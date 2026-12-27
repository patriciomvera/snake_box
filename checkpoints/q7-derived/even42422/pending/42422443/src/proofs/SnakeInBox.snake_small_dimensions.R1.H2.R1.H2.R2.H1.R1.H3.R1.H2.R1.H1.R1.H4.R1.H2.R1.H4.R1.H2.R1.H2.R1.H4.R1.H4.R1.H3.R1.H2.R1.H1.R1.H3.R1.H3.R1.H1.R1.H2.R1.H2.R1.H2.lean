import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 221207) (lf 9664462864) (lf 221207) (lf 221207)) (node (lf 1053955576127045770) (lf 1098953083654234120) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 8560027917512914272268) (lf 16175194287) (lf 16175194287))) (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 8855301932278463594524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 1099000915631702052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 103364025614356) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2007229) (lf 1135002771930857516) (lf 2007229) (lf 2007229)) (node (lf 16913219796) (lf 909830485197799484) (lf 16913219796) (lf 16913219796)) (node (lf 1007727) (lf 765703203366191142) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 981891932828155950) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 12885688384) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 7231790284410349322248) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 127557442535506) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 1826959) (lf 837753097467265048) (lf 1826959) (lf 1826959)) (node (lf 44535523106831) (lf 909832137485139980) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 9396125708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5033287691) (lf 119857706909763) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 9298275991627431346204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916741) (lf 882810541734133802) (lf 14295916741) (lf 14295916741)) (node (lf 141303956283625) (lf 7305793440084505690132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 936836693155233928) (lf 100060054863912) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581239) (lf 13825065004) (lf 1581239) (lf 1581239)) (node (lf 1585337444088922144) (lf 122608700719172) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 9002956955159259398182) (lf 2105473) (lf 2105473))) (node (node (lf 10805780617) (lf 864793393975787578) (lf 10805780617) (lf 10805780617)) (node (lf 11806492703664705601568) (lf 16912449632) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 9002776794681489833992) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506473) (lf 7748569357542543196210) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 10805780625) (lf 105563317338136) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 936830092729516052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 927831143100301328) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 981884780365135912) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 13289119814) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 91270471270436) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 131952334995496) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 1135039055815114796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 111063493083210) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 891806191956049962) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182341) (lf 122606687084582) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 9002812823478508863496) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 9003056046445689634876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 1116978477548240924) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131955422773392) (lf 882810541331480612) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724918087124272316500) (lf 6567779561946705330196) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301739535) (lf 89620398571544) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 14227767336) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072629275) (lf 16376127604) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889492541) (lf 7453367401470543560740) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312389) (lf 117660831105068) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 9298239977124063477814) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 115461874925636) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 1080983770423492698) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177349128326) (lf 860285394489851912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 1044909887589253128) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1044943972449714246) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 86441664369572614215221262) (lf 954842292282884112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529803) (lf 860268902083624972) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 116558702215196) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 882796792805621798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 114359142055956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728584) (lf 864780749122306076) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443023509) (lf 100062001020972) (lf 16443023509) (lf 16443023509)) (node (lf 138553096568988) (lf 891820484734795844) (lf 138553096568988) (lf 138553096568988)) (node (lf 2105591) (lf 111061815083046) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 9298113881832055013440) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 1080947480969150488) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 1098983321835044876) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507124957392) (lf 9002812825677532119052) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 116553870049320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007253) (lf 936853737262678058) (lf 2007253) (lf 2007253)) (node (lf 2040053) (lf 882786898073387028) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 105564055535656) (lf 1812111379) (lf 1812111379)) (node (lf 2040001) (lf 16643981356) (lf 2040001) (lf 2040001)) (node (lf 942181) (lf 936857580520210502) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 107763548586026) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231151776) (lf 8855392031758801862734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 111059801817096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 945853785531105330) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 131951596797976) (lf 1335331) (lf 1335331)) (node (lf 5436465169) (lf 1044916484390510612) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8560199054298754662412) (lf 16577880243) (lf 16577880243))) (node (node (lf 80999653353768227677749252) (lf 981891930814890000) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594852366) (lf 12482723880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711868629) (lf 14966931530) (lf 16711868629) (lf 16711868629)) (node (lf 16846315739) (lf 103365099356196) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 138549404860456) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 116559910174766) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 1044949469739343952) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 115460666966066) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 122608834625599) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960523) (lf 9002857859474782650376) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 891820485607211076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 85768349777948) (lf 30239724216359) (lf 30239724216359)) (node (lf 63227757764691) (lf 1004411579561197604) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662549) (lf 8560027921910960783380) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301985295) (lf 10939990040) (lf 5301985295) (lf 5301985295)) (node (lf 12550856883) (lf 16912449576) (lf 12550856883) (lf 12550856883)) (node (lf 16846119123) (lf 1004410480989077554) (lf 16846119123) (lf 16846119123)) (node (lf 14020102025499227553852) (lf 7453376408669798318116) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1677910035) (lf 13087014956) (lf 1677910035) (lf 1677910035)) (node (lf 68723570745373) (lf 9150449853951027707962) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 6936606350433440595976) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 114362497499206) (lf 3178773) (lf 3178773))) (node (node (lf 10805813397) (lf 1117024662070427760) (lf 10805813397) (lf 10805813397)) (node (lf 6107553867) (lf 891787499385962504) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 1098989367538319434) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 1564833) (lf 702645107438092312) (lf 1564833) (lf 1564833)) (node (lf 7315480589) (lf 12818939916) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946281) (lf 9002776796880513089548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747504683) (lf 136349911810076) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 936839988334166054) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623476) (lf 134150351650836) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 114908697059465) (lf 963877533110681628) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 102261024309292) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 936856481008582724) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 134151559610406) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 963877534855512118) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 738665112927502344) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7674728338052042227762) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 4362346521) (lf 10200907800) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 9932890132) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 846753703007846412) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 107212047745040) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 136347495268392) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416725) (lf 122606955888682) (lf 16443416725) (lf 16443416725)) (node (lf 2040041) (lf 9002920916466635718676) (lf 2040041) (lf 2040041))) (node (node (lf 5570453523) (lf 116561319460904) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 116554675683372) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 108858899685446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 11409391658) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644171) (lf 13826023502) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 1080980466318442580) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 9127690248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 7453367414664683094076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 9150666008041444212760) (lf 417827) (lf 417827)) (node (lf 7584096337) (lf 122605479493652) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 936825695555420172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 1080971122617221136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 1135009369000722472) (lf 131403384971407) (lf 131403384971407)) (node (lf 14363033752) (lf 14093639762) (lf 14363033752) (lf 14363033752)) (node (lf 16846119099) (lf 114360215797796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 102265520603180) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 8855274924974350483510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 1044950569250971730) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 107764756545596) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 1080977173353726030) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 134153237332063) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 9002893888271801679880) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 909834884116725828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 30239724199943) (lf 8855256896282189807644) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 945860936114782244) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549845) (lf 747678909252026388) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 107212585041944) (lf 13892722831) (lf 13892722831)) (node (lf 1548467) (lf 131948912312360) (lf 1548467) (lf 1548467)) (node (lf 16846119067) (lf 945860937054306354) (lf 16846119067) (lf 16846119067)) (node (lf 16980598973) (lf 909817291930681380) (lf 16980598973) (lf 16980598973))) (node (node (lf 5838921751) (lf 138551552344108) (lf 5838921751) (lf 5838921751)) (node (lf 11658900736126696652828) (lf 138550948364346) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16443547813) (lf 7748263089678137262088) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 115462277578826) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 864770297587662864) (lf 103914386137229) (lf 103914386137229)) (node (lf 6107521035) (lf 1004413776705437704) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 7748299120674179547148) (lf 7584210991) (lf 7584210991)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 1138823) (lf 1138823)) (node (lf 1564827) (lf 8855139800492854706200) (lf 1564827) (lf 1564827)) (node (lf 7315431437) (lf 882782497342480396) (lf 7315431437) (lf 7315431437)) (node (lf 13577312605488510992464) (lf 111060070252556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1138699) (lf 107214597963811) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 9150566931048665137180) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1745107) (lf 122606687453222) (lf 1745107) (lf 1745107)) (node (lf 16712130805) (lf 7674647256766074994708) (lf 16712130805) (lf 16712130805))) (node (node (lf 114909770817673) (lf 1135014318951071772) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282388647) (lf 105559559241772) (lf 12282388647) (lf 12282388647)) (node (lf 1827031) (lf 1044942872669577284) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 9002893904764476096550) (lf 2023663) (lf 2023663))) (node (node (lf 10805780629) (lf 1080971125167358006) (lf 10805780629) (lf 10805780629)) (node (lf 1564847) (lf 14362083414) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 93467615510536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 7748524321546269409330) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 6510092321) (lf 1134990677302935576) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297862) (lf 1004410478975811604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 7674728317161321299980) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 837769590141796392) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672278) (lf 12819333180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 1044916484659019796) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 6442778659) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 131948912312364) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876163) (lf 936859779543466058) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 7453367404769078444074) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 14631329882) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 7453286321284087955464) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 909830486070214716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 837755296490520604) (lf 1466531) (lf 1466531)) (node (lf 132505178595473) (lf 860280998322323492) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 1044912086612508684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85771571798148) (lf 878287699444989976) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 1080969471201902632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644735128) (lf 15571083368) (lf 16644735128) (lf 16644735128)) (node (lf 68727732084797) (lf 134151425392676) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537345173) (lf 1597484) (lf 10537345173) (lf 10537345173)) (node (lf 35738222026781) (lf 8855364996966898057270) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 127550597431391) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 12617351228) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 981902379597906006) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821735768159698950) (lf 1004393985495842824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194667) (lf 9002920909869565952008) (lf 7584194667) (lf 7584194667)) (node (lf 3522875) (lf 945863681135755332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 9150422815860589019164) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 105014367191076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 7674611227969055965204) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 107212853018652) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 1135039055815114792) (lf 16443138213) (lf 16443138213)) (node (lf 16980336853) (lf 1098983324385181746) (lf 16980336853) (lf 16980336853)) (node (lf 1153060609606975676) (lf 9003056033251550101540) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 9298239979323086733370) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 6051198663690790535176) (lf 7449944167) (lf 7449944167)) (node (lf 3277083) (lf 115462680232016) (lf 3277083) (lf 3277083))) (node (node (lf 6936696433977169445004) (lf 1080943082922672144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 1044909887320743944) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 6125057699778824273932) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 221199) (lf 131951059927056) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 738667311950757900) (lf 16040943823) (lf 16040943823))) (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 12819152934) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907356971112272592904) (lf 878301993364799516) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1351829) (lf 12214255660) (lf 1351829) (lf 1351829)) (node (lf 14631469212) (lf 945859282216828988) (lf 14631469212) (lf 14631469212)) (node (lf 974959) (lf 97867675353126) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472861) (lf 131954281152576) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798663) (lf 7453151213295266594824) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 14093746258) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 8191210140627507527822) (lf 10200875032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 105012756578316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 134149814779916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885902347) (lf 138549404860483) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064422562) (lf 100059182366760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416787) (lf 882798991828877354) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 7453367392674450538516) (lf 17249018101) (lf 17249018101))) (node (node (lf 936836693155217544) (lf 107214597963816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1499289) (lf 14227767340) (lf 1499289) (lf 1499289)) (node (lf 12987084341976450596896) (lf 1098986074036666436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 9003056034351061729318) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319065) (lf 13087752250) (lf 1319065) (lf 1319065)) (node (lf 1441222253865320480) (lf 138554572243056) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 97865662087176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 936846586276347954) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 864774697781821464) (lf 12953329817) (lf 12953329817)) (node (lf 1712209) (lf 1004417076045676564) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 8560181039900245147660) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 927848735286345744) (lf 1946296333) (lf 1946296333)) (node (lf 25841409253391) (lf 100062001020968) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036119) (lf 13288333382) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 93469494558756) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 131954482479144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 1135043453861691436) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 111057922941002) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 103366038880306) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 125358554259650) (lf 1564767) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 7231970428395444469768) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 1098981670956924988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 1134992876326158364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16107839632) (lf 882795693293994020) (lf 16107839632) (lf 16107839632)) (node (lf 13724936101522781798484) (lf 7305649324896429572116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239499) (lf 107212584615960) (lf 3154239499) (lf 3154239499)) (node (lf 11289668611578869858322) (lf 786472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12765696389844703002650) (lf 16375513183) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727329366077) (lf 8560172045895129923620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 119857706909740) (lf 14295474325) (lf 14295474325)) (node (lf 35738221912093) (lf 105565599039546) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 6272523563778688778248) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))) (node (node (lf 10537361549) (lf 131952334995552) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575395639430) (lf 882780300131205128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194605) (lf 1098953083654602760) (lf 7584194605) (lf 7584194605)) (node (lf 3375425) (lf 8560226109981379395658) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 1319067) (lf 8855391997673941401616) (lf 1319067) (lf 1319067)) (node (lf 5436432397) (lf 1004384090159480844) (lf 5436432397) (lf 5436432397)) (node (lf 16040714415) (lf 7231871351402665394188) (lf 16040714415) (lf 16040714415))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 119857237147676) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 1004410480183771174) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 115458653700116) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512712200) (lf 13087506460) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1098981675118133396) (lf 1080963973643681836) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16913170588) (lf 1004411581708681284) (lf 16913170588) (lf 16913170588)) (node (lf 2105583) (lf 114360350015526) (lf 2105583) (lf 2105583))) (node (node (lf 18143619751945) (lf 13087719478) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 9298239982621621616704) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 6272631650169745866760) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 16375513196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1134990677302902808) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300559) (lf 747678908379611156) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 7231970430594467725324) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10403029131) (lf 89619861667856) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 119852807585832) (lf 33538124898341) (lf 33538124898341)) (node (lf 1745045) (lf 945860936517435434) (lf 1745045) (lf 1745045)) (node (lf 17249018089) (lf 891794097328144404) (lf 17249018089) (lf 17249018089))) (node (node (lf 3422724115) (lf 1335336) (lf 3422724115) (lf 3422724115)) (node (lf 2039961) (lf 16912449580) (lf 2039961) (lf 2039961)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 108863060230186) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378251) (lf 1116999922454822970) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 1117005965339394126) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 114358336749576) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375405) (lf 1044932977333436466) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 1080947480969609240) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 81371108728852) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 909804097791148044) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 89619862126608) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 954865381221548072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150809) (lf 13959299135) (lf 14430150809) (lf 14430150809)) (node (lf 16846315707) (lf 107763145932836) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 107214061027372) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 131953073193006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 114356457824336) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 127555295051826) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 113260637192270) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 114362027860048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266891) (lf 7453367386077380771848) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 7674755369545411149892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 1116978477548273692) (lf 56628003282983) (lf 56628003282983)) (node (lf 47834460741651) (lf 909832139095752740) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582645) (lf 738671709997269012) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956875) (lf 13087473688) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 116554675683368) (lf 12550824083) (lf 12550824083)) (node (lf 14698569883) (lf 1004411580500721714) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025498824900668) (lf 891802893421166628) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3691192343) (lf 131954482479148) (lf 3691192343) (lf 3691192343)) (node (lf 11658630518499585654812) (lf 119859250413626) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15638241477) (lf 7231754255613330292744) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 13288439878) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 684626314640162832) (lf 103914654638221) (lf 103914654638221)) (node (lf 7181295691) (lf 1004411577682149384) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 7231790286609372577804) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 9003056058540317540434) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 1826977) (lf 6715317487938654404632) (lf 1826977) (lf 1826977)) (node (lf 7315529797) (lf 9396019212) (lf 7315529797) (lf 7315529797)) (node (lf 70926084186217) (lf 97865930522636) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83572078723204) (lf 3539327) (lf 83572078723204) (lf 83572078723204)) (node (lf 58827026571307) (lf 138548935098396) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 1004418176765280294) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623464) (lf 7231925398996240449556) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437260579116744491030) (lf 1116994970222805036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778327) (lf 1004417079266902084) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 7748515307749944885286) (lf 2056431) (lf 2056431))) (node (node (lf 10268893321) (lf 981884785264377910) (lf 10268893321) (lf 10268893321)) (node (lf 1581247) (lf 14227865684) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 8560172053591711318066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 83569326522392) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 14966489108) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 9002857861673805905932) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 819744752043212816) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 138546786959400) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416773) (lf 1098983323848310826) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 936830093601931284) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 117660831105064) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 1117009263874179116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 122608834936902) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 134151828045866) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107127819) (lf 14227767331) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 1117024657037197408) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 134149546344456) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 7674728343549600366652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 9298239960631389061144) (lf 1351843) (lf 1351843)) (node (lf 6510223377) (lf 1098983322371915796) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 9002947933666353479692) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 1116999919636250640) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384938639) (lf 12885426216) (lf 131403384938639) (lf 131403384938639)) (node (lf 136353804877976) (lf 14966997074) (lf 136353804877976) (lf 136353804877976)) (node (lf 9298289549712696230074) (lf 115459727441956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 107214866432044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 115461539594322) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 108864268189756) (lf 3326211) (lf 3326211))) (node (node (lf 33537319477269) (lf 981901280086278228) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664488512300269574) (lf 666607518017028104) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 891787500258377736) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 9002920942854914785348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 102265050841116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 945846088077295652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 93468420816916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 1080971123154092056) (lf 11745222795) (lf 11745222795)) (node (lf 1466533) (lf 136347495694376) (lf 1466533) (lf 1466533)) (node (lf 138003407855819) (lf 1044940128856637490) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 9002920925262728740900) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893331) (lf 878301994572759086) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 9150566947541339553850) (lf 12953559227) (lf 12953559227)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 127556905664586) (lf 3326229) (lf 3326229))) (node (node (lf 10537312397) (lf 9664036880) (lf 10537312397) (lf 10537312397)) (node (lf 58829174300683) (lf 936823495659749384) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 8559955859918876213260) (lf 7449960527) (lf 7449960527)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 1826971) (lf 9150287705672744402968) (lf 1826971) (lf 1826971)) (node (lf 1495254455284219916) (lf 882810539720867852) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 13577380161132323242064) (lf 114358605185036) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 102265520676922) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 1080949679992864796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295916741) (lf 1099000915765919782) (lf 14295916741) (lf 14295916741)) (node (lf 16712130793) (lf 8560090972305744085012) (lf 16712130793) (lf 16712130793))) (node (node (lf 720655664502898824) (lf 10939105320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282290327) (lf 1080969471201902636) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 107759387836479) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 909818391442309158) (lf 1958111) (lf 1958111))) (node (node (lf 10268876937) (lf 1116999922186387510) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 14630518874) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 7231889363602151653384) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 891810590002561074) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 10805813401) (lf 9297942723055982067736) (lf 10805813401) (lf 10805813401)) (node (lf 8191291231262545068174) (lf 891817739512496148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332435) (lf 7748515293456293724172) (lf 8255332435) (lf 8255332435))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 12214255656) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 13154902084) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 9003056024455457079316) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 10939531304) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 136347495694380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 945866978798223434) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 7748515309948968140842) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361547) (lf 1335392) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 105012488036360) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 7748434226463977652232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162419) (lf 936852083834486844) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 864776894657396764) (lf 1351717) (lf 1351717)) (node (lf 16107839694) (lf 12819136548) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 9003056020057410568204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 83565568352280) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1116998268757737512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 1564780) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 7453286336677250744356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117108525703317) (lf 113262784528428) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311931) (lf 8855419040162426601526) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 134153237332076) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 134153036005436) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799912972) (lf 117660831187030) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023109831) (lf 860280996443275272) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501035) (lf 9002947931467330224136) (lf 8389501035) (lf 8389501035)) (node (lf 3178813) (lf 1044942872938086468) (lf 3178813) (lf 3178813)))) (node (node (node (lf 22541666164743) (lf 3219847) (lf 22541666164743) (lf 22541666164743)) (node (lf 819750800901554310) (lf 105563585773596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222074355730) (lf 90167202013220) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 7748398204264028389396) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 89620667007004) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 864786790262095916) (lf 16443138197) (lf 16443138197)) (node (lf 14698586269) (lf 882808887433527356) (lf 14698586269) (lf 14698586269)) (node (lf 1056891) (lf 1098968476817391652) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 9298276008120105762874) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 81372987424776) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 127557308317776) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 105562780467216) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 105012488142856) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 90169349013516) (lf 16175194347) (lf 16175194347)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 90119) (lf 90119)) (node (lf 188431) (lf 7822347307946563190800) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 9002749775282748817420) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 9298023790048298139676) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056162730178) (lf 14966636582) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389073414974177288) (lf 837759151358033948) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2007205) (lf 954863182198259756) (lf 2007205) (lf 2007205)) (node (lf 138553096568988) (lf 103361341284412) (lf 138553096568988) (lf 138553096568988)) (node (lf 115457138689183988937637950) (lf 103365233573926) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7896026202252887867526) (lf 837769597188259894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 136352327729216) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 7748299118475156291592) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 954846689523728408) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 76973062479884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731804368) (lf 7231925394598193938444) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033385995) (lf 878285499884830736) (lf 5033385995) (lf 5033385995)) (node (lf 1053937981793255562) (lf 105557411594280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916693) (lf 891817740988891178) (lf 14295916693) (lf 14295916693)) (node (lf 16712114409) (lf 7748515297854340235284) (lf 16712114409) (lf 16712114409))) (node (node (lf 1204243) (lf 102265520603176) (lf 1204243) (lf 1204243)) (node (lf 2039991) (lf 786476) (lf 2039991) (lf 2039991)) (node (lf 12987084341976450596896) (lf 1099000917779185732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067569) (lf 97867943788586) (lf 8658067569) (lf 8658067569))) (node (node (lf 1253513) (lf 927843788759089210) (lf 1253513) (lf 1253513)) (node (lf 12953559201) (lf 138555109113976) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860044900) (lf 103363220307976) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 9002947954557074407474) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 12953329809) (lf 116558433779736) (lf 12953329809) (lf 12953329809)) (node (lf 6510223439) (lf 945837291984273428) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020038157) (lf 963877532305375248) (lf 3020038157) (lf 3020038157)) (node (lf 61026049810471) (lf 1080963973643681832) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 14966898758) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 7674611236765148987428) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 136347495456808) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 7822239238048180518958) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1098989372571549770) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 107764085456946) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 116561454579844) (lf 105015306608690) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742795) (lf 7453331357280361742344) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 125355399856260) (lf 10469343260) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 1004410480049553444) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 7453223277486374420500) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301723147) (lf 878301993096364056) (lf 5301723147) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 16107044904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696389844702937114) (lf 16376389748) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227619436) (lf 882795694166409252) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7822122132367603810436) (lf 119859854393388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311917) (lf 864793389479493690) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 13154222148) (lf 3490065) (lf 3490065))) (node (node (lf 12684861595) (lf 131954482479200) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489704943750) (lf 1004410478170505224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973)) (node (lf 3408193) (lf 936859780415881290) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1116971880478933008) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 860277698176778252) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 93467883945996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333122667058085896) (lf 10469769244) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929206034056095482002) (lf 1004411579695415334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 127553281785876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 927848736091652124) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1116992771199516716) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 127554489745446) (lf 2105567) (lf 2105567))) (node (node (lf 1261025489527685140) (lf 927848737836482614) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516155) (lf 9298276011418640646208) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 90169080578056) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 7231970451485188653106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 819738698689380376) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967751) (lf 860280997248581652) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 7453331359479384997900) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476770955) (lf 107212047712272) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 6442811432) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416773) (lf 105014769844266) (lf 16443416773) (lf 16443416773)) (node (lf 17249018089) (lf 9002902902068126203924) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570207763) (lf 1597480) (lf 5570207763) (lf 5570207763)) (node (lf 16711688345) (lf 113256140750892) (lf 16711688345) (lf 16711688345)) (node (lf 942183) (lf 1004418178912763974) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 114360618450986) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 13087801408) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 9150666037728258162766) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 115457848393736) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391789) (lf 9003056040948131495986) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 1116976278525444120) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 105013293449236) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 107212048171024) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 102261024309288) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711852185) (lf 13959422032) (lf 16711852185) (lf 16711852185)) (node (lf 16846250203) (lf 108862657576996) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980732527781374738436) (lf 100066497314860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 9298276001523035996206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 122609506025552) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 11946262578) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 113262784675918) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 127556167467103) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 7748515291257270468616) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 7748542345840383574084) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 30239321546759) (lf 95667980976156) (lf 30239321546759) (lf 30239321546759)) (node (lf 63228026200147) (lf 909817291058266148) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114389) (lf 9002749779680795328532) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956871) (lf 927848735823216664) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 1080980466318344232) (lf 16308986035) (lf 16308986035)) (node (lf 16846119115) (lf 1004413779524010034) (lf 16846119115) (lf 16846119115)) (node (lf 16980599029) (lf 9002902910864219226148) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838675991) (lf 138549404860460) (lf 5838675991) (lf 5838675991)) (node (lf 11658900736126696767532) (lf 12483035194) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638241445) (lf 7305541231908302716936) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 134153707094086) (lf 3227925) (lf 3227925))) (node (node (lf 10805813389) (lf 9664004112) (lf 10805813389) (lf 10805813389)) (node (lf 5302214667) (lf 909832137216704520) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 7305577262904345001996) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 1099005860212736104) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1335429) (lf 1335429)) (node (lf 1269911) (lf 7084252369413516525592) (lf 1269911) (lf 1269911)) (node (lf 5436383245) (lf 14966423564) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 103363488743436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83572548509830) (lf 107212852977692) (lf 83572548509830) (lf 83572548509830)) (node (lf 32438613270539) (lf 9150512887853136592924) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327135158293) (lf 1044926379995160614) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756607080) (lf 7305712375291212873748) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 114908697043081) (lf 107212853477404) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503578646) (lf 12885426220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 8560172046994641551398) (lf 2056415) (lf 2056415))) (node (node (lf 10268893321) (lf 981891933365026870) (lf 10268893321) (lf 10268893321)) (node (lf 1564859) (lf 131955623329876) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 882803390747803698) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 4362346513) (lf 1080947480969183256) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717199) (lf 860285395295158292) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 7305793435686459179020) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 878301992559493136) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 11677319208) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 12819251250) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 9002947938064399990804) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 119857706909736) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487963) (lf 1135023662652096556) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 1098987173548294214) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 7231925411090868355114) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 14228676692) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1135039055815114848) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 6936777487219280986120) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 882808888305942588) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 7583965201) (lf 1099000914557960212) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867123) (lf 8560235083095773691916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771571798154) (lf 1134996725959720976) (lf 85771571798154) (lf 85771571798154)) (node (lf 855780147877691534) (lf 954868679756480552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136353804877976) (lf 15570821224) (lf 136353804877976) (lf 136353804877976)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 105564055535660) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1548349) (lf 12214599734) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 115455969452114) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 114361826410556) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 116561319559252) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 1004384089891045384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 9002902895471056437256) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 936856481880997956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 837755299040804892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 1004418176631062564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 7231889370199221420052) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1116999920173121560) (lf 13892706443) (lf 13892706443)) (node (lf 1466517) (lf 138546787385384) (lf 1466517) (lf 1466517)) (node (lf 120410684874907) (lf 105015306715186) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050813) (lf 9002947946860493013028) (lf 17249050813) (lf 17249050813))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187741) (lf 1080966172667281466) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099005867796758692) (lf 630578721870413832) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424537) (lf 13556875338) (lf 3424537) (lf 3424537))) (node (node (lf 12684861589) (lf 927820693310373904) (lf 12684861589) (lf 12684861589)) (node (lf 58829979607051) (lf 945860934235734024) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960495) (lf 666609717912698892) (lf 7449960495) (lf 7449960495)) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1237135) (lf 9297861658262689251352) (lf 1237135) (lf 1237135)) (node (lf 1495254455284170764) (lf 882782499154460684) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 13577380161132323209296) (lf 115458116829196) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033271307) (lf 105564055560256) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 1116978477548699676) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416787) (lf 12819185706) (lf 16443416787) (lf 16443416787)) (node (lf 16712130793) (lf 801722104780570644) (lf 16712130793) (lf 16712130793))) (node (node (lf 936828446616682632) (lf 13086588968) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16577388711) (lf 1116998268757737516) (lf 16577388711) (lf 16577388711)) (node (lf 1585337444088922192) (lf 107764958199876) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1958079) (lf 9002920926362240368678) (lf 1958079) (lf 1958079))) (node (node (lf 10268876937) (lf 1135007172595253302) (lf 10268876937) (lf 10268876937)) (node (lf 1441187619047702560) (lf 16107044960) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 7748542335944778924082) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 9297978751853001097240) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297806) (lf 891794096455729172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332403) (lf 8560172032700990390284) (lf 8255332403) (lf 8255332403))) (node (node (lf 24740957888523) (lf 10939924496) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723149) (lf 927841584031383592) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134471) (lf 13154115652) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 1098959680724369428) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 6442999848) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 138546787385388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 8560172049193664806954) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550643867) (lf 1597536) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 105012756471820) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 8560090965708674318344) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227955) (lf 945859283089244220) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 55528357437477) (lf 10469310492) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027440272) (lf 14966620196) (lf 14027440272) (lf 14027440272)) (node (lf 112434676557187077582389332) (lf 1098955282677858316) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973579) (lf 83567380332568) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1135012667535654952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 884831) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 7748434241857140441124) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876933) (lf 116561319460908) (lf 10268876933) (lf 10268876933)) (node (lf 33539064438813) (lf 1080963973644025910) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 134155384815724) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 111063828348996) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 12818907144) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792478765) (lf 945830695786921992) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244349) (lf 9003056050843736145988) (lf 3244349) (lf 3244349)))) (node (node (node (lf 22541666164741) (lf 3375485) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981531652258) (lf 7822284264148849655836) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410953392339) (lf 122606553235492) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 765693307761541140) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 107212853051420) (lf 1187857) (lf 1187857)) (node (lf 1548453) (lf 11677319212) (lf 1548453) (lf 1548453)) (node (lf 16980336797) (lf 1004410481660166204) (lf 16980336797) (lf 16980336797)) (node (lf 1056879) (lf 93469628776486) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 954870335063883822) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 116561118134336) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 6567707497755597504520) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 13959528528) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 113259361976336) (lf 270359) (lf 270359)) (node (lf 1053962173398212802) (lf 74774039224328) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 7231862344203410636812) (lf 16175194343) (lf 16175194343)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 516119) (lf 9150512881256066826256) (lf 516119) (lf 516119)) (node (lf 5436432453) (lf 1099000913752653832) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 6272640659568023879692) (lf 16040911055) (lf 16040911055))) (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 113260167282716) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043744303020015894674) (lf 1004400584578973734) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 111060607123476) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 878304192388087836) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2007189) (lf 963870381587218476) (lf 2007189) (lf 2007189)) (node (lf 16913219740) (lf 103361341546556) (lf 16913219740) (lf 16913219740)) (node (lf 2105595) (lf 108862791794726) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 878304194132918326) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730652) (lf 138551351017536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 666607518889443336) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 15570141288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 83569326489624) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 122604942622732) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541480) (lf 8560090967907697573900) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 360488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745093) (lf 909832139498405930) (lf 1745093) (lf 1745093)) (node (lf 16712114409) (lf 8560172037099036901396) (lf 16712114409) (lf 16712114409))) (node (node (lf 1543675923) (lf 107214866432040) (lf 1543675923) (lf 1543675923)) (node (lf 1581209) (lf 16107044908) (lf 1581209) (lf 1581209)) (node (lf 843877) (lf 909835982755938374) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 103365502009386) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 107214866743354) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 954876377143345230) (lf 17248559293) (lf 17248559293)) (node (lf 108807751488355205487820840) (lf 107761266884616) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260715) (lf 8560235103986494619698) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 864779649611399312) (lf 10201333784) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7583965263) (lf 1004418175557320724) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 7674755338759085572108) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020136461) (lf 981874338628845584) (lf 3020136461) (lf 3020136461)) (node (lf 61026049777679) (lf 864793387331960872) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 13557555274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 97867541135396) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 136352529055784) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 7822257252446690033710) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 945870277333106768) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 114361155321906) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 107764958093380) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 846751503984590856) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 7748524331441874059332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 954848888547016732) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 891817740586237988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 7674584206371291693076) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 837759151089598488) (lf 5301723143) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 16643981352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14698569931) (lf 882803389875388466) (lf 14698569931) (lf 14698569931)) (node (lf 14020102025499227619388) (lf 9002893903664964468772) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1237015) (lf 10939531308) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 6567671468958578475016) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833))) (node (node (lf 88521223348365) (lf 136352529055840) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 891817738707189768) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 81373255860236) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 1044946171472969802) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 1319055) (lf 9150666003643397701648) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 860280996711710732) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 7231889365801174908940) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 909818390569893926) (lf 1744981) (lf 1744981)) (node (lf 70926621122665) (lf 9932996628) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 114908697059469) (lf 954870333855924252) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 12482723884) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 936856487451033668) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 11140956198) (lf 2105535) (lf 2105535))) (node (node (lf 1261025489527685128) (lf 954870335600754742) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 516151) (lf 13825212494) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 7453223270889304653832) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 7453367409167124955186) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 864774695634173976) (lf 2214797329) (lf 2214797329)) (node (lf 114912858267791) (lf 12819005460) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663492304) (lf 7674692288364302270476) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624254603) (lf 89619861700624) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 131948911886376) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295802005) (lf 93465736896554) (lf 14295802005) (lf 14295802005)) (node (lf 2105593) (lf 909808495837659156) (lf 2105593) (lf 2105593))) (node (node (lf 3422773267) (lf 113262784528424) (lf 3422773267) (lf 3422773267)) (node (lf 136352328237208) (lf 1117005965339246636) (lf 136352328237208) (lf 136352328237208)) (node (lf 942187) (lf 1044943972181205062) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 127554758180906) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 105564055797824) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 981901273442500692) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 127552476479496) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440941) (lf 1098976173398786098) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 1134990677303361560) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 81371108990996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 8560226075896518934540) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 1080953530431176720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 1116994970222805032) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644751572) (lf 14094426194) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 111061680865316) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187346) (lf 107214597963820) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150620029082) (lf 7822257256844736544822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 1098992671106433104) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 134152364916786) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1080977171206242382) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151012359) (lf 12818677855) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 882780301003620360) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8560199085085080240196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 56628540153895) (lf 9297942725255005323292) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033483997203) (lf 1004417077119418404) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 954870333587488792) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1135023662652096552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698504347) (lf 936846585403932722) (lf 14698504347) (lf 14698504347)) (node (lf 139105067245757) (lf 8560199067492894195748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175955) (lf 138546787147820) (lf 3691175955) (lf 3691175955)) (node (lf 11658900734477227884572) (lf 131953878499386) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443547845) (lf 7453115184498247565320) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 114362765934666) (lf 3277077) (lf 3277077))) (node (node (lf 12684894365) (lf 1116971880478474256) (lf 12684894365) (lf 12684894365)) (node (lf 7181393995) (lf 909801897895477256) (lf 7181393995) (lf 7181393995)) (node (lf 7584211023) (lf 7453151215494289850380) (lf 7584211023) (lf 7584211023)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 1269903) (lf 702645111196188696) (lf 1269903) (lf 1269903)) (node (lf 7315529741) (lf 860285394758287372) (lf 7315529741) (lf 7315529741)) (node (lf 111225898279995991999184976) (lf 107761535320076) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83572548509828) (lf 89620667195420) (lf 83572548509828) (lf 83572548509828)) (node (lf 58827831877675) (lf 9298113862040845713436) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 91266713640998) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 7453286327881157722132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114909770817677) (lf 1080971123422527516) (lf 114909770817677) (lf 114909770817677)) (node (lf 11437512784544503480342) (lf 954868679756480556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827035) (lf 1044942878508122180) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 882796793678037030) (lf 2056383) (lf 2056383))) (node (node (lf 1253527) (lf 107214598307894) (lf 1253527) (lf 1253527)) (node (lf 1564855) (lf 136353669906516) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 9002758780282980319240) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 7453376416366379712562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 6509830161) (lf 1116976278525018136) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 882786897200971796) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896979) (lf 7453367388276404027404) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 837759150552727568) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 1135002771930857512) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 14966734898) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 8560235087493820203028) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 119859854393384) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232307) (lf 1117012562409111596) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 7305793452179133595690) (lf 17249050873) (lf 17249050873))) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 1135043453861691488) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 7231925392399170682888) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 891816087560699964) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 819740897712603164) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 1004393987374891044) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306159701) (lf 9002956940865608237068) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85771370446980) (lf 1135014318145765392) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 105559559241768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644751512) (lf 15570108511) (lf 16644751512) (lf 16644751512)) (node (lf 68727732084845) (lf 11006738468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 1335340) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026797) (lf 138550679928886) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 122609640243282) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 127555966140476) (lf 3383707) (lf 3383707))) (node (node (lf 10477894764999764770828) (lf 1080980471888609364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504384708614) (lf 747672311309844488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 909801898767892488) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 8560235113882099269700) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 8855274910680699322396) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 1044940127917113380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 7305676346494193844244) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 89620666974236) (lf 11745222791) (lf 11745222791)) (node (lf 2007219) (lf 1117024657037197352) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 122607492759602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549821) (lf 1044925280752042020) (lf 16980549821) (lf 16980549821))) (node (node (lf 12282175639) (lf 11678277678) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472891) (lf 1116994970223116346) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 134153975529546) (lf 3490073) (lf 3490073))) (node (node (lf 12684861581) (lf 79171280011280) (lf 12684861581) (lf 12684861581)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 1564815) (lf 83565836828696) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 1004410478438940684) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 127552744914956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2885804043) (lf 1597475) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 9298239962830412316700) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 860285396771553322) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 846758101054357524) (lf 2040055) (lf 2040055))) (node (node (lf 936836693155233932) (lf 100059182333987) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 1135012667535654956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 107759388057668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9445859000902036996286) (lf 8560235097389424853030) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1253525) (lf 1135014320695902262) (lf 1253525) (lf 1253525)) (node (lf 1441222253865320508) (lf 16643981408) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 62129454243881) (lf 765686710691774472) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457321) (lf 8560199075189475590194) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 12953329821) (lf 9150422813661565763608) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 909808494965243924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 882782500026875916) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946263563) (lf 13087408144) (lf 1946263563) (lf 1946263563)) (node (lf 11068532865973856059404) (lf 963870381587218472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134423) (lf 14966882372) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 6272640672762163413028) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 13087014952) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1117024657037197356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1044946171204460618) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 882798992701292586) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 105013293342740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880548) (lf 801715507710803976) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277107) (lf 1044938474891575356) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 85768349745180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131955422773392) (lf 1004400584444756004) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681444) (lf 90169885884436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 107212584583192) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 13825065000) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1826924) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558077) (lf 846766897147379748) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14295441557) (lf 117658683621420) (lf 14295441557) (lf 14295441557)) (node (lf 68723570860077) (lf 1135007169977778230) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 114362363281476) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 119859854442586) (lf 10537361557) (lf 10537361557)) (node (lf 963883583311200390) (lf 14966390792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389533805) (lf 9002956938666584981512) (lf 8389533805) (lf 8389533805)) (node (lf 3277117) (lf 1098986069003436100) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 864776896805077020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605092925651) (lf 1098983323445657636) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 97866467393556) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 878297595318222876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548437) (lf 95663954444332) (lf 1548437) (lf 1548437)) (node (lf 16980287645) (lf 1004411581171810364) (lf 16980287645) (lf 16980287645)) (node (lf 1007735) (lf 6936741474914936373286) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 119859653066816) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 134154378182736) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 116557896908816) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 122604674187272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 7453223273088327909388) (lf 16175194319) (lf 16175194319)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p25222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12161dd848486a70e541a9434d872a0d321a5c39506950a0612a828084fb095413e428384aa0a0a153c257054d12361dd848c890f0eec243427b84aa09ea1f1c3b707c5131e28c84c6a0130e5480442ef84b20bba154c25705510f861db83e087bb0edc1ee43df876e0f7a200c3b90801100e1dc840289170eec24544f78a2e13da800c3b920010f961db83e4a18f0eec86350b384ae42ca2a7c54f21a1426611f9098a233013c80f462f84aa18ba25ac0510969445e09582e52122054a88ac12100da09fa889c18d222320e43bac8730ee9443e1488ec285b309ec140859305b1443616a80f701de02323c2c7850411442e01f83bea213054c883d0a1077d209641f88248f9321cc3e4510580da088a881c6010c4d44061208120a1ff198487ec3bf21f71fdc43550f98256434a87bc23f0751090e12183a8a1eb1dc443542d38e3e0b4c11143e580ea165c1f246c184b21b1c36082eea1e703dc079802a877f0eb41df50f1802e14e406c50ef8a82007c13f50ed8a1e1cd429050eb86b24312244c3bb091143a61b190c4a1cf0e640779032a1cb094c02390c91faf14cc06c481f84a6163c844800f0501119e24b84951fad071e0e380eb044507f6396851321ca119c414882b1116220441a881f0a4207f425c47818fde1e02862c239218943960da86bf08ce138a871c6c7069914962878524879301241e450e18a32133a86fc58f0b7543762fe85fb0aa1436e41c887190e621c286cc50f045a148286bc58f0b6d435620684191c99427e2b9909ea1a70eb401f815121420efa244c64f09112c7658e8a8314f20d5c5354f859ece3a442498f848913050424450c58a1e1cd4290906f07412c768628b1d06b22c4a868c541003e0a021a7c395069d1ea63f087a8a19f005c00f808ca19b165486450cb8a32134a864c0690501431e28b8519090916562ca85930e3d0b9612882e4a18b0d741b18b68a1870af46fd50c18d8e0d3a834c73920d142fe1dd8488a17b21443aec8330eb942ee0bf8092a1730edc2c683e0a16f09542c7827c86a30e541a850b5872a1b1c1a850b38bae02e415342db87320b6a858ce0d1c2a0acc71050af8ab216aa856c2d7215718243028550a153093c04d829aa14f15641df50a5849e029c14d47f790661fda851c12d007a125481e876f02a11dc64198770a1431fe43b9c7e10ee5427e02980d89fcb165c7f2509d8be20e4406f82c8a13703bc08f50998706425e39d83a8a12b17c42f0861a8a47143c39884570a45424e12283a8a1231da43ddc8790f75048e2f185df16790476091820f0239423e84785650ac23f7a847cee50aba3b9a846c14109190c561c78314a1171d6c3f950898ada0362835c38b20d5421e18c8fe4a10b15b4841c04d01b1420605783fea0ff14640c0802b0372088a83ec7e30f67222c3d9507b906e1dee440877aa0f31b0c3608550a0ef091483ac0ef024109967688f0b050a36aa06cc25304c9035606a801101b109fe12a827ea01702bc2004fe584aa402a7e5cf7d081a3dba728ce511faa38e47e54e519fca103c2068e509fcb3f9420c8e469c7310442068e38887b146c07d843ca0e702bc20150718a1e08e4835852320df1fac41ec83f107941b61c7906b84720e8a814c04b205200aa834c5fb0e3d0f1e02883c6a0cf03bc122811aa0cb125c0958152a0c7156c1305061810a417e3c8875b90f61d6a82ec6010c55416e12590598572098a82bc187010d41560e68508a0a7092c3c78260a0a31b1c38f504f8516097a826c7470fe1412e29c853307c1412612580390576098a823c0cf03ba079c11150458682088a42ac86d10a9410e08980cea0831b8c331474f8e9e21a433143cb8a9614dc1e5503f892a04b40a9503d8aca098a81dc22d041214843c1888b106940e60a9876f8f2a1a8642c876e8d2f1a5c350871ea06f05b433c818f0d261ddc41f8874a06b17fc31550338c020b6a818c38f02d619ec18b8693012f1f14445886e812b025c00780948d571a6c355871ea05f0ee4817462f8b1e0c6c03882808c5318a4385862ea05f175c05c8400a05304d409982228f3740a43cd443d8c1610f2816c39905b140ae28d860b0881201628d843c900320cc40047fb90f220123a3c7470ff540a643c884c896b0ed425a47a390f21e8a403c7fd100d409e0bc8222a04b171c2e28f38902f1d3c40b484f8afa0f523a5c74b109d1efe3a787be8ffb1d2c3fe5023876a12bc1e25021876a15cc1e344b58ade12d280fc3b50ad60f1a25ac4b507910b561cc82d4a03b12bc809c3b5079138068098dfd0ad6380280dc8790f3540661da83c6a02f1ef43d2c86d0f4940562bf85aaa02715b42b98e3ca023042c807c83b0ec7217c3b1418182fa0604015417b82fe05ec015417382ea05cc01543a987260ea2806c0df0211402e03a8280a0130dd411f83a88eaf1f3c445887c87430e2c1d047558be21144398851101be08dc291883510761d5c3aa88290ec6217427281070822186a803c0c10201401670682bb1e61400e6fd8ed7056a3b0a800c1bb037e100a7ffc3b9076a3ffc7dc8fb188323ec27ffc411081e3ed212fc24b04bd3ff63878707037a0d3a7fdcf4d0c2a3d2a7fccff714072e742298a029fef11442238b8e9feb1c3c386806d00e2088a7f9c04f07953fc615e82b31c193fbe15982b91d85) (q (ReplayFast.packedGroup 6 0x9d28d9c60b2365471e2ea82a6a38b08b4228917ea3871ae437451c18bbe1e028dfc423102220ea8dec16d041146ee29091210dcd46e618a91b78f9a1c128a8c72722a146d623e8184a36703ec16d41c38386088a3c0c1ad0d761e040ec500d90761c0480651b180fe4472896c0fb225946be10b8120a35b01241e251ab86c646828d4c23920dd469e09c802a9f973f2c7af51a58a6a0a920ebc14903ad468e4158836a3430e840ec877f0fd5467e0708106a2d345a41df519d8bde0384836519b9efa0ae47685199903a20d429250938e82424a8bdc1ad22f5465e0dc81bb005545ee1b0917aa12f091484b47878ec61e1a407c82b101d216e42d861aa16b06f485a5195881e3d928c9c3e9232317dc21146498c921c7a8c7c23f231b1d041d4518b8bee0b228c4c5ab0e961e428c3c70b05b546163a2878f04c5460e0d6835903b1460606f8106a2ff1c9c292517d835a45ee35d833ca04f146481351798e5245de1d086e910b21f928bac291067945ce4238821097544462929111031d448e39891230a4545c602783c4a2bb1ccc8ae516f85aa0b6c30282a6a2db07643bd88370a3d45ae13091698f321fe28b3d00f0a49459635f83e909c910960748424a26b1b4427b4203845a115c0608523226a20ec1018763020d458e27b847d0a154586120811aa2bf012c068515da292221e431861a8f0b1dec3c247818dd21e04443515b836a1afc19e5159850a04021e7c1b509c906a6393822d0a4a20dc42c88090ef620d440680c70bca454c20e81d903b6106c37587010d6e1ae435a8203035206ac24b866110ca1fec3c6874507ee0f3c212515780d209fa8aac2af1df9454e39385e522a3448c292514f8b1e09fa8a6c5ef0845452e2cb83e2a2871ae42725135845a450a899d1350c35187e35d888b0be20a4442d87b30f9e44cc16446198c3e1bf430c51498456451e39983a0a28b03bc81651438a4641ee83d81d8a28303bc897506f8e6a0e848378524a27f15a42dd513d90ba187289dc0af01ad44e62098e16a26f076483d85248df71bec1d048638fda218a89ac8610a4944ce101833ca263428c0484861907a2182897c601205944b6305902ca25717dc16551298b1a16ea893c56b07851d9e08487670c39449640b87f489c71ae427151238dd2448642c8836a23f148c88ed00f0211446e1448ed4a19b110c29250c38fd620f487650ad8fee1e223d4c7a90f15429e3a98834a02308dc22980c520221492851c06500ce088a84ac7510f1141c61048848a0db041c30d87678ece218a834c5ff087d419600c808ca0c7158c87f50538bfe1892823cecb0ac63b6281ec4911d0540ee6bc84951b25403642e861aa00f180416b47d98fb2210271cc56320a50b4e1cc82d29127012c82348918a1e40ea16cc25505b107f633c81fc911f0e64856488d84aa4332445c725212922262b2904091030e2c838487f8452401a0e3c517038d21ee01a90a68d871b0c83448798572430a439c24b214521b63a0862a909f0ebc4274869807a40f242fc24b20c520fe39a906c9067102471c4831807e4192171c25105c50e8e1c583a285930e441644299849e0a6214dc24f05350fde1d883f68fdf08d480643d1875e0f421ebc3af07ad0c5e1c7831684eb093413a4273849a09ca165c39105950c4e1c7831284c3092c13042638496098a173c25105cd0e7e1c5839e873b0e2c1ce4477876611da1e9c3af07a50f561d783d487b30ebc1ec4473876611ca23dc3b308f511d61d9847489cb144427244238a2a108a3c1c7ef0f051fb63f787ec8fb31fbc3ec47cd8fde1f323dcc7ef0f711d9e3f78766841320fc104477f907e1dfa405c83f10151f8641f88308ecb20fc3b24777907e1dda006c7e100191e663f087988ebf1f843af47c38fc21f0a3a8c8330ea11d864198760903320cc40c485d90be2172408c85f10211ec642f87b08f3f217c3cf482190e6208242cc88110fd20ae440882a9013220440447d191021f423d6c8810f59211644588448ea7222c3a94829911620a240ec88b10392036445880c8f9f222c3e747c591161f120dbc859036d215e42c88688fbf21643ef47dd90da1f722fcc87b0bf11e3643c878c8e8b21e43a2481390f2204a382c8930e09212e4468704909322443824847911e1c12422c8890e0917e642b85f88a63211c2984843908a14c23c6c8430a611e2e42585308f13212429842098f1608223c3c78904111e0e3c682088ef31e1c10447538f0608220dbc779036d00363a9800c8ea31d44006474d8e9a00323a4c74900191d163a2800ca0b3092c2ae9058867b0e3419e44e38a22138a25cc513097112ee28984ba884b14542124479876611e2290c50f0a411476287851c8a3f143c28f50ed847243b2871c39521c50f261da83c8a19309548644ff3876a3fca860c3952181421e2cb90868a4708dc291506b8e6a41aa852c5cd2149426e122909aa1030ee4840508d8c9e4232839c3b920e541262b09048a09701ac825500b8772402a1e5c04f07950f1e1da83c6a0670e6481950d1809e406280ec56b2039408e028902285af0e6416b42dd87320b72220c51b08810a8612b82a0854b095c15242a384ae0a8a1e2c3b507890f0e1da83c2880b0ee420243ff87720ffa1fec3b907f910ee28d843a8873146c21c443f8a3610fa18fc397063d) (ReplayFast.packedGroup 6 0xe4c3bb8a190bbe1bfa3bbc0ad01de1a56066892086270c841938245065206a40778a07015a1cfc1c98a11019a0dfc49083a885d7159c1df41db86c21e020d4c7d903b60bac119824501de281c056873f0176247c506831303520a9c29e85352106435c40483690eee1a52404ca610eef3b5c7c38321051643246d841a98626283448f81db05d608cc12280ef140e02b439f8373064202b40d48a610dff035c0078043009a3b5c1408db10516163c7c341a98e4e02b405d8369083600b4021804d009e41dc76f8fb50886092c2b383ad0351106e2a782450752095c0778393145a069c0e081d900561dec0348837219a41da189ca0d123e1f640ed82eb0e4e08cc12280ef140e02b439f82cf04ce02ec59f8a6b0dfe0dcc1d4870706423f94586816b238a114441c88370f92202420d83e708820c4c59782df07d20d3c0e48b368dff1ddc37f4a0d848a03bc50380ad0e7e0e4c066837f07520c84490c1e31459247e3ec81db05d6177c2f28b3e8eef2c4c1b08a6a8dff2c4c3c08a6a8d2b1c9c5588acf14c22bdc2f0878083b71a2c3ec869505d61c9c119824501de281c056873f04ce0a3c05d83210eee1bfc1b981da8fb3281c0568a0c8eef08cc0b591db0f9620f43bb8525031e110c03b90768dff1c9c37f8ab914ae2b141b091c08dff1bfc3ec8a7106c22d423ecc5a30e4e11442ef85210c2f20e441d887110ba185c34946ff8fb2168c3938521107220dc43888590d261bfc2ef86e88fb31c9c5388b5122fa1f6429041db848a46340778a07015a1cfc190869505d61c9c119826701762af40078043009a0a0483b85770b1e110c29288390f92476c0ed8a7116160da42f28f5883b708cc39385251076217441b88090ef620e44388ac112422a8c52b891f0bc60da40ed841d1dbe3efc6e39153029221ec2b386b50d6e42b2560c5a30d261c0c30e4abd940e02b434a80d68c2f1c0c30b469585d61c9c119824501de281c056873f059e099c12b80bb072603341bf83a9231a0c84383870d0a9e3f948f490770886149441c8835106e1f2443888291012476c5ab8a2d034e06e40df81bd03ba42cc15384410a6a151484182ef0616194c34a85a315822ae48b28abc945b153c38687071fea088c140906714592d5e38687071616179420d83e708822d641f48b5b037e13dc7fa813b00550bae12280ef140e02b439f82670faa0e4c8f382eb019a0dfc1d4832106521c1c38691e916ad1f3629291db0f9a21028f4c54f04ae01a4864802b0a7a06e4153906704452d5e5ab9076a3cf281c05687d50e621cb41948a0d17710bae12280ef140e02b439f826706420baa39fc2db0e160ea41b9916e85d7281c056825701de09148f383a90e0e1c2c16d854f0e7e41dc0218069219200ac29e82a703820bac1a7473f848a479c1d4873f0faa2d5e2218b56a3cf281c05680ef06e645bc8f2c2a723bf14f45d2c281001e035a5abcba50466149441c87c923b62d5a814c0ad04ae40a28d3c0ad01ad2d7e8188b5e8247469c0918b38a3bb112c547507ba0f614828edc16b0cf60c5a8dace1f05763b528d3c1230bca2ed25aac0c71c41281e50391db0e7e1d04077870b05b61c845aa506784ae0a748d3834e96ab0c841938267148e2e7c5718b9d16aa168c8184b078306131a52ac233031d28fe0b5816d160d28f60b591d2945b14f4153413b827e04ec1114a07a3b60e9c5034a1388fa135a503d1dd20ce03bc8ed870b05b601a43a0870d0e0e1c841228a0700ee426c22187d507260c9c19090c90a7a284c119852510721dd451e850714aa28b48ef4a3d947a07241118167031d28f685982a7004202d40e391b509ed284e07782db219214f47f282670886479414e8a2d147a088c0b38a12947b072420191e2945b06f452a4a138a0e07241a782df0a3a20e43e48313142628b451e8369147d479685991e38882116a52ac16303f129462d18f86947f3d642f285e314a528de5288a55146e28fc2f091e186be3d628efc1bb054d47768ed873f064e13628edc24501de419c50383a906e60c9c19091db05b601a4864853d054e004404951db81de0b3c8b791d98022006404951d38e5a44461199110940f40b416a86090642432243eca070faa2edc1b98b770d760dfc54e81ad16760d5414780ad067a28343e78bb310fa178439286e8941b1d048498373054e14f429a91d28fab0e0484b47b19676091405d83690f620dcc8c68bb30bc23d623d8cb3b06d20a3c5bb81ad0d760cf43ea87b10bca0afa503c393140e283412280ef23af40b416a870b07520dfc19091d585b22eae007801901ad281e8968bab01762cec07e80e123aa426411f837f176e0ea48c687211766281c19385ef0bc22934117906ca3ab03f406a51d38b76440a5d6c395037a088a507c1bd06a1281e5038bb3141e11345d64a07940e115c2278baa940f28342258a06a2ff182c07d843ea2b73b2470a82ad1e4d42d61ab829122b51eae2f8835705220afc3d587b10f661fa416481ff228d0df61be90b4879f1afc1e749fd888a114c4fe509d846a427439987b30fc60e8a806c0c11bf5216e2ef8725045a11448bf900d22a116fe422885a8b7b16f429985bea3a30384114844d22fe473e8078106a33b1cc411b919c8f0f1e1c08351cd846e459c08451cb8086033a853c50f02da429c29251c980b6))) (q (ReplayFast.packedGroup 6 0x104125857d075a098471c87970f221fdc3a583bf142216a432b85d90f19117e1ca83970732117c65a8ba5176f006c177853f04f92e961cb839904f52dde249916888bf117c66a4ac3822a118a22fc45f1976336c2068cc716b62b0c2e38c9c95871034663884f0c7e0e5c1cc827b04fa236c00c853d17ea28a62738402909f10341d68a2904a2210c3fe8ac3072e0e6413d827d11b6015400c853d17ce2fb4200841f109d28a65618397073215dc2be828300d22f9a22fc25115860e541cb839908be0a2c13d827d18c2319c63f8c7900aa006429e853f0aee0eb41548c590b8e10346358401083e213c3fe8b771085117e5618a2908be2d465618cc088bf117c6308c79081a31ac2be83af04a22d6c62c85c716a21e243188b778c7e31c41cb83990832303425184e7015e122c201801b0a7a0a0a5a8cb5b18b2171c01a857d00ba0ebc12888010eba1fdc42783d7010e0efc20f84b7030e123c56084e718e2134c31f868b0f1a2134508445f8afa01741d78ac30e3a087c1c4803316ee2f1c68e885f16a21e3c3cb879119421d1c3ae874b16b6213c04285a9088203f4307844f08be343a5abc03316ad2dde019857d00ba0ebc5bb887b0fe21fe43f987470ebe1e643a5884f010e021412f85a90b5608bc22480e1018a1cac2f185ef20d92dde24780330afa01745ae874707ae12dc42f87970f221d743a580870b56061c5afc68b09a52d76019878f10bd2d6e1ca839916b3175c05c82a894530e541c483991a4634d45e88c7f1ab60eb40208b51196610642068c291a8a02bc5144b578ff21e6442f4b518afa017412885c7055e097c3c787970f221d1c3c6875d0e96213c1eb863f0c7a18e404385a90b5617bc189872b104a212259fc03310bd2b366418acd07320e5c299827c966f004c8094b2f8a7a1002566cc83159a4062589c55b2312217a3aac1b50d7e1d52586c73511012c2e3fe8748944304ac5104acd872e0e64007827a958b20643cb49fd93fa2e3c2248a0095870e5c1cc859700ea0a0a560c39707320ff41ff8abd8a7a00641414ab9811e2a7600c80d094e3109c81743d18afa0f42535c4e720e5298603583e294af15bc1e14a518c8a19ca527c723206129361ca83971497050432782ee924315ac4904a398ad63fca3dcc05120391c163dc8704946f11640904a35872a0e645134a2d80a615cc8094a2b8666171c8544a298bae0aa2513c0ad054128860a8876f10bd286e2be805d07ad286601e81510ede0982508c57d215d283625e858d07c5281e31f813108ed0f262b784ad079124f613186611273215c3ca49218092406246ec6350cc1236e1cb839910fb01a413d480b88b241a23ecc38d0d7621123e2c7c50fc5193612b825505ad120e24184c68c93193432446e98d761ba23e3c56f21a11ec607491908f03205c29847778e121c64313473f8cf205b425d46ff846e03848df85248dd7021c82f82608d6f1c9c8dd46b581d603b401541bb837606e434ac08b011200aa0d5c0bf03560762343c687063d107611b844d233d106e33e8171062d06a6122839301de281c0d491d6862705b433c84b883530c4c0d483290fb21f540914313864e1f54503824506521f640d4831301de02b439f8267051e02ec1c98bb3176a292c59c832116ba476c3e387ad08360dcc1d482bf06d2236c54d441b96720a3c05d8b7506be0afa189c3270d2a0c840d4824501de281c056873f06520e4c1898b3b10fa0ea43d891e1153a236c5bb4313848a03bc50380ad0e7e0c4c34a8725064206a413380bb0726106c1d4870d0eee24e449e8aad1586476c3e587c70efe202c3e888590f0241dc22188dd0dfe248414085330aee420c5068a2d005a033452f83690dd210743758edf1f7e1ad435b85590f1a38e2506c1a7037a297c113836903b12486386800f00e22eb406b48dd955a0a3c1538acd0a7a1aec1af8281067a069c7fa47818a9e02b412b804300d24324516802b0a7a07041534777940e091419480ad01de1cfc3ec832108360ea438685a30f020a9c52886ff81de09143178bad0eed106e12280ef140e02b420d873e8d2b0c4c0d48245065203bc50380ad0e7e099c3ea83210d2a0a9c1b983a9176e2bd439085a316bd1a560d4824506521f640778a07015a1cfc3ea853521ae2edc5288af4862706a43ea8313149d106e1bf837306424792189c3210626091419487d901de281c056873f0faa1bfc46e82a70d2a0dfc20d48dd835209140778a07015a1cfc1c983730752285c46dc0cd037a28b237fc3130352091419480ef140e02b439f81cd0eee106c1538373149a28cc2d183691ead106e05691de8627289c0d4c24506521f640778a07015a1cfc05d87d503520c9c1908313039a08b437f8a2b1452237446d87270bbe076c5108373143e1ddc1b4841b001e00b4026804f05023ed42bb845122a63efc76f85590d6a1adc42f88098f321e2a37fc327065206a43ea86ff1012177c2f18a38923f0b7c329830a90130c9c19487d903521f5452985e514691bfe18981cd064209140778a07015a1bfc39f47778b1e2e9234ac0ad054e28dc29a85a30eed0c4e1908327048a0ca40d487d901de281c056873f0faa0c4c34a83a906fe0dcc50d8a1d14320a9c2d185df0f0314d43bbd0d71f0d1a5605680ef048a0e4c1d387770d2a28723bbc0ad048a) (q (ReplayFast.packedGroup 6 0x17404e858486db18cc09685350aa614cc1b68e011ae618e42c2863d08f2136c20183f11c9118f6125881b10261e6443288690bca198a31cc12d00ba390c1f184b708ee206c3b9879902a201ec1304585849618cc09683b30e8a00343b4886510360c460a8866108ee061c1884581896e13521b6c633025a0db423b881b10261dcc4328389a07e198c0e686d50a150db61b58633096e04b42088eef0806136c2688479030e206c3b9815086d718cc096824b057621cc43481870f1e1e54409885708ee1984188c4b716bd0c3e75c8ebb1cd237cc31990490f2a215c330830f0d1612dc267430f8c664124171c78f0f2a204c42b84730cc6136c36a8500858b19bc37c42c38d122c1a14cc5350a66109c1f0801908010a5e01c80331ad506de09882e7036e098a097c1b704c1028e5bb812f014612a4185426f90ae09b6173883106c2198a051cc1118b632ec0978b77146a159c02083ad091e117c12683890602028c61a8bbf185a313462982af0b8e18d413182c30f1e1e543c688570b0a160433186610dae1b740d5c84510de1a4a051c301146a0d542b38041075a123c22f824d07120a5c095826f19662f446ad82af04c61e3c3cb877102a605440e68187044e104c136805b03121d1404f80a30f0a06aa137ccdb146a0d542b3804108be09bc607826284df18d409583ad049a1e3c3cb87950f761dc442b88310cc6176c3c6857f058a09ba14bc5670082123c22f824d178a327c67a8cf905860abc4348875093233c2097c12f197506de3dd878e825f04bc62d8b77182206dc617849703ee0e541c983870dee338214ac22b234106de0db8e3884df18d417282e70cc61984188917d0dba1a4c43887d2836f32d42b3804108be31ac0db426d9806319c55c41b7985e0d5413681b719c109b6095856700820eb422f824d072a0e6431a82c510d2098414c826d04de09a45a38295052e4252162c63502561e3c3cb87950f761dc442b82e505ce20c40a886630cc20c4419d82270e46076434988710ef90b0e2b38c7085330e541cb8399169e2d141488b04829304c40a442718ace010413141b783ee1bdc28541498c7e11e2097ccb918b62ddc0a48c1b182e30240208567036e098c3c787970f2a1e4c3b8885518461eec3d18bbd025e10345ad41b78572308a0a4cc5b16ee052465d412f8fbe04ac22f83890666171c0db82e705c60a6414d86e10db618e41878269058a0b0c051884915860824113812e836f04ac22f83890666171c14c829b05ce0db41b782e30bce0b1416180a30c7218f439981d3061e41c20a4c30b196a2b2c0a48c2e80130024173412f86661f7c1b582310e520e8c3f587e30412211409780a30d7206da0a4c0410ace3b7c3c8874b0f2621543ca87df0f2e1d743b8878f0f761e8c329845f072a0e24095849317b60aac19982e3214a0b9c18783110a5e14b43188299053609a416180a3194a1aa413886730ad22b443708ac302920dac11883a30fce1fac43882090d2216ac5e64ac3872a0e4c0a58367158d09c622f826904e21b542f3836f0826183c0a481d3010e2b3c5dd8ac31795329665386a9194a19ca653c5351a8229ac6a94ca58daa0dbc0e98bcf159d2f6e02085671dbe1e4c42a878f0e8e3f5c51a84930ace117c65586450d52407433986d5195a40c42f3840d0826183c6538ca91586139c5ed9081090a016c20f8427096e0f4c65250318b8217145358ca6a03b14d45358cad081a329a7ebc2b9146a32b276fc263055638e2565cacb1c7328d464e4acb88be0e541cb839906662d3c5a382691595353e17387c30f1535163dd87da959f117c1c4830f04d208243f5839507262b1c5678d358e5e0e8a5bbcb7705e6316a691c1cd01ad34763a287689a2f073481f4b7796ee159c2b08d1c9a1f008400980d2994300640694ab980862ae2641c01300420342375c05b050a1baa63cc02101ad2dde65d82f516ee31e263fc39707260694358832e98f330bc6088c7905ee338263cc041149a31e41318ccf178621d263cca35193a0aac1788cb890eb18cc24a812d0766117c12683890f1e1e5c3ca88130ee2215c23b8479207e054433086630cf205b435c81af044e1c8c349903710ea016c3f082090e8a02842724c77892a18cc8204b7785ea2ddc6174c718082117c635c28722d2217a5bbccbb0082117c143885f149a2ddc6674c67980604546a74c618afa01742d48085089e0f5262cc57d184318542d44c0f855e32725adcc0f16b63082614c57d0b512d460348b50981b191485f4bfb8ad212b4809445f99060e5c1cc90b708bd2fd684583be97db1a2c3304be7806a0efc8458084974b01045d2445f99062f9c22f47a98b9a1ea48524be7872e0e6413d800f072e0e647eb827c957b0e541cb839905462af41504acd8eba195a22fcacd08be2f9c2ad855918c12f9e68b856718ed117e6418acd08bd2d76408882296af04c43a24b51808a06740474ac18c1e16a2508c4e70909213e24b90f88caf0174043445f9976117c5088b5119aa195c63c884f11b62fea427c0410afa18d412883ad00ba0a2c5ae8b570e8e1e341df83d50922107c1f58d531a82139c560465799aa316c31a8395072e0e6432b828b04f609f446d884f003214f42e382a917b52ede2ed878c9423284465a4ba5a2d20982508c395072e0e645db827a8caf) (ReplayFast.packedGroup 6 0x1f02064c0050785018615280598a7a09fa029c5d708050016027804900a601440168011001e0ef429985530a6a15bc1e0856b001a016424a812d1f1204bc6f1903b180a301c6bb8c0118060aec824878f0f2e1e4c3a387710ec2215412f852f0a5a18dc234863b082e376c2088dd90806100427684270852107c6ea83d9000a018402f80c9039a07440e7850b04121b5432e40c9829603240c380fd0712118a12fd0490f221d2c3c78813025a097c6ed84091bb2100c20084db08f612dc1f18dd522fe3164143827f1b2d097e82487970ee21e3c4098c03180e04b42088dd908061004276842909b611ec25b84cf09a2061c0a581cd0a161cdc34f871e825f003c008802d00b212547c4846f1cba119424a85531c0a0a2c29a812f04be1e3c3a387970eba1e443a585c91c8a14cc1f087fb0b0a14bc296846d0c7e38a46108e53083e14d414c8e4d07ee029c70882a7068e0d1427b8aaa8b0b0a2c097825f0f1e1d1c3cb875d0f221d2c2e48e4507c612dc3c988550f2a1f7c409812d08f6136c2018e4d0b8a10242c285010a0638cc36a81cd06e2179c30988811649172663085c91ca504be09682af0572384471982a706620cfc0978e2888df003c008802d00b2125476c800f002200b402c846f0d0104be31f812f05cd1a0624a8f8a80f301e4064446f801e00440168059092a3e2414585530576097c3c7874708dd19762f386130c222122237c4950a6a11bc200841f07aa105c7bf82991ed911be2088f7680b30164746438989b211bc39e871e80b301646bd416f8346065c11140598a6a154c2998de700b205bc29a85531cbe0e2474341bf8a0206fc28546398a02177628585db837e13da2e4c05d07aa021420f84dd81fa11721c4c40105160aec12f878f0e8e107c1ea83891d0911be26c868109a10e2620b84271d1105be75e8e6b1d5e18cc145830f080610043c7879709b6107c3a388130eba0f5475583e3084e12dc759847b01fe001c0424059813a104475e8e6b0c660c3c3c787bb00b214ac2e485cb0b9a39f40b78e9d02620b9c19882a682df3af4735830f0f221d2c3c7901b0516092c6278c4b07660b7c1c4805b0dc21d140b785ab0d1e1a348dc43898efa39c202cc30f0f2a1f7c42b87970ec21e3c3fd824b0c66313c625809d07661e342bd85790afa3aac1f0841f07ee136c23784df09ba1d1402c80570a02140c36a81cd0b0a3a7c15b83710cbe032411a872f20e10dae8db8316861f0a2c59f42e38b3a197a006c5350aa614cc0168011001e0ecc187800d06d60b8c6fa8de51bee092c31983890f1e1e543a3881310ae22246f485db1bde17143c6857d1bda0f8c25b847309b616122edc4030802136c20f847307aa12dc1f18dec87130a2c42f42e38a6a154c29983b307123af4735863304960a2c1718eab00ba176c3ac878f010a031412f45db8afa1d1c3c683d507d6107c2008eae85c70f8c25b828b0c660b8c42f43898a6a154c20b83891cda399c2ed8e630532104473245db8c660ecc2be89b308223994201840109b6107c1ea87ff0ffa215c40b884308e6176c25b865d0d16133a1c4c41705160aec12f878f0e8e0e2475a84111d621004213841f07aa3ab21c4c38908223a1a2c2c501070a140a1c4c63305160aec12f879510ae1e3c409840309b611cc25b8bed099d0dae29a8d871af236246af863320921e3c3ca881310ae22246bf82f11afa052426d84030822360a006c5350aa614cc0168011001e04b400686330b0a0dac6c88d610bba206c409877310ca0e222eec47909b6100c2088d8e86d718cc09683b304960dac6ba85dd08ee11e425b84db07c6100c6b68d6f0afa171429888570d42198c81f86d520a91776125881b102e204c3cc886510be21a433186610b421774298436b849618e41b5824b0c6604b41d9847708f212dc26d83e30806374c6eb857d07de14c43508d170a051616319812d0aa616144398633025a14d42a9853310ea1dc440c903f039a28821eac57d00ba0f5243ac86b1dae18cc1d986630cc21a2c5618769102621d42d089b3176d2b0e43583898c660e22554cc7703aa21ac3b8903e944311e426d850290eb18cc096847708f212dc26d83e3080613540c381510ed61d6c43a86571dd521d632b84111dd121ce145826106231e3c3cb879510261dc442b83108efb0c6414046e18afe47222c2cae1051637ea006c12d0aa614cc016800f001a38146bb828b0b0a38a431f8a2104c2061c3c7879110261d2c23b84b707c61354722868b0db715f42d5458585e239747028e3305720a2c554400d8aa6003477d8de30b0a3ebc77d8b2305e20adc7e14585851604b4016863f144209840c3878f102611dc1b6c4b709a1003629a802d002200346c990490f1e204c1b68dc10292136c20184111bb10db60968d9320921e5c3b8815303aa0bc46e4400d882e04b429a802d00220ecc1b68ef508223bcc20184010532136c20f8eed0afa01741ea89b310061ffc3b9800d102e02fc23a814d096e061c268436d85762c8a187c553061e0db47f68ef91cb64124562812d005a41243cb877102a2054c0c381d51f82134425b84770c7e0bc47d6436d8a6a154c299802d0022003c1b68ef71bc2396412585850c73206c3b98799207e031c43445858c6604b40168011001e11dc23c84b709b60f8c2018fe11fce)))) (q (q (ReplayFast.packedGroup 6 0x38b42068e2a9a8303bc11e81209a6f34dc77084111bf934de20c840d1bfd34ce2078e309a5b02b40694d1d9a3a054a68bc20b042e046a685cfdf1fd2103c72e4a0f86a2283c0e280d68eb3016c6258759010933fe08a804301a533e611e81f895f32abc2f28af899ef10a48054cf5807e125c31a906299e301ac1f04ceb8c6a04ac1734cdf85e60d3a659c23d0235282e0958a0a996300641524405876610125f6c49517d906de31f81b684bf00e412f47a987621ea2656c233214d2aa62ae8aa88dff113437f4caba36a3e1a654c44f2339187e1af861e911b236c4464bd9846e2f62653c03d04c132962ac910a8c770e5431d446d849611b2515c2b31455327e0749192993706d48b24c9986d2080a583c689160d30d61b19148976f00cc61a46838f8e2eda14bc041052d120e341848290f70eb443d4869849621a2649c0472111202e078880a991b082c10b811e9917005400b90dc966f125459b40798762027403c8744990f45bc1504c858ad21a9486f458b8b12162c38f4c778cf60c52638c0ad015240b2635c0210026045c0f680d098d31c64389865121b9319e2a085390b69318603983de98b316441f04c5180de088a626c23d01da088a610c32504f9305e2bf8272981f117c1428bdc82eb165414081752209302628d80f104452c1e24e8b0697d7175c05c84fd08052f6e301855097b3037c22b91cf0a452f26116873523551a562f087250c3502de05b84ef0805071e05682a6838709040e386950a2e070a5e0c1af045a07625d4c22b23052cde01e8bec941718d417249b38e5a08cc8cc831290eb00f481c826090df146c5ed481d903a21ba423cba91762113450548258ae2420a282c1f90df214123e5c32b09a10f9628c851b198a0f9464245a18ade3fca25dc4950cc112ce2be857f0aee12ec60b8beb191a16845ec84b3179a30ca2d0c1a50092303a259c57d0afe12cc60484bb182e2f042bd85790a4e14b428c850d0a2e00c43e58c210b421e3c3cb879510261dc442b8825166e3132412c12d092a11dc0a884790cc2198c0b6868f0d7245ca3e5c4bb182e129c25d8a2d182d12ce25d84b3182d16861458260897715f42bf8c510976123c24b8493181226cc62644bb98a215f42bf857b0a4e14b428c851b0b42302435487cb07ca21d45ec84bb05ee321a3e5cc51007e149c2be857f0b42302435483bf0fe21eec2bd852d0aee323442390c917b212ec17b8cea897700fc1df87f110261eec28c812b21a60b940c38189062e134c3e5849d104a313425d8476908f0c3418c8ceb02560b922d0cc51007e1684610857d0afe15ec2bc85270a5a15dc28c851b21fe1a3c42383dd1919211e01f83bf0fea215c33190ff17821464286851b07ca2f2442387c918ae0bcc6754c57807e0efc3f887bb02560b948ed90d29793146c28c83e50db20bf467f4bc18a32146c5e483e517811686293852d0b4131462cd848c8b4343fc1df85a122d524e649c8260989b146428d8c9307ca34b2336c51909ae19b426845738ae643425f5c5190a360f725ecc5190a362fac1f28bd88eb3406c3ac4c218a32146c6104c23815a0a923afc75f10051236619848d180f07cc28b84ab0a05128e37c8506891b039c60a4405826218fc6a740e781ce30ca1e3c4a31365039e1e38c5719b23144202855901ce3482202ccd918ae31446038c7d091a355c2028cb11846145c28d83fd0b82039c690803b18b21fc41df8491189931661278c6681cf12bc0734c0798ae33646308c511846301c2468d569847146428d857f0afa308a603cc070ab6092c28b851b18ce17041fe4c07880a31643c78c0698cf0ecc3c6863f0c6633dc17d8d5c98c330cc1e3cc570a2e146c1fe853508320f1c65f4c5985760ab46584c579992104466f4c5382620b9a626c3091ab9167e2cf878c989715fc02d828904e530d62ad904e984734cc1f28c98984315fc2be8c5707ca31a260dc3b3092221ea600c2390e6a430c1d14bbd833e2ef2444c519034a135a259c517096630044444b3789362cda5e6c4af1799305e28c851b0afe15f464583e51a150116022819b181f01a40494c098a32146c64d83e51a6d2f360cf8bcc90c3218430d4c078ab600e41314c058a2e146c84048898f8e084c10d8517096a2222600c6f70a012fb63198ac5207d2f6e08a845c976f129c5db4bd1902e1d325e6c51909a12f2e86d8692978b198c5a3c1cd168d017e02f8744904320843bc4bbf8c6a198a5dec4ab21952eee02d8744976f1c5438685170a02140c0fb86f8966f121c8638537166d21d628c851b10e91d3e3a787f496b7129c1e1448d8a32145c28d83ff07fa00842a2848c969f145c28044058a2e146c05c85d708092d1e36a8506968b0e1437c40e78a2e146c1ff83fd002214d480940e581ca039c3a24b3f90e21a4a591c5190a2e2202567c51909ad2b2e0a88ac5a1ea198a561c0e92315187630e8524829b42840a64aaba1a2046a543c73108ae148c30ec8610c39288689e87e893671914863488983f2140a137c63502560efc3f887f90fea1eec3b9826e91030eec846487580d60f7a439c6d103920d4240cc7290d7245da370c07522951a061bd90c08cbb4774543463b8e7241422e4d09105cd1616031827288df163c3be446d857621a2234c2ad1b3d0f0625380c884bf40e482441d19032) (q (ReplayFast.packedGroup 6 0x16c8305189859e436a830c03320c209828c1c03f092e418a8b9c2f70df12dd6327917296cb2d9453f4a9b96ea2a6a521c22d148545f676882bb1c35433626890cd0a054526389870b0df20b148be50b59fde42d2899c66f0ae937b676a8f2f055e3e1a5d4c71d0e361c642688503175237b47f450e98812104c7ae4f2b9e520abc7654ecd9d9a0abc7954ff19eca101c7ba4bb3976629ec58a835d16c53fbe7f78f3105563b5a793cf27056a3d6250bc2b11fe23cc250aca17142942d67938f59055e3b225bfc7130e161be4162866717b528863998a2122912d965b2835d16312dd659c80c716e929ce5bf8b1494db29b45478a650f5629ca5d9cbb306c60d645874bb394ca0d5c5394b7597662dd4857c72f035a0a5281ec71d204e13ac7f44fd78e261c2c1bd88730df219c42814ba9842a134428184eb098d0d461bd8350951713647eb84d694871cc45454a15942a290a3d5c5e30f552dae00a802301ad2a2e22885e322651f867fb8b9c8f9f0e743f587e30efe1f843e7872f15160a545d481af16d52dce3898719215d2db639983a296231ccc30d4a99a07a3a2a54ac731226529d659390e9151d29a654a8a7506ae29a254ac36306b22c420e2d0e3038a4302545ca8b14e629b485a8a6494f32a345d48b6c942f2854118822b142d1f863f0877f16e62a5453c8c9b15312dce5b981d8a2fb199c8554b7b96f60d6c1b38a7896f72a841ac8b7aa26f173c21483fc9c8f08dc72346b78cb61ada723c0c3226d09d61f48e4680c7018c13a517b895613628bbc5df0dd142f685e917a9f5b08dc7d646e590b21b928b9c141091545ae33d8b3e9d5f018c757408f8086023a629c63518a545964de844513613fa638987191fd1455e27f84d89aff06f46bf834ea297060c26b5077876e41da89ec13702c941de1dc9077222b03c421d4b3f8e5e2cfa50ac239045a08cc50a51138ba20aa2833c56920cd374e2c883dc96cf08346e9460d8a661832540cb8b15020d845b35091841a4242521ca43044e29fa888cb83220b11445c0460d8a6a18325b9c1af035a2dca83bc54120ed165638e87130e361c2c2ca50ff8b9e100287ac0f108b53ae605580a904450b4638e871b059e0b4475c50458e3a1c6c3e6900f208901be03783e0a08302ac82050db8ba20a9286bc0b5044516562ca8282a19b120426341dd83ba035a863c20b235d2dfe53d8b810a3e2dfa634c4a9093231a2861c21706a54236106908ca17b1d5c3744d7980320f823e6c5d105451d661198fad107221c4396816b0f9a1d6451e42ed86f20bb46bc50af8cce1942856c1a9065d25a638c81830c0a0b0c1db90ab04aa096418f46058c0a182438c83bb12d242ac12a831ea15325644ab8550a14f16242dc4097812e361a84ac237089a1492415c51519361afc4154d459a8a0dba0e2c1c505493a7674e8778a1230874090508d843a047a845c20b075141de2a3860c880b09442025071837a0de4174834ea0db17446114b458e261c2c5a2482b9056212a834c1a709ed419e2c485b497b7181c5ed44e189c2108a7dcc7230cb61a42699cfb91a663ed2832c017004a035a82fc1bd0d0119a618286f888ff1c4c38c847f0cd219424b0c3bb076e2584161894ea0ab0bfc37c5051809605923acc7591b0d25a612c83bb0c9e1542471c8e111c615424b3c96712d21542827c00f003241060f180d6a077010c049503984ae09546af50318cf21a4a373c35b0d76196c373501d965a18a228fc22d0a3e20dc5e0c0c70ef62f02807c0b10549203e64d880f193d3fa627b8215098d3f9e0078019047a035a23ec4d708fa13627f0cc23054a02c408d4875825a21d27ebc49b098d3f0e1b38a689f832c942228b2088fb11f41614fafa2ae44524fac9f5088a27da596c5ff08b91126229844916593eb639685249edb060c18f4efb86fe463a77ac17109713bce03f8a3c8eb31d646ea4af78e5a2bda3afc05d14361d7c0424ef1871e19f48db841a9ddf08f46044eed86ce4312775c2e90d0131de0b58c769dd312f427b4ee18e5a3b7e11987cc9db31cc42924ebd8e62147218bc7c9062d3ae66f482229d6b01746cb8c289d631cc48884a1394261362757c58707b13ab60198bb700ba4182081c2370a4a403c08145858b0e1612755c45b023938a63588e28858b1c4c38582c49d3f0dfc87b4e9d8f9231da742c3e101ee0b5273ece2d00ea182c62c4e7189b2135c24c84c69cdb06540494e6b80e20a02734c4a70789380e7728e03081e3bc2583cb0709ad399e0218dfe9ccb07241a94ba38bca2e8a716c07504fd1e6e0388e2c8b5315fc625879b0b511f1639782310f8937a610b8de905a9398e03984c307c53976578906f15b11d6601887589cb3182c22d4e538cf605ac8384e4d8c5e088a722c06900ce0c7a71cc72d0466149254ec00f153938ce0b591109c5b0c6c1404e298d5215d2708c5df1655381625391709bff02ac0f080d69bfb1f2420d4df5802241923e2d1db0f8a0e826f7c49b058537b625f82229bd30d0405a916e9bcb0d041534bcb8e5a2f2a59fc3a10fcf2cfc3f34de1846241ba6ead1130a49374e10e811a9b2f42f40424d9383ee03525e5cbcb0a49363e25484d89b0f19ec3494d83825a1d126bfc2f503f135f603590b89af306f41a74d6d8bbe2aca6afc0ef05a9356e35885bc9aa7) (ReplayFast.packedGroup 6 0x47640e286070c06297c33480770e3238a438d84f90932132420186510c12110c08a8e5d147e37b48019047050e3c3a38dc7130e161be41c08b4501e20b1436a84d112d21c6c08c8429232525a63898719076e01ac25e80930ca200545ed488d87021c647c2447f858a069423f82c50ce219ac26a87d50cd6199c337832f030625a430290cc88ff11fc306c2c500930124734447f858a069423f87130e161be41c082c50c0a297c38c8f850d161834389870b0df20e045a290a70daa116c38dca751fd63ac430a911a88ff03bc389870b0df20b1438e871b08fe09040c98323044622346f4447f858a1c4c38586f906f603bc334871b23b245bc44683250b7a44cc16282f1070211fa205ce4b081610547e84e4b9c7e101c7254eb19f123d8c54d8e8c947f238c4b38b1b147e3ac288dce8f1eca2a6c7c550fd95ca11445715077802a0074049505580d631627f5cf7f1ebe2a6c7444a619da23fdc7af46098c0e298488a460580d2360223fc6090c1633c40d287130e361c2c446879b064a46fc26c84d708fe18127c2d19109ad3afe24a8e3a9bf337e41588ebe9d773fac2498eba9537158c01f849721fa199254cca9b15323e1281eced11ef60a1c7854c218702424a52fc7130e160c1c82a42c594be1804610832315b20b14334903d038a047453684431cb930861628a5f184240f6310811c9843297c30082c5207a110c5b38669038a30845368e5da0ee3972610c6010bfa1c6473e8c211ce1433619287130e161c6472c831f05e21be2848c2f3063d218639888611d793966848832e95b3164c13e4a5f8cd20b1456c8a5f0652396481e86b12199396681e911b1cb2071288dd03d0886297c162907695b31f5456c903d0b7a297c16290cd94da4334823844322232c54874cb0d1649433616781c49d572b4c5868ae295b340f42218ad914bf1f5452f8eab0d623cc252fc7130e163aac33586f906aa2d14195903d142a110c2f48a5e9d5740f416285bd1e6203f476b8db11f0e42bc7b5842d1d5542be2ad805d20c1424617b831e9fc3090408d80ef1fc12b6670385e315b22c3457850778faa381c823d003055e4012798cd8b1f0d39763ea8e211dae3cc41568e068cd31c4c38582fd0cd10716389870b0ba21f341bd91730389362e6d8828b1dad35866c58d609c0f2a945868aac9b170ad415d8d8a96cb2b7c571844b15c929a65348b6496232b4c553836314b9218e431914694bf297c72e486390c62c4256bc2b70556381a52fcad7152a297a56bca9522ba2b5a81ec2c502393fde1388567008245a27ebcef7065d3be62b18ef89e3704b424990d29def0c641854ee98922418a6c8c55f0ab23bda6c4c55b0ac2159c7ed4d85880e3c6a6c0c59304fd31e61438b12979300d48314ba9a08e15942b38f6696ff18cc31a8dba96e72dcc6c08d85092236225b9cb73092e124c6ef4b739ba212546e64b6b850a462a252c04b094a44f2536cb6b1b5e29b46c64b6b96d6446c7604b6b85160a147864a9b9f0a125424b8f6094e7004c63c4a6d85160a1c6ca45758c66198a162c5750b120b143e7c6b10b750d466d88d8d055e3662162c5750ada1f3c31080bb0e26431c300906d06a216cc1628355070a1f548578589175609fc13285fb0bfe402c2b58ff0944319ac2dd47cf9ab615d232ecf7d055e3cb22bac5750f9e381432e47cf8c0241b42fe85fb0cde199c84190a9216a0e148328b6b233d19762ba86290cba17ec67b8117021e1c4c3858b450df241945b58ba90f9e0bf471482f118d11f3e38587130faa15d43148443021e045c2fd8cf70cba17fc3008b4520da3f5c37c8355175213e405d8a7323521f3c546465d8bfe46ac62c83851755164633891b88aeb38142ba8591070a2d14162866708b6420c30586030c0e41b485a90a88b2315d472c8b6b20ca15d408b91c1021e110c3ea80bb0bd241b422d8fd708522ecc2c88bb30bd22ea427c8a210cba29ca510cb7f05e212645b982fd1c522f6a32eca6d23522a6c51085a3173d16468cc903c8aeb38142c88d910aea08f41c28121236e03bc841906d20ee42d47e045759c0a16446c890c70faa02ec2ba90831dd20dec83b91111f821f847fb865d035a2f2283bcf7d1b563b447bd828b23313f2e7e58ff1a1d23fc2774cb6b20ca1c4c8a4906d216a0d445938b211766111c7aa45758aea0b126c8d091218e1c740788c09220208f488a80af0c1641dc6c8871916d6035c026913317b613e486645918e3a16448da823d1dd22eac62c4ee98e3a16448da823d076e2dac5d58b7f07c647145ed8ee905e211fa8e2c71d0b2246d411e83b716d62dfc70285758cde0bf42ba51c1885a116a8b6c22d22d940f65698ae522ba297253acb9d14ea2e0a5d4d03d06562ea28dfc32f23770b0c26b503da07a140a8dcc66b09b146de84890c70e3a048460480ef0c193ba6863871d0e2646d411e8bab0a0631641f184311dd146d684890c70242302403751af89b2133c0bc84c6a35717fc1db8c59003a46828cfc66f233d1f3e11587cea15f2b9c5698a5d215e2b228d0c7130e161be4162919f8cce43727fbcff716dd40f626c903d099d2c6e58d8b0d16714676398861ca3332b942f18aa6a32713645d4866b1689464619782f11ed93646301907322292e462228b909ac3358c1578d6088d335d42348d90a317))) (q (q (ReplayFast.packedGroup 6 0x3aec50d4acd959a1e5a76ec5551dba3e641458ebb07a945a63a383d4a2bb107c1ea513f8822446a892c4e70915446e1e191ad078a14d46dc8011000a28a46dd41d9835a0d840ec4eb1854203d47584ead85163ab264dc7c703f120be2a2848a90230c8414044e58a7e14dc2dd43e98c920bba0ffc0c70529042e1f486bf036a326c272882f03fe20442114105820a07fc08550d7871e05ac3c150378e5206bc14a4fed87d2139629291a309c93ee614486929c8f114c7234f858e4a45da77ccad9216e18b2612c2a10162435a5edc5f1150d13a62748484979f04c47c24bc78abe15642b18fec971f156477c4a758a8614ec2db49eb8a7a14d42da49bb84ae29d249cc56b2251220e86e86268d9b1cf431546858d4a44fa312c231046a27aa30ac24f01361d12218c5190a3610c2286c565127215d2279c12d092a13163198478887f1d0431344378b2603ec2cb4435845a41ea218c58d07b90fee0219036805b00b45c741798e7a1ce4339402d805a12a401681790d461b3421a850d08861bcc0df867322de139c267870b0e120fec21844358a1e462c01684a90a26143c5cc8179005a191438587070e121434221843122ba201427783fb8de61c3c35183fb0a1510c689e843e87f7446c11d84d882f3143c0bc802d09522e4a1fcc88310e23ee21edc1c90da20d3a0bcd1250a1e14445cd83fb088605e41ed843108720fe41dc8685043e1434016864101e200b42878443137615442b48625140211545ce44318e2213148ae43db843e087428684430e3e10c41db83db0866143c4dd916f0d9110c626384f308710fee38c8179043a10dc263802d0c8a0eec21a80f10bfe143c8b78bdb13c6115446541798d9a123c0168a5722d205e434c86a5178e0fec1dc802d091e295c28785ff13762e7430a8c2482f300b42478a5722d21b3426c8179179e139c2184bcf8d9a45a4221843f09822f1e8c98bc708262f3a612c4e7086206046aa8d1f09261054627804b1849464e28684ed0e3d46462b48672a31714445cd51738a6e0f0a30ac4130c2a34628b7c02d0ade45a68b48d43080e347a8b4c409082634328aec217086613da8a4c3810751451e21c843b0e3244f610e84c6a26b085c27b51338d8a13da895c1c922691b36288850f17351b2636486cd0aa143fe2b190fea24b144c2878b9888631c6421884c6a237130c2198222a1e7143c5c94b8f8a2a143c5c74cdd897a12642738a290a8a1212016c02d19ba104c65e402d805a2d6a1fbc5150a22029c2e683f6a08706941e9c047012500b601683d30ad6410c66e50bb897a34ea821c4430c5218542878b9c87a700b42b58cd6805b32f420a90bb19c614ec29c85350aa6143488d90f3092243fc866802d006a00fc40a87fd07a2104c2038c4f1a622f3c5fe8d4303e60f4c057900b005604cc82150f38a6a104c20390f2a237104c61250bba176338a1e9c5150a26015403583d31a6143fe248911aa17742ec2488413082a101c87f50bb8aa610542098407217643fc88dc3bf224a433287fc53521e730946a18a6b1aa9433628885130c6611ca85dc04119ae15b463d5043808641cc21980af09de410c1115037815e00aa802c0a9015e20121e8c5150a260f42801d1251fd71444289812d08e93fa602e83d29f0b18fc1724ebb90061d1c3cc884d176e178c6144e9d8dc615742f341278252049c0958e9c9d631f345ac880480a702e40294e7d88b203bc819859780ea165a72ec5b30b6215426f4c0150046034a2cbc59707c10b5e30090331bd20b5a72cc53d0a6a16ea49ec56512793946117807f206d3936726903281e700640798e4b850240ca323c64b0c8e1c7a716c343238d37a607982a680df42e42c6806f00ea40ca6e9c58f05011d5e3ab833c8c871ac489446418c86190438f4d918e7a41726a7c23506ae0e8267bc0e92255186e2f7844f0c35322e11a80e10e6617bc227876698d30cac2de43838706424a62cc563106218d45624b378ad6404a563c6e105b6182c6e94aa98c9a00ac879806905b529d612a82dc94bf08d41d047058a2a0e442fb87050595296601e82610edf1dbc0a54a3f9d763f724abc95712b200aa510c53f00dd1f9e7c08f6309263a321d1c7e7074525a638987070c4d223638987070c55221e2d985b120f10e7e3998887073d05562b38493025a28620a7c1550006053a30ec731045a187238dc35b14b119be52d8add06c22b1a334c35b153d199e39887271715194624b8ff68c1b2e845c08367151918262b28b368c0b00dc55446038ace3642252c1f3094910962fb842485db1b2c17645938b2e38b2241c5cf19ed05f60be8482825f123c0974079805e01e22c4c2511a9d1326389870b0b121be43378a208903164c73e447f885a3162205ce51058b102c2098417081238da0e2c1c5058a18043028c210e321204337847e8903180c162832b0e261c2c37c82f1168a19a40e286b109920cac24084d0899341dc3898719094e1264899865118d2322c00f809289030b1419591d9038a17fc87f86b120ee19a42fe8cf10992140c7f483bb0902012489990dc8c070b14389870b0df206940e28601058a1814446447f8cce19ac64581a51cb242ec19741c5858a06940e242ada006411c80282ad1c4107162c8860d08fe1c4c38586f90c160e041628605111a1ac4192868b05e2) (ReplayFast.packedGroup 6 0x143c24780310a4220d442082730252054c3b487bb0f3a26e40da898b112b19ec63b8e9b0d211e761d583b9077644ac27d8907112a240c0d88bbb23b509ce4148031091e0ee41dd84e3137244ac27d89071172240c3ec869318ee435c8ed82c70af204ac02b828904e6054c3b8879c918b0edc1dd8973058625fa45cc3b7077619e433d891090f3276416189948dcb1b9441b4811876e0ee4221844b222a26c2404c3b70772116c231878581e211023b3c2851b450a5606082948e4b086c38f40a186660b9c80b90a480bf028402f447b8a26144423d461d849600e404e91848bb7092c2b085c51012098a2a7c20312f1018e2c380628a471c4437c44df871e0e444b942d3a27a1102110c3b9077644ca101c203035226b2101c9ad04060884186861d220e0b4c26f8efb121a246448a844d0e4e23e4291807f1c65137e18682d30c3a441c2a784df121a246448b87250ece23e226fc61d06fe0ca40b5822f030e0e3c1869107003e15041db83b9077643dc8a887090e0e1c2c14085db14ee0b6c26380db1ca2143c89f8525106a20ec40687530ec6137c4a18ef313d1137e3c2892f126624dc4a3914d09be26ca3c2c22f00fe04222a7c61d220e0ca419388ed11e623d42f788f10a9e237a169c3270f0a426416988d88f0b0e0439d801f0a820ea41078e4a85a7187488383810e7620441d44221840626b430e82d30f0a0c84110478586421e123b3c44f01c208bc03f810922ce1d9c19489e6902308bc11f890d11f2245448b80e100fe44fc88f4785845e441c481898d133e08fc194837f13361c8c491807f0ece46344cc476781c2113c2f785a30ecd0b4e4d682d3064e23922a7c5a3150d148e19388d885a70c844d64221a132240a101c9ad04060882121c3b9077606bc0d689652256254a110c61d0442030c883895b12e2152c29c85470a8247444b342218c3a07340128017019e03041da83b91c32385c2068e20840707344d6861d004a005c067824301820c9c867820311e224fc03f8d648407441c30e81cd044244fc0128017019e090c878873b0452007c2a090cf07020ca419083a90406319c140820f10f20b6c53685e9152a250a121c61d039a088488385410a8e14e42a589670e7608a41c0824305a5080e06082031ad223cc03f894285a744fc2a585390a8e15044ad896b11c6247407091b10a45088639d80250a8e0ee41dd82d307520ddc37882a7044244d489742d38c020e64107821305a640cc38f831d0a9d075e11489cd134e23c44ea851501c20e340d688110f0a075a408c3b7077605ac0b6877d932e0b0c4ed461d919a1874468801f0a8e15043be881105ad1df630e88d11172007c2a083b9077644ac462883711a6463410790330efa422c28348d3917222a41bb88d70e4e4362462c8b91152187446888b1118a0eec1dc912b17822322462c01f0a820d541b4918d11ae083c845877d2065187630e832911a5230e45a82c31189187645c88a9220e230c22585ef115a168c30e48b9a20e230c28a8025002e08fc19088b5071e0ca4469872d0cf6402446885ef089645cc41a88450d6645bc45c837501a635fa8b9c72d0a3945be1dc83bb0d661afc2ed88c8a0131d0480485470a9e0b5a8a8d15113ce1cc44f451518e561cb44f24e51927e279c4f288f113b6168c728513f889a115c4e8491192060b0c48842d3804a151c38986c7054e40b2110c029003e00942a3854105ae0a9c0e58281225e083c110821d063a0b4a845c73b06ee422c860511b86c21ba2883c60b076e0ee407d8440a17b0edc1dc85ff088141562ff8438a0571c448d7488381f640aa2d8c5330a7e16c44414e0384762eb269bcd371c0510de21b902c8d6f0d6c35b4fa586c242f2323c64709153e7e7768a5c9f3b0ba418f4435835a0d7406384349f330d6c3744f6d81e2116408f4b79845a4542540c5ff20a929560b58a5494ef083410e9187075119a6540866914ee0d9c5bc466986b219a2772ce2d074e1c7a76ec645091536266c486031dca15547714edba36640ba75dc4e70a0d3ab607880eb08013a6e31a82e69d331ce43164c7198e2035a004c33300120a6a5d2c56717493a5607782da819303241e24b5d81e217fc22c88048973163c74a44238cf205b422785ef01c2108c5ae84b89d2b05dc735414fa20e053a50bc355142e42c2730c8791dae0adc7104789954e27cc03f8a3088e31a247b6446b80ba0ecc3a3874508e2286a017c05d0afa0ecc0178555049e026c2e388430f121ff43a8846b143501662018e6100b113b62e984ed08053986029912d07fd02ce059842b07fd16d629f85370b69001600284191e89001681180051cc23e5c74d4e6188223984253911a9cc31554002909f1d2a105c8118e991cc20aec1458ead1d7603f41ea841f08b93a56002841708223b6c74a812f20463a6274ad0231d293b6e8118e96825f0a642139019001b003c0088b2f07c10016253800500260f12002d173227e01dc5168145082e104420c80bb025e3e5c76d83c314ae0f140068fa1000a3e72097d173227e104476d913f028a105c20880bb1f2e04bc1e1856f000a3e9424a8fa0800b14d45168299078a004400284011f4e107c76e412f80ee28b47ce83c314ae04bc1e24edb945a42fc25e8edb224a3e7c7cbc56b16b53b6e85f84b7224a155476d8f970516)) (q (ReplayFast.packedGroup 6 0x5a43838e9e836306c40ec872307f21b9a0ebcd0b21aa3f4c2088e40836b07ec3ab41b18d7608e435b4127805e073406d81270a1105b601789c2824f00bc06d83b7077605b2017c02f09fa009400b80d7024e00bc11082170416036c29c8541076e0eec08f91af0e121c642dd86271011049e0178221034e13f41c689c1024e2454454872d046e148422988410fda0e2c0da81b111b106d628783b7077632b486b891083631cb419389ad1a9e23f2093c02f0442085c19889c101b606c4093872d22a242f40da4127805e08841058127135a1cec8a441b5919a030c0eb41b1938206c4397824283630c9c4d6812786b200bc11081a7024e233421a88b0824f152c29c85470a82391c103410b84622db2017c9c1005e042c4ef89650e5a10d448981b11192114c11b81270a4a260442082030fda353a0d8c3b710160e0c4e489ad088a063e1ab91a8821700bc4de8c01135a30844de89c101b61cb46008203135a042c0fe8025002e034c1c090f104e643bc01283310a8e0aa44bc8291024e22b40c782691dfe2b5c6fc412788a608dc7d680c510761d8c8c0410b92ba10d484c890e805f06c44e080db076e0ee41dd810b040200bc4eb89e513c207f44ee8463228d00be0858201220e454401789bd0d7e14448839151071a27041db83b908a2147441e8127109217a42318438824f19e433d88c50eaa063a017c38d1382036c1da83b707720eec4e989df130209d4464850f08a2147406f8bdb0be208dc5ec883510762a543d988450ec6104420c82c90d7a04247e2802f1f99042e8a883b5083e11840938203052a17bc223810b13be260446482370dfe2f6454a80bb1065049e8a881b50216277c4f088c9088a147411c86ff10762a543b18126836345440d88201049a0b4c10181b50216277c875891285a7454414a85ef0216277c489843512c90a564f289e113061114407424d8362080412682950bde17dc4c142958a2a45441c689c10216277c4f08981088a3af441a883d0f6609d44249099135a431419c8ac284eb0edc1dd86790cf621e2126c203036208048a881b51372042e1268445021509361c689c103b220aa0dac7010bde27944f08239088a06d47f64201a2a20e344e080db138a27344e889c90a1e07f422886bf0402147433d883d109217c44bd8b0d040506c606d83b70776131c38c91ae82db40ac0b4c3b907761772093c4110839040e0e2862681b7270406d84cb04ea26da06dc9bd04ea05a41db83b90776135c161816d052a110c475810301b603f45ae842481b7110c71c883910e21f2442082330e720edc1dd82c30e5a143c36a848f131605ac76f854f049a016c018845d18ee361c1db83bb058614641d59107217a17fc16984df01b6087c38f867521ae1a4409386350aae198c43287bb0e8a06c444a410382d209d44de83b70776135c161816d052a23ac221872d147a138445a845d217a036c08180c5129d138627c8443147a265471c8835101a0ee45ae898d193e231410184ff1bc2253c1b18902852b0edc26b83b90776451c0b4816d22ca183c16189bd0e5a09d427c84e10bea20e441a88eb117e26e44c589b110e2203433d8ef31dbe361c51e8c9f0d22155c2d4416d876e0eec26b82c3137a09d40b484f907720a548a3816d0a3e138607e84258e5a147441a880d107221c439688eb131626c40b5867b1dbe361c51e854f1f7200c43ac875f084905b6396850f1ff217d445f8835046e23ac4df89b902da262c4d8880d02d619ec2f780e10ea6138442242d3876e0ee41dd87110e260b4a2face391f5a22922a7c2331ba90a560b48463038a202213ac9bd052a05a427188bf1f5a20ec3b1823709f226e401280170772256406980c5230225e4883845d04ea26c2271c453117d0a561db83b909c6110c14a451f902226fa271c9bd07de05a427c84ff064e26b44dc890b0052007c012801712ae0d8c28f44c7876e0ee43c243ef896e135a1c5c0e101be243488388fe852b44548b242738052007c012801712ad05a64e189bd04e605a414a823904850a5627d81690e4e00a400f8025002e26e4290883710b2255c2f291c306ca090a139c90b02d226f47768243864e26b2103c29512cd05a60b489bc83b30edc1dd86790cf61df20b6c38b0722153a0b4c3b9077605a40e6816d2256141a0b6c8eb138605a40b68eed135905b61cd82030e4e08b4290883710b220d440681cd076a0ee428381d906aa419416282070486254c4a5816d20f6446c7c288b1082225ac5ae87b112b5081e116872707720eec8a980c70d6641a483d41d98e4e08b429088370ef620e43e481d913560e6c10189750642261c493826923b507661b08fff03b108061db83bb131a0b0c4e3418f876e0eec461416d845a1484420850f12960e4406f889121ae05b44b0416991d6270411989c30e4e05a43ba88390a4105a64e183b7077646ec11987270a1e123c1d583b70776148441c883510e209cc4148a55031e240c44c81670402081c0b6816909f626444ca84c70d72450c2718675108a0fbc31b86910d2615e423b86590f0109ce11987270a1e0eac3e482730c6e262c0b5867b18ee361c8ed818d0d2209440958557051215fc02d8031207e1da480d87bb0f1a148460b8895106a17d43ec46378c6e195434842738f9208cc139818d02d6262a139c2330e4e) (ReplayFast.packedGroup 6 0x1fac3eb82d306aa0a0c45788bb116e1bec8ba42c98522037c3db87eb05921bf46a7454385060a4416983550f6e1f5c164870122e90ede169854312a90b2e1db82d28183007400a891b0182023416580288183246c14182d304b2094c12b8187018223dc1bc8159124a0a447398ec31e4a04ac52c856506023cca060c6cf1292246c45580c1064e1b2a367c91b11560a0c169802304ae005413a8385124a033c06d88f68d97073436a82d312520e1c2a081af12691b2614188ab04d222ca165c2cb12551afe22991a88d7b238403f891a8d6f25440d7896280e701cc62846b586e6424a359c0b90bae0a922f7c5ef0bc6218a07cc0f900551a661b191a88d272eac08d4691819603340b9467f8b2610f42cb40018002001c0a845b1825a11e22d7c04b03b916b636286f883bb02ac0ee45278b5e149c2d64017802e16c21fdc01707f519d600b86c88ccf005c5544659802e465a32ac017110d193600b91a08387005c0e141bb802e06ea31bc0170d69189600b90288bef005c85545f5802e43722f4c017111d177600b907e8b4b005c83c417b802e05ea0b9c01702e5060600b81808057005c0154551802e15422a6c25304aa29b40d2825304aa41dc536454986020b4a2a1c38112d914ee2a6853b0a92150c4a6832311c50ad6169835505060a444c285a506f206bc1b9890113260ad44c445a585a626141bd899c8a9f04ac31a85888a97225c44e854111410ad61158541056a20622a3c2190e490a5639482948a830d9c81b42d185a20faa274c64b09d114e66078c5a8a3f159c5c7451d8e82417227bc4ad14ad08e611c862489c71cd433344e1805a310226fc02d1999131e0168d1088d700b45f94469805a3522222c02d192110e60168cee886b00b46a54425805a34e220ec02d1a8d0fe60168d2887db0e3c72943eb8ba241121ebc5131de1093e12787a887770a2c85743b98cba3b421dbc37f12a90ce67618efd050a02446cc42d386720b4a1dac0051c490aae70682ab1bf5063671c818d10710eae4d081ad12110e2e23884d6836b1aec3948f99036a45e21c1c48f09150d2e11591788673094c12b90b4865b241406088b685a7153429d85490a8642a2014cde900510b2e45e807f11d10aa61428da4850725dc12a82571abe0aa44bb8283065a1182154c97706720aa481c82cb0696113419688ce85530b4c4bb82a9207222aa154c2a901fa0b4c4bb864d0e1624a4129802304ae005474f80cf055a246a154c339046e41bc154825904ae0d4e7a383331e590aa64bb83390552096412a82570c9a401c16a8713218626a21a5c28304aa095c80389ce855308dc837828306aa0aa44d2895104a6095c1a58ca905660ae4762434b84a6095c15882b71d890ce6169893a865b095412b900685a725dc12a8257200e25dc141903905a60cb416588cf089a273a196c53b0a86094c12a85b920790b4e4bb90390506094c12a8257002a272c4f188cb059609947688f0b207a01dc886828714ea0cb464589ae859725dc14182d30596232a169c9770506115c22789ca8597112c460402984a6095c01442a984b2095c1a5834d042e1c4c4dd429586b6297a141c0fb0c1626ea0d7c1c9035d09d612c825706f6438a0c6c67b02d61dd43e48871031a31dc3488145123d09ce2b38b6a849b163c8644243897a1b82118c34f06961754611422181e228da105d031103a1cfa103c6990d461c7a101c1f3015e457a0a6c03f02990806434803d0edd07fe33f859883fb00fc096814d829a0efa0fdc0170d961b3c72e41d996fe370431f8dde835f096412b86d106a505b61158229117505a627b86c50a15024e0c186891ce101ee197802585fa424a00fce191eba10647ba401792b224b403d8187002e007c04985390a82009430785b921e2178c798407b937a23ac121802500f62c3203ec563077d01ee40884e2804b26fc03e892d00f6007c0ec8541050200941db898b117e202c87389b112f203a42fb826905961ecc3f1883f1379009600f85410502009400b8203135a262c4bc832d04d2024c6ca407d80f6009403e80fd02d226f203ec329135901ee03d832b004901ee0d7801f03b215041408025076e1aa435889bf125a23ac4c590e700fa01ec4bc82691e0e26fc8738979076e202c4d881d9131609a444f83b503f605b478a855703f905b60ec898b04d2009434583bb0ac607f40b68f1e83fb09a4012868b0afa16944268cf70e8e1ed46fe83d683f7009434583ab076a0ee41dd8f1d1e423c8c78c83eb07da15f42ac85a5109a11ac3c641d9864a00920d8c7e9073906be45f892d00fe23aa0b6c6331dd105a645f823509c61cd42928169107626c43b191070fde25e20b4c0e1089a447484a40db81820a4470640299ac211a2012c02501b60ee41dd912b02d200a428182f720bd00a60b483bb077244ac01480db076a2a6428182f520bd05a61dd83b92256036c2804025804a268a093c1c50c5500be0d7836303fd00a606d89b4804b00bc06d89c102da1c8c00f854107722754012802902d2080c4d6897d064e0c84477898f050624c41348d851dbd009606d812702da2704391802f004a00a62f2895c804b275448783310a9600a40128547076a05a410189ad05520dfc7da8f3f06420ccc1778f9482d33e6489090ec805f27040b681b1135a036c01785010a16))))) (q (q (q (ReplayFast.packedGroup 6 0x12640738c43188e315405e8633181600ec83140e781be00fc06f83bd02d9037e65f80810a32129c0d284d0819f161c3c640bd90de02061498c5d17be033c04080bd19b20b2c20c84151a9902f60738bbd075a00cc1258431198a0174870848f095212641758ff70fe21fe415d87731866037c6ab80bd1b0502060408c1481cf00cc34586b10569033e04080cf0202039c6198bcd183d0406358826b177a30e2067c0810526145c080848f0952129c24c8c1f1a4234948478d152092033c096879504be215c5e24101828a084c10d85170a02140c1c281f881bf355c81f8d5c81032f7c17081010d060a4c0da8cd90966037c0408d1318de0104145830f174a2c4c3cb848f0d161d7482b90ca81030a4c08081b519b2037c25986830a320204603825d186606c4125855b061e0b2c3c787970f32204c26883b1091e12a424c8d251a2a033c09684790f160fd43a841b18a2e31942ac8201091e12a424c887b190231d43fc87f5036204b43b988570cc62d1c0a942018a32145c26985010d161aa436a8a9b1901020666c80df0526146c0c3819f04ba30cc100828b061e1e5c3ae84dd0101080663285591e3631d41e38b2319020a5462f41b58d0606d4632840d18f906d63418cbf0ace1ac460285190402092426781871866123c24c81b521a50b2e2b380df0516418407e82ca85c304043418407197d0b2e2b3851b09660a2c18787910e962b04230427f80662c4a0b6c5190a2e339413f86350c6605b2164c0330dd50ad666c84b305162c4a149c305056a0a4c18182fd0596129c24c82c91a490ad614982b5091a336418187150e1a1a0c17e830504ba348467e86f91a4a155437185170a0e14040e6849917da3452149c2b5091a336438a870d0a2e146c01f829305fa0c1437c8b4f091e12648408507039a06d40a986a10fea21ec5ff840d17e106d6095812d036a10346ab429385260c0c18282fd05971c5438682130436145c2824293860612a417e8292856b09ac18186b105e60c14567818705690b2667e8c39183e34843028d14856b30cc65f8ce5196e0a562b1884e8527145c109821b03f21c3438a84a284ff32fc8318ce484eb129c064426b894e146435884ce84bb097401f803517a9097661c803117c9053e01f814e8493067c100c5190d62135a0f8c565177d06c63198635036231d20dac5190a2e33b44408d3c83632c8c62f416d82da32da046c08d174d06be01e8c7882db2204669410981a6006404841018a2e146c8408cc881bf016c02e83e481b7003c65040cf8c6618d468a8b2319d1030633e8ef4811b11342278bb0805b3ebc7f3827e805318d42ae86e30b8e198c43287a30f760022011c12d092611da00ec49b224d005601682d3005200540118373064e239a00ac0c1003a094c12a8257002a0ce2011c0db0362031406d80cf05060a4c0168109011a040406f8022819f03041418259003a094c12a80151e063b1c134876702da0ad2011c02901b600b4060828305a6008c12a8015035e033c0f883791cde239c1348323056906be17f8de6820300a401680c105a6008c00a810106f2033c1808e2282030a0c12a88e70646261413485491e21037e09580c105060b4c12980230492095400a863505ce1f0c06f81f7019d037e6fd8e0904ba09ac3c5408d85a6226c45181af06f2152a014c0db018206c400e8015030e01fc046802881b700b40d8810905a625b44a886b706f20dcc47d895501861502016c28303620424169802304ae0054198802d039a0e1c06780db01be0c9c35e40df850603040168015039a0b4c0848331070e007412a80df04d23654193808c81bf095c14181b1005a008c00a81cd019e036c169810906620e1c190894c805b030414181b1003a095412b8015036a00b406f82911dfa3664134808d06460c9c4c440df859623ea016c0c1036206d414180df046a00b405d81010ec61d943f482c9052a0eda0dac28304a6095c03f81b504d20a14887853a836b0b4c141825904a6095412b8efd1e063b04148854905fe09d429d402d85a60424198839b070e0a0c12c801d04a6095412b8015005a3bf47818ec11b2a0a44046818702b214ec73782e10a920804788402d81820a0c00e825304ae0054134802d1d863634148808d030e14ea016c0c1050609a40d8823502120b4c1aa8259003a095c00a839d0fd606d40468d991b460a4419d802c836b0b4c1aa828304a6095c0c383230a7626741489047036909d67888e6f05c208020d8c1b10212235416983550506094c0118257002a22bc14888b7035e0de41b988c7114e033c45d86b9208e0d2a0d8c0c1003a094c12a8257002a11c2084c10901820b4c141801d04a6095412b801504ea0e1447d890505223bf47618269050a0e44480416d86460232084c2d306aa07341c0827502da04240d683ab116e0cb43b181b082130304141801d04a6095412b801504ea042445788b7052211c677e8ec30d920a141c8c323011a3662084c6d505a60e0413a85430eca008c0e68015019e0304141825304aa037c06186ca805b0a0c06f87650722096412a8269050a14ec4a6810908e200b48de895e8d9737ec8ac8e08865b0a0c06f8023039a005406780c104a609544a8832d201a21fc1428e088a870b4c1aa82830fd61b2c06f83b70a860e744d043b785a60d541ce83b68d97) (q (ReplayFast.packedGroup 6 0x1464152800f0a7a0f82158c10f022e03f4383873b0402150c7648f571b4a0a2c158473b8e3a02b408781c7190e14f482782808e0f02b412b8173019a150c38386c39d923d5c1458da4855f043c361816e839f0574336810312d21ddc25c81c308b20cbc8a5871d0d86073c73e85971f3a1ec20e7c0fd039e41c42a18ec91eae36941dd8f52839f02b408781c7190e14d42a281cf1dee2c1c339415d8972070c22c80fd22323964805873b216a45040ae8efb17560c048a78ba9055e3cac2068ecf1b522dac78442af9dae3c3c5b58db082bb069c85a815d06f60de45d5914f055e1ed4275c1c90a0d0abe26b832f03061a247ce41a7993a336c1578c5a82bb1ecc7f790b52232045c05d84430f6a069c10a81e11bfe29cc392815d06021e142758a99151245b45c947b5821e05ba3d9d0b509ae13641978183072e1e1608b871d03c229cc1c384f90e491cee72c810f022e28d461181c721ce437c0e785690c9319241858345056919263c582b489730ab40e184590972040c32486fd8d6a1ed2324c437055a0b6c156902f0e1a10da16dcb670e7632cc07782da89730ab40e18e591fc212e435a832d054512e631181c30e760ab421b84b90686188407386fb065d12e672c82ad03862d9c68b873b0c920a8c3c283c70127024c26b41c388b2044408c84b91926011c3bb81030cda1bf402380d92096094c10a81111ce206ec0e185068dfb19b40da8e6d01bd12e608a8437055a12e41ca83410232044406f8195022a10dc15684b9072a0d041b981190222037c8a5832e897304541568111023210dc25c87b50cda040c1c387b30df91ed619687cd087d1ece156819323b20cbc18d8c868c93116473e87b0897339643c582a3054e0e6416b91d90972037a31dc63b056d14660568a270c9214623d8c2a3054214f46bc42b7856e2e1c1af8b6286af1ce437c42b786ca0d5c5b842b19d923d5c6d28f530ab600cc75a42aba2b60aac15b82b11d8510de7308ec91c2a0aec7ac4431886e10c431585fb20163f2a3d4c739038a18b23cec5590aaa3d9210dc48f0435074625b8f671e8a12f40e88f608f03384c0028f4c85b708f43c0421d843a18bc16d478b816a37923c2c2a705ae163c079478186f20b8234dc69b03f51df611e81e1019a09742c54687a1be1a1a3bdce67218d1dd639687231769074662981d1140d1af60868113008606ec06586bc8ecf06540d0834105c11d4e2ea87528eb31b4473247578e72189a3aac29301ad061600c81848ea70d0c151473f8302135a081c73902051cee108821f02351cd6130827a8e4b1c7414981ca8e3f14d480c46f1893628b2284c4a70a111b2637886c88e3b045c08780de8e2b156c52c45678032159a039c07307bd1c46178831e8e1b0e1c2858507093244aa383cad315d23e7c57146ff95a646a457146fd83ca037a37dc68909ad1bd656e90c515e91bae18e80e68acf003c2b3444b940a112c50446e7809a34b2367c493092e395a366c13b217d1b2e6f58df7092237c2364c6f501cd07be0f782468d870d040f083868d7b05cc06f46b98ba6039a2a4c535038d0a761608283059a0a742a441858042061235bc69f0d5e039a355cc230d2f14d484145a585a616942dc46838422087c090467d847607e2336c70f0e3a189a333cac502a519260c08c608c8f345c67c4641a05e102a31dc2d30e721934313416982d2140a312c035075516e633587370df1162e140865902f6037a2b3c01b0ccd150e2b3854314f5159e1b283631525152e0f681e301bd079e0f3836506c62a5a0e7c117039d079e5c4836914f906c605681b122bd07764fd84531701073e025808103ba09820d8c0ad0362079c03881ce838308ec813417781de044c034903b2192199c0e081768a9305cc19c40d3809e034a2a1c369170d1506120811e8a7737d40d0c1950342037a28dc29301a5146610080d68a2f04a431345058cb2037a224c44913e913768be8f7c89673b4470d82b71ea9128e108821f023d12367668f6a8903159465344798b82210a238c2a51cb20a9486d853d0d9a16e21a4c349054d07ee1ca81fb01cd113e2ff90a6889b09745d544378c524464490811c8863116481a4177872e05dc06f440790e62dd21fac58d1cc50f1e12080ef01bd0b962b585ba84c301c403680de82ab125c01e856504c20554286878f0e46204c105802283e3125c01e807d0fea215c3f887bb025618d41e381f1149e0b921f4c28b1749008e319802287cb155c80a43c78ace43e21dbc56322150eae24b8831214201f21cec481086e164a196c60107260914077832d056a10fa196d141212618043a08393068202d419682a722061a7472c4391816a037a1c4c34b1c222c9a1a5c5e31745020608b81ce80e7020403942078102081a19dc0810c8d0ce60408e02865b0204772416f810205ba170c08118490b2e04083e8856b0204726429381023ae2135c0810c81097e040913082eb02040ba425d81023132124c0810b15088e040863a843702041c4421381021922100c0811759073e04086248277020409d41b58102428a0d8c081112505b604086c282530204355410181021a5a073c0810e3d037e0408222817b04a40e781528103037c04084071992037c0408415082630146134081817a222404040bd81020694336868b01be1464268848f0956) (ReplayFast.packedGroup 6 0x3a4238909114d900b61e380810bfe005c30085fd005a07440128224805b0f1c08e8017010217f4200802d16562c9458a8eed14c910061e38081002e18a408e90850bfe08921e3c39b01d20204540809287731914185408181d20c84040417f878e2eaa040c47f073612e472c84e50c4603a41cb83b9021e421408b840121be15a40bf914104ee071c040864882ff11fc1cd84b901d2188c2728e590772421420090df0ad20e5c8a7800f02fe11342d78dff1ded10061cb84d70d12060c0738f9d0e3a13c436942e592720b921dcc017073612e422184dd16ce116407484eb0df63e741dc43fd9cb210041fe8019217211f2275c5970125097668b8b67072e097485c80928057032c066802a89bb11fc1cd80e9097211646be8092897321b400b82c288ff005c3148443087e4442238c5970736024c07443b996562c541dc82c4878f08f412a8397003203b40bf877d02350e6e19280e8844b3f0413240e9878e0e6c00b8b15212609141968381044a1ad45948b0316422bf45958b0f0cf61c8c07482690d761c121e3c3290736005c58a439b87360cbc1e38443002e43a21e3c6b10f52300425c847f002e0f1c23844b988fe005c25c844307430e6c1d082c4897312e439e8d911df112e635890e70e7a005c31685ff069903ce299853501e639ac10082a688ff08f411280171f8243a2112cf6d101608941104471802e28cc59d8b090f8a099c13490e715fd0d365928afd16062c848358269069910c632a86a506ad0fae3638356878f3f0c59e43b986b62c3a1d0cb2b06ce29921c5cfbb1c5e10647d9437b8826105c715434da0fa33da172c4d70d122a2a162cb1523522c92161cb1518022c9215dc3b10bb50ade08b8a730e4901ee574836515a5005e00b807b0c510a360078019234a036213cd1551d8109ce2048e4882ef150c0de82b680f705dc39e807b002e10c2126c3c71f5d00b66a0802c82ef01ec88c817683a309147d7417780f642140bb81d11dad086e1c381a785e21d620bbc1a702ee45042c7807b002e00b20d3c1a703a205dc03d908501fa13ac1398f0e834f01ec0bb908506a2069403d801702ee42140d390b5022640ec3bd81b483a301ec842817703a2104c27541d182ee01ec8428017077105de72c807b1846071c87390df0aa615a42b581d1002e417439c851d00f602b430090e70b1e05dc6a0854301de4404133888d146a0a3c05d8f591eca36c47c582bf067e1ebc7a682ff0f9218d410d8e8f18ae2f220e8c07b1cb2308c0e390e721be15a42b5824d002e417439c851d015a18042c781771a82150c0779101111a0cc451a82790dc2104c7a8833f0436074213cc07b1cb2308c8738017015a202c86f856b1cb210047e5424d802e417439c851d00f602b430090e70b1e05dc6a0854301de4404133888d146a42142cd8ed11eaa3d7c7bf8dab067e3d1c17f86351d12086c0f88bc8844b01ac81d4177808605da0aec2b31c1d01ee00b811d211a324c156843700f61cf42d98d910c5611c41f5824123b101ee1268017023a324c15684dd00ee128c8468c8d0b36396403d909b20ba03bc8738279078e135c3908739023e437c17291d9044a08f42b482bb101610dc15682a7067e0cc426c848f09ae099c73081d102ba0a343d0879f107a1fa429083a1170e29fc2f28b5482bb05742f284151c410aee6be82c31426014c162424d802e047464982ad049a439c03dc11d1cb20a94807854123b1005e03d8325002d0abe15782ac802f0aec08a807b0e7a110c194837b04a6420c84280170a6a25a4881827d05fa0bcc611834d0c7612e40c7437b857601ec19481150e7a110c1bd91030c4e41b456c8fef0a310dee358807a85770aec1bd82fd05e60e2c0e742b18562354a1c5c38b00f61cf468b896922060d3c0e1418f95a62b8c0c78ac8871701ec39e91030c4e17ec17e90431962073a1bdc2bb055e0aec40f90e70c42094c03d873d0d36070a18fc56f20310aee15d82ac85b71c7c15242bb88b240bc03d873d086e0aec5b382db0d62440c313810307d6091438642bb853210dc03d873d04ae005c08881192192439c3a9876723b2436c28b42999822336c15d8c5a801b0a6400680d8856310447d842a18b5a142a0e1c2a3054214d400880d882bb0d541bd86f480f7070c0ae909f056225a4336831f08fe420c02681170ae2009403d82fd141e0bcc181832307160c6c3aa863b039a36947a88e811eb618947a1458ba082098203dc15d08fe0ac4026866d00f6065c820871c89733d5c6d282891e0911fe18f82af02b90c7e158866d02ba094c18f9083009a045c08780ad0d5614cc29a82a701ae440c87381bd1fea162a18fc47f03862d9c158877702ba11641798323063e165c738447f83862d9c68b82b10cda25a40ae82fd00f609041e38cdf05c10ac60ae856d1cb2422484290df0022439c15282af85fa073e50b8f272161057625c81c301fa0574081866d039e37b485a914106a20abc1938efb087e135c5d58d8108fe0bfc25b8a6d091a1d7c1dd80311cbd0abe15783231fde42d4087844305622eac16c851994da1bfa275cf2b1ec90ac608b80cb019a078438e873502e629b449542afa16a135c19781830e3a07842758386839f057437e84b90a32057433681030386183c0e782af06460ac228cc0ad04ae043c08b84591cfa))) (q (q (ReplayFast.packedGroup 6 0x44b402988828bb73b2c7b1828b1b4d174e3f0845117210d66185840715310b56896859706b2288416a4593842e083c0fc45419da23dec1458daa8737164c13d8ad900da110207cc39b0e4e1cc45dc40f581ea03e2165c093059502de05b85408b9f142c0df81e9833e19f20efc1e903be037a2dbc51f0aca156c7ee45b3948a2b8403f89fe8b5f168c30c43478b460d1a2d6caeb161a2b52061c0c302090b768bf8fe505b9101e2038a4a87732dd41dc848a8b5328fc2338eb709223a9a2d2c25d1975063e0c78aa68b331b2c3678ebf1c8101be8d9806e8b2b308c85a42e58e720b94315439181620e4203dc07b154d162e2fa862a894b12a425245678e7a154e00b8543a03a189a2a0c42b01bd14be58f8b0d167914061ed850087d336ac7688f7b07d23d7a0c6c233031914862218eaa89d727c458689f689730a4c06844a584d646420a7c1cd029d121e00783e288bb35b4557444d96221bfa21ec01708b910566c68ff71b4d1006124855085bb182c16e43fd93da114c57142dd81f60b721e9c3730352289a1b3cf651ea20af470b4083806a020a161c5690b6d072e1a281ca857f17c454a428d81de403a13cc5e315f106d6254850a827b088433481b50b4604f2106c4151f6904f609e8b6906c22e320f3c1e7172507fe859843c83d72e142d18b8283cf30045be41b5844219a42d18b7a818f178c06341af962e2c34598417783ce2cd458b836714cd04f65bd8a82818f031c15f4095842a0832012c095004a04f466d8a35193a171c22f903b00d633042c383af06060c1417e8c2f19c232e4179855d058a32d209ec095004a0e5c1c9832f0d16381462d80bb19762ddc0518041196a0c1c670863520c612442528cce822743f47554095812a0094089903b036a010c82041398a860b0a093c2791e1d04666178ce1075632d2073c1eb03c2037a06cc03f2211024e09c813c81032a9c59485a3164d01de51485452249011e0238402803f13ac00f40478b9e1ae2022c4e7090d00960248024807312e4359402d8e0245e2012c02506520c9434584eb003e025414b81110886476403b8039008e0c1417e830305e60f4c06c90e5035e05dc29a84030d5e16b40164039804a1aa4012869f1c521ac4194832509d6007c2908297088602541fe807708b610a401c82ff008a10dc146802c80730094357869f1c521ac4192868b09d6007c29091d9012a00e407385d3024e020420081fe804b025414b8119004a0bf422640258a420a5c221809507fa01dc049832f03521f54275801f0d660ab4594839b0049148614b91d909d6007c2138b2f19e1145e8bf864089e30f6c02944eb89d6465471044eb881a104470b44dda25a42cc44144b9a2fe40ba093c5d51c5a049c153428d838a16642d241cf9c3e3a347c48f4b1ec6075437183a08073117c66a803918b505de0e7828d190e159c38981c502ee0d3a23fc45b088211c602983db16b111361e9806700d60bcc226832f07521c2473844598d660ab20d7cf511eb63a0467a8f42807315fc14381af162600e46f3444d87a6135c3448e44888f3d7c7a38f7f07563a22200c8db00d221f407782d887fb005c04a420d841a07e20d8cabd036107ee39e81fa84ff0a2c13f43c7888e17ba0fec49303f9017e1d7805e875700fc1d540bd806e02f21d0c49718b10d661ac85e887371cac3ba42eb80820baa1acd03900290d3627384a10a6a100c010853709150d261d8861c868f1cac30b42b587320ad2196c2890b510b96169864c835f15fc0d742c58666153a15bc7450fe20efa154c6870b750a5e14b8e212272386a14bc2971ebe10647be4297882e10547b2413d827a037a12eccdb049b1064608422385a618da110c22304410896115916b167e19e455f42238cde0d9c1ac8ad08443298c38d8a5a82ff444c00c8594824f0d1c1854103820635bc2068d74820710642078dd681e71c9c37285248103476483b8675080500b65188b1516562c0c59287291c6500965188b031c662c9200bc017154e040c093802d004a09040bf82670b1e18bc22f80f3063a396411086230c42039c040914101de0ad47f080ad06910206133845f0482453c076808122c10886133845f0482431c12640f38206049c01680250482374c85b800f003203b48a0916101ae03cc86f417f804a0c8c0bf41d79d920aa4782417f804a0c9c01690e7004a0904110801702fd040e012832304460094016801703ae450407791612202110c1968103162a0b1459583a106b6033414e8b0e83af088c133845f004a09040168221002e1cd413d8d17001e37fc0eb422384460c8c0124223805a29b487380250482088400b82fd03af424c0bf41d18c022b620bfc34d1629049e195802481d31cf4313402d834a009601281c500590206007858a805b0204016845908e10206016839b004a1ce407483970102135c344818301ce088c38e86c503c60ada040c0e9064203a41cd8081005a11645b3847f07fa0b942cd8443004a1ce436a8397002e183c37d87111f3a039c8488d3704ba1bb426c8297142a075c247856504c61e543c9885710aa198c332852f0cee179c5e58a691eb1020601281c509b900b60128739024d00961e380810c0217f4074802d0c4207441129093004a29b40bf8d80844b00b42218017222107461e38b67010200b431085ff0e32) (ReplayFast.packedGroup 6 0x425c197400d801a0c840c98245010e0ea4385854d0056013406b8755015e061400b84c30bf900360c98087213e0bcc00b845b01e2050c00f800d08520f6c23f80ea8287427c2218017009a035c05a80ad02863d5a0c9c193010e00ac197801706163bdc1748a6d04423d647ab8af90bc60202043c08707020bf41aa84430a3200ac0438381065e0714120408785fa021c0c9c245064206a412b827b14da06a40c94087802e0e9c1aa8387010e0d041a1801700560cbc221845b0446073c05a8cab09ae060c38e425781da1a4a120c31d0d91088e8d9860b0dd5057e0af8fdf1fa23aa47ca8f3f0762173416241ff9c4610647b341bb82ae05840dd41f58056005c5248451148d07ae5c083631519078659384511649077e7bd8ed11b560eec7b441cf8c3a2c6c2f8852f0bbe21841cf8b18834b005c2e9419580561cfc2a541418056135a09ec4bf0d9900166b380051b7d044615085028107365c2d5402b8222056409e81110432050433e80bb039a00ac8b880a316ee20940414141834a04f4088802b0c5e02ec06683c505fa028a09ec13d002e31a209ec1a5048204440ca815906460cac193811d019a073c169802b22e202ec00b812120ea431c07886370e6a04f40a0830505ee29b4553823115ca2b4c55a87ab159105060e68a990282174c22341cf832a04440fb811c832b06540878111032e152a0e5d05f0a0106ee0fa822303bd068638587130df10656088801721ea32ca0c7cb1718022cc209ecae1169204f45a982691e19056e5be8b0d1725024e04982b08207040c2f6414d94ba2a442d18a8e82873cbc7c48f4b1ec63e1c7468497005104f62cb8ae0823f07fc16e4111834a0cac088411988861132088c62f0482065c0888683023201343aa41198232090408890c720ea1a0c00b85bd023e29b4553411f86461cd208cc11f064e046208fc0170b79046612081110d06048407890c720ea005c191873514da2b4c5888a5d15be0dec5724111832e18bc12080170b7a044402682fd104a0c9c3aa870f0e2e1be409e4111864e0442089ca6d1c0d04463178bab032e067c05d802b22e2028c38e82410526005c19185bd08b6044c536839b09de0162075c2af0102073a045c6f30dda151a044cb8323522e72039cba123522e1a02aca8d235229ea015c0eb01760154044808b02b6129c0ca811105a606ec35e802b16ee01ca088c0eb03ee022a075c08b094e090427d8111191a128c08f908d181203ac1ff840a8223005c26685bd0222095c12982ad0395044602a81110116129c0dd85a503410156045862f019a056c0e684a700aa094c348830505e6078c24c81430c6e152c041c119197501ce24c814280ab129c317808b02b613340668241039a123c0c380170b7a01cc1698055024203c431b85d3024a13fc254851f0712053202ac327011618bc066807305a6065c25380bb02b6028c38e865900aa043c19c8017088613342de848f030e03f40c78d8903d6176c0418dae80e7005c26685bd032e129c31780bb0116056c05182410996123c0c380fd03c21c740398c090ba636247b48f5f1b5601740414217951e1144546408b86460694045419b978e057e0af8fdd0aba3f6a0afc5550aae3f7a049cbb3218204e2045c4f90482065c0458093009a085a049c08b002e31a4253848f2202066c1f4408b864e005c0af84cd094e061c221808b060a0bcc30b408b89f2043c193801718d2057c266808b0176129c12080a302de024c338813907123d62049c4430c5a02ec051810f002e0c2c22d8bab0736120c221801701260b6431642178d061d520cdc0f10ba5064e00b863a8107020c01a8bf4811713e4045810d01e203bc10f82170482005c19382fd18d21cd45368b650899022e27c80bb094e0904168819b0326022c17e80a30ea90b460af84a709f202ec12084cb05fa028c1aa8017099a065c0b785bd0242110c19386ff14da1b8432482d1068242cc2fe46178b7a185a324c241002e13342de812108860d5437f8a6d094e13e405d80a323a9185e05a86168c83013406b46258c4a2b8a31dcab514ba2b9457183c7154d13e60d2862e85630ac469942cb8ac61d3a05ac1eb1d55024e0498345016a13e4165462f8482153227cc4f90e85153600b862f0239072e2a6891a816b02d40e541eb8c4a2c340f5402f951a2e040178b9a8c5f43d408d462d94da1132312cb9f0b462e721e3c5f1148504f61ca8cb9027a33521bdc22b078d073e7c381cf1ead08361bd820c82bb057471f414d9faa0534759420d841a38c204dcf3f013638fa2f6cdcf1b9610446b545eb86ca45e210dc19b0049021e10d8506800f1d74003808687f72a741fd4029856600a222bc015002e2502006c4270019112e2f585ed0f190236423844b08ae023230ecafb161a2bfa1edc5e907b61372304ca2f161a28ca1becd0f01aa0df417746079db61aca22ac45508a2114c4fc445593ee115459c45f78bee40b21a9c3531ea910ee402843b0c0e0f8a2dbc6091ef10e6e7f288830735147e2db851f1dce155c7714359891e0d6230cc4931ebd185e7b18e8d1f120a547a54597972a168c5cb43fb802a320c1fd43df834a0092039cc0900e50e9e1d3874285ab44b416a40f7958e03dc07d83de85ab0b542cb85331d0917f608791e28bf7125c7af45ef940611542288a008bd3)) (q (ReplayFast.packedGroup 6 0x8a072c2f301ca12647d484131f41039617983051e9e02cc24b80e508263d1a072c6291f463fec5ca409f893201140108cdc80af0eac14a82270f7633ac0d68a0b0c6a04ac1288497007e0eb4072833d0b8e1e3402b833b0af20fb202bc057013e1d12072c67b071e05ac0958251007e0eb43e987d70fa21f2443882091096315c6c380e50af218442e182c70bf1106e0d686e903b63e94442861500ae0822202c4b7097a286c7cd43e79a8a33aa1e7c7bb19d509b624b826c86df1f2c267431d8c6a445a0f3c4d9064e079a11ac2350cf60c720fcc23f03f10cee86b88771b0d0cb62ae85631f690b8e7e48f37067638d20dcc1b909ea20bc80042cb83aa00dc0958635066617240a942c1805202847e8426d8ac604ac31a826c850737246e183ab1b69094e165807c849f075465c41b589ce44dc14140b381660c0c74740b3836a106405941ef8c1e356a059c3030166379a0dad09f06063a0a059c573210a02cc026830506063a4421e86e305821574179806703de094431a81b5015a1b9c84180d7002e14d40e681c70662417c1b78ab312de2d043ed85d90b3d06d631a86e30aba06d47518e75204a0ccc0a4824f10a621941718e9c836b103474341498f461eec31a8008816702cc34b8a6a827f013489d40b385e60bf422380b3089a06d4516830506063a4421e813f153200a209fca2d1cea104c73c40b3860a0c0c748844d0c6a094417982fd088e06d451683e7087a1b8c2ae80b30052198c73a8c2d10ca0eb43dd8813027639ec6298bcf0292281c26d83cf210241cc41684270b821f2473b878d0b0e106a059c303060a0bf40da82f3088e3a442028491016630b409d8e7a81670c141818e91080a1244057843d036a113431a804d0dc6157412985c70666115c53584e70a8a42040598a1109160cb4213818118d604fc06f845f0b0e30ea22bc3031d151016181830505fa10f40da82f3088e11345168e910aba32ec73a85c706660e9409d8ea11d4a10142bb857d0b5215b43e7444d86060bcc73f41b585e60bf4223848f087a0c141818e91036a39fa223c5d709e2071a067c3af019d10f617e83031d010b0618182fd05823a021c1c66321f621ea196c251075a14c42c48857024a0e0c1a042c1860a0c0c74882bd087a379c355804d210a420c746853305820f7c6bd42c1858202b4617855d0bc60cb473782cd0f36152c06b443d85fa0c0c74082b31ce510c66e182b31b3510a618d8734869b38e441c88710e5a3b8433d8fb91479096e2d7888b156906d60148e72826b07dc09a4077869a12848098011002601da033c1b504b6108c6558f73081a10442118e3d00ce06d421490231be510a62538b5b235a13dc73480c9022e14dc6b98e5b0026395420f90bf10d212dc25e878f1c861d1c7f444239ee610347028f6288031f540434007807a120450c80070f2d04ce099905087f704ac31a8aca836b06d41db43db89fe13f45ba43b7876e3dca050c12b0c6a02821dbc40d1ec506d67b98411081a38147008b5a826b1bdc0da4133826a04cc641413d83da04f42a542738aba18cc24a863d09e5019e033841704e5019e0338e4e873f0ecc1cf42cf8ab230a20bfc2cf02fd0ea61de8fca84f70a0429f82550a6617dc13d43918d4a1292152c39105490a8e15182a7043a0e421d3c01713f9025e04b8c76832b00ac0ca413b94d6139c2a280b3091631ac09d43a5884e045a1d1c0af002a010c1fd806502e6152a133d1b3054901c602e8b0b1435019e2088fe280cb023c55c806500ce152a036c26708be2a7403680710a950e7e1288b56871707cc02580d701aa008401584ab02c906760ce84d8870f126426c4381a0ce15a432285f486f7191c5b381ba86873f647ef84951d510d062b18662841b08341c5433b8dc60a4a195c63309750c7639783a283330b4c2184191805606640c884b885d3125c1db42e1809e2fea105c633025a1a8442b857502a21984391820a85bb00c4145850c85b31b6c61483d51436108c32b406980d20246021809085a3005c3c442c589ce014a150c56d0c8509861308dd2853715a435284a904824642149ca2b06661e9c3ef836e8507011c010833a834306843ab42698be2467212bc7090a45090637986ed04d61002111c88d06ad08862b590de840b0f0c1e28533090d07be74b840d1d2504ce099871c839f00ac23141c3840a47320d8c6350256199a0cac0250239048601580250241064e0c9873115ed064e578872b15e506362e3829a830b00ac0124183802e2cb2048c025005602420a1c6ad0283188c2de411b859a06c208bc43d08b5044e1d281ee81d737ec6b2828b1c3d039e5b3811b01de0b82043c27908b9003600680870c8e003404380cb021e0334169819481272a8c5588a1f031a2ab2043c00d047a0dfc17e838506f200ac197808706aa110c00b8cb316ce03bc17082af039d021e22180cd021e032c073831b02f629b414189251292115c30f891a801b110c043800d02860c8404981171a2e3bac07582f3063210dc08940eb802e0c2c84f81c301d5045e0a183210126021c221811705e60ba418c8a2714da42d47034117822e050c043830b009a1d540c181408127021c00681c502860614190819305e6427c0e291451a2e1a0485980928327071477b8e94830b3a54638804d1ded050e043800d0056) (ReplayFast.packedGroup 6 0x1d6c0a0831d061a03647f28fd51e2e03fc02d8289010901c601480b307be001400480bf0282427c182819b01420114095825105fa0bcc181834300e23f2404f84bd027e102a038c19b008a02841a1809b092a3f6c68f8d1b03aa00c40958251075e017403887510e921d3425b87c10ffa1a8409f8a0b19d60f540a58fd5018205c419a84210316208204dc09b013a0b147e8413f891e0d0c09f8fc91fb632ec0ea803109d2053c00684d3030e173c0a583570ed211843a3915c829f3f6c09f8fc90afa01741d78cbb0d160c94357869f0d6e04440da81cb1fa2057c0bf809d1e2e1d44428814e827f12f41b740d9816602fc0ea8141001200c4002812b04a20b2c18e81531e7e0c343508a711fca3f4478b83b1013a016c3a640a1808a0754095849701b1011631a8031025638fc24b80d9077e05ac0e987f10dbe076c1e74029817e05043718305213e066c00280b3005201140ea82bd006e0a4c20883a108ce3cf41628fce808b1b8c31a816b1c7900a605f81410dc60c1484f819b000a18d400480b30606079c022816b1c1e05740508029066638dc2478599027e0f9a050ce0f02ba0282022c6e3006204ac0ea82bd0c0a00dc14983a1091e3cec02284111e71011631a825109ce027c1718209096e011424280210a8a100a104c57d075e01c450d80990ffa11e4201409f897a027a0f3c0bf02821b8c00280b303ce075415e83e7066242cc84f801e83ff214c74e41e7817e0504182909f03360014059800903ce125c70b41e78dc618d4018812b04a206c41fd8663070606244328867183a30643dd8855141633ac19b835d03ce38ec1628e370762171474e878d0c26112c2bd857f06d5079e409863504a20ecc2628a0709b6014c71b85c51d3a1e34309844b0afe0f5a0ecc4f1216505061828f8b213e02cc002812b060a0c0c7b3855f03b2050406c848f1532338420684191eee04ec7114141860a050405f80b3039a075406a8e2283b3427c1828f6708263dfa0a0d09f03ce013418281d9033602cc0028303210614d40a041e7860a07fa0a0c12b1ece079c0e680d9153229ac0a041e7a27605020ecc0171ab505062068f76817f0bf418280bf1eb5040e0a08110817f0bf484f80b3000a002405f81031ea1053e14483e48207125c0a740bfa13e040c004800501660bf47da83ab01763ed410683ad0c6a04ac12881cd017e0ac40ec86d502d5076601883a51d76141c7db8fbd09b601745e884f282070bf40818e31009a408417e81031a0a341c002863501660024018812b1f6a0cb41d6849703b23efc1c1887b07560a548c187230fe2062c0c487bb083633aa0ecc2fd020642147184103a13e02cc0ec84970205076600280b300120bf4081814f8c6a00c414a918300ae061c34590ff070e340a02bc55d0c6a00c412982e923061b7436b87f100ae1fca081c2fd1ea1002610482fd00120f7c84f8dc3060a02cc1798419081a35a46e2804d2276073414140d1802e16f400640098412427c059800502560f7c17e82f3060a0c0c08181e7180637446d0803f0566171c0a7840d1bb2104c20c8ddb1aee03440a987690f461eec00481ad03b103466e884191aee123c0688b72829f079c0ea8d77213e37440e6804d029d079e84f855d0dc6079c24b83a1005200dc0e68d63009a103489d8d9c83cf1b8c6cd843100520ccc050848f16e60f9c6e5813f89ce073428141038412427c1ef83050206374409f84191aed04fe10482f300461b9c072801720be0e22081c209213e00141ef80b305fa0c1418186350aba1b8c0f388650cc6123c24b8b7319760b14081813f0046420c37382ed0a6a0a3409e41e78412427c00283df01661eec4098ceb0662008c1638d6b0c0a079c6e642c7883210346b78053058a136c2798d708413427c00283df01660bf41828de31b8e373c1638d9f041220c43b487bb102633ac19880230206014c16284db09e63772163c30507be378c059909f1b9e125c002863505fa371c19982cb19d635d43e087bb009a1dc44328831068207341b480a12276375a104c1cd03aa03946ba41e7858a040a0b5c03f092e094a09fc0e51b3610c4050813f1b95053e89d840d1bb1039602691a681a3300c209840d1bb604ec6ec4037806e07540d840238a92420a002c2f3000a42143c0400585e60c141ef80b305fa00147d58dbf213e3e547a78557092e21ec3f888130ff21dcc3fa885700463ea43a38031093210140688125217e18c48c182530d161b54269850b030e053a068c0d921a607340c381110d5e134a011c031025a131481f857509b62d1a002d09f05e60c147a780e50dc6008c1ef80b3060600146de8cf31f2600c40b5868b001a034420c8e2681a333cc7a786e30aba01341db80af01a207340d68bed1f4d05ae54d8f92800b0bcc1828f4f01ca1b8c01183df01660c0c0b58db717c200140f3800d0d162a6a0f3c04d1b6e00fc5f08f4f0dc615742068db9015e03440e681ad17da36ea0d6c499027505ae1798f4501ca0bcc1828f4f0166125c2ae86e307062a6c34586331e9212640f340e585e60bf47a1402385e6008c072909f1f29039617983051e9e008c17e909f1f1a1b8c7c884091f1e0ed422380af009a420c79a8535056641cc06b84fd1655008e05982f3060a3d3c17487f110262f1c07286331e36460c0c3868b07de)))) (q (q (ReplayFast.packedGroup 6 0x6a44f6912306be2a9a051cf591c2a10647a840a19daa0ae47c3409b8b2a10da04bc029025102561d385d280db00a4099406780521ada02cc02904761412020c04100ce3e1a020c0411ec601dc13a8f8080833e1c0148ed50082180c1de80850832387c03680af0906080c27680591d1a136c2738f810fce04b41398f89040e0efc78d87f1030e204c23a84a90b0102161ef8084811700a428d4085800a29b2041c0050615018e01482a480c33dec2be8f6880bf15842ad8f8680b7018453640378306118a014c00508be316c014828701063352014c06319c200a41e48c5b00b600dc66a855b0d16117c1cb839317ba0cbc0c382c8806f018c670802905c20c0414c8c1100c6338402f80290422086464d803680b7017c0318ce100520e5410882190726016c35383011972326c58e405b88be33542bf8c5b0ab6017c617806319c20bdc65a803d10be1e443a585a70f1e406c09580290ade087c108839307921f1c3548bdd1556304402d8c4b128a2b6c4f786152139018e62d805f185e00f4014845f00c633542bf8085199e293465a86351c0a336c14c82bb00ee331a042c45f18b6018c66a828700be30bc01e885f0f2e1dc43c78813005218cc24a850d0b6240fc36a84db039a1422031cc5b00be30bc2b2803d08be166c04184810f1e1e5480d881310ae021465a8a4d199e18cc09684950a1a0cac23b8a190e46082c04b8062810b316c02f8c2f010612043ca88570f2e1dc43c788130f76406c22f8c7f17ba016c2cd8565007a2f0c09586351416021466784950a1a0e7c2d88a07207e0cac50c87230366082c113833b01c61612042c45f18fe2f7402d8c5b00be30bc04184810f1e00a42b58565007a0e541cc849b1472404c6088299001e0d245068cc719822d641d786151939020e01489210a71017e8118028806f29941278c2e805300a401b8005014500de65d80bb04b900a666d8cbb07160932011c05b006a15642bf8082801712a408b842d0016133c26886a50d46189c0e7400b822e10b41d284a9097a130c260800b02d2008c6c786a500523bbc103896908c500a625487170b2218e2011c4a9074a12f408b842d0982002c0b4842f09ee00ac23181c10e2e18e437b830703d202ec05182a10cd9002e04581be801312f46064005a13e00140058f64800b050405f80b3001200c400284970ac609ba005c00b03de050405f800500460acc2e3814903fd008e0598005001205042ae80bf0dc6002c31a8031213e008c24b834107420fec43281870f7633ac1ae86b105a216f2011c0b3000a00240a0855d017e1b8c018800b0b3618d40958023054200a40ea82bd0c0a104401b83e7091e0e3419b808500ba017c0c3814b0ed21db43b887470f761f7442a886b14160dc42f3865f0e5e14ac2e1867b0356144c28a83d8810b3f141628fc680bf002c022c6b109b100a60058303060a02cc00280bf028200242ae86e3210a0a8465d803102560bf460e8c191c6a011402e81cd0362123c2cc80291c6e1714042814b0316062402f885306ce179a02fc3af0c6a04ac12887bb0e8a017c3c680cf141602943bc8583062d02162ae863504a21da43dd80cf1416382c186881e808b002c84280bf02821b8c2ae80050c6a02cc00480310256094417e82f3060a0a84022848f093200dc3318e3b1c6a21941d9805d10261d1426284db07e2014c71b40458d62040c205851708e1008e65d80b3000a02fc0a086e30aba008c7078605082200dc79d8f39091e139c281802980161ac42b682fd05e60c0c04a8593037205bc0fc82a9065d008e842800b800a050431a80bf016600240188029008a15743718085013605ac0058023036207340728f2880171b8c2ae863505660ccc2e38ceb02921ef442988650f4a179c32f818d0b3a002c2a74023804602140598141000a18d405f80450dc605ac79440238166050424a848f010a00240028635017e0114371809b02d632ec01482fd05e6039437380232106005c0de905f05da08c4299808701de0a242a5813d0f363c4a04dc09b017e050402286e3000a18d40b580b281373d8c042c57300510116014804d204200a40268141000a02cc182819b008a021404c809b19d61f043b88d231061026e00281410c6a02fc059816b06c20eaa042c1410166125c05f800900620014095825100e2021402d809b0f76282c675830d06660284198802281433d047f28f0081371fc41744085875a04ac12887450e9a1da443287bf04d901c61d6805d056d0116182819b005200140a0863504a202cc1818fdb010a33ac3e087bf008a0d0c038809b015e027c5148fc90b8215f41d78530813702cc0048031000a04ac1288fd107621d4402d805d1e2e090c7e4407186060c141a181410166123c002808519d61f0440080090016026432081e300e23f242be83d50a9e17041f98a6b1fa101c617e82f3013e12f47e884e9014e0d3c0384045816605040028029010a33ac3dd8305033602fc0228008810b02fc0028331066601c60118f3e808b013431a803102561da443281530cc607341b480e51e7e44ec1604029800a050431a80bf01660024018812b04a20c1484f819b005201140ea80a11fb601c416581531e7e1da43a380851f920ebc02e857d07aa34743c6841f07e640bc7e84085816602fc0ea80090062001409581530ed6) (q (ReplayFast.packedGroup 6 0x127401e800300922944288850f00ca1a142de80b3173501960018cd6809300ec3528cd68007000c024806507a2200c3cc803b093a137c0af830f005231b42068c7a80cb0c1401d40498076127426f815f00522fbc2068bfc8007057c1e88747109a166c26f811500060b3c3078462807b00ec24e84df00920f44403803c809300ec2b4815f1ab200a4211403d807615c426f83d110061e6401e8c7b009206c46a1404982be0fdc65780ad061e33fc5fe403d87a2200c3cc803b0ae2057c20681b118da04d468082b904e1000e03480848003057c000804f063e00ea000c0030002053461b4001807a000c7f5881b102a1dcc3fe818d1912145428981911a3201242be818700020f62024c5151a320f540128be2807b000c263815f0076123c0a68049025a04c4673803d00ca05fc5f188030ffe00c43cc881708f614a403b82f918c501de0ce8262807b000c247814d0092057c0988ce7025a145428981870056066c631819d035600f413181750f1e07343a387fb102601dc23d91cb0a5a2f8c02e83d88357158468f419d8076057c09a8cfb0572347a0cdc2f9007504c6001803b02be123c0a68049026a33ec096863f0262206c40a87c30f321ff417383331946347c0bf802b0dce318c01e856120b505fe263815f0076144c0328be3143634643528d8e80cb0454032414d8006131c0af814d026220543fe818d1912066c0bf8be2833700ec28a851300ba286c1ec8d190aee1a120a6c03b05f6339a024c15f0076168461b40038006124c0248131102a1ff40a640499862057c01d806d05f610e2001c0030fe21d1c4098feb0299000e2888513009211d423980030a520efa024c8150ffa01240a6c3d1031a00ec0a6819b0d4a321461584b10339066e0af8c4908d232540bfc11516a105360c6817f17ae05340c8cc850075012640a87fd031a05fc01d804903222fe46428bd68323012440a87fd031a00ec0c88445190a11a20c8c8150ffa06340af8069192e10340a98c8e830715a43529128818315a431180c101c7038c2dd415f982600ec287815f1b1e00ac50080c5818a2c920afc6a9007505361e8817f17f104c631f813108f5042627b803a8093060c652400b801600ee01d8c131c0a012203bc0af015a066a024ccbd0092137c03b806d809607cc255814d00d901de02484df00ee010c08a810880ef137c67185130a1e06ac87f8077035a0e945cc8191097a10346aa407799c606ac87f84df036601dc0af8c4480ef125c1748077036a1fc20d9cce3035643fc0d9849705d243cc3f88499036b1d1c0bf8bf68367313c2068c3e835b338c61e8d2b1a62125c03b840d1a4d06ae01a803f17a5054e08a81530856045a03bc5110a1e12642738bae8093304c01dc03b086a012420e8411084a01dc20c84c68093106413a84c6807700ec20c8ce3007606cc65e8049213e119428a902300ee12840d58c3f224e0f0c8d683c508da34fc29b8bef00261e3c85f874707aa12f40d64049997a06cc024803b19c606d469d90cd10361e64811909f187e11b463641b5997a06cc024803b19c604bc0da84a70a26449c8d680c91aa206e45fb41b5a13e200c3ff8799102e43340d5846d204631120d9c411007501260248cbd083200ea0c6c5150a263aba024c48f19c600ec0c68465145a408c5ad912700ee39a40248537002642fc25e81bb036a06ca0ddc411035506d628a846d08221e3c69f8d2722d22fba0c6c03b19c6123c51690230a2606d424a8c73224e11b473480491aa210443c7818d1a761d1c09781b9943634aa0dac0c9188906ce2088c3e807700ec68f81b3091e28b463d851516b6449c7348049019214dc6ac801317fa355485f830f097a1e3c8b48d30836700ec68f850f094e2e4a01dc03b19c6103c87f8d431aaa06c6288850f09ce2e6a0d6c0771a4d06ae636807718e5066e65183f71a190646289850f21fe42ec5cc418d87822fda0c1d04d07a105fe28a85131fd1052e72c84e505a646442b484c9029504fe1bf813f03f103d600a84431d323fe422a80f5100a2fac1554175807a1dbc13140ef8086078c077405980560054217806b00b105c62f08a9482df3e1c6d88e8f1f063b5c16e8f8a82db2ccc8b58b1682d72994115822913e104ee1878033159900a6014813a82d300a4214416780520a8a068c02901a1057e01481ac82bb00a429d415380520e8a0a7c02906f501960148064829b00a40c8414b805209020a4c029053505060148260827f00a40dd40e78052039a006c029001902de01480b6827b00a41c841338052152a023c029008d04a601486c8820700a439a41018052070207fc02902dd03ce014826a81df00a412f40e5805205d2071c0290491037e014821281b300a40b640cf80521772060c029020102fe01480de816700a439c86c50491029e272919080f7189407c8ae915ca2b9c03d80b313da43f411b80bf047e029c56483751db220e441d8aa70f92217413c86950c36096c381870115be03cc19080fb0ca6196c55d820115c2059c0b1831505be020a053d0fd014d02fe05989ed15ca2ba4312814d19322a9a059c6250056288c119807b15ce2b9457480f9010209e487e8525107621740d4825a80f72b4c31290fd00f646a2053cae9014e2b4c1ad86fe814f2ba457280a7156a187c55340a78c4a2ba435d8ae50bbe) (ReplayFast.packedGroup 6 0x162a024c187093628e408e85b2807b0f7c6d580070316062401f846519963dec0028ed1009201c43508f6900c20c3c0ef827f0f1e1d1c50d83d50626038441188270ec600f405e810680e301c47a3803f097a3dec1ef8007030e3b44024855b10ae0fa424d84d50d161aa446e8f7e80e300fc25e83df0912126c02bc00507d1001e1ef8dab000a3b4403c8f7f00ae001c7bd405780fa00fc1ef8dab0062015c350800502a204ac7a3812500e202cc51283270b5902ce327825904ca163c18c82f10aa20bbc85b829f080d01f61ef8dab0062015c350800500f205440958f471efe3b441ef8dab000e3dec2b58f7d1ebe194415c82f11ea901e602b86a107be36ac018815102560bdc7a34071893200fa02bc05700931fd43ca803f07be36ac76880491efe127432280710ade0c3c7bd86a517f616f433980130d0a02cc76e407185d63d7a024ced10fea1e541ef8dab006212042a082650d62088402440578fea0f7c6d58031007e0c147bf86f1009301f47af40458de200fe00283df008a00fc7bf84ad091e0fa4022803f1efe12c425680571d1100fe02283df00920014768803f095e3a24240854104ca1ac4110403f800a194c022848f07be12ac744803f07d101263cb87f70ca601140248071007e12ac7444071894e0112024c045091e0f7c6d58f7b10f6129c7af40459ef20f7c6d580491efe18cc0028ed1006615940228e89025a125418880451d12001476880491efe0f7c240854104ca1ac4110803e808b0f7c6d580051da201147bd830f008a3dec0248f7f1ef20f7c6d587970fee408c60d8f5e808b067c022404980923de41ef8dab060e3a240188493025a3d7c2b7912706023fcc17b8f7b1c36001403884b31e8e3b442a08bb704a21c542ad878f0f2e06dc3b0833106a601e47b7902f16b202d48bf404987be01240028265190a1502024c0491d1212d47af8ba506123b42024cf7900923d7c06491271ef503260248f5f145a3b442ad88750f8e01c204fc09f075101265d2804881330bc47a340719c3607541808f5480af0f7c01f86a50ad23d7c0648f78807f3d7c7bc8493025a0f7c6d5859b007e05147bf85630c660014768824b01b214d47be80df1ed229845d28bc900ae01c432e828503e23d5404c82a7067e3d1a06fcf7f000a3b443198f5f09260f7c6d5859b079a037c1428265210e2f240f88f4681bf3dfc76886331ebe124c01f81550a1a179449e40d99ef20f7c7af86b1000a03267688493174a437c13240c18736021205ac0b50182129c0648f82818312f424d8204816b02d4253917107860f140648533001e0f8c25e8e1d019210447b8812f1ef102d6253917107860f140648533001e0f8c25e84171c39024668b8b67027d023e00180c10b1e1b1c16b408d8bc217aa003c5570516001a03bc281010901b613d808480d71ac42b3406983a210fc197406585fe3d5202cca3116522c0c7708b2480af3de4744919b0c322982026c1c323a500a6014804c8077397c74782b91d0100a601d86f300ca00a4191823b2132015c1c2803b0cd619c40ac82f720be1f1c0f186ed01ca13f468783b900b242d451391b30296150c7fc8069016a1f9a032c03b0ce219ac1c280570052426421b86f300b3052c2a184552221015e182803a809b164401d40018002015a025c0010b7d010e0008786807b00043c1403b807a086c0b0815902ae001401d83850052426421b8b45008603d40d086091c0e13ac03f84631b55010e01e8385007605640b187b900860a5c01484628087066426c403d800a00ec1c29099010613fc1ed803d086e0684172912708862a640d7403d870a020c01d83db000a00a436a81cd086e1154231803c80770e1401486d5039a00ec02c80130086013c025804d01061b0403284ff0b72078c0f683db153201ac0a085b513d60df461191b308c2023401e406b8052426454c84ff0daa07340b7818f216a2fac7f8803d08c2178c1cd808515d901a62f7815a80cb00ec02c8013070a012c04186c106ad016601d838503e6020c0f680590e720e140148b4504ae0fac0d080df01b2059c1be4059870a07cc27f8005007600a484c80831a5a42d41be845507960d640d7403d9da23a242db8f7e80770c8c1929156805300a401d81f709fe033416980cb021e04cc0c0802b09a100ee11e802b004a1532014c195019a002c014901f1f96032c27e83fe805300ec076800b00520f84299853d21a23ab47e5402980760434014803d09fe45c201ecf7b1ed23d7c6d5803d051601260028ed0807b00d42ac805d005603f45f3875f091e0db201dc23d0241002e11e800a805308f40d2800b81e20482001c56901e61542000c001007a060c01d40018002057c01d800b00061f1c68440038002002c69783f90006057c01d84a900da30f402c8d2b00520192004c49d0011002e0248003001611a403484e100b2107404f8425081a10d2034c307007500f60008cc28007000c235800100162fa2001c00100060fe4035809102bd000e000803d0006057c0a980659a4e103469840038006057a01ec00102be00ec01e83c9098e000c684403d82be00ec3e38be28007045401e800280b3124c801887a8007045400a8003008605cc8e58059022d000e035808e800300040018cd08093042465e40038212000c65e403d815202ac0ae40038076))) (q (q (ReplayFast.packedGroup 6 0x299400b8b270272216a019c02b078e28ea016c8630e022c940468ba08023110c00b8b270022008e1b291a8802301148d4400d805a001400884430056005c190832903520dfc0118193001a289c85a8092801b0de40de8185029e07cc11882f7001900b60088520801b0614003800c8023061400881f305fe053a011c18501210046003823d0056008c08780cd0196021412a8133006605ec00890ac804706140118301001b00440064023830a191a008c0110042008c11e81850a9a08f412a810f019a032c01686e100ea033a016c185002e03f41c48f871b623dac1dd80051dad008e194802100562854221801702720e2402a80730112216c0168b80802300843458011030a03f404280431f0e36c478780231ec90086010832900520462010c737038a19ac34f8021005204a40884021838a019c36283250d3e1ac439b866b006a12ac08b80830d82008402380c0806b071409440319d9e0a2c6d44011802600ac00884d9006a00c2008c32516b614cc734800f050214d400880491c0a004c08b84431c0e099c15740499f2e0c947348b5b001e14cc03b40158e7a00548294045802e2c9c54f8363171500d626b80b51bdd00761fe801721f9006e05880b90881005600b80150d3a07ea001c0050036000c01a800107be007400b87891b62035420b8d64800700d400180450445000e002801b003a0c9c00b816b14ca065c00181a30d623964031819f07be00142cd8323216e0124265813903ae2b9c0eb8225154901262cd80a71f2e0d640bb816d16090076002801b0d62463c00b859b003a0c8c58189f3165208d458a401d802e0f7c358800509b21e242478f970829000e3588005006a39640248003225a006c00e4049800a10dc01a804900de421c33f81d905a901268bf801c8007001400d80032366001c00ec01708920002001c01702361ac405691890b1e00540e3801d08de03547fe80030105007600b800f04ee2a7414e918f065d006e00b8437216a007461181c70c021ac410e80070a3a012417b83450036046c166846f1fae02fc11d8a9c8037007400d4049a16a10dc00e81c71846180400b862b1ffa035200ed0b5003a396200dc437216a308c8d9900b0c0201bc00d81170c55006e00b8143003501160228049000e0b92024c7390ad21a9c37780e2808b1a9c27286a709524642021c017010d00fe2f78000800f1ac42de8f97006a0f7c00380170886364c01f8db11b4e10646b24007802e00d43588e59008601143c58007059a0ad407f8112800f00d400b8f9700860114310821d2066083c6c98006808b005c00280448087001400b8035008601166c982ac80873e5c3588e590d66308c00f4035800a1ac472c83df1ab63e5c01a804301362ea43078443007e36346d88da71b66369413886e30f2621542f3840d0b8e36a43598d9880871ac46ad84e50c420b4c72c8148806b1ac46ad86230c420b4c72c8035011e04f201ac035225a045a01fc0170f1200f61939110806b356c310821d000a1ac472c8117236603ec01a8d5b1f2e001421b801707be1ac40518007003e068c162878922f636b46d88db31aca18146bd4035802e071c1c580d5231e0ce47eb40238512008a019c21502d100c6015832e805b00b4431402786d208b42f081710e022de2012c117012a000200dc01b000100762e885d5012d001e14b8007003d006e22185ef20aa27f2009c005065200ac0098245002e0c840d480250b7a02045538ed51b5e29b41428103218e110c02c40138026005c00d83290b7a00741909097001206a4611853d04fa021403d401d80260f4c00dc02b004a004c122843706e6039a009c185002e0ca42de80130036049c200835101fa3b5c02f8b6a8037005c2de8ded06a203f400d85e31dae0e741dd848c8037005c5724013802e0ca42de8ded030a0d446c5828b0bc63b0c0d490b507122d2c1bb829116dd00260508f56800f40bc2eb80b6800300fc003801d000e1ac40008f5f007e123c003800909ca44941d44009807e00c4000848f000e00240098027026e05f4744801b1cb22cdc7af84971efe0e040a440318002123c267801b8d62001a004c58d097a28341ee801b217e14dc32584e5089e025a003c001000e3a2401880091efe125c05a8f5e801300fc0048013063e027c7af4031800e000401883051d1200047bf80450bf500c67448f7b1da2156c12583df0a8236ac7b4805d075e00c401f846519960c3c0ef813b0f1e1e5c3c8822f028e06243a3875d0e961d1416c80dd014a02740214007860e3dfc0cf8f7b000a3b442ad83df0a8200fc0008dab19960bfc17a8f551e8e0c3c31a879510ae001c25e80330cbe1b8c36f86d9061e1e443a5827f0a4e15e42bd804a8067123c5af400787be36ac7bd8ed1061e1e443a587970eba1e3c3a3855b0066092c2a0803f08ca332c7b4806103be0ebc36d83d518521e3416c868d0d1e17cc2e285cb0095000601f8007006a1bc400383df0a8200047448007006a014401f849f026e0c1c0cf82ff1efe05947aa802915de1b8c7be403587be015a003c0011d121ee47af830706063dfc76882eb0ff21e641ef8dab1ebe00d47be905900c9000600283df1b56001c01e86b1007e3b440248f5f174a09940388f7f07be3b447fb8dab1efa466c7aa8001013101c62c78255093a1914161856902f2) (ReplayFast.packedGroup 5 0x40748009001a00f401a4001800e0004004800d8026114c5924009800a00243148003055a0024817803921661acc0298433002214740e480ff07ea0cbc05f802b002d00260048003055d002681790b300a610ac53886070392001c2b380ff08fa01a2001c02300060024314806b006610fc197844300510026004800c801f003c00c82da802317fc00a4009864e00240f2802506f2004422191111d56008407d810101ee1372010c323000a07dc0f2823b020600bc7cb8084802300241bc8323004a07dc1aa83270002047c7588041055e2c9435f8012801308ec023803f004a0c8c0028159064e07340c3802d008a110c8888eab00061b0c85a8009004202142ed8011007602b402d879d1fca0e6c0fe82b9004e17a2023c045000a0c9c22184372221011600186288087220c012402f88b2007a011c1f700190086042804f0046008401780a9063601b2013c4e71da5002e00580268083002c0ee403f801603ba01bc00b008100ce0058036805f002c045402d8016036a011c00b01a500860058d2c802f002c1234013801627ca006c0d50017005c0118021012a00340c2811d0176004c010801708a207d4882810b0e661fac3f2877f0f5a00b400580cd03c2085c0f5802f018e0a3c53c81a710e500b607880130042003400b8019015602bc065900503c210ec0178713038a458a005c0d7001a002a015c6d120e100a6019802d004200ac56989fb17022c541918a4100fe00a45c38727202100ae0008021000e00aa01ac035164900ce1908032806b00844f98a3116521e24396804c80670c8c010802d14f627ec5698a4100fe030c0168a4117021d8c41d8e39064a2e12016c323161a2b8c0108a01148e01fc11c8325173e34d43f58765018a0412015c7410a85009e231803e8047008c006846280472e7401f8c0100262e0a010c001001b0034010802b0b2100860158185004245ec068402180420032008c0051e6100360088017173a004400680130c1a00ac50a8443002e048c0168b808023004c2218011001a00d401180270d32005c5c1402394f6110c0114011801a110c019801100862c345424011802e00445c54043801a00cc0158a15006a005c27184430a4a21043f68c35170d00ce01a800d0886005c0d4803315ca298c55b822d010e0afa019c1a906520034221802b002e00cc54f8a1d14de2a841198044806706a40158017008600cc529404383520ca402183290886005c5dc834d06422d82021c443045a005c07c8525148617c45a6834b068d00d60068443002e2c9c532822d006a2acc0218b1f065206a45a18b01008b168c134404388862c3201ac00d0026)) (q (ReplayFast.packedGroup 1 0x1d042a9800d0006001415680b50e160024012800f0036016c0034011806e1044018400d8002000c00f4009800202d40214007803a3aaa000c0250bfe) (ReplayFast.packedGroup 0 0x583df000200340028f97000e2a9c31480031e62004407540078aa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25222 : (runProg 6 (evenMask 217) (s25222,get4 s25222 0) p25222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h92 h100 h102 h108 h110 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1920 u102 102),Z6025,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6914,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z162,Z3875,Z162,Z162⟩,⟨(R Z967 u84 84),Z5145,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2121,Z6232,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4138,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5326 u86 86),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6503,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7305 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4352,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2607 49),Z6738,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R (R Z7554 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4925 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨Z2891,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z207 1),Z3955,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),Z5192,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u110 Z2167 110),Z6310,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3108,Z7128,Z3108,Z3108⟩⟩,⟨⟨(R Z404 u88 88),(R Z4203 u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6564 u118 118),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3264,Z7387,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z609 108),Z4470,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1630 u24 24),(R (R (R Z5785 u36 36) u100 100) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,Z6792,Z2656,Z2656⟩,⟨Z3514,Z7612,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z789 79),(R (R Z5002 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,Z6143,Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z7000,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,Z4018,Z261,Z261⟩,⟨Z1129,(R Z5242 u84 84),Z1129,Z1129⟩,⟨(R u108 Z2223 108),(R (R Z6366 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4242 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R Z5416 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6622 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z7459 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4584 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1758,Z5890,Z1758,Z1758⟩,⟨Z2700,Z6817,Z2700,Z2700⟩,⟨Z3560,Z7731,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z888 u26 26),(R Z5071 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6194,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2989 u26 26),Z7040,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4058 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1247,Z1247⟩,⟨Z2315,(R (R Z6398 u24 24) u88 88),Z2315,Z2315⟩,⟨Z3192,Z7249,Z3192,Z3192⟩⟩,⟨⟨(R u90 Z502 90),(R Z4292 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1510,Z5651,Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6714,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7525 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨(R Z1814 u100 100),Z5978,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,(R Z6881 u118 118),Z2768,Z2768⟩,⟨Z3613,(R Z7794 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R Z4885 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1927 38),Z6030,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2850 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z172,Z3880,Z172,Z172⟩,⟨Z980,(R (R Z5150 u36 36) u100 100),Z980,Z980⟩,⟨Z2133,Z6255,Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4146,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1334 90),(R (R Z5348 u86 86) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6535,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u127 Z3249 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z567,Z4426,Z567,Z567⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6747,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R (R Z7565 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4934 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,Z6098,Z2006,Z2006⟩,⟨(R (R Z2908 u88 88) u118 118),Z6970,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R (R Z5201 u84 84) u86 86),Z1075,Z1075⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6322,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z7135 u118 118),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4210 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2511 49),Z6575,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1656 u88 88),Z5820,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),(R (R Z6798 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,(R Z7621 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,(R (R Z5018 u36 36) u100 100),Z811,Z811⟩,⟨(R u38 Z2034 38),Z6159,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2953 113),Z7013,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z268,Z4032,Z268,Z268⟩,⟨(R Z1153 u24 24),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2271 108),(R (R Z6372 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3162 127),(R (R Z7204 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4250 u84 84),Z472,Z472⟩,⟨Z1493,(R (R Z5466 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z6643,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R (R Z7495 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),Z5918,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2712 49),Z6838,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,(R Z7739 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R (R Z5084 u86 86) u112 112),Z922,Z922⟩,⟨Z2086,Z6200,Z2086,Z2086⟩,⟨(R u90 Z3001 90),Z7050,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4082 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u110 Z2327 110),Z6412,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R Z3201 u46 46),Z7257,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4300 u86 86) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6720,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R (R Z7532 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u110 Z710 110),Z4724,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u38 Z1873 38),Z5995,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z6890,Z2806,Z2806⟩,⟨Z3617,(R Z7817 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4904 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1934 38),(R (R Z6046 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2860,Z6945,Z2860,Z2860⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1025,(R (R Z5155 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2144,Z6267,Z2144,Z2144⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7094 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z386,Z4168,Z386,Z386⟩,⟨Z1356,(R (R Z5359 u86 86) u112 112),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6543,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4448,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5765 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6762 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7590,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R (R Z6115 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2912,(R Z6990 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z3988 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1084,(R (R Z5206 u84 84) u86 86),Z1084,Z1084⟩,⟨(R u108 Z2178 108),(R Z6344 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7151,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4228 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z5399 u86 86) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6595 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4560 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5847 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2678,Z2678⟩,⟨Z3531,Z7689,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5054,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2044 38),(R Z6164 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,(R Z7020 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z4040,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R Z5257 u84 84),Z1171,Z1171⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z6379 u24 24) u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z7208 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4266 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1497,Z5595,Z1497,Z1497⟩,⟨(R u113 Z2540 113),Z6663,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7512 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z682,Z4640,Z682,Z682⟩,⟨(R Z1786 u36 36),Z5951,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6847,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7746 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z5124,Z934,Z934⟩,⟨Z2099,Z6210,Z2099,Z2099⟩,⟨(R u90 Z3010 90),(R Z7066 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4108 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5307 u84 84) u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u110 Z2331 110),Z6426,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u110 Z3213 110),(R Z7270 u118 118),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4312 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1526 u26 26),(R (R Z5671 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2576 113),Z6725,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,(R (R Z7540 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z714,(R Z4788 u86 86),Z714,Z714⟩,⟨(R u38 Z1880 38),Z6000,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2815 63),Z6895,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4918,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1943 38),Z6061,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2882 u24 24),(R (R Z6951 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z194,Z3922,Z194,Z194⟩,⟨Z1045,Z5185,Z1045,Z1045⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z6288 u118 118),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u108 Z3100 108),Z7100,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z397,Z4188,Z397,Z397⟩,⟨(R u92 Z1369 92),(R (R Z5369 u86 86) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6559,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7361,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4460,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R (R Z6779 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3496,Z7599,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R Z4951 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2024,Z6132,Z2024,Z2024⟩,⟨(R u49 Z2927 49),Z6994,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,(R Z5235 u84 84),Z1094,Z1094⟩,⟨(R Z2212 u44 44),(R (R Z6358 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7170 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4237 u84 84) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,(R (R Z5412 u86 86) u112 112),Z1456,Z1456⟩,⟨(R u113 Z2528 113),Z6603,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7445,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4572 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5872,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6810,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3543,(R Z7710 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5061 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2066,Z6174,Z2066,Z2066⟩,⟨Z2976,(R Z7034 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4052,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R Z5265 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R Z6392 u24 24) u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3184,(R (R Z7214 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1503,Z5629,Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z6703 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R (R (R Z7520 u24 24) u88 88) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z695 u46 46),Z4676,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1791,Z5968,Z1791,Z1791⟩,⟨(R u38 Z2756 38),Z6862,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3596,(R Z7757 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,⟨Z961,Z5136,Z961,Z961⟩,⟨Z2108,(R Z6226 u118 118),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7075,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4124 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),(R Z5311 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u110 Z2380 110),Z6446,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R Z3225 u118 118),Z7291,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4332 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1532 90),Z5706,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2595 49),Z6731,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3446,(R (R Z7546 u24 24) u88 88),Z3446,Z3446⟩⟩,⟨⟨Z718,(R Z4796 u86 86),Z718,Z718⟩,⟨Z1911,Z6019,Z1911,Z1911⟩,⟨Z2829,Z6901,Z2829,Z2829⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4865 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6915 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z163 u36 36),Z3876,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,Z5146,Z969,Z969⟩,⟨Z2125,(R (R Z6238 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z375,Z4140,Z375,Z375⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),Z6511,(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1542,(R (R Z5714 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2608 49),Z6740,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,(R (R (R Z7555 u24 24) u88 88) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R Z6094 u118 118),Z2001,Z2001⟩,⟨Z2902,(R (R Z6958 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z211 1),Z3971,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 Z2168 110),Z6311,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u108 Z3109 108),Z7129,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4204 u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2478 u46 46),Z6566,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3265 63),Z7396,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R (R Z4476 u36 36) u100 100),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5787 u36 36) u100 100),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2665,(R (R Z6793 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3517,(R Z7616 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),(R Z5008 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2030,Z6144,Z2030,Z2030⟩,⟨(R u113 Z2943 113),Z7006,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4020,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1141,(R (R Z5243 u84 84) u112 112),Z1141,Z1141⟩,⟨(R u108 Z2224 108),(R (R Z6367 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R Z4244 u84 84),Z455,Z455⟩,⟨Z1482,(R Z5417 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6623 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u112 112),(R (R Z7490 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4588 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5899 u24 24) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2701 49),Z6829,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,(R Z7732 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z889 u26 26),(R Z5072 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6195,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2990 u26 26),Z7044,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4060 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1256 u26 26),(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2318 u46 46),(R (R Z6399 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3195,Z7254,Z3195,Z3195⟩⟩,⟨⟨(R u90 Z504 90),(R Z4294 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1514,(R (R Z5653 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u49 Z2549 49),Z6716,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7528 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z706 110),(R Z4710 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1815 u100 100),Z5991,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2769 38),(R Z6883 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3614,Z7800,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z742 79),Z4886,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1928 38),Z6032,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2852 127),Z6922,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨Z986,(R (R Z5152 u36 36) u100 100),Z986,Z986⟩,⟨Z2134,Z6256,Z2134,Z2134⟩,⟨Z3071,(R (R Z7089 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4152 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1339 90),(R Z5349 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),Z6536,(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z576,(R (R Z4432 u36 36) u100 100),Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5751,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6749,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z4936 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2007,Z6107,Z2007,Z2007⟩,⟨(R (R Z2909 u88 88) u118 118),Z6982,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3982 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1081,(R (R Z5203 u84 84) u86 86),Z1081,Z1081⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6326,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u108 Z3114 108),(R Z7143 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4508,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1659,(R Z5833 u112 112),Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R (R Z6799 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3527,(R Z7630 u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5051 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R Z6161 u118 118),Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R Z7014 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R Z4034 u112 112),Z275,Z275⟩,⟨(R Z1154 u24 24),(R Z5251 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2272 108),(R (R Z6373 u24 24) u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3163 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4256 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1494,(R (R Z5470 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6647 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7498 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4634 u112 112),Z669,Z669⟩,⟨(R Z1763 u102 102),Z5927,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2717 49),Z6840,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,Z7741,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,(R Z5086 u86 86),Z924,Z924⟩,⟨Z2087,Z6202,Z2087,Z2087⟩,⟨(R u90 Z3004 90),(R Z7051 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4084 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R (R Z5294 u84 84) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2328 110),Z6416,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3203 u46 46),(R Z7263 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4304 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1521 u26 26),(R (R Z5667 u36 36) u100 100),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2570 113),Z6721,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3413,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z711,(R Z4747 u112 112),Z711,Z711⟩,⟨(R u38 Z1874 38),Z5996,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2808 63),Z6891,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,Z7841,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4908,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1936 38),(R (R Z6047 u24 24) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2870,(R (R Z6946 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3886,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1027,(R (R Z5156 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2145,Z6272,Z2145,Z2145⟩,⟨(R (R Z3096 u28 28) u44 44),Z7097,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z390,Z4172,Z390,Z390⟩,⟨(R Z1362 u28 28),(R Z5361 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6544,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7356,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4450,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6763,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z7594,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R (R Z4948 u86 86) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,(R (R Z6116 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6991,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1085,(R (R Z5207 u84 84) u86 86),Z1085,Z1085⟩,⟨(R u110 Z2179 110),Z6346,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3124,(R Z7156 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4232 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5401 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6596 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4561 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5869 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R Z6805 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3536,Z7690,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5055,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2045 38),Z6166,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,Z7021,Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4044,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1174,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1174,Z1174⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6380 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3175,(R (R Z7209 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4268 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1499,(R (R Z5610 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2541,(R Z6666 u118 118),Z2541,Z2541⟩,⟨Z3327,(R (R Z7513 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z683,Z4656,Z683,Z683⟩,⟨(R Z1787 u36 36),Z5959,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6854 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7747,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z940,(R (R Z5128 u36 36) u100 100),Z940,Z940⟩,⟨Z2104,Z6211,Z2104,Z2104⟩,⟨Z3012,(R (R Z7068 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z340 79),Z4112,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5308 u84 84) u112 112),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2338,Z6438,Z2338,Z2338⟩,⟨(R u110 Z3215 110),Z7271,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z539 79),Z4320,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1527 90),Z5700,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2577 113),Z6728,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R (R Z7543 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1887,Z6003,Z1887,Z1887⟩,⟨(R u63 Z2820 63),Z6898,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4919,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6062,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2883 u24 24),(R (R Z6952 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3927,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1048,(R Z5187 u112 112),Z1048,Z1048⟩,⟨(R u108 Z2164 108),Z6292,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3105 108),Z7104,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4190 u84 84) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1375 92),(R Z5370 u86 86),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6561 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7375 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u92 Z605 92),Z4464,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1606,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1606,Z1606⟩,⟨Z2647,Z6783,Z2647,Z2647⟩,⟨Z3498,(R Z7603 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),Z4965,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨(R u49 Z2929 49),Z6995,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z247,Z4006,Z247,Z247⟩,⟨Z1095,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1095,Z1095⟩,⟨(R Z2214 u44 44),(R (R Z6362 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z7171,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4238 u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5413 u86 86) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2529 113),Z6607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z7447,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5875,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6812,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3553,(R Z7716 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6178 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2977,Z7035,Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4053 u84 84),Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5266 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2295,Z2295⟩,⟨Z3186,Z7219,Z3186,Z3186⟩⟩,⟨⟨Z498,(R Z4284 u86 86),Z498,Z498⟩,⟨Z1504,Z5644,Z1504,Z1504⟩,⟨(R u49 Z2545 49),(R Z6710 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R (R Z7521 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z697 u46 46),(R Z4680 u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u38 Z2761 38),Z6868,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3598,(R Z7766 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z149,Z3868,Z149,Z149⟩,⟨(R Z964 u84 84),(R (R Z5138 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2109,(R Z6227 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z7076,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4126 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R Z5316 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 Z2381 110),Z6495,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3232 63),(R Z7292 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),Z5707,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2596 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R (R Z7549 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4849 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,(R Z6022 u118 118),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z6903 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4876,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6916,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z164 u36 36),Z3878,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,Z5147,Z973,Z973⟩,⟨Z2130,(R (R Z6240 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4142,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5345 u86 86),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6525 u118 118),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z562,Z4422,Z562,Z562⟩,⟨(R u90 Z1545 90),(R (R Z5715 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2609 49),Z6742,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R (R Z7556 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R Z4930 u84 84),Z758,Z758⟩,⟨Z2002,(R Z6095 u118 118),Z2002,Z2002⟩,⟨(R Z2906 u118 118),Z6961,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3976,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1072 u86 86),(R (R Z5197 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u110 Z2169 110),Z6314,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u108 Z3111 108),Z7131,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z406,(R Z4206 u84 84),Z406,Z406⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2479 u44 44),Z6568,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4482,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u92 Z1644 92),(R (R Z5788 u36 36) u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2668 u36 36),(R (R Z6795 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,Z7617,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),(R (R Z5014 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2032 38),Z6147,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2946 113),Z7008,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4028,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1142,(R Z5244 u84 84),Z1142,Z1142⟩,⟨Z2229,(R (R Z6368 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z7195,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4247 u84 84),Z459,Z459⟩,⟨Z1490,Z5436,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6626,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7491 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4624,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5903,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6831,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,Z7733,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5078 u36 36) u86 86) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2083,Z6196,Z2083,Z2083⟩,⟨(R Z2991 u26 26),Z7045,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),Z4072,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2319 u46 46),(R (R Z6400 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3198 u46 46),(R Z7255 u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z507,(R Z4296 u86 86),Z507,Z507⟩,⟨Z1515,(R Z5659 u112 112),Z1515,Z1515⟩,⟨(R u49 Z2550 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R (R Z7529 u24 24) u88 88) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u110 Z707 110),(R Z4712 u112 112),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨(R u38 Z2773 38),Z6884,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3615,(R Z7801 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4899 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),Z6034,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,(R (R Z6932 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z188 u84 84),Z3882,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5153 u36 36) u100 100) u112 112),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨Z3073,(R (R Z7092 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z380,Z4160,Z380,Z380⟩,⟨Z1341,(R Z5350 u86 86),Z1341,Z1341⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4440,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5752,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u15 Z762 15),(R Z4939 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2009,Z6110,Z2009,Z2009⟩,⟨(R Z2910 u88 88),Z6984,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3984 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1082,Z1082⟩,⟨(R u108 Z2176 108),(R Z6342 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u92 Z3115 92),Z7144,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1439 92),(R (R Z5393 u86 86) u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2515 49),Z6580,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4516 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5835,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R (R Z6800 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3528,Z7631,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5052 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R Z6162 u118 118),Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,(R Z4036 u112 112),Z284,Z284⟩,⟨Z1167,(R (R Z5254 u84 84) u112 112),Z1167,Z1167⟩,⟨(R u108 Z2284 108),(R (R Z6375 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3164 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z481,(R Z4262 u86 86),Z481,Z481⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6648 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R (R Z7499 u24 24) u88 88) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z671,(R Z4636 u112 112),Z671,Z671⟩,⟨Z1765,Z5943,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6842,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7742,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,(R (R Z5092 u36 36) u100 100),Z925,Z925⟩,⟨Z2089,Z6203,Z2089,Z2089⟩,⟨(R u90 Z3007 90),Z7052,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R Z5295 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2329 110),Z6420,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3209 110),Z7264,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4310 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1522 u26 26),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2571 113),Z6722,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3415,(R (R Z7538 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u38 Z1875 38),Z5998,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2811 63),Z6892,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,(R Z7852 u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4910,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1937 38),(R (R Z6048 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2871,(R (R Z6948 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3902,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1031,Z5170,Z1031,Z1031⟩,⟨Z2146,Z6283,Z2146,Z2146⟩,⟨(R (R Z3097 u28 28) u44 44),Z7098,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z392,(R Z4176 u112 112),Z392,Z392⟩,⟨(R Z1364 u28 28),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z7359,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4452,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5771 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7595 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z4949 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2019,Z6118,Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z6992,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1086,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1086,Z1086⟩,⟨Z2182,(R (R Z6350 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u63 Z3125 63),Z7157,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4234 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1453,(R Z5402 u86 86),Z1453,Z1453⟩,⟨(R u113 Z2526 113),Z6598,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z7413,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4564 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5870 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2694 u100 100),Z6807,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3539,(R Z7695 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z5056,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2046 38),Z6168,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2966,Z7024,Z2966,Z2966⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4046,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R Z5261 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z6390 u24 24) u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3177,(R (R Z7212 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),(R Z4270 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1500,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z6667 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3335,(R (R Z7515 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z688,(R Z4660 u112 112),Z688,Z688⟩,⟨(R Z1788 u36 36),Z5960,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6855,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,(R Z7752 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,(R Z5134 u112 112),Z941,Z941⟩,⟨Z2105,Z6212,Z2105,Z2105⟩,⟨Z3018,Z7072,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4116,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5309 u84 84) u112 112),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2339,(R Z6442 u118 118),Z2339,Z2339⟩,⟨(R u110 Z3219 110),Z7277,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1529,(R Z5702 u112 112),Z1529,Z1529⟩,⟨(R Z2593 u118 118),(R Z6729 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3434,(R (R (R Z7544 u24 24) u88 88) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u110 Z716 110),(R Z4791 u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1891,Z6006,Z1891,Z1891⟩,⟨(R u63 Z2821 63),(R Z6899 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4920,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6063,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z2884 u24 24),(R (R Z6953 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z3931,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R Z5188 u112 112),Z1063,Z1063⟩,⟨(R u108 Z2165 108),(R (R Z6294 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u92 Z3106 92),(R Z7105 u118 118),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4192 u84 84) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1376 92),(R Z5371 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z6562 u118 118),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3261 127),Z7376,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4466,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5783 u36 36) u100 100) u112 112),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2652,Z6785,Z2652,Z2652⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4990,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2027,Z6135,Z2027,Z2027⟩,⟨(R u49 Z2930 49),Z6998,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z255,(R (R Z4010 u36 36) u100 100),Z255,Z255⟩,⟨Z1096,(R Z5239 u84 84),Z1096,Z1096⟩,⟨(R u108 Z2217 108),(R (R Z6363 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),(R Z7172 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4239 u84 84) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5414 u86 86) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7450,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R (R Z2698 u84 84) u100 100),Z6815,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3557,(R Z7721 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z877,(R (R (R Z5063 u36 36) u84 84) u100 100),Z877,Z877⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z6180 u24 24) u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2986,(R Z7036 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z302 15),(R Z4055 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,(R Z5267 u84 84),Z1181,Z1181⟩,⟨Z2312,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2312,Z2312⟩,⟨Z3188,Z7221,Z3188,Z3188⟩⟩,⟨⟨(R u90 Z499 90),(R Z4288 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1508,(R Z5647 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z6712 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z7523 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨(R Z1812 u100 100),(R (R Z5974 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2762,(R Z6872 u118 118),Z2762,Z2762⟩,⟨Z3601,Z7767,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z155,Z3873,Z155,Z155⟩,⟨(R Z965 u84 84),Z5141,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2110,(R Z6228 u118 118),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z7080 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4128 u86 86),Z353,Z353⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u110 Z2384 110),Z6496,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3234 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4344,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,(R (R Z5710 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6735,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R (R (R Z7550 u24 24) u88 88) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4860 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1918 u102 102),(R Z6023 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z6907,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z736 15),Z4881,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1925 38),Z6028,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),Z6917,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z974,(R (R Z5149 u36 36) u100 100),Z974,Z974⟩,⟨Z2131,Z6244,Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4144,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5346 u86 86),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6527 u118 118),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨(R Z1550 u86 86),(R (R Z5716 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),(R Z6746 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R (R (R Z7564 u24 24) u88 88) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R Z4933 u84 84) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,(R Z6096 u118 118),Z2004,Z2004⟩,⟨(R (R Z2907 u88 88) u118 118),Z6968,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6318,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u92 Z3112 92),Z7134,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4208 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2509 49),Z6571,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R Z4500 u112 112),Z618,Z618⟩,⟨(R u92 Z1645 92),(R Z5819 u112 112),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2669,(R (R Z6796 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3522,Z7620,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z810 u112 112),(R (R (R Z5017 u36 36) u100 100) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u38 Z2033 38),Z6148,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2952 113),Z7009,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4030,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1148,(R Z5247 u84 84),Z1148,Z1148⟩,⟨Z2241,(R (R Z6370 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,(R Z4248 u84 84),Z463,Z463⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6631,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R Z7494 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5915,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6837 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3574,Z7735,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,(R Z5081 u86 86),Z917,Z917⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R u90 Z2998 90),Z7046,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4074,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 Z2326 110),Z6411,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3200 u46 46),Z7256,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z512,(R (R Z4298 u86 86) u112 112),Z512,Z512⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6718,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R Z7530 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z708,(R Z4716 u112 112),Z708,Z708⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨Z2775,(R (R Z6887 u24 24) u88 88),Z2775,Z2775⟩,⟨Z3616,(R Z7815 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4901,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),Z6042,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,Z6936,Z2859,Z2859⟩⟩,⟨⟨(R Z189 u100 100),Z3883,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1023,(R (R Z5154 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2136,Z6263,Z2136,Z2136⟩,⟨Z3082,(R (R (R Z7093 u24 24) u88 88) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z383,Z4164,Z383,Z383⟩,⟨Z1355,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6542,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4444,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6756,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4941 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2010,(R (R Z6114 u24 24) u88 88),Z2010,Z2010⟩,⟨(R (R Z2911 u88 88) u118 118),Z6985,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3986 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R (R Z5205 u84 84) u86 86),Z1083,Z1083⟩,⟨(R u108 Z2177 108),(R Z6343 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z7150 u118 118),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4224 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R Z1445 u84 84) 92),(R Z5395 u86 86),(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R u49 Z2518 49),Z6591,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5843 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R (R Z6803 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3530,(R Z7632 u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5053 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R Z6163 u118 118),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7019,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4038,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1168,(R Z5256 u84 84),Z1168,Z1168⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6378 u24 24) u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4264 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1496,Z5591,Z1496,Z1496⟩,⟨(R u113 Z2539 113),Z6650,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R (R Z7500 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z676,Z4638,Z676,Z676⟩,⟨Z1784,(R Z5947 u118 118),Z1784,Z1784⟩,⟨(R u113 Z2738 113),(R Z6846 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7745,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z5101,Z926,Z926⟩,⟨Z2090,Z6208,Z2090,Z2090⟩,⟨(R u90 Z3009 90),(R (R Z7054 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4096,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R Z5297 u84 84),Z1287,Z1287⟩,⟨(R u110 Z2330 110),Z6423,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3210,Z7269,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z524 15),(R Z4311 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1525 u26 26),(R (R Z5669 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2575 113),Z6723,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7539 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u110 Z713 110),(R Z4782 u84 84),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u38 Z1879 38),Z5999,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2814 63),Z6893,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4917 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1940 38),Z6050,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2880,(R (R Z6949 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3903,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1032,Z5177,Z1032,Z1032⟩,⟨Z2156,(R Z6287 u118 118),Z2156,Z2156⟩,⟨Z3099,Z7099,Z3099,Z3099⟩⟩,⟨⟨Z394,Z4180,Z394,Z394⟩,⟨(R Z1366 u28 28),(R Z5366 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6558,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7360 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z4456 u112 112),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5772 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6778,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R Z4950 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,Z6131,Z2022,Z2022⟩,⟨(R u49 Z2926 49),Z6993,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,(R Z5221 u84 84),Z1093,Z1093⟩,⟨Z2189,(R (R Z6352 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7160,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4236 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,(R Z5410 u86 86),Z1454,Z1454⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7444,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z643,(R (R Z4568 u36 36) u100 100),Z643,Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5871 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),Z6808,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3542,(R Z7703 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5060 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,Z6172,Z2050,Z2050⟩,⟨Z2968,Z7026,Z2968,Z2968⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4048,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5264 u84 84) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R Z6391 u24 24) u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3182,(R (R (R Z7213 u24 24) u88 88) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1502,(R (R Z5616 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2543 49),(R Z6668 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,(R (R Z7519 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z693 u46 46),Z4664,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1789 u36 36),Z5967,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6861 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7756,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z960,Z5135,Z960,Z960⟩,⟨Z2107,Z6222,Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z7073,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4122 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5310 u84 84),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2347,(R Z6444 u118 118),Z2347,Z2347⟩,⟨(R u110 Z3222 110),(R Z7290 u118 118),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4330 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1530,(R Z5703 u112 112),Z1530,Z1530⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,⟨Z3437,(R (R Z7545 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4795 u86 86) u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R Z4921 u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨(R Z2885 u24 24),(R (R Z6956 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3934 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,Z5191,Z1064,Z1064⟩,⟨(R u108 Z2166 108),Z6298,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z7126 u118 118),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4201 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,(R Z5372 u86 86),Z1393,Z1393⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6563 u118 118),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3263 127),Z7385,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4468,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5784 u36 36) u100 100) u112 112),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2654,(R Z6791 u118 118),Z2654,Z2654⟩,⟨Z3512,Z7609,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z5000,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,Z6139,Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R Z6999 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4012 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1100 u24 24),(R Z5241 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2219 108),(R (R Z6364 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),Z7173,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4240 u84 84) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z5415 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6619,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R Z7451 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4580 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u36 36),Z5883,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6816 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3559,(R Z7730 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z887,(R (R Z5069 u84 84) u112 112),Z887,Z887⟩,⟨(R (R Z2079 u100 100) u102 102),Z6184,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2987 u26 26),(R (R Z7039 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4056 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨Z2313,(R (R (R Z6396 u24 24) u88 88) u118 118),Z2313,Z2313⟩,⟨Z3190,(R Z7246 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u90 Z501 90),(R Z4290 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1509,(R Z5649 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R (R Z7524 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u110 Z704 110),(R Z4696 u112 112),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1813 u100 100),(R (R Z5976 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2767 38),Z6873,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3602,(R Z7768 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨(R Z966 u84 84),(R Z5144 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2112,Z6230,Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5323 u86 86) u112 112),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u110 Z2393 110),Z6500,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3237 63),Z7296,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),(R (R Z5712 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7551 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4861 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),(R Z6024 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6909,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25222 ok25222)
