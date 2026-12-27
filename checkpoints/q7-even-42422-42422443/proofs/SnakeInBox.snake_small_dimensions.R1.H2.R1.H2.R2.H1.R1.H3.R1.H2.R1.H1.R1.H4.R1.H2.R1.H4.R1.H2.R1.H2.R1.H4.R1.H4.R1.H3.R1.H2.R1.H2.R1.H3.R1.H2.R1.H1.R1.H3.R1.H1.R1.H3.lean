import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 7305577260705321746440) (lf 57349)) (node (lf 128105521160329) (lf 981902379597906006) (lf 1098986069003108388) (lf 128105521160329)) (node (lf 15906611403) (lf 963875884916981824) (lf 15906611403) (lf 15906611403)) (node (lf 8389599349) (lf 1098983322371915796) (lf 8389599349) (lf 8389599349))) (node (node (lf 11342520455) (lf 3473791) (lf 9002956938666584981512) (lf 11342520455)) (node (lf 1089973376620322978) (lf 1135002771930857488) (lf 1044932977064558640) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 864791191529979958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 93464864096298) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 107214598897718) (lf 801722100888141844) (lf 14161436819)) (node (lf 105565532897448) (lf 95663954444312) (lf 8707773027779420438578) (lf 105565532897448)) (node (lf 1925283) (lf 1135024762163740756) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 1004410481391730744) (lf 2023647) (lf 2023647))) (node (node (lf 990895282853200012) (lf 95668451278894) (lf 1098997066267262996) (lf 990895282853200012)) (node (lf 1153027620231119008) (lf 864791195288076342) (lf 1062968272469459012) (lf 1153027620231119008)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 118760813355082) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3440993) (lf 1062924286098178056) (lf 1204359)) (node (lf 102815948431499) (lf 136350381572208) (lf 134154915053604) (lf 102815948431499)) (node (lf 12322920488879339946054) (lf 117659287683158) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147447) (lf 107758515421220) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 100066497314832) (lf 828739301008506892) (lf 11476787339)) (node (lf 7852236857) (lf 1135012667535654928) (lf 1098981670956531760) (lf 7852236857)) (node (lf 8191345281055680184474) (lf 864793390553235514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 101161445556272) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642899) (lf 136352529449080) (lf 846758097833033748) (lf 14429642899)) (node (lf 138001394393267) (lf 963875879145439256) (lf 9002857885863061717048) (lf 138001394393267)) (node (lf 15906709733) (lf 1135026961187078234) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 1004410481660166204) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 100066497790006) (lf 909820588183601188) (lf 1269911)) (node (lf 1876165) (lf 1135012670488936512) (lf 990910679370924114) (lf 1876165)) (node (lf 1639378441600868458) (lf 1004411577950584844) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162419) (lf 1004423677276291154) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 7748434226463977652232) (lf 2483200005)) (node (lf 129754989961356) (lf 7516389392) (lf 7231970444888118886438) (lf 129754989961356)) (node (lf 133605361377491) (lf 819750796135940142) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 122610311200804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1417357) (lf 136352529055760) (lf 882782497342357516) (lf 1417357)) (node (lf 65424633258007) (lf 136347495694352) (lf 990907372917112880) (lf 65424633258007)) (node (lf 1826911) (lf 105559559356480) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 122610311200816) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644179) (lf 11543412803) (lf 6936804515414115024916) (lf 3959644179)) (node (lf 12953559227) (lf 138546787287064) (lf 1098997068683182136) (lf 12953559227)) (node (lf 15638257863) (lf 1004379691844468744) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 945863680263340100) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 1135014320964337722) (lf 134148203610148) (lf 6510092321)) (node (lf 1908935) (lf 138549740404848) (lf 1908935) (lf 1908935)) (node (lf 131407344877742) (lf 105013292859412) (lf 131407344877742) (lf 131407344877742)) (node (lf 3440961) (lf 134154915668084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 7453331357280361742344) (lf 4765048839)) (node (lf 35737416622097) (lf 105564659515408) (lf 9002812842170206535722) (lf 35737416622097)) (node (lf 64327672045589) (lf 95663954755630) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 860290894061338662) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1204243) (lf 117658683621400) (lf 7231970430594467725324) (lf 1204243)) (node (lf 9076653868811560468630) (lf 138549740404760) (lf 9002839868166017318962) (lf 9076653868811560468630)) (node (lf 942183) (lf 1135012667535917120) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 909832140035276850) (lf 1056887) (lf 1056887))) (node (node (lf 12684845205) (lf 819750800632234030) (lf 8560172037099036901396) (lf 12684845205)) (node (lf 1564859) (lf 11544100942) (lf 8707908141265799938108) (lf 1564859)) (node (lf 1621361844068098148) (lf 990866691188293640) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408153) (lf 909835989198389318) (lf 3408153) (lf 3408153))) (node (node (lf 88859811120685952352403462) (lf 10939531342) (lf 1062950674377408548) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 963870387358842934) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 1004411578487455764) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 5460866824533992112136) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3473751) (lf 8559955857719852957704) (lf 548869)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 1062958370958917668) (lf 1044936279962468488)) (node (lf 1941701) (lf 1116998272247857216) (lf 1941701) (lf 1941701)) (node (lf 139104933028083) (lf 105014769303588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812045835) (lf 117660831105059) (lf 8707908112678497615880) (lf 1812045835)) (node (lf 4094107699) (lf 100063074762768) (lf 909828284765110320) (lf 4094107699)) (node (lf 16644776150) (lf 963870381587464246) (lf 16644776150) (lf 16644776150)) (node (lf 16980599019) (lf 882810541734133802) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 105564391891008) (lf 891794094777729044) (lf 5704458261)) (node (lf 136352328261800) (lf 837769590141796376) (lf 990910677223440434) (lf 136352328261800)) (node (lf 8929278100447367282850) (lf 1135026961187029076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1827007) (lf 945860937456959544) (lf 1827007) (lf 1827007))) (node (node (lf 778273) (lf 1135002774548742190) (lf 8707908119275567382548) (lf 778273)) (node (lf 614467) (lf 864793394311331898) (lf 9003002007648207601732) (lf 614467)) (node (lf 15906726091) (lf 76972189679628) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 1004423676739420234) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3539297) (lf 8560054936911655288840) (lf 1597579)) (node (lf 8633859947400709554314) (lf 1135043456478969976) (lf 1062977062656868388) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 119858311069786) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 122608834625572) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 105564055535632) (lf 945832893064970252) (lf 7453250302387237781643)) (node (lf 4093943829) (lf 119852807913488) (lf 118760409694256) (lf 4093943829)) (node (lf 1810525) (lf 102261024522298) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 107764957872176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 95669055676462) (lf 118757188304916) (lf 963870385950048390)) (node (lf 138001260109995) (lf 1116998268757737496) (lf 8117450199120411656248) (lf 138001260109995)) (node (lf 15906676933) (lf 1135043453861691488) (lf 15906676933) (lf 15906676933)) (node (lf 141304157634752) (lf 122610043551804) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1237135) (lf 1135007172595253302) (lf 1062942977795899428) (lf 1237135)) (node (lf 12027736550504854511682) (lf 11275075668) (lf 9003002015344788996178) (lf 12027736550504854511682)) (node (lf 15906726061) (lf 118760074739724) (lf 15906726061) (lf 15906726061)) (node (lf 3359031) (lf 1062972121699680338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 8707664918298619166728) (lf 10000343173)) (node (lf 61026049810471) (lf 95668786282512) (lf 972885282792177702) (lf 61026049810471)) (node (lf 981902380672499858) (lf 837765194645454894) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 127558314950692) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723147) (lf 11544059928) (lf 1098955282677366796) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 1135043453861691408) (lf 129756868476976) (lf 93696104730989123407757334)) (node (lf 778319) (lf 105560633147456) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 134153237332016) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 11543511075) (lf 8117396136133673811988) (lf 6107389979)) (node (lf 16980091067) (lf 1135024762163740696) (lf 7748515319844572790844) (lf 16980091067)) (node (lf 16577781959) (lf 122604673597448) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 122610043617348) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 963877535526600768) (lf 891810587452260388) (lf 319523)) (node (lf 15637995657) (lf 864786797510000686) (lf 15637995657) (lf 15637995657)) (node (lf 62129722695729) (lf 105013292957716) (lf 62129722695729) (lf 62129722695729)) (node (lf 3547567) (lf 1062970471157170268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 8707709954294892953608) (lf 13355786375)) (node (lf 1369129474381430800) (lf 119858310889488) (lf 7453367404769078444074) (lf 1369129474381430800)) (node (lf 12544308438262509879316) (lf 963865985285799982) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445854497302812360920) (lf 909832139229970470) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570224147) (lf 10939662360) (lf 8560172032700990390284) (lf 5570224147)) (node (lf 8120639543) (lf 105564659515416) (lf 8560136024794692288562) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 117653516222542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974943) (lf 122610043469874) (lf 974943) (lf 974943))) (node (node (lf 10805747853) (lf 864786790262095907) (lf 8707754996888236507156) (lf 10805747853)) (node (lf 35738222010417) (lf 11544100960) (lf 8560181070686570725444) (lf 35738222010417)) (node (lf 16712016101) (lf 1044957718224109576) (lf 16712016101) (lf 16712016101)) (node (lf 3244315) (lf 118760544919622) (lf 3244315) (lf 3244315))) (node (node (lf 100616656707719) (lf 138549404860494) (lf 909830483788398628) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 1116992774689718326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 1004418175557320724) (lf 16443662515) (lf 16443662515)) (node (lf 3293515) (lf 6567671468958578475016) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 801715503818375176) (lf 286739)) (node (lf 58827831894059) (lf 1135026965952036954) (lf 1044946171204288548) (lf 58827831894059)) (node (lf 1941645) (lf 11543642190) (lf 1941645) (lf 1941645)) (node (lf 138555110105330) (lf 14965669924) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5033287691) (lf 13086425104) (lf 6936642381429482881036) (lf 5033287691)) (node (lf 4094058533) (lf 102261024309264) (lf 1098979471933243440) (lf 4094058533)) (node (lf 67626206978123) (lf 1116992771199762486) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 990896932791222314) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 117660831776854) (lf 1062930883167944724) (lf 1677910035)) (node (lf 67623924949035) (lf 100063074762776) (lf 9003001997752602951730) (lf 67623924949035)) (node (lf 7047258181) (lf 136347495825492) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 122610043519032) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 864791194952532022) (lf 846767993437601828) (lf 778263)) (node (lf 1663171) (lf 1116994973444538426) (lf 8117513257211776352326) (lf 1663171)) (node (lf 16846250187) (lf 860288693293219852) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 1062960575552520266) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3260771) (lf 882780298319101960) (lf 1089541)) (node (lf 130304812884139) (lf 95660598820880) (lf 846767993437683750) (lf 130304812884139)) (node (lf 50033618214931) (lf 136350985551968) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 115461539381284) (lf 16577880279) (lf 16577880279))) (node (node (lf 147335631970314) (lf 13086916624) (lf 1062926485121433612) (lf 147335631970314)) (node (lf 11363716799950966112292) (lf 138546787287056) (lf 1098986069003108400) (lf 11363716799950966112292)) (node (lf 68725987057749) (lf 981886980865081402) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 122608834625584) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338296188937) (lf 107214598930486) (lf 6789203541226405904404) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 6443089944) (lf 8707755016679445807160) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 122607492390962) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 1099000917242314812) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 107214866645050) (lf 107756703318052) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 117659019247702) (lf 1098999269853921372) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 1004423672578670604) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359035) (lf 120960775348316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 7453313342881852227592) (lf 882786900221427845)) (node (lf 131403384971431) (lf 11274977296) (lf 9002893904764476096550) (lf 131403384971431)) (node (lf 51132995625029) (lf 864786791201767470) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 134148203995172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 100066497314840) (lf 8560090967907697573900) (lf 11745222791)) (node (lf 101717107859607) (lf 102265856147480) (lf 1098999263142838320) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 963875880890449984) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139104664527037) (lf 1004403883919212594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1532059) (lf 11543642147) (lf 972880883537641492) (lf 1532059)) (node (lf 16980091053) (lf 136347495694360) (lf 9002893916859104002108) (lf 16980091053)) (node (lf 1908841) (lf 1004410478170505224) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1044942872669577284) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 105564055928896) (lf 1062947375842476068) (lf 1400995)) (node (lf 15638143173) (lf 95669055127598) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242032) (lf 860288693830090772) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3260741) (lf 1099000919389798492) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 8117450172732132589576) (lf 13355901063)) (node (lf 3959840787) (lf 138550008840208) (lf 9003001993354556440618) (lf 3959840787)) (node (lf 47834326425623) (lf 1135002771931267118) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 1004423674323501094) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10134659219) (lf 138551552344088) (lf 972892977628856332) (lf 10134659219)) (node (lf 4362543129) (lf 119858310889496) (lf 972885283597484082) (lf 4362543129)) (node (lf 1876163) (lf 138546787287118) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 1044940128856637490) (lf 2105583) (lf 2105583))) (node (node (lf 14832607393) (lf 107214061289518) (lf 9002920916466635718676) (lf 14832607393)) (node (lf 96718788228421268288176160) (lf 819750800967778350) (lf 8560199085085080240196) (lf 96718788228421268288176160)) (node (lf 1117020816129425576) (lf 1098953083654496264) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522847) (lf 1004423676470984774) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 119859854393428) (lf 1044938474622779428) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 102266124795962) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 990896931314827284) (lf 16846315699) (lf 16846315699)) (node (lf 3490127) (lf 8707493781512778776584) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 891787497707962376) (lf 1204357)) (node (lf 10994736881380117200906) (lf 13087146080) (lf 1098993765584617508) (lf 10994736881380117200906)) (node (lf 15906611341) (lf 11543511124) (lf 15906611341) (lf 15906611341)) (node (lf 2023543) (lf 122607894986788) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 11543273488) (lf 9002677717688710758412) (lf 9597722763)) (node (lf 7852154917) (lf 963875879145439248) (lf 118759872757808) (lf 7852154917)) (node (lf 104576584825608357357961242) (lf 100063075106870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1062972119015325738) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 11275075651) (lf 765693303735009300) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 102260219002904) (lf 7231970454783723536440) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 117655261151318) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 1098983324787834936) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 963870386754863158) (lf 1062940778772611108) (lf 1319063)) (node (lf 1459212463387459588) (lf 981890283158061120) (lf 8117513259410799607882) (lf 1459212463387459588)) (node (lf 68727060930667) (lf 882810539720867852) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178801) (lf 1099000918181838922) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 1098953083654111240) (lf 4630585349)) (node (lf 129754989961386) (lf 5637341200) (lf 7231925408891845099558) (lf 129754989961386)) (node (lf 102157552558725185994768402) (lf 1135043457082949752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 14496292900) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155211) (lf 13087014928) (lf 8707628891700623392780) (lf 1155211)) (node (lf 1499191) (lf 119854284357648) (lf 118760812396592) (lf 1499191)) (node (lf 16980353243) (lf 1116994970223116346) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 122609640030256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428896601853558792) (lf 105564660326464) (lf 972875385979420692) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 119852807913496) (lf 9002956965054864048184) (lf 68723839311931)) (node (lf 7986798631) (lf 122609640030271) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 909834889686761540) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 107214866743354) (lf 14495907876) (lf 4362346521)) (node (lf 1630405) (lf 11275206752) (lf 9003056064037875679324) (lf 1630405)) (node (lf 7449960527) (lf 1062954524816015372) (lf 7449960527) (lf 7449960527)) (node (lf 3522875) (lf 127558315868264) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 8560117987306438590472) (lf 2617319431)) (node (lf 1071961176664260774) (lf 138549740404752) (lf 909820588183650346) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 864786792409727022) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 860285396503117862) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 26939175837705) (lf 107214866432024) (lf 972878683977482252) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 119858042454040) (lf 6936804531906789441586) (lf 7010591510958326464662)) (node (lf 843877) (lf 9150566950839874437184) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 882803389875388466) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 136352529481848) (lf 7305793440084505690132) (lf 12550627467)) (node (lf 516155) (lf 95669055717422) (lf 990910677894529084) (lf 516155)) (node (lf 13282196226605860044900) (lf 1004418174752014344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 1062972120760156228) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 5637783587) (lf 891813885987192868) (lf 56628003266567)) (node (lf 1777801) (lf 837769597792239670) (lf 1777801) (lf 1777801)) (node (lf 7852679251) (lf 882810540257738772) (lf 7852679251) (lf 7852679251)) (node (lf 3211591) (lf 1099005860212703327) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 9002902895471056437256) (lf 13745036271623)) (node (lf 133603213631667) (lf 95663149137936) (lf 882803388063301680) (lf 133603213631667)) (node (lf 135804250415315) (lf 864791189650931766) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 1062972118746890278) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 13087637672) (lf 9003001976861882023948) (lf 12013723795)) (node (lf 106115288719529) (lf 138550008840216) (lf 9002893911361545863218) (lf 106115288719529)) (node (lf 1892547) (lf 136347495694414) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1098983324385181746) (lf 2056431) (lf 2056431))) (node (node (lf 14832607373) (lf 95663954444323) (lf 9002956945263654748180) (lf 14832607373)) (node (lf 869299194305118368) (lf 95668786692142) (lf 8560235113882099269700) (lf 869299194305118368)) (node (lf 7315742795) (lf 1004384090159480844) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1062972120894373958) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 10939662420) (lf 118760409694244) (lf 8486322024707295297670)) (node (lf 1941707) (lf 1116994973712973882) (lf 1941707) (lf 1941707)) (node (lf 68727597867123) (lf 1044957719029415956) (lf 68727597867123) (lf 68727597867123)) (node (lf 3227987) (lf 666607514862911496) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 7453151213295266594824) (lf 90117)) (node (lf 101166412513416) (lf 117660831187030) (lf 118760543928356) (lf 101166412513416)) (node (lf 14832722061) (lf 981890283426496576) (lf 14832722061) (lf 14832722061)) (node (lf 8121131093) (lf 1099000914557960212) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342520453) (lf 3506559) (lf 990910674404868104) (lf 11342520453)) (node (lf 1089971177395601554) (lf 864791188308672528) (lf 1098976173398310960) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 9150449851752004452406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266875) (lf 122606955397162) (lf 8255266875) (lf 8255266875))) (node (node (lf 7748434236364146507923) (lf 102265857007674) (lf 828743699055018004) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 95665028186136) (lf 9002920932959310135346) (lf 1116998273120780456)) (node (lf 1990851) (lf 119853210615892) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 891817741928415288) (lf 2023615) (lf 2023615))) (node (node (lf 990895282450497676) (lf 107214061568046) (lf 8560280123490093989908) (lf 990895282450497676)) (node (lf 1597507) (lf 963870387090407478) (lf 1098997069488488516) (lf 1597507)) (node (lf 109412288176133265261412394) (lf 747674510333100044) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227943) (lf 118760812568650) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3473761) (lf 1098953083654012936) (lf 1597575)) (node (lf 102816082649227) (lf 136352529055856) (lf 1044956066809085988) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 117659287814230) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 122608700391460) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624270987) (lf 107214597963792) (lf 846753699786424332) (lf 13624270987)) (node (lf 3825508373) (lf 5637783568) (lf 891820483057057840) (lf 3825508373)) (node (lf 9224371956933029675162) (lf 9150449853951027707962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 105015977410608) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 138549740724348) (lf 882786895388868628) (lf 12282159239)) (node (lf 103916399583387) (lf 981890277923356696) (lf 7305793459875714990136) (lf 103916399583387)) (node (lf 16443580645) (lf 9298276025712291807322) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 1004411581171810364) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 107214598438966) (lf 118758664650788) (lf 1269903)) (node (lf 1630279) (lf 11274977358) (lf 1062968273408983122) (lf 1630279)) (node (lf 1639378441399517284) (lf 909804096918732812) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391797) (lf 1044950569250971730) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 972875385174114312) (lf 4630683653)) (node (lf 1433647) (lf 136347495104528) (lf 972880884745601062) (lf 1433647)) (node (lf 120410953375891) (lf 819750797209681966) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 127550328660004) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1140973579) (lf 138549404860432) (lf 118756651433996) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 138546787385360) (lf 1098993765584617520) (lf 93694038668630720082395158)) (node (lf 794719) (lf 963875879145603136) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 127550328922160) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107127827) (lf 13087637588) (lf 7231952420594004721684) (lf 6107127827)) (node (lf 139101174472891) (lf 981902372551442456) (lf 9003002001051137835064) (lf 139101174472891)) (node (lf 15638257831) (lf 1004384089891045384) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1004418178778546244) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 105564055650368) (lf 828760191729549348) (lf 1581217)) (node (lf 1630345) (lf 1135043456814514296) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 122605478903828) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 134155385634932) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 7748479262460251439112) (lf 9597689991)) (node (lf 62126769446959) (lf 11543363600) (lf 6936804527508742930474) (lf 62126769446959)) (node (lf 64327135043605) (lf 95665028497454) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185273) (lf 1004406082137194534) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 117660831105048) (lf 8560136003903971360780) (lf 1812111379)) (node (lf 1515577) (lf 95669054717976) (lf 7231970451485188653106) (lf 1515577)) (node (lf 942187) (lf 1116998268758130752) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 1004413779524010034) (lf 1056863) (lf 1056863))) (node (node (lf 14832328853) (lf 819750794189783086) (lf 8707745989688981749780) (lf 14832328853)) (node (lf 1564855) (lf 11544100948) (lf 9003074060844199149628) (lf 1564855)) (node (lf 16712016103) (lf 1004423672310235144) (lf 16712016103) (lf 16712016103)) (node (lf 3424537) (lf 909835982755938374) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 13087014990) (lf 1098979471933243428) (lf 100617059377319)) (node (lf 58829979639883) (lf 981884785868357686) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577896691) (lf 1004413777510744084) (lf 16577896691) (lf 16577896691)) (node (lf 3195211) (lf 630578717038575624) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 8707529810309797806088) (lf 90119)) (node (lf 1044936279962468488) (lf 119859854442586) (lf 1098987168514752548) (lf 1044936279962468488)) (node (lf 1613965) (lf 1135012670757371968) (lf 1613965) (lf 1613965)) (node (lf 139104933028069) (lf 122606955348004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 119859854393379) (lf 9003074032256896827400) (lf 2885787659)) (node (lf 3825623077) (lf 1116992771199516688) (lf 118759604289584) (lf 3825623077)) (node (lf 1794139) (lf 981884780365381686) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1004410480452206634) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 107215269986368) (lf 945837291111481364) (lf 10182981044251920580612)) (node (lf 1531963) (lf 864791188308672536) (lf 1044953872751984690) (lf 1531963)) (node (lf 1876069) (lf 7516979284) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 1004418177973239864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 1135014320159031342) (lf 9003056024455457079316) (lf 221207)) (node (lf 680003) (lf 102265856360506) (lf 8707908145663846449220) (lf 680003)) (node (lf 15906726059) (lf 860285394758287372) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 1044946177043005514) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3162467) (lf 8707628889501600137224) (lf 1335443)) (node (lf 8633913990596238000266) (lf 1135043458626453624) (lf 1099005860212703268) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 1117012565899018330) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 111063492804644) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 107215269134352) (lf 118756651335692) (lf 1155085)) (node (lf 7852236837) (lf 6443139088) (lf 990899676335603760) (lf 7852236837)) (node (lf 53332555817045) (lf 1116994970223018042) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 107758515421232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301641) (lf 95669054890030) (lf 990873288056373268) (lf 31337759301641)) (node (lf 7010609527555859234970) (lf 1135012667535654936) (lf 8707746009480191049784) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1135043453861691504) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1004423675799896124) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1135014320695902262) (lf 97859890708516) (lf 1564823)) (node (lf 12027664488512300269574) (lf 11275206740) (lf 9003056058540317540434) (lf 12027664488512300269574)) (node (lf 16980484325) (lf 118756651819020) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 1098993770618060882) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 9002812823478508863496) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 100066832859152) (lf 8117450189224807006246) (lf 91277957943850287122169870)) (node (lf 1089988771729391762) (lf 837765195719196718) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125199416) (lf 129755190755364) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301723143) (lf 13087637528) (lf 6789203536828359393292) (lf 5301723143)) (node (lf 101717107957927) (lf 11544100888) (lf 134154915053616) (lf 101717107957927)) (node (lf 1827035) (lf 1116998268757901376) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 134148203995184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10404369013426299748362) (lf 11544060000) (lf 9002839851673342902292) (lf 10404369013426299748362)) (node (lf 12953559213) (lf 119853210615832) (lf 972885284268572732) (lf 12953559213)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 990899676537126980) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 981891934036115520) (lf 118759201587236) (lf 352291)) (node (lf 1777861) (lf 95669055029294) (lf 1777861) (lf 1777861)) (node (lf 70926084186161) (lf 122605479002132) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178821) (lf 1062970465587028060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 9002857859474782650376) (lf 11208351879)) (node (lf 1369155863667154990) (lf 11543511056) (lf 8560172049193664806954) (lf 1369155863667154990)) (node (lf 12544308438262509764628) (lf 981880382721572910) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812360888) (lf 1004413778718703654) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422773267) (lf 13087146008) (lf 8707745985290935238668) (lf 3422773267)) (node (lf 35737953558553) (lf 11543363608) (lf 8707709977384637136946) (lf 35737953558553)) (node (lf 1892581) (lf 119852807913550) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 990896933328093234) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684894357) (lf 864786796906020910) (lf 9002902902068126203924) (lf 12684894357)) (node (lf 96716463925156082222497824) (lf 11544100976) (lf 9002902928456405270596) (lf 96716463925156082222497824)) (node (lf 136904835899561) (lf 1062954524547579912) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 118760544133190) (lf 3359007) (lf 3359007))) (node (node (lf 127005875314855) (lf 138551552344142) (lf 945859281344233508) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 1135007173199233078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 118760074805268) (lf 16577880275) (lf 16577880275)) (node (lf 3359055) (lf 6789032397843495747592) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 828737101985251336) (lf 77978150488493595035746308)) (node (lf 58827026554891) (lf 7516979235) (lf 1062960569982205988) (lf 58827026554891)) (node (lf 15906611397) (lf 136350985551950) (lf 15906611397) (lf 15906611397)) (node (lf 136355885498596) (lf 105015306240036) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2885902347) (lf 11275624464) (lf 7231790286609372577804) (lf 2885902347)) (node (lf 4094058517) (lf 102262098051088) (lf 882808885621522480) (lf 4094058517)) (node (lf 51133398212635) (lf 1135007169977679926) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1004423674591936554) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 119858043052122) (lf 1098959680723779604) (lf 1677910023)) (node (lf 67623924949019) (lf 1116992771199516696) (lf 8707908135768241799218) (lf 67623924949019)) (node (lf 7047258149) (lf 138546787516500) (lf 7047258149) (lf 7047258149)) (node (lf 8658067553) (lf 1004423675531460664) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 878307492667850806) (lf 118758396182564) (lf 778255)) (node (lf 1728707) (lf 105564391194688) (lf 1062968272603676742) (lf 1728707)) (node (lf 16846250155) (lf 1004403881369075724) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 1062960569982378058) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3309923) (lf 891787497708060680) (lf 872488965)) (node (lf 130303739125901) (lf 100059182202896) (lf 118758396264486) (lf 130303739125901)) (node (lf 63227757748243) (lf 138550008840288) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 122609640030244) (lf 16577880247) (lf 16577880247))) (node (node (lf 147335430619140) (lf 117660831105040) (lf 1098955282677268492) (lf 147335430619140)) (node (lf 11363716799950966112276) (lf 117654187327504) (lf 118760543928368) (lf 11363716799950966112276)) (node (lf 12839492374438441861204) (lf 9150566947541339553850) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 111063492804656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 102266125443130) (lf 6936777493816350752788) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 136347495546904) (lf 972888582535069752) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 122608700391487) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 891820491177246788) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 108856349163556) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 1135024765116842070) (lf 1062977069904658536) (lf 15503909063)) (node (lf 1957999) (lf 1044940126306500620) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 122610312216668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7748461248061741924360) (lf 1105927)) (node (lf 131403384971407) (lf 11275075600) (lf 828755793683021866) (lf 131403384971407)) (node (lf 64327672045651) (lf 864786791604420654) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 134155384815652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95667109314694) (lf 100060054863896) (lf 8707664920497642422284) (lf 95667109314694)) (node (lf 135802102669479) (lf 105564391079960) (lf 1062977062656868400) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 9298122889031309770816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664395965) (lf 860290894866645042) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1794203) (lf 11544060016) (lf 8560136008302017871892) (lf 1794203)) (node (lf 1135012671898730668) (lf 138546787385368) (lf 8560199080687033729084) (lf 1135012671898730668)) (node (lf 66528037642343) (lf 1004411577682149384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 1044957722250641476) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 107215269527616) (lf 1098976173398310948) (lf 1466531)) (node (lf 14564237449) (lf 95669055258670) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323209264) (lf 1004403881905946644) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293509) (lf 1062977068226936936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 8560172030501967134728) (lf 13356032135)) (node (lf 7718002739) (lf 819750793317302288) (lf 8707908131370195288106) (lf 7718002739)) (node (lf 12618104422856248672278) (lf 1116988373153480750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854496202495295672) (lf 1044940128051331110) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 11544100899) (lf 990910674673303564) (lf 10403094675)) (node (lf 8120705081) (lf 11543511064) (lf 8117450195821876772914) (lf 8120705081)) (node (lf 1876131) (lf 117654187327566) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 1044957721042681906) (lf 2105567) (lf 2105567))) (node (node (lf 12684796045) (lf 95668451049518) (lf 972892978165727252) (lf 12684796045)) (node (lf 96718788228421268019740704) (lf 837765199477293102) (lf 8707773037675025088580) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 1099000913752653832) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1044943972181205062) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 6443139107) (lf 1062952873400696868) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 981886984891613242) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 990873288258060308) (lf 16309182643) (lf 16309182643)) (node (lf 3539279) (lf 9002641686692668473352) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 118756382900232) (lf 1335429)) (node (lf 102816082665643) (lf 136352529055840) (lf 120960775323684) (lf 102816082665643)) (node (lf 1062970471896088716) (lf 11543642196) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147507) (lf 105015977410596) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403029131) (lf 13087637520) (lf 765688905285795852) (lf 10403029131)) (node (lf 7852154901) (lf 105559559241744) (lf 990895278289027120) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 1116992771199860790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 105015306240048) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 13087604832) (lf 7231889370199221420052) (lf 5838659603)) (node (lf 94905178124557991190806554) (lf 1135009369000722456) (lf 972880885953560632) (lf 94905178124557991190806554)) (node (lf 7852564549) (lf 1135024762163822678) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 1099000916973879352) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 963877534855512118) (lf 93461709930532) (lf 1319055)) (node (lf 1459221259480481796) (lf 105564391342144) (lf 1098997069891141706) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 882782499154460684) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211569) (lf 118761350226002) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 6789203534629336137736) (lf 1409392645)) (node (lf 129753983303820) (lf 117653515730960) (lf 9002812839971183280166) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 7084369475098456277038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 14967046180) (lf 2039929) (lf 2039929))) (node (node (lf 11610988683) (lf 10939662352) (lf 801717702841729036) (lf 11610988683)) (node (lf 31339772796967) (lf 1117012562409111568) (lf 1062960569982206000) (lf 31339772796967)) (node (lf 1810651) (lf 1135009369001033786) (lf 1810651) (lf 1810651)) (node (lf 139105067245805) (lf 14497079344) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 105564659540032) (lf 8560090972305744085012) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 6443139096) (lf 990910677626093624) (lf 8389107771)) (node (lf 6912794663) (lf 127558314950719) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 909834883244310596) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 102265521045562) (lf 120952453464100) (lf 6509830169)) (node (lf 14564253893) (lf 136350717116512) (lf 9003074078436385194076) (lf 14564253893)) (node (lf 7449731119) (lf 1062926485121916940) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 129756869156972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 8707691939896383438856) (lf 4764803079)) (node (lf 1071961176664260750) (lf 95669054717968) (lf 118758664699946) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 864786793483468846) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 1004400584578973734) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035172900632860393480) (lf 105564055535640) (lf 8117396131735627300876) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 11275075608) (lf 7231952437086679138354) (lf 9076653869361651925158)) (node (lf 876645) (lf 9298140903429819285568) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 1004410480989077554) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 138550009159804) (lf 7748515297854340235284) (lf 14698111115)) (node (lf 516151) (lf 100067102228534) (lf 1062968271932588092) (lf 516151)) (node (lf 1621357445551800420) (lf 118760074706952) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522833) (lf 1098986074036666436) (lf 3522833) (lf 3522833))) (node (node (lf 10846928735012479320070) (lf 13086916686) (lf 118759604289572) (lf 10846928735012479320070)) (node (lf 1908873) (lf 864791195556511798) (lf 1908873) (lf 1908873)) (node (lf 7852679219) (lf 882786897200971796) (lf 7852679219) (lf 7852679219)) (node (lf 3227975) (lf 1099005867393450088) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271621) (lf 3359103) (lf 9002920909869565952008) (lf 13745036271621)) (node (lf 133602945163411) (lf 963865983540641808) (lf 909824986230177840) (lf 133602945163411)) (node (lf 118211661586583) (lf 7896071254737473241142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 1098983323579875366) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 95668787241006) (lf 8707908114877520871436) (lf 14161207443)) (node (lf 136902151184567) (lf 819750793317302296) (lf 9002902918560800620594) (lf 136902151184567)) (node (lf 1892515) (lf 138546787385422) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 1099000916571226162) (lf 2056415) (lf 2056415))) (node (node (lf 846764701211852940) (lf 95668451147822) (lf 990910675210174484) (lf 846764701211852940)) (node (lf 1153027620231151800) (lf 95668786823214) (lf 9002956971651933814852) (lf 1153027620231151800)) (node (lf 7315742763) (lf 105012755988492) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1099000917913403462) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335497) (lf 13087146068) (lf 990899676335603748) (lf 101716168335497)) (node (lf 1663117) (lf 1135009372222488634) (lf 1663117) (lf 1663117)) (node (lf 8121131123) (lf 1062954525352886292) (lf 8121131123) (lf 8121131123)) (node (lf 3277139) (lf 6567707497755597504520) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 7748299118475156291592) (lf 155653)) (node (lf 127555698237606) (lf 117660831318102) (lf 990900775847247908) (lf 127555698237606)) (node (lf 15906463885) (lf 105564659777600) (lf 15906463885) (lf 15906463885)) (node (lf 8389566549) (lf 105014500835364) (lf 8389566549) (lf 8389566549))) (node (node (lf 92368171745412) (lf 3539327) (lf 1098997065461956616) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 100061195714576) (lf 846777889042399280) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 9298023804341949300790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1004400584847409194) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 107214867333178) (lf 846758097832935444) (lf 1220629)) (node (lf 136352328261814) (lf 1116988373152940056) (lf 972892980178993202) (lf 136352328261814)) (node (lf 1990819) (lf 119854284357716) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 1004411580903374904) (lf 1958111) (lf 1958111))) (node (node (lf 990895282853150860) (lf 1116988376039227438) (lf 8707854076080038838292) (lf 990895282853150860)) (node (lf 565315) (lf 100066833203254) (lf 8560280149878373056580) (lf 565315)) (node (lf 16040960235) (lf 1004393985764278284) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 122610043666506) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3490145) (lf 8707610875103090622472) (lf 1204363)) (node (lf 6862972516324592599178) (lf 138549404860528) (lf 1062970465587003428) (lf 6862972516324592599178)) (node (lf 12322920488879339913230) (lf 1117010366875762774) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 108864469516324) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 102265520603152) (lf 882782497342259212) (lf 11476885643)) (node (lf 7852204069) (lf 6443089936) (lf 909834881834975280) (lf 7852204069)) (node (lf 9224371956933029609626) (lf 102261024473146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558109) (lf 103360468844592) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429642887) (lf 138551552704636) (lf 891794094777827348) (lf 14429642887)) (node (lf 138001394393259) (lf 105559559241752) (lf 7748515317645549535288) (lf 138001394393259)) (node (lf 15638241477) (lf 136347495825504) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 1004418178241675324) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 1116992774085738550) (lf 990885382684229668) (lf 1564827)) (node (lf 56630687948871) (lf 11275075662) (lf 1098997070428012626) (lf 56630687948871)) (node (lf 1639378441600868452) (lf 945832893937762316) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3424565) (lf 1044957723190165586) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 8117369107938839773192) (lf 4630814725)) (node (lf 26941189349415) (lf 138546786795536) (lf 9002857875967457067046) (lf 26941189349415)) (node (lf 133605092909203) (lf 9297978763947629002798) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 127556167467044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154255887) (lf 138551552344080) (lf 990868890009862156) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 136347495825424) (lf 120960775323696) (lf 93696104730989123407855654)) (node (lf 778331) (lf 981890277923520576) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 129755190755376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644171) (lf 117660831809622) (lf 7748461254658811691028) (lf 3959644171)) (node (lf 12685107373) (lf 117654187327512) (lf 9003074058645175894072) (lf 12685107373)) (node (lf 16040911047) (lf 105012487553032) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 118760410701892) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 107215269249088) (lf 846774590507466788) (lf 1335331)) (node (lf 15638143175) (lf 819750801236213806) (lf 15638143175) (lf 15638143175)) (node (lf 62129856946225) (lf 860278798225293332) (lf 62129856946225) (lf 62129856946225)) (node (lf 3506497) (lf 1044956066809110620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 8117414143935113560072) (lf 10134560903)) (node (lf 62125695688721) (lf 11543412752) (lf 972878685990748202) (lf 62125695688721)) (node (lf 12544308438262509879364) (lf 1116988373153251374) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956054201) (lf 1004410480183771174) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422724115) (lf 119859854393368) (lf 9002857861673805905932) (lf 3422724115)) (node (lf 4362543159) (lf 100067101294616) (lf 972880885550907442) (lf 4362543159)) (node (lf 876579) (lf 1135012667536048192) (lf 876579) (lf 876579)) (node (lf 1007735) (lf 1004418177570586674) (lf 1007735) (lf 1007735))) (node (node (lf 12684845197) (lf 878301994572759086) (lf 9002893894868871446548) (lf 12684845197)) (node (lf 1564847) (lf 117659288272982) (lf 972886384317087812) (lf 1564847)) (node (lf 136904835915945) (lf 1044940126038065160) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473689) (lf 1004413780866187334) (lf 3473689) (lf 3473689))) (node (node (lf 96218610196615) (lf 13087146062) (lf 882808885621522468) (lf 96218610196615)) (node (lf 50033081278475) (lf 100067101638710) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846332147) (lf 945860935041040404) (lf 16846332147) (lf 16846332147)) (node (lf 3244363) (lf 6272523563778688778248) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 9002677715489687502856) (lf 155655)) (node (lf 127555698237576) (lf 119859854573658) (lf 118760812396580) (lf 127555698237576)) (node (lf 1941725) (lf 11543412814) (lf 1941725) (lf 1941725)) (node (lf 1135043461982863588) (lf 4228251684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033271307) (lf 136352529055779) (lf 666609713080860684) (lf 5033271307)) (node (lf 3825623061) (lf 864793387331960848) (lf 990893079265738800) (lf 3825623061)) (node (lf 51133398278219) (lf 100062001266742) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 891817740988891178) (lf 16980598971) (lf 16980598971))) (node (node (lf 10000416900) (lf 13087604814) (lf 118757188206612) (lf 10000416900)) (node (lf 33539064487979) (lf 100061195714584) (lf 1062968271261499442) (lf 33539064487979)) (node (lf 7315726437) (lf 136347495694420) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 118760075100216) (lf 2105473) (lf 2105473))) (node (node (lf 516123) (lf 837769597188259894) (lf 9003074038853966594068) (lf 516123)) (node (lf 1614019) (lf 102265856458810) (lf 9003056050843736145988) (lf 1614019)) (node (lf 16040943819) (lf 801717705861644300) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 1044946171204460618) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3195235) (lf 801715503818473480) (lf 1597587)) (node (lf 8633913991695749628042) (lf 11274485776) (lf 1099008059235991588) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 1135026964408533082) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130775) (lf 111057050353700) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 13086867472) (lf 990868890009763852) (lf 1206973497100812292)) (node (lf 7852236821) (lf 7516880912) (lf 1044942872669356080) (lf 7852236821)) (node (lf 68725987057755) (lf 1135009369000935482) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 122608700391472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 107214062059566) (lf 1044916484390125588) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 5637783576) (lf 9002893914660080746552) (lf 9224227824150620029098)) (node (lf 1099008067021611204) (lf 122604673818632) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 1044957721713770556) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 878307492936286266) (lf 101158828245028) (lf 1826967)) (node (lf 12027736546106338197510) (lf 136350717116500) (lf 1044956074325377116) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 122610043158540) (lf 15906676909) (lf 15906676909)) (node (lf 3506487) (lf 1099000918718709842) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 6936804508817045258248) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 102265856147472) (lf 8560172046994641551398) (lf 91277957943850287122137102)) (node (lf 1089990970752647314) (lf 9150422825756193669166) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 129757338239012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 107214061027352) (lf 7231925394598193938444) (lf 5301985295)) (node (lf 101717107957911) (lf 95668786282520) (lf 1044956066809086000) (lf 101717107957911)) (node (lf 1827031) (lf 1135012667535818816) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 134155384815664) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269907) (lf 11543511107) (lf 7231970434992514236436) (lf 1269907)) (node (lf 139101174472877) (lf 1135026961187029016) (lf 8560172059089269456956) (lf 139101174472877)) (node (lf 15503777959) (lf 882810539452432392) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 1004423676336767044) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 105564055797824) (lf 990889780730806308) (lf 417827)) (node (lf 1908933) (lf 963865989312331822) (lf 1908933) (lf 1908933)) (node (lf 13577380161132323242088) (lf 860285395295158292) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 1062972122370768988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 7748515291257270468616) (lf 13355835527)) (node (lf 1466419) (lf 11543642128) (lf 8707746001783609655338) (lf 1466419)) (node (lf 1761367) (lf 95665028595758) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 1004418176765280294) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570256915) (lf 136350381572120) (lf 9002893890470824935436) (lf 5570256915)) (node (lf 66524816023607) (lf 11543412760) (lf 9002857882564526833714) (lf 66524816023607)) (node (lf 1925349) (lf 6443139150) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 990889780932476978) (lf 2105595) (lf 2105595))) (node (node (lf 14832378005) (lf 864786790463569966) (lf 972888580119150612) (lf 14832378005)) (node (lf 96718788228421268288241712) (lf 136350985945208) (lf 972888583340376132) (lf 96718788228421268288241712)) (node (lf 15638241449) (lf 1062924286098661384) (lf 15638241449) (lf 15638241449)) (node (lf 3408159) (lf 122610043633734) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 117660831105108) (lf 118759872757796) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 864793394579767354) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 118757188689940) (lf 16577880243) (lf 16577880243)) (node (lf 3440975) (lf 6936606350433440595976) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 846751500763168776) (lf 1106053)) (node (lf 10994736881380318601250) (lf 10939662432) (lf 118761349333028) (lf 10994736881380318601250)) (node (lf 14832672909) (lf 117659287601236) (lf 14832672909) (lf 14832672909)) (node (lf 138554908754148) (lf 122607492284452) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033385995) (lf 13087604752) (lf 972858892767887372) (lf 5033385995)) (node (lf 7852236851) (lf 1116994970222805008) (lf 891816085010481200) (lf 7852236851)) (node (lf 50033349713947) (lf 963870382258569270) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 1044940128319766570) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 11275075619) (lf 747678905225494548) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 1135007169977434136) (lf 9003056040948131495986) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 1135043453861691476) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 1044940129259290680) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 107214598160438) (lf 990883183660941348) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 105564391243840) (lf 9003002008747719229510) (lf 1613893)) (node (lf 15772246187) (lf 846753702135431180) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 1062972121162809418) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 118756382998536) (lf 1409359877)) (node (lf 130304812884109) (lf 102258473893904) (lf 1098969576328527910) (lf 130304812884109)) (node (lf 63228026183699) (lf 136350985551984) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 14496030756) (lf 16577781975) (lf 16577781975))) (node (node (lf 147335631970308) (lf 119859854393360) (lf 8560036924712169029644) (lf 147335631970308)) (node (lf 11363716797751540088852) (lf 117655261069328) (lf 990900775847247920) (lf 11363716797751540088852)) (node (lf 1567320846287716436) (lf 9298140900131284402234) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658288700) (lf 111057050353712) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 107214867365946) (lf 7231925398996240449556) (lf 10330320810210796666888)) (node (lf 1548349) (lf 138546787237912) (lf 972892980581646392) (lf 1548349)) (node (lf 7047274567) (lf 107764958093380) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 891820484734795844) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 981891933633462330) (lf 111055640854564) (lf 1318945)) (node (lf 14430036103) (lf 119858042634330) (lf 1099005866923688040) (lf 14430036103)) (node (lf 7584211023) (lf 1044912086343999500) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 127557845901416) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 972878683709046792) (lf 1006706695)) (node (lf 131403384938639) (lf 11275206672) (lf 846770192460939306) (lf 131403384938639)) (node (lf 51132995624981) (lf 7896071250339426730030) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 860280998456541222) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9346855575561) (lf 107214597963800) (lf 9002812825677532119052) (lf 9346855575561)) (node (lf 100617327796375) (lf 11274977304) (lf 1099005860212703280) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 981890278326222912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 1004406082942500914) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 11543642179) (lf 8707709960891962720276) (lf 12550627475)) (node (lf 1564735) (lf 136347495825432) (lf 972892980850081852) (lf 1564735)) (node (lf 66528037642341) (lf 909801897895477256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 1062957277017636932) (lf 3375377) (lf 3375377))) (node (node (lf 1315106069256880132) (lf 1116998271643877440) (lf 846777889042399268) (lf 1315106069256880132)) (node (lf 15637979273) (lf 1116988376643207214) (lf 15637979273) (lf 15637979273)) (node (lf 1990771) (lf 860290892853379092) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 1062977062656868447) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8707745983091911983112) (lf 7305658333200028598407)) (node (lf 92487031319406406267060242) (lf 837765192095219728) (lf 828760191729549360) (lf 92487031319406406267060242)) (node (lf 12618104422856248573974) (lf 1135002771931398190) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 1044926379995160614) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 11544101027) (lf 1062968268711362572) (lf 12013707411)) (node (lf 8120639513) (lf 11543642136) (lf 8560172053591711318066) (lf 8120639513)) (node (lf 1925351) (lf 119853210615886) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 1062954527366152242) (lf 2105535) (lf 2105535))) (node (node (lf 14832279693) (lf 107214061338670) (lf 8117513229723985657876) (lf 14832279693)) (node (lf 106115557171361) (lf 864786797241565230) (lf 972892981386952772) (lf 106115557171361)) (node (lf 7449976939) (lf 860268902083624972) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1044957722384859206) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 6443139139) (lf 1098981670956531748) (lf 8486285992611741450374)) (node (lf 1663173) (lf 102266124894266) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 1004423673115541524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162451) (lf 666607514057605128) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 990866690986508296) (lf 1597573)) (node (lf 96218878664843) (lf 138549404860512) (lf 127557845188644) (lf 96218878664843)) (node (lf 61028197556295) (lf 136350985551956) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 122608163455012) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 95668450738192) (lf 76969035464716) (lf 11476770955)) (node (lf 4094107685) (lf 105560632983568) (lf 1044938474622779440) (lf 4094107685)) (node (lf 138003407855819) (lf 864793388674187322) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 122607492284464) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 11275624560) (lf 801722100888240148) (lf 5838921751)) (node (lf 103916399648939) (lf 105558351282200) (lf 8117414170323392626744) (lf 103916399648939)) (node (lf 7852564517) (lf 119854284406874) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 882810542942093372) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 981891933365026870) (lf 801734195516096548) (lf 1564833)) (node (lf 11953940565910645915652) (lf 105564391473216) (lf 9003002010946742485066) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 1004410478438940684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244337) (lf 122610043732050) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 7231925392399170682888) (lf 2483134469)) (node (lf 1062952877763674252) (lf 119852807421968) (lf 6936804525309719674918) (lf 1062952877763674252)) (node (lf 102158438020455122562727954) (lf 819750794927980590) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 120959097602084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11610988677) (lf 13087146000) (lf 828739301008605196) (lf 11610988677)) (node (lf 30239992635415) (lf 1135026961187029008) (lf 1098989367538040880) (lf 30239992635415)) (node (lf 16980353243) (lf 1116994970223247418) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 14496292912) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 107215270019136) (lf 8707664924895688933396) (lf 10330428900450345582600)) (node (lf 8389140541) (lf 7516880920) (lf 1044953873154637880) (lf 8389140541)) (node (lf 16040927463) (lf 860264503768612872) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 1004413780731969604) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 1116994973108994106) (lf 127550328537124) (lf 4362346513)) (node (lf 13356277897) (lf 138549740404832) (lf 9003074085033454960744) (lf 13356277897)) (node (lf 16040943791) (lf 1098955282677751820) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 129756868477023) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3309941) (lf 9002839845076273135624) (lf 4764852231)) (node (lf 1071961176664227982) (lf 100067101294608) (lf 6936777505910978658346) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 9150449847353957941294) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 860288695038050342) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10035244966473436872716) (lf 5637431320) (lf 8560117989505461846028) (lf 10035244966473436872716)) (node (lf 9076653869361651925142) (lf 11275206680) (lf 972878686527619122) (lf 9076653869361651925142)) (node (lf 942181) (lf 105560633245760) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 891810589130145842) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 138551552737404) (lf 972885281584218132) (lf 14698373275)) (node (lf 516143) (lf 102266125484090) (lf 1098997068951617596) (lf 516143)) (node (lf 1621361843598311524) (lf 118756383383560) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326229) (lf 1098986069003329604) (lf 3326229) (lf 3326229))) (node (node (lf 10847144907794593103878) (lf 117660831105102) (lf 990893079265738788) (lf 10847144907794593103878)) (node (lf 15638143113) (lf 100067101491254) (lf 15638143113) (lf 15638143113)) (node (lf 7986896947) (lf 1004410478975811604) (lf 7986896947) (lf 7986896947)) (node (lf 3293511) (lf 1099008059235991647) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 972892977360420872) (lf 1188959098322862084)) (node (lf 133603213598867) (lf 95663954444304) (lf 118759201587248) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 8043645207327418089526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332443) (lf 1099000915765919782) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 107214062026798) (lf 9003074034455920082956) (lf 12013756563)) (node (lf 136901614297257) (lf 864786790262095896) (lf 972888582132416562) (lf 136901614297257)) (node (lf 1990891) (lf 981902372551442516) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1004406083345154104) (lf 2056383) (lf 2056383))) (node (node (lf 990879889287708812) (lf 95663954616366) (lf 1044953870738718740) (lf 990879889287708812)) (node (lf 9445602264933595545760) (lf 1116988376374771758) (lf 990910678431400004) (lf 9445602264933595545760)) (node (lf 7449960523) (lf 76972189581324) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 945866978798223434) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160359) (lf 136352529055828) (lf 1044942872669356068) (lf 128105521160359)) (node (lf 14832722117) (lf 105564659630144) (lf 14832722117) (lf 14832722117)) (node (lf 8389566579) (lf 1062930883168428052) (lf 8389566579) (lf 8389566579)) (node (lf 3342675) (lf 6789068426640514777096) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 972858892499451912) (lf 286725)) (node (lf 127554691580040) (lf 1117010366271782998) (lf 1044943972181000228) (lf 127554691580040)) (node (lf 1810629) (lf 105564659908672) (lf 1810629) (lf 1810629)) (node (lf 112434676557187077582389332) (lf 122606686879780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1138699) (lf 11275624515) (lf 9003001974662858768392) (lf 1138699)) (node (lf 8929061901273685835922) (lf 100062001020944) (lf 882806686598234160) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 100062001217590) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 860288695306485802) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 105564391079971) (lf 882786895388770324) (lf 1677893637)) (node (lf 136351858475176) (lf 1135002771930857496) (lf 9002956961756329164850) (lf 136351858475176)) (node (lf 1597603) (lf 1117012562409111636) (lf 1597603) (lf 1597603)) (node (lf 1958079) (lf 1004413779926663224) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1116999921649516590) (lf 9003001981259928535060) (lf 270359)) (node (lf 581699) (lf 100066833334326) (lf 8707854102468317904964) (lf 581699)) (node (lf 16846266603) (lf 105012756086796) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 990902975072010314) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7231889363602151653384) (lf 1335435)) (node (lf 8633913991695816810658) (lf 138551552344176) (lf 1098999263142838308) (lf 8633913991695816810658)) (node (lf 1728595) (lf 119858310938714) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 108858027065380) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 107214866432016) (lf 909804095509135372) (lf 13624500363)) (node (lf 7852204053) (lf 117653516222480) (lf 945863679390810160) (lf 7852204053)) (node (lf 9224371956382669815962) (lf 963872580610719802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558077) (lf 107756703440944) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 95669054717987) (lf 945837291111579668) (lf 14429905047)) (node (lf 102816351084699) (lf 105560632983576) (lf 972885284000137272) (lf 102816351084699)) (node (lf 16443613413) (lf 138546787516512) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 118760075132988) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1116999922186387510) (lf 1044928579017981988) (lf 1826971)) (node (lf 47834057990151) (lf 117659019165780) (lf 8560280157574954451026) (lf 47834057990151)) (node (lf 16980484331) (lf 1004418175020449804) (lf 16980484331) (lf 16980484331)) (node (lf 3522869) (lf 1062964968028889170) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 8560090965708674318344) (lf 9463472261)) (node (lf 25841409253391) (lf 11544100880) (lf 7305793449980110340134) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 7084387489496965791790) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466164280) (lf 127550328922148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301739535) (lf 13087604760) (lf 1062926485121531916) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 138546787516432) (lf 127557845188656) (lf 93696104730989123407855638)) (node (lf 778327) (lf 105559559405632) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 129749620613168) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 119859855065178) (lf 972878684514353172) (lf 6107127819)) (node (lf 139100906021037) (lf 117655261069336) (lf 7305793462074738245692) (lf 139100906021037)) (node (lf 16040911015) (lf 74773166325768) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 118760409915460) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 107215269298240) (lf 882803388063301668) (lf 303139)) (node (lf 14564253833) (lf 837765199745728558) (lf 14564253833) (lf 14564253833)) (node (lf 70926084186217) (lf 860280997248581652) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522881) (lf 1044957723861254236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 8560136001704948105224) (lf 11208302727)) (node (lf 62126769446929) (lf 117659287601168) (lf 9002857878166480322602) (lf 62126769446929)) (node (lf 12544200348022960848916) (lf 963865984212058158) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136904835801273) (lf 1004411579695415334) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570207763) (lf 13087014936) (lf 972885281047347212) (lf 5570207763)) (node (lf 3825655833) (lf 102266124582936) (lf 8117414167024857743410) (lf 3825655833)) (node (lf 942115) (lf 9298276011418640646208) (lf 942115) (lf 942115)) (node (lf 974959) (lf 118760075051058) (lf 974959) (lf 974959))) (node (node (lf 14832607387) (lf 837765199141748782) (lf 972886381095862292) (lf 14832607387)) (node (lf 1581121) (lf 119858311528538) (lf 8117459212916736180292) (lf 1581121)) (node (lf 15638257833) (lf 1044909887320743944) (lf 15638257833) (lf 15638257833)) (node (lf 3490073) (lf 1004418178912763974) (lf 3490073) (lf 3490073))) (node (node (lf 127005338443943) (lf 136352529055822) (lf 891816085010481188) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 100067101769782) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 945837291984273428) (lf 16443662547) (lf 16443662547)) (node (lf 3260747) (lf 630578717843881992) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 74770012209160) (lf 155659)) (node (lf 1400875) (lf 1117012567442522202) (lf 990902974870536228) (lf 1400875)) (node (lf 1810573) (lf 11543511118) (lf 1810573) (lf 1810573)) (node (lf 1135043461982863588) (lf 12818186276) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2885804043) (lf 10938941456) (lf 666609713886167052) (lf 2885804043)) (node (lf 7852204083) (lf 102260219002896) (lf 1062950674377408560) (lf 7852204083)) (node (lf 51133398278171) (lf 100063075008566) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 118760074985514) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 13087604820) (lf 1044916484390027284) (lf 1237015)) (node (lf 32439015923739) (lf 100062001020952) (lf 1098997068280528946) (lf 32439015923739)) (node (lf 7852597349) (lf 138546787385428) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 118759604609080) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 878304194132918326) (lf 91262686642212) (lf 188431)) (node (lf 1630403) (lf 102265856589882) (lf 9003074065242245660740) (lf 1630403)) (node (lf 16040943787) (lf 1004400582834143244) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 1044957722653294666) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 846751500763267080) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 11542921232) (lf 828753594659766310) (lf 103915460059277)) (node (lf 63228026216531) (lf 11543642208) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 122609103093796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 10939432976) (lf 1044912086343516172) (lf 1206973497100812292)) (node (lf 7852040213) (lf 136347495596048) (lf 1062957271447273520) (lf 7852040213)) (node (lf 68725718605909) (lf 981886979791339578) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 108864469516336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 100067102187574) (lf 1098959680723877908) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 117653516173336) (lf 972886383511781432) (lf 9224227824150620029082)) (node (lf 1892455) (lf 14965792804) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 1062952873400983612) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 107214866595898) (lf 103358119936036) (lf 1564815)) (node (lf 12027736550504384708614) (lf 138549740404820) (lf 1062970472834891868) (lf 12027736550504384708614)) (node (lf 16980484269) (lf 990868890211549196) (lf 16980484269) (lf 16980484269)) (node (lf 3522871) (lf 120960776134748) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 7231952413996934955016) (lf 13221666949)) (node (lf 96218744414351) (lf 105564391079952) (lf 8707745999584586399782) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 9297996778346138517550) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 134153237332004) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 100059182293016) (lf 972875385442549772) (lf 11745222795)) (node (lf 135802102669491) (lf 100066832859160) (lf 1062970465587003440) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 963875879816708160) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104664527069) (lf 860288695843356722) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269899) (lf 13087637600) (lf 7453331363877431509012) (lf 1269899)) (node (lf 16980123837) (lf 7516979224) (lf 8707746011679214305340) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 882780300131205128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1044942878508122180) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 107215269396544) (lf 1044932977064558628) (lf 1368227)) (node (lf 1613961) (lf 981880387821846574) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991999184944) (lf 1004400583371014164) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3227973) (lf 1098999268176199772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 972885280778911752) (lf 11208417415)) (node (lf 3959873587) (lf 136350985551888) (lf 1098997067743658026) (lf 3959873587)) (node (lf 65426781003847) (lf 1116988373153349678) (lf 65426781003847) (lf 65426781003847)) (node (lf 9187586568371679461560) (lf 122610043371558) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570453523) (lf 138549404860440) (lf 8560181039900245147660) (lf 5570453523)) (node (lf 66524279136281) (lf 117659287601176) (lf 7305793456577180106802) (lf 66524279136281)) (node (lf 1990885) (lf 136347495596110) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 1004423675128807474) (lf 2105591) (lf 2105591))) (node (node (lf 12684894349) (lf 878307492130979886) (lf 8560199058696801173524) (lf 12684894349)) (node (lf 96718788228421268288241696) (lf 138550009200764) (lf 8117477227315245695044) (lf 96718788228421268288241696)) (node (lf 16712016041) (lf 1062972116733624328) (lf 16712016041) (lf 16712016041)) (node (lf 3490079) (lf 990900776048754758) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 119852807913507) (lf 990895278289027108) (lf 127005875364007)) (node (lf 15772377291) (lf 102266124746810) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 122610043224084) (lf 16846315731) (lf 16846315731)) (node (lf 3457359) (lf 7231754255613330292744) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 882780298319003656) (lf 1138821)) (node (lf 10994736874783047434250) (lf 7516979267) (lf 990907372917112868) (lf 10994736874783047434250)) (node (lf 15906414733) (lf 119858310889556) (lf 15906414733) (lf 15906414733)) (node (lf 138555110105316) (lf 105015708942372) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5033517067) (lf 11544059920) (lf 8559955859918876213260) (lf 5033517067)) (node (lf 3422855189) (lf 105558753935376) (lf 945859281344233520) (lf 3422855189)) (node (lf 67626072629275) (lf 963870383332311094) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846119099) (lf 1044957720505810986) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 11275624544) (lf 7231871355800711905300) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 864793387331960856) (lf 9003074055346641010738) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 981902372954128470) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 1044957721445335096) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 107214598209590) (lf 1044926379994693668) (lf 1319067)) (node (lf 1459221260487139394) (lf 963875884648546368) (lf 9003074066341757288518) (lf 1459221260487139394)) (node (lf 1941613) (lf 1004406080392364044) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 1098989367538212938) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 990866690986606600) (lf 2483101701)) (node (lf 103365704237196) (lf 105557411430416) (lf 6936777503711955402790) (lf 103365704237196)) (node (lf 102158438020456222141603906) (lf 138550008840304) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 14497079332) (lf 16577781943) (lf 16577781943))) (node (node (lf 11610988683) (lf 10939531280) (lf 8560054939110678544396) (lf 11610988683)) (node (lf 11363716799950965997588) (lf 119853210615824) (lf 1098987168514752560) (lf 11363716799950965997588)) (node (lf 1567320846489067604) (lf 102262098362426) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 114852675792889672121417788) (lf 122609103093808) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598996) (lf 105564659515427) (lf 7305712375291212873748) (lf 10330428900450345598996)) (node (lf 4362575931) (lf 117653516222488) (lf 8117513249515194957880) (lf 4362575931)) (node (lf 7047274535) (lf 122609103093823) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1004411581708681284) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 102265520914490) (lf 115454224236580) (lf 2214797329)) (node (lf 1035945575395639430) (lf 1117012565630582874) (lf 1099008065946943596) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1044957718492545036) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 127557845188703) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 8117396129536604045320) (lf 1543577607)) (node (lf 855780147877691534) (lf 136350717116432) (lf 882798990016774186) (lf 855780147877691534)) (node (lf 64327135158341) (lf 8043645202929371578414) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 122606686961702) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143082815497) (lf 102265520603160) (lf 7231952416195958210572) (lf 18143082815497)) (node (lf 135801968418983) (lf 117659019165720) (lf 1099008059235991600) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 981890279399964736) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345131196) (lf 882810542271004722) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 13087637616) (lf 9002857866071852417044) (lf 14698111123)) (node (lf 532543) (lf 138546787516440) (lf 9002956967253887303740) (lf 532543)) (node (lf 13282196226605860044900) (lf 1004413776705437704) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 1062957271447494724) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 1135014321366990912) (lf 882806686598234148) (lf 1368103)) (node (lf 1908953) (lf 1135002775152721966) (lf 1908953) (lf 1908953)) (node (lf 8255348851) (lf 1004406080929234964) (lf 8255348851) (lf 8255348851)) (node (lf 3162439) (lf 1062977070374420584) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3441021) (lf 9002893888271801679880) (lf 1122313)) (node (lf 102816619585683) (lf 864786790262095888) (lf 846774590507466800) (lf 102816619585683)) (node (lf 119311441748167) (lf 9298276001523035996206) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615731) (lf 1044957720237375526) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 11544100931) (lf 1098997065730392076) (lf 14161191059)) (node (lf 66524816023577) (lf 136350985551896) (lf 8707746006181656166450) (lf 66524816023577)) (node (lf 1990887) (lf 7516979278) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 1062972119552196658) (lf 2056439) (lf 2056439))) (node (node (lf 14832607381) (lf 963877534318641198) (lf 8560235087493820203028) (lf 14832607381)) (node (lf 141300197728441) (lf 95668786593838) (lf 8117513256112264724548) (lf 141300197728441)) (node (lf 8255283307) (lf 666609717040283660) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 1062958370959122502) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 13087014996) (lf 945863679390810148) (lf 8486322021408760414342)) (node (lf 1810635) (lf 102266125025338) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 1044916484390510612) (lf 2007157) (lf 2007157)) (node (lf 3195219) (lf 6272559592575707807752) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1044909887320260616) (lf 1138823)) (node (lf 129204361732267) (lf 138551552344160) (lf 129756868476964) (lf 129204361732267)) (node (lf 43435743043599) (lf 138550008840276) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 107764957872164) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 107214061027344) (lf 801717702841630732) (lf 13624254603)) (node (lf 4094107669) (lf 1116998268757737488) (lf 1062952873400696880) (lf 4094107669)) (node (lf 9224371956933029675210) (lf 864793389479493690) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 105015708942384) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282159251) (lf 13087604848) (lf 828743699055116308) (lf 12282159251)) (node (lf 103916399648923) (lf 105558753935384) (lf 8560136028093227171896) (lf 103916399648923)) (node (lf 6778560549) (lf 1117012562409160794) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 882808887433527356) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 107214598307894) (lf 846770192460890148) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1116998271979421760) (lf 9003074068540780544074) (lf 11953940565910645915652)) (node (lf 1639371844329750628) (lf 891789698409218060) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326257) (lf 990907373118521426) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 7305712368694143107080) (lf 4630618117)) (node (lf 1062952877763674252) (lf 6442647568) (lf 972878685722312742) (lf 1062952877763674252)) (node (lf 102158438020456222074355730) (lf 819750795330633774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 120952655151140) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1155205) (lf 136350381572112) (lf 846753699786522636) (lf 1155205)) (node (lf 65424633258023) (lf 7516979216) (lf 118761349333040) (lf 65424633258023)) (node (lf 2072797) (lf 105558754050112) (lf 2072797) (lf 2072797)) (node (lf 139105067245757) (lf 14967046192) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 11544059982) (lf 9002812830075578630164) (lf 1269787)) (node (lf 106115557187757) (lf 136347495596056) (lf 1062968271664152632) (lf 106115557187757)) (node (lf 16577798375) (lf 630578720997998600) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 945863686705791044) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 1116999922454822970) (lf 129749620228132) (lf 6509830161)) (node (lf 1777863) (lf 136350717116528) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 1099000914021089292) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 129757339123820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 7231970428395444469768) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 102266124582928) (lf 7231925411090868355114) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 9298023799943902789678) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238713) (lf 1004403883113906214) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035244966473436872712) (lf 13086916632) (lf 9002839847275296391180) (lf 10035244966473436872712)) (node (lf 9076653869361651826838) (lf 136350717116440) (lf 8117396152626348228658) (lf 9076653869361651826838)) (node (lf 876647) (lf 1116998268757999680) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 1004411580500721714) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10403094669) (lf 819750793317302307) (lf 8117450179329202356244) (lf 10403094669)) (node (lf 1581247) (lf 105564660367424) (lf 9003002003250161090620) (lf 1581247)) (node (lf 1621361844068098150) (lf 122610043125768) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375385) (lf 1099000917779185732) (lf 3375385) (lf 3375385))) (node (node (lf 10847144912192639614982) (lf 119859854393422) (lf 1044936275599491108) (lf 10847144912192639614982)) (node (lf 1044953874094915720) (lf 100067101540406) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8255332435) (lf 891794096455729172) (lf 8255332435) (lf 8255332435)) (node (lf 3342663) (lf 1099008066416705644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 8117513223126915891208) (lf 1188963496369373188)) (node (lf 837769598262853778) (lf 1116988373152940048) (lf 990889780730806320) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 864791190456238134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332411) (lf 105014769352746) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 100066833752118) (lf 81367081975828) (lf 14161240211)) (node (lf 136902151184553) (lf 95663149137944) (lf 8560199075189475590194) (lf 136902151184553)) (node (lf 1925315) (lf 117654187327572) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 882810542673657912) (lf 2023663) (lf 2023663))) (node (node (lf 990895282853200020) (lf 107214061436974) (lf 1062968269248233492) (lf 990895282853200020)) (node (lf 1153027620231151776) (lf 1135002774884286510) (lf 1044953873959944260) (lf 1153027620231151776)) (node (lf 8255266891) (lf 122604942032908) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 1004418179181199434) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 138551552344148) (lf 1062957271447273508) (lf 128104447402121)) (node (lf 15906463941) (lf 105564659679296) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867093) (lf 1062972117538930708) (lf 68727597867093) (lf 68727597867093)) (node (lf 3391829) (lf 7231790284410349322248) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x527e1328c5ca93b0e4c07b844aa9371a3419754998e4a0df2a4bc3930895502629a805b0aba01fc41ac83d0e8f206c3a341f3839e150c0f947918ba650243c845dd818a093229cc5390bba0afc27481df0e7e20d2198c361066152561b0868d0661524e0a88180a9231654053822aa91f1c3c30086b484bb0d9412e548d86be070c1bc548b8a221572a44c259290f16fc2de850887330e141cc54858396022c10c5483876e0f7aa40c511073951fe9ff874aa8fb1bdc3768670a8f71c4435a547986c217942f48332a8ef00fc1cf54758396025c10c439f8a2e0e7a3c4c5170af60e140e5808b007e08643c4839e8fa7206c3e953e58a4e1b44307507f8da618423aec7d50f761d72838d07f210e115c838478d8a9a4f923abc5210a86515208cc1bf0e3a130c2db835d018a0c2c40e882310fa214c3b5879110f61d5c4289473049a037406f85d10ba6083c29b8059011600cc2bd850d04321e3c3c6881b10be1ce44178783002613a40ef81190c4a0654375813f0cea0cc2a39c5b706ba0994062824aa8e30d3c392837ea8df1c541b744d589861c7426a546d870a145c1cd52698a2a49a2a35d4550e461c2aa34c38f099a0edaa33c097042d1e8643687a0a8cb519428e8519271d51968ff85152401518e080844e858f0d6c16354618e6a1f32a21c3572885517e01c839aa8bb0b2c9f2545b805e4fac13d82dca8b321f43c85457a8121faaa2ac6890d0e1422a29c58d0b8107d60e781f4a7cb073c9f2438186be1c9c17d8380a8a30d7c1c0544f8d1612f436d544d8f8a20964138824a88707041b9542f8d0a052418b542789960d8434b870aa84717cc0808282830b178c284862b0c25060e0c181970309508627494430b45436629d8061075d211e9ec874380fa1cee3ba873590de1d0a396c735267a149499385230a424cfc39690d923b64d0415782ab228e05cc98d4735a84241548ed944d0e764ccc285942f0a524cfc2bc93d90eee1cd4423942728461672a13d42f0a524cfca1393410d52101c99d542fa3b6509c9a084f309de4c9ca1782af05560a648a3931b25ba03d4142831d24ca07540b990d8a85f508482a9327289a1cec99983890a1650ba339c07307bd19be33986ef0cdd513601b91da8e771cec1c2944c8e771ceca26c3f5264d512ea1987768e77512c3e9873b0ef60e54a1393410aa213cc27791db0a5a101415782ab053243648a3931b25ba075407a8285063a4992a25c50b0735512635485a2a88f1cd4423859ea88b1f5c3e55421a88a508499f543b8fa61cec3bd93d8a843142ca1393410a524c9ca1087d30e761dec8ed943b27b151162cb94270aa20f3c2965443908621b441554418b92167aa1fc5790b3d50f62e4855aa87714a48ed8045264d50e60af8169036550de1cd85a3286b1f3ca19c85f108d50c60b281b2a84f142c29591db264e0e140229427285f1dec39d87d30735509e8ed852b264e011428593d88f13509c3c4472da3b6165c01e9341038e142c27984ef070a0e54296942f055e4b748a382ab01ea0a1498d830b063a4994045857b04321e2439687cb10860e7c30285a2a85f148ca16d1db28570a649a054298c72049c16e47e18fc2509e43687caa84b102c86c54238b924a2a0eac03f0396147c0ea5421870a507c8a383970736117401f933b02ea4362a0fc51b0086118c1cf541d8be21a5c142541b8c72049c240476d8936065440888750ed9506605994178fc221b43a554158c9a195c3855413822e187c09d864928231d9c4138868a81f066c0cc825d0dfe0b7aa06c35b022a188416486490f5221f443045a58a8607f4168806f03ed16862d284db0b41502e2bc85a2a803137c2ad53e381e603c40d9477fa8021dfa36fc36504b51b7636e86ed0dbd1e1e0e993e28e7f1cfc3c347dd90361f72a04c87d109d501e43687e08faf1cb43eb5405800e000429b81dca8071f5ca00c86d106d4ffe4368788a7f315ec9fc53fd800e000c2bd8216a4d31aac2d147fb8af615e493447378e6e1fea41cc55d0e631cc441c47d98e621f629fdc7e510be1fe29fcc8430b454fde38885d28f0321bc3c0425786ca095a3f4c73b0fd11e2e3c0886f0f154fd638b8644a7e721b43bf53f18a6e15729f7c82327db214c3ab41258242049401753eb8246047c017437f86be0dfa9f4c68b02a6128a9f3c0c504c2037a9f2c07303ed320e1a081c306fd0dc61ab83708c2f03d414146118c2e13bc3084b139626320c17a82e91615320e5898c8305ce2ca2589c2f305ca0bc45894bf3a7ca0cdc5f98bf509562fc29f2cbff180612ac60250dba64e114499a5057a1b6036482b53e381ea17a414153e1833206840c053df8336068c0c053dda6860aac8ee53db85960c129ecc1c703a94f560e784f704f207e29e4d2e127924f548fa828b25d94b8697082a105120a748e953cba7960a8414e91c0a7af1bd43768151065d4f5614782a523894f4e9e389d3115609944b753c7a78e260c13088bca7a346bc14c9276a7934b849e453cf81ea00bc2818284a5c34b8414a82ab23854b868f1829125c14f36131826714e94f2e8d682ab25214f268ea92d905324c829e3c26304ce227a9e2c06b00de06ca9e1c26304ce29fa7f0d3c31fc200cc01b908c9fc34f0c7fa803d1fc14f0e01a803b00823f8a9e0c081010600ba9dfc1c106dd) (ReplayFast.packedGroup 6 0x4c3ef83aeaa57135ca77813aa9bf1c74a6f84d4aa531cc4422552784ae09742de822aaa4b4fbc26b5523a8b21d52a90c36f29fa04eaa8fd3eb05bd54760668424aa371a5c25354b784ce52daa81c5b52a0554661b8950901b909f6348815504fa0ccaa8bc21b0dbd545642b85d0aa27150c0fa551182a61292a87c8550ba554360ae86970949542e38f8370aa131d643e255078e420dc2a82c8250f29540e0638422aa0321442e948578f8e215aa7fd4f909ad53f63b387c4a9f75374a7cc82510a953de33c8498a9eb5374a6fc6b729a3213440f54cb89aa4fbc06f54a187361f4c3b55489822e04daa40c73d103951be0e19450a8cf018c03281b2a8bf14842b8545b832a20c2a24c01f010950de06380dea81f46c428d91c0a81b115c89153e790a217423dcc7b910514f3e08085f3050904661b08118a77f0d94a6f488586c6516a441c385286d096e0e7825a9103187ca684539839214e243fc3652911211e01b884689a71c64269487d807602d243dc2ef281921d628a944890e7074c9e7486f898a532a436c039290117761ae85dc90cf0d94a504757839e1d5a42fc35728dd0e7e1c2839e90b70e14a2f48538b02519a413c19d281d206e28993d886e70d5c1b9424b86ba092a10ac1cb042908660e58218842f072c10b4813837a4f9a1d4c38707510ebe1c383ae85930d6c16441df8392077a0eec1c903b9076e0e481da83c307240f0424d86ba09321f5c38907d50b161ad82c485870d6c161431586b20c5213ac1cd04e91f261ab93be86df0d5c1b7436d86ae0db21b5c35706d50e6e1c2839a872f0e141cb443b871610ea1d5c38707550eb61c383ac87630e1c1d84437871610da21fc38b087d10e61c584388937131424d44238992108a3b4c7c90ed11f1e3e487c68f731f243dc47af8f921eba3d3c7c90f4d1e5e3e487968eb71f243ad4195904e06523f8c8270fe11eee41388128eb3209c3ac4767904e1d9a009c7bb00251e7e3dd879e8efb1eec3be47538f761d4a3a4c7bb0e911ce640d87388ea3206c3a8485190a621423f7c8530fdd1e4e42987929003219c40047a590ce1e92403c867100d213643a8872902321d440847ff90ea1ffa3d9c8750f651e8e43a87a2905b21f4416473d90fa1cf2407c87d101d200e43e88028fd721f43f547b190fa1ec23d4c87d0f512106426885a9033213440c414b90be052a40bc85f102d1f9642f87e48f3b217c3ce474f90be1d3a3cdc86f0f351dbe436876e8e5721b439547f590da1fd2375c8810dd520ce44286ea9063220c375482f90fe1baa416c87b0dd5160e420858289d320c4274482b905e13a23b8c82d09d11dbe41584e88ed720cc27441958ede06523b4c77103291cf63b5819482971da40a540138e7a004a39cc73900251cce39980128e5f1cbc009472b8e56004a18dc35906350c5e1ac831686330d6418c4499898a1262239c4c708e511d62638474884313242104425899210921f4c38907d10fb61c483ec87cf0e241f3443d871610f2a6ec4c309a5133e26184ce89a3130c26854d78382535aa64c361299152661af9498a94f073ca53549b86c2526aa58c393296151762a6945c89ab06fc26a54438e42510aa3ac58128e9518e2f99462a83f0e14a0f541d83a65072a17c359285d43661c390d8a7d312f49f4425986ca096212fc36504bd08960e8822484530744114422783a2089a24fc4cb093d0fce1c883f28c2f074c30b42db86c60b6a16fc36305bd0b861b182e0888f0e4c223433386c20cca196c36106590cae1b0832a83ef073c0fb41f9839e07e2115c1d1045509fe0e9827e8507074c141444f8726113a224c393089107c60e781f0890b13342424483899a120a240c4cd09010b661b182d885bb0d8c16e4c8386c2320a143c1d3050d0a060e98280850b074c142422d83a208b21dbc38f076d11361c9844c88fb133423e447f899a11fa1bdc35f06f50df61af837c86f30d7c1bc44a78996129a251c4cb0945128626584a0894b132c25254b5871e5372a52c393294952460e894908a0f141ca5a5471838651c2a0dc4cd2835508e0e99422a8530d8ca1445a5839e1692a79c5230c1d53c609b94ef90421d8e433876284b707c40fb854704b553b68e086a9237553ae021839ca9d3148c2b894e789ee183a405c82710151eae43387aaa9cb01ac0d9485d8fa62172a71c1c306fd53862a585430cd519ce0338672a9bf1c2c12a81b2a9bb01cc2a683b6a9b70344067802e873b0e141ce54d989f2008c0fa54d789861c8426954d5a9aa116c22b915ca9ab45cc2319374a9a71a2c25e86d888970e4c225537788b64ddaa68c719098e532c214880f102221f443a881d100a134c0c38472a99f0704a5b54cd948e099c5b554cb82921a142148498a9931a3419644d78986135aa63c82110cb219c4324cd7999233442148cd6a98b150c2b854c380ce012404253a9a30e4e2422c93a8a9831bbc37b86d4889717cc22554bf829e02dc0bd54bd899a18d41d98482a977380c7d684591ebd4d5e8ab935708b24d42a5cd2b1225e1164961444b8202112aa5bc4c30e42134ca268370a96b13e401181f6865f0d8419754b380ce0212a58c0f7089952be00e8023010952b60108084a957485422891f8a953133424454a780ce07daa52c4cb099a111aa51c54b0a8e1c2aa50c21b0659)) (q (ReplayFast.packedGroup 6 0xd8c1b296518a9a01cc0fc564f811a591ab26c5350751592e04b858107d9592604680b2ac8f1dec3a880b2ac8b179c306564386c20d8cb20c1010be60a1ab1ad4330b39587e1b083652c6939ee60482eb17d138161b083652a6d36066c08e049ce71434a204e618bd20a0272ed55b0165396604580b29cab0c346e2c57b29093606b0f8e59052e0a2c14882991b8a39747308e7b2c82197c739851302e6360401e93d91caa39a63a787769cab0d841b281731b0202cc043808b011a3954734859504595906b0f8e59051639741b1963f86be0c12b1ec36306be1984182563b8bce55dab1cc77b2c6f1f4c1cd5635813a0892b18c7750e621ddca1985130b9258c2b19c63b060958c62cf84df0ab158be29a962d80b60ebab15c535291558a623b949cac4f1784077843aac4b0124b11c0f7021958861e98670ac3f0d841b1828129be17a46e282af1cf55866b0c8302ac3b1b441a9561b8bce52c2b0cc6f506c61c0c1af83010cd507c61b1836500ce07c2651c5b71945585e19e885eac2b0d6433d882cac270ce408e862704de0b94163885f2c231ea43de55198e3e06f41339518ac1f0114a1d8396ac1b0114020911aac1707440e78258ac13111424245ed8be217b2acdc02f29b6566ab03c6df04ba087c0f38508aaaf0334aab4c9b837e031c64d84d6ac0b016401c807f28c20e62b01c1170e3258060dd94efa9de04daaffc15d0d2e128aad9c7132b655426a848372abfb19ec18b55fb8c6e0b82afcc713095a5372afbc34b06fd55b60df956cabdb0bfcaf655f584ba549c3788c82abe7045c30f8472abe31eac3da55ef8a3e0e72af6c72728a11ee63dc94dc8f5f1ebc41455eb8b6a1742af4c2ef2bb5579e5f382c985de045431082c8abcb187caef8869104a202c26b818708e5578e0938484a9df53bc26b55e18cf253d2aefc61f0c89577608a811717c1576e08a95d681f703fc07d81b2abb3045caebc7192a5706eca954cb18cf619e465855d58cf212bca3d55d383720cf438a82f106dd57461b081510365573e0a88330ab9b054c1f784a4ab9712c4a6755c983c6097aa98c11d0c4e54c43e0485d8a360e6c42e8606ab4f0474ad355c782d64f8aae2d4df27911ece3d987beab87162c114556186925582a83c1c12a0d57061a885af2b7b030412055bb82a2526aadcc5e90c2556d60de94730e3e51643de8372a7df4fbc06e549582a25252ad1c1bf2a4b549406f54818986045ca4084d6ab3b149c307558780b2077a66cc25703520b8265ec5930455328e13285d0952b2a5454f8ce3199618146518cbd1576302265ec4bb197a19e466c5547850a50742f984a299bf12c4ade4cbd895251ecadc8cde9947332c3888ca30cf618145948cb919bd326e2118ac18fde208a55dc0c1068a524a54ac69b0c22326c5628aaf0e22181454a8341158212c49af84bb157619e465c8a42952b2a5465e8a42a1cb09bca174cbd8cf618143888ac1197312c40dd95b29937326c1a0837905c6320c9eb826d0e1a1a6c3088cbd21ca307430292a12b3a2bdc0df84b1021232e2872cc830e1a0d049eb81510d361844060953b292605ec25480f5021a0124aa3860520d74a8487280d920d5551e6868c6509aa0994aa34cbd9a4a2d5468881bf096204243028cb9a9ba0acc3d38828993756d465e8711193656ea655c4b11759326e34d86110696568c655869b0c22343465c8b5119361814084826f22ae4bb4a6fc0f504fd32ae0608cab0962561ca6f4cab818232ac648826f2b8212a4256818102a6341aae0d4df09aa12ec40e8d070f6250baad1c2f92b464a843028bacab7f049c24155a3ab462eb45c88605096219ecaded5b928f532f66928713197956ee6188c1d17f21814258867b0d6a56e6a6884d4ab6b51443868379069630c460e95b517f156de1328bd4997b349465e8d112b6b06fc33d84b10c0a56cea6e95b1a9a21ad2a7ac71329e956bea6d825cab5b0e4c1c884a0ab5709bc93b54df8182524c0c0815319665594a6f55a9831e037aad3c627058d56963b487f2ab4709945dd95a118dd32ce33d86791965568617c94512b3f1bbc3789592ab3b0994637953b1861566e10e86deab331cc43b85597815608eaac8c1e304b2095c37f9590aa9b109421185352a9a0fb2acac3f7094d564e0f1825d2b2306a416f553b867e54eaac7c39b2b1b02bcac5c7530fa956263ea839aab0f103412055858e621f32ac1c07703ae56062a8820aaaff0124a33802eaafb4d748a88463269555eea338084aaf35344a6e55778a46184aabac4ed09fa184aab9c807104155c60a8820f066155be408881eaadb031c06e553baa7e086c1bf8197033654eaab5c19b06fd55a6401881d09ad525610d9494aacf05340a7802eaacb165c120556382a60602ab0c1512929557e26b94ef0279557637786f70db5556e3a9884aaab318c438555578b76108a2f6c5ed0e15092e2dd824aaaab070ca4955538e621dd2aa8c7c52a9f209426b553d82a254f2aa6c7e90ed5552e01f80b2aa93030411e55478b6e2074411945910a251cc2e8820f0b2e08f2aa2c5e30c25550e062826101b9550638994dcaa7f086c37686f10662068ca8b411984ca0462a9ec21b2a77545ca9cc6f9066154de2c582268d6f1adca9ac84d0f7d54ce4179531900e11d2a7fd4ff0ba154be2cb841aaa5b) (q (ReplayFast.packedGroup 6 0x37ac2f38d6b051637426b5c51f008a198430893e50d3635ac6fd4dc79d9e371c22f81791d213b3e117961e9bab03bc6ea4eaf8a3e01149ec4e958a3e583a6eac5e1087936ce69a874d1b663b4c14b8dd49d1b149c30a4db39a6a1d346d94e4f8e9a38c61488ed69c371dec3e98dc09c1309940ee4dc18a3e01141cd4db385220aa46e64d818cc21842435c7c710d535ae2bd88829a6b1d3469a8d6b1c36385c70982951b6520f6a45883d0fa60e5a6b5c74d1c26387c6bd8d6b1af636046e08e090536393a704c84906c20d7c060961f06a6382434d86d11c96145c712c57b0b4537060218d7b06c20d7c3e9829b1c9e38941a982351b8138963688dc1873e392a6d9ce372c7a393a6c0cd8102f238f26c0c45f1ad705cc6e04d359c2635ec69a8dc1051205cc70d473f8e7e1f5269ac28d1c251d363a68d351af6590c70f836106c60d941af827f29be0a040128dc109fa17a41168e4f1c1235ac6d9835302f208d46c08e3d0d52392a6d9ce4f1c62387c6e084590dfa1c2437a869b1b0205e49f48e3d0daa1014715848d182d360611a8e4b0af6203640688490b4535ae7278dc1055a386a6a2d3f303b934d63a68d350a36387a69ac74d06c20d8c7308e4e8e9b09b43a6851f0a3a598a3a6c74d0ee2351469a4d658af6167a6a2d6432c1e116423187fb1f5534f61ce94350b3d34d6b218de50ff6380422b960e901b1f4ca0f47fb86c20d8c7304791804a09fa3b8c36106c6537a3a6c26d06c20d8ca6f966306ab0abc6ec41f38ff6167a075c57b10e9001e6c09669000d0026046848d07d9001e07580070012144c0f983552d1a3b5a215c77d27b10d560f980eb1d36001c004851308120fd49ec8ef51dc21ddc2e48579288d07ce0758007008a00f476b840b1b1507c6a25859e81d703ac20581f1000e00242898d812ca607cc9ec83550eee3abca198e730af615e4746965d1ec10d56004853503e607c4003851327b21dec3ba87510e6250f407581f11b0e0fd4b248eb283e707cc6dc80eb03e2001c00485131d8a4f643bd875107ea3e4404680af01b20f3c6b541f3881203ae0f981f1000e002428981c71b02594c1aa842b00ee4f643b9877b0eea1f5c3a387d30e621d3469a8f331b325a9c1c385352d025a5c1d7807d0aba06dc08b872b01aa03ac0778769101a57ca215c1f1000e002428993d903e2001c00485130ef61f4c1cd8d4d07b23d120f9c1f1000e002428981f31d524f643bb9433082210aa0f9c1f1000e002428993d9000e0024289963883e3001c01b803d008a360414582990ee207c42058d4c83e307cc6c086f506c61c0c1b2806703e207e477f8f1909d613dc1e986710c251dc669e81f11b2110ae00380090a263d54a20857b0af25a52004c1f31b0200240f88f15000e0a2c778400983e6359400487710f223d3c3a687d50efa10ac0034791881600223b8c00703e65a2428c84171fa500260f980091fa61dc40f984092d111dc60f980091fa6001c6b2803727b207cc3bd87d30e9a10247a7474d800e00dc1cd400983e636cc0038d65006e00247c5808d2c8e001c28c842b806e4f62004c1f30012001c6d985191aca00dcb2e8e9527b2022c3b9877b0eee4ffc3a89433042e02bc2cf85a30b6e036438887910bb900262bd85791d2a59747c5400780123b3c0038d7b007e0f3c70f4009800e3b3c6a280331af5001e0038ecf2d421d32003c74d1b02383cb4d81f31c8a1724286836306ca019c0fc852f09ee594c7128ecf0012000400380431b82156c41b883d0e621f5c3e983af072e11b4a4e8e31085611443b88e3d0af2100c715569b9c9610447678e4b1af600fcb4d5529aa5200e40198d98aa53353401f8d3c9d9f54a4767874d8816387a39ac74d0e6a01f2b35c5350ab554a6b4e81f306ca0d7c7228d7b1c961434a948e090af608ec70785c917a6301c2cf82612d522122a94c1f31c8a59aca9456ab8166556ca05552983e639146c096531c4a597471585790a1a14d42ad95290b3d5aa63a89660ad4f353402d8f32ad3b3b3cb4dc4091c3d5a4e3c796838ea23962767d6831d9d59de132826715f93b3e1ca81f31b02594cb448e451c4a383c6a2853500b6216c3ea87cd0e921cc403e855b2d2617242088e4a83e736041b1836503e607f4b3b8ecf1c2e5a6c6e04ecfacee36041b1836503e607f4b34969d1ba20a5c767569d85465a72b52c5e7292d5a8e1b083652d1d59de1b18d8106ca150cb3b56a1808a00e46a2569f8bce1422b4ec28b2cd23732b4dc28d2cd2384ab4cd46107395a5e045808d2d2b3a24b2e8f38ad27383c06c8d7aad2300e41ce946100f95a3e12082370b1608b2b46d63927b15a2e17782f717b53bc6b348ef0ad135a2428985111c3d5a267a7851f1c8920263f78808ad0f045caef9411a82204dab42c26704ca314ab41c3d91c6d5a0602d807eacff13f4307567d8bce5272b3dc03f073659e6ac58e58acef07e4b3ac015004204320f8c1fb03e159ce3688614ac330d8c1af9618ace30a6476b566f8eea1cc4b15566d80b604bc03f566b8b92383ab2fd65f27b159a61b0836306ca599e140827f09ee599601081f8acc70d841b18f5b1cc23b5ab30c08b015d597e3bd87d310b559761b083652cb71654053822cacb3202c4185599ab321572b2bd54f0f591cee39d93d8acab0d8c1af8300aca7) (ReplayFast.packedGroup 6 0x149c0a38e2f0c2a18442f48ee305163c1c3308f84828f02ac0cf81a70da2060209ac0ab2a5d04ae02e840907960f3c1dc8f851f7e357c7b6850d006614d4095883b287a3afa095c74f2c91032e2468dd4818751046e540bf81ea0a12048c03d0a2650ea047c2cb0f0d017e72c958b073d017606580bf2d2a3e9402e96af08a237e47e396d51c9202fc7dc84cd0912198414e8f1680bb2cdc20180bf2d2a3e94266839d0faa1df47dc84890cc23c5c02e80e101ce03bc6fc8ef30bd20a14086804b1b6e39240ea829d1d2e0c74796405d9f720e743e58b43077e3dd405f84cd2d2a3e941c584cb00ba33ac4f78cfd01920e9c395805f01260254202405f8996133467e875d037634eca40871d1a0901767dc839d0f960efc7ba80bf2d2a3e9402e80910eba2d0c0dd80bf099a12243308f172d2a3e9469d84c100be123420f84d107b220746b4812b0e79017e3ae81bb0fea1f5c05f96951f4a0e2c69d84c11f1e5b0c74b81cb0192023c21d84e10baa17841d78ef30186177c02f876c818713342568d012ac20a1407a8b2e811f0e2c21784b680bb3ee43ae80bf099a12243308f1700ba37e409783d91ad1017605f96951f4a1334674875d022e3ee41ce87cb16860efc7ba81bb1a761304082808f00ba016c09a875f0e7a024624784011f8d023e082875d099a33a408b89d91f720e743e58b43037602fc24486612d2a3e941c58d3b09821cac0a380c3026a1d7c39e8091011e10162028f8e81871334674875d037634ec379819f2d22030ca40872128a232fa5a1c0bf099a1d7424486611e2e5a547d2838b035a1c042658d0319fe33b44f98431085e12dc7ba94b505be0b9c64644b789960e9c1d2872b0ede021c1f2857307e63e3a05fc0bf01973d4c1e58fb8817f3f6c06580bf0807011472440bf9fb62d0c05f4401892a05247c796c30802100c74b8fd70f1236da202d6c31d2d091e0dd871929ba0786a638648817f10146fc8fdb2d92176405f851b073a1f4440c87cb0fea4fcc3eb875d05ea1804b698fc7091a123c7c796c31d2e12dc3ae9603099a1d7438c81bb1a76130421d800d01d204dc3af87670e7a21a4324861d0c420ebc7ba94b51cee091c0f056d39fb605dc79682ab1c9110166fc8fdb2d92176405f851b073a1f4442087d50ea6181c2028fc72da63f5c35596d582ee3cb2b69c40d1f8d1016265848d0d523e3c7eb84050b120fcc6db808701655b267ed84cd09965b2205fcfdb099a132c05f96c99f4a0e4ca318ef32d365b22b68c11703761c4cb67d4f129b902fe7ed851b073a1f2c3fa85d9087a039c6fc80ed01c2003c3ae8437022e1f543a98d3b0de6130438084cb1a0633ac7dc81bb295219ac1718137021a1d7c05f873d1b6e031c05656cd8fc20e7a3fcc5790ff21cdc3f287d107da000c1cf56cb80d251a2b64c29b1bf15066a0c83ec8197118c22b80cb1bf134263548d08ad8f02ac0cf81a7020a05f2b62c51711055b0e2658595814e16541f956c181ea52962f4828496870abc72448dd88e211bc20f841d28b51d767dc88dd1f1e1d741df8f7491bb0fdc5a1475d8eba52947d296c31ea65b046db8b4311ba10347eb48dd811a00fc1c585170af20e6c3e587d3280e3c541f683a5085210bc46e876aad87101c5a154a5a94a1334b4d8df90bce3f6c225829b1de55b062078b4281975a6c7d240c98192032c39556bf9082181ab5ec8650c912d0e5a18fc709965af425684b116715af67e384cb169612bc59d56ad84ce5ab2b5dc31d06a52d0e7e384cb16862d345a984ab16815ace26684cb2cc52d0e5a196b2ad73013c08656b3833e069c79696b30302012c72482911de65ade07a810cad6b0dfc18256b39e5a37e41548e48968b17a430a4b439f8e132c1a88af315e212ac5764b2f965e37e2125c0cd04952cbe1518e488ebb1d745978fc7099a132c5a184ab16892cbe2548fb9081e36dc2668b45165e2d1c2da83d9147635a406c96a8ad6300fcb1b4b378a3e39223aec4cd166d042e3ae810aad5f118c22c8fdb2d2a3e92b56c71f0b6a06f4a80d50106e55aa638e84d52d4f53e42e956a18e3e0db2a80d5010f855976b2e8dacad3b0b2c180565dacba36dab4dc4cd09961122b4ac5e72949112607b8448acc70e4ca314e098ab6382403e565dacc614441cd87cd0e625974b44c4cd0c7612226d0cda1296a3612b31c0451afd597628884cd2c563684a5a93f11b09583e288960e8d731c4c35c56538d2e05741984d3d8af2145c69e5647839e0812b21c4c3096217fc2699639a98e1912b0ed5850ab557be16593d50505578e03081dca897512c14c829b1fe9512e7fd82af2021511e165825ca7cb0c74a484fef863a0b2c13f4fd3887600341d74fab8d16127a7c5c4f703ed3d8604680ae9e8b0e2c07680890e553c660a984a69e2b023478a43ad8a6a016c1d64f158af20faa77ac2cb03ed3bc629b95868f0314d42ae472f8f021cba770c2cb05053b4e31c95e29c0300f401b8fee9bf71e743c14d8b9b160a2c6c8963d1b5137c63c087749bcb0114af74dcd8e360dbc6d9c86b0c8935d61b0835f2c3935ae69a874d1ad63b5c14b8dd89ad736cc69a874d1ad6362c14b8d749b8f198483f4d6b9d2a35ac6e6845f02f23baa6b5ce951ad6371a6e8c5230bce19743094d6b852e35ac0bc8df09ad711742288e011bca)))) (q (q (ReplayFast.packedGroup 6 0x2b626585c9288216846178c290af612b4749401180ba00440618513007a103421a84310ef61f4c056840707363d62056c05d0a2600f421887750e621724b2780ad0ab510d6061803d00ba3adcb278431807a206a061c01101861034726442f8a220364ac740c38186004402e969b1c6610bc2e48e10885f165c05584cd099605dc1208c1b184610a46144403809252b408641d58a6e01640ee412b9ef252d473c411b8b1608aa076c5370a6a03a670394b51c5103560e0872106e65134a6b40c38022378c2038ddd007e0174288839b0f9e50cc2068dff0af2030a064c72b086a1dba008c0110156067c0d3817c8027373c14c8dc2802304ac2018011002603241e5969b0de61c0433484cb1f863e7422985de8193100c095801100265a6cb448fc30df61bcc2658f9d08a6123420486d51a123efa009c0130de61c0402ac3cb0cd1004e26684891f090046201812b00ba10bcb4d8011070a144401f801300aa3dfc7cc84510bb20e743e580ad0ede071c71740ad899a14dc29a8e6b296a3d9202ac03f00ba14441c2969b099a130404680e91a723eb4064845d10da01543e587d50f9a1f5c9f994070e921d4c39883ed07d602b424880d51ece52d4736853700b23bc40ee96050aba156c31085b7022a18fc3b240d58a6a016c20e80d5075d03a601f845100121f841ce40c9ad3603a2009c403025610bc008805d2d36004c7bf8fad011a0324074c3d91ab10326b4d80c901b23ae206ac55d00fe18f431f96592be5032622e803f0a2256341ce40558a22015406a401389c6100c095842f002200fc02e8511098211441ce87cb0faa1f5c3fa8753023634dc7cc86a51aae004c21e800f001a03a407680c90b7202b406b80d581aa5a4206bd5a5084502b601f80d7015903261d68530802734dc01f851108a20e743e687310f964fcc3eb84df099a1304340848f00260eb47b294b51cd6016477881dd2c0a1574b48855b0c4216dc08a863f01aa035ca2d40138d0200fc2888451073a1f2c3fa87d70faa13941c2869f0862004c064808b03a91a7e34f8531877e3d92009c4cd086214c40098f6500b252d473541d581560752352c3d9085d07562dc841b0b2e075234fc4e309be3f4a298c431074e1caa08dc403025610bc008803f00ba1444228839d0f961fd427184df011a123421b843d001a046c29883d91ae514c63e687310faa1d2401f85112916156c34f807f0e2e0bd4b43411b89c604ac201842f0022114401f805d0a220e743e587f5091a10f4076843702360034a03808d07d21f3439884df07b2522c288839d0fa220643ea87490c7e19042988601096514c626084cb2c0628f406381bf09ae01fc40e8d2d0e7910ae06395a280235a6c02e8f3d1ebe3d0c28785d908a614c41ec857d002210ac7114011891a0e2400487e70fd21cdc3b58011087915f626685370a6a3994a5a8f36885734cc02e863d0c7e00f422985d90a1e35442be842b0ff915f62be84c10afe20c44058825091a02342658437087a003408d80ed08ea1a7c26b88dd19e91a7e06b8735015914c67af969b1e86114c2ec805d0a1e34cc260876d1db603d471181c70a62137c2b985790b023d64745869f1072216234fc7050362181c35682a51e423c0418e823104fe511c113453188a612342ec850f071200243f387e910821cdc3b58607086e10f429885330a6a1a7c352811b2a651db614c8e22885f10bc7a4476589261244a2d444fa96a0f7a217c70102561bcc334840300ba144401f876d073a1f2c3ea87cd27e61d243988fc3089e190431f8f110eca14dc4ec8d5f00b23bc40ee8d5f007e017428880ab0ab601fcb488115036e04dc06c841b0b6e10ba4ecc0491c760a64b5b8ee88ecb133473794b513b1113e3b2844e93df133473794b51ed927661ef81fb29851db622e8fc28ecb00fc28884cb09c214dc29a875d08ba0e746838d0d0fa212b4b5f475d899a39f4a5a8f7a889f113c7e145df891a341a227c03f0a221bec37984cb08ba0e743e587d11082113c6838d0d095a181c68a85d50bb6176436c8349017e3b92227c45d0a220e1426684cb0726518c07b844f0baa13f427786070d361aa435685df038e0a643b78ef71dc63b542c08e85046216c22efc511070a38bc7268e151c3a07343b785810b6208c470544038256100a217c7650b2e4f9a201c403007e00cc7a683cf1ac5100e7e8805d0156100c20d83cb1f65100e20184091e99100eb4d8fa10a1e3e240468457085d04d673894b51ee104ae02e812b026a3d34288803f07361f543be93d91c8104d609a808d0806177c2288f4907b23544019808d016611443a58751280e1dec00484db27b2388a2efd6951e8614442c1c03f016612d63a99588880704d404696950806123425a44b78b1616c2201c135011a5a5420184b59e86144401f842f873a107e3ea84058ea602ca201c0ab083604d40cf81a70806060426584cd19fa27bc6758527011a0e243688e230c2a00f427b85e91db6032c07787fd0026014c1d394691e6d100e2658ceb1a0602ac20d85270b2e04d404685f7033e069c2608511007e0e743e587d50fa2501c3fa87531032002406584e30afe10f407480ed096a02b40c0869b0e26031c0df83350d66185443c85e91a620652200c71d29fd051ea7c85d0826b04d40a38f9483ab108c3f88582828f) (ReplayFast.packedGroup 6 0x36760a984410976128a6c2c58d07e535e62c285210a1135be25d844c9ad301b40d94d5f83d20b7a6acc45d08c6460a6abc53703b9354e6a98299052e45aa6a9d137055e4bea6a8cd51262a0abc89d4d5185320a5c8c54d4ba6d60a649774d418bda0a1269dc1b9026d238e0e7838f0a9a5152470c8e111c6142269cc26f056534de13280c527de1352699c0c70b6a1092698c09d045534b637886f90da933a63918668985316d4b54485990de55bc268475d84ce29aa2dcc7192bbd15ce41487c72885096e38c81bb2ad257ca04fc2af05363852048c091013e096c6d684070aa25b1c008425b8816027e048812b070e03b42a888590a22096c00884c10b725a6c3ae8dad1c763efc7ce8ee9038e01142f094a10ae615e404f8f848ebb154412d84c1012204ac1d180f507be1c26024810c84b7024412d857d9dd20a5c71d425b8e1215f442c875d012204ac2888043073a1f343988e3b05463c4412d863b2c5515f6048812b074615f259bc5e91dc121667a480918aa202441e588591eb216e41e5809110b23d642938e2305523c8436882a3052e3c0476d8661165f17a4307485981220f2c71180ed07b235444ec8eac8d3f0a7c70e409181221a7c59783d910b12cbe288855100722cbc008965f1afd2cbe01c812b0a221d74b4c966c90b315446a08d4905460042048c69f0a22154442c80450c7e364c008875d01220e7242cc63f1c311a7e42c869f00861d74b4a8b2f0a220e743e6873101da50f42088fa8965f5a5475c469f8aa21304b4d869f1c65216631f88589107220c70a82a91da9220e14b82931c39216609588590a2203b44418e19072e1f543e687490e62157417a83d91a9200e4b4048838a2203b4022839d0f9a1cc4b44855c90b315443ae8451098221640ba8f13053a05cc795485982ea3902384c551060739bc18180110982361470387091cfa0aac4414709835a1c0431f8e5f05be0a2c69943039cde0c0c73e8e07054618fc72f4303855e381a12dc6f3033e019c0fd82cb1dea0c0c27b828106fe0b2c38481b104b51d763ae8b2f10b20aa41518b371e0218fc7a44b37ad2a117c22c8f9d1f423c946e38f0a90b32cbc3ae8859055e3d7a42ccb2f0eba041426684cb08c652ec1c9946310b12cbe3ae8b2f1c46118c7294b2f965e5a547194b2f8eba1164711475d880e0f2c3ae49ef9ca6216614b8efa8ffb0eb43ee877a8ebb1d74b4a8fb308c23f0a3aecfb308aa3e72095c12b01d115f62a883de81d31334074412b8afa2cbc076855110b21ff43ae89d902560abc2dc49d9806e144ca1e883f0efa206a095c4cd02551ff63fe8859899a3ac4a5a8e568ffb15444f7857d09822cdc00887fd10b216e426689d9296a2d0e20583de93b315441038e790b922eaa42cc63f13b221624f7c2a310b218fc4f749d9853a276259bc55100221ff426084cd2d362cdc5a194b518523cdc228840f1ee130a62a8801108161ff25a1c55109825a6c59b80110ffa2d0c7328451081e39c25a1ce67077627ba2bec3d913dd096e18e825a81db154429785370a6a15f459796cb1852004426087fd01da33a45a182911a5933a629785370a6a15f459796cb185233a4698885899d35b2c6744c298a6e14d42be8b2f0a5e399c076829705462d0c61488589a2b00841414d0981ea1e222bec5350a6e15442be875d1a12004426087fd01da0aac4ecc17313b23c8a684c5350a6e15f4684875c968713345a1457d8a6a14dc4f7863f0a6a14dc0d684cd0e02154442c8d150eba15f426080ed051634c4a5a82df1a671e1c72d457d8a6a14dc42c812f0a6a14dc68a875d13de0f2c2be803909b25a5459b84590217039c085839c9a6314d429b8551002213043fe80ed053a34b60b98f229a2b0a940764d09855e03b2683c661091133a67338c2983f6019c77a4b439dbe52d472d4b37899a39b4a5a8f66965f13346a994b51a95276626694b5110705cc7314859899a3c14a5a8e5e8ffb13346d047e7a7e61d023c4c04b021903b626680ec8edb072c12288528ecb027411446a58a4e59ca34fd69b0c7e3c2c14e81731e4916e60088409082216e231fc6612951177e2ef828b053a3b522efcefd05223b422dcd65d1b3914c61658280813f132c04f83f28983370c0088d7900ba13042058ddc8983144c20fc0452d19030e178813729fa0dba056cf95091a3ea2008c01107f202b46e180c3015a0044b618e0b07ee390420f83f51c45107e0458385007e5a6c7198451083e51da21ad58529151016354860681873934056c01100ba030c20280ad1bfe130421a969b1f51130626685370a6a04aa21ac4cb038e144c26084350ae60fcc272c025002e0432260c03d0a261dcc9ec443587164ffc3b794850bc217641858ef72d823f7a056c0ad086a372a247c059108d10d62028011015a017421a969b1d7110d60e38513007a13341c5848f1d6252d472b853727b21dcc3bd83f52c6e10d2247c38b0af614d41fa83f71d5a3b04441839b08a21aa43e587891d9a1dbc18596c10bc23a7221ac57b27fe1dbc6e285e10bb20c2c76d96c11ebd101600896c3015a3a0a061c03d00ba144c20287d50736030a202c4cb002216241f98087007a1012061c01107fe3ab4056c01107f20044b6180ab04760174218877728661dec3a8803d0a260fdc0568e992cc203646b783d91f7d)) (q (ReplayFast.packedGroup 6 0x306a7dfc1b91ef230ba7dcc2f515e93e96532826717fd3e56a6b944d0f913de639095510f9120d641a807c9ecf016c7ca442f811610ba79bcc091e47099c5374ef7ab6e29ba772c367066a0d3c54aca9518711cfe60f860118391a9e353826504c62982353cbc904ce296a25ac60316c502d6378873f0d4e02d41bd86f9096a301c77b836923be148c36b8ee523c53bde378837b180e1be48f885230dae30dc5b5856b1ece30d225ac6f1016a0dec3c184b483c3078426b4ef5824e39560f182de8f0715b47cc44b5896a1bc405a837b0df2477c1b4878318161b5c3058c0905ea2ba23c1d1df06d21bc41bd84ed0a1613ac3579223080e103c8fe90af16be08143c182430b811e0e5e48251234e396cb58878e896b02d48f8856d0de20dec7cc40b58de23e9405a8ef70a463de48f840b58de2538c3c18fa5096a148c29591fd1dea42bc01f80b51caa07ec1e19197240e018429d84bf1816098c13383f703ba48443c28edb8ea23d8272ac52b0a4647f4857803f23e213bc276901f040e036476f85311db6473c8d3966128fe395277ac40f1f4a12d405ac6f90de21b6c05a47839f4a12d4291852b23fa1be43788b6f0db6103c857803f07ee3c8c90844b58d363bd425a82ff0c2112d677a852323e21abc911852b23fa142c25a81fb0786465c903840f215e14ec0308f3714c2098c0ee80b10e9e1e0a79bc03f0a7601841328f36896b148c8f886af244614ac8fe850b203e00e420783f7215e484406c84b51ec13bd629191f10d5e488c20790af1dea407c7d4c3d924393e9637c86f10dae3e947d48fbf1f7230da7dfc6f90de21b5c7d28fa905c6172c7df82ff06fe0be40da8fb9187230cc5f58fd309ad3ee63558fb89f7f1be437886d71f4a3efc3558fc69faf18843244fd390421884b5e4fc78df21bc436b80b59ea6302a058c0b5000602c27dfcfa91f7315b49154fa996de1abc35592272456103c1ed90b31dea408a7d2c6f90de21b5c8f88fa523e93e5601c8f949f4b15b45b786a923de103c85183db1dea40527ccca4704ce2d7a7cac07d1f1f518442d4f13a98e135a353c73f0d4e148c91446a78e7e1a9c2b692288d4f1be437886d70e7e47cc91686a71e253dfe19e8b6e8d4f47cc2d98b6f16d2291c35386ad09aa3d9641188510b991cfe39f8f7f1ec93e1617982f116a93dfe2e486f106f6301c7ba91d51ef30cf43b68c369eeb0bc457a4f6d84c22f4a7b3c60105e64c827b2c6f10e7e0dec2a891f323c20da45af820d1eb30f6490f4f5384ce29c2782c2510b812fee782833d066e2fea782cbed0676302a76fc4ef09da13ac37c8edf05960a0c010815503f209441984845908a2fda779c6050c0630e2422c3371ded1db637c86f1097e1b6a39fcebf108a1db439f85c91de63c1428586f90de21b6c61b86ab0d5e42b491391950a5614dc8fd803f1e8758741cd4ef39de63c1625f8f169de713bc27686f90de21b6c7828edf0596185c0c1473f8eda154428590b10e7e0fdc203921323fe023401f8f2d2332081c29b83c3241201841cd87cb0faa1f349f987530e62355c77980ae8e7f1db442290b10aa21be437886db244a3d0c8cc8207074242c4276850b09d647fc01f85c10786090c90480610e7e355a7a1c1fb2042036401980b50ea61f5473191ff0a5648b43568a709adf03dc6b7476d908a13b437c86f1081e102c1fd86db0eda17247828c3706161abc8fd920f0af239cc421884927fe4fcc3e994751cc6469480e809d03f608a48ca82431aae0f0c03092048edb1be4378840f0db60fec20585510a5a47fc9098f2d2332081c3b688371e860f0c9044f43ac563cf631d86108edb13b49ff93f30eda46a404e82290486355c1e1806124113cb627684eb03f6408473187cb27fe1704121825110a646a2422c5510df21bc442291f30b92428c7969191040e3cf48f2852b080e1b5c8fa91ef0d5230da79ec03f0a6e13b428584eb0b820f0c12191e700c23cde0ee873f8e7e0e6a796c1fb202a036453648458a16102c1fd91f30b9247948f485791ce6212442287d30e62398c80a81fb23223cae29b855a9dc713b42758ee29e4715e4b624f21a99a2d7a77ac0d9148d3afe3788ebe9a2b0b2c68a8ef49e2f1bc4789cc371e0a0cf46418c069e0f21843224f05986e2fdc19c8ef7a9c6301a704c0590f961f543e693f30e921cc47044ef384ca156a772c6ab186d3b8e12881f5003e08a276fc6f9065a0cbc12880a504513b6e12882269d7f5334a718b5e885f00fc2174eb9ac16566a75bd4872c0d3ac60dd955e910b140c44243b58c620ed26c5c74d1b1521662558858880b14542024ead807e0e6a74ec70f2c853a66286943c9d2f12b4af04cb98e2632e26bcc53d1af134de0df8d369d1700f49ec4e858a2253aa741c03f073939f628b940a9cf3099cada4e77868a54f2738c1bd2a8539be0df94b689a7130c2694d5f8246357a736c037103538060228e009cd718c4b044347868e5252733c4bb2b9921b61c2886c90a7072c42947c98e421f22732c4cb27d1398e288885a9cbf17245b54e5b8116395e2bd82169c93146c1ce43b58a0a140c092802f076a120a708c6392b7d14fe29e853f0e15381e0e195f69bff18841634df9813a026436f4de3a9ba2b042124dcba76659ac9c94db782a6128a6cec68f1b3936860d0819902f9) (q (ReplayFast.packedGroup 6 0x2daa989c03d262659829f4c03d01624c4e73493d8a017402c14b9048a3134c4c14b91889c87199c7215009a896403414b904a827b04f480450d388524e92823c04127b101569f780549d7f17dc65c8c1a827b0a5c8234139827a061c09c405580aa3c845b5947116de1bc46418b5d0cf6291ca7183352825015679086f100aa51ba54ac29921a501565b58ebf1e420d041a78375066a2d845b78b5d0e2250f40bb816116d219ec5658a4706ce015454a860127d150f67908ebf069e2dbc5658a4706820dd419a836709de50f454a8601288e42648c680d90b9240341ed918aa88f2b2ca20c10916c550f65ae82fb16b60a045b1826f0c0a042489f53efa7de2daaa1dc8710d654fbe9f78ebf1e42291c19a834f06822dbc5ae867b282717dc5b18cdf16d14fbe5b58ebf02f205947908341069e0cd45238b6116de2d74388867b00aa2db43008acb16d24fa60db86f90b66326cad983e1095a12945b340558ad201529b5d3ef16d5488e000839aa41f0b9c5c0520ba3860a6c8814a8b95160bd41748a3295172a2c1738a42a40f0bd45df5205964e0bd467151d185ea2bf28e4c3750e0e1c14a59808501c6519a8d3c1b92a4144269059109053647228d2c065090946760dd8e96a33312e436a519582ba0cca039c07303e945ae3308308a15f01bca1d501f8df21c1437886ff0b4a4efa7ccc1e306093d66067916a9e5b512c8114ee399923ea46854c978c0604248c04733822e045464b45fb8c0258e426b414b8c423a72071c1a3240a095a04ac6010e1e031c26481b70c8a21a443087670fe20654b0a882d026e04ec21180e3012a19e4083807902961cca292c1bb0c42045438c84d710420ade3b187ab10ca37fc09b829b0c890ac60dd8fda83ab45846ac918a828b042430182b6816b02d419a86f103aa05145b5856d040a29b457a82b128de301a158c1b704c22f4c0f18be705d60ac461a871b26d62552158c6f10dfe17ec335414583aa02d4171814500ee149415882f905fe2bd45f38c35022a3b8c7e381389dc718843af87670f5221a4163826f17ee0d0c61b877f8e1e180432242b183f6080403b82e3066a142c37f8c071dc630d438d8a6d15ea06f41b787c10ec61e9418282b9056248748c9813b0a6e044c2ad877f03bd0ac603b83d3027614b408785f705c209b41584ee380ee0b8c17e8be715ea04540dc813b0ec61f043e48c2e9caf188408a945a9c871984296478380ce0194170414583aa02d43c181450ada2daa0a2c37506ce2dac17c82ff040e2bd45f38c3503ae0b240a287ac9c6b1c646fdc1bb09ad05165f3811506b613bc27587070e0a29b40db814517a607e4062806f00d606cc09f8165032a35f406c8d46828b2f9c1ad86f904860954128826b182246543cc84c9018e4ffc0ca813f06662fdc137814523a2395c8ce40558de21bfc02a852c8f0714942b680b503aa1494103878309da13ac18281e30b811e0e19a8c0705c62bd41d285fb8bee182c61b8c1b2ba604243e087a5056d14960ea8b6a874b0e8429641d583aa17ec3c1856d0de251440cc85fb0a4a148c2a8850b0b661bfc565856916da1e1438b91e107ae0f0424183a48f0707543c185fa91ef0bd41798ae891e70bc45af442f885e487a3c2cacb05ea2db22fdc5fb0de251ba2fdd20f1f32081435390a303c60b9c1788bda83ab02d40ea8f2c896b0a6c8e841d583aa12d42b4856d16da1c5c29285230aa20b8c28585b315960c1c1eb83c11c220e9647988f7148e2d945b081b7098e187ca098e35244247e4901864900f6180c2fd83a510c20e7441687cb0aee1dba25ac523245a15a42b684b516d907567ac81d4885f172490e41d589da13ac2e081d505fe081c128842f0b92469c2bd901f243a0f2c29693e90c2107560ea85cb89da13ac2e041d586ea0d9c2d982431c8607542e4901f0b920dd41b384ed0b96291c8d380d9215e0d0469841d58a1648a481091990a6e075402c8acb1bf61e1406c807b0fa642c40b991a5222247fc084839c9c8716cc771943d0b92407c8d385cb8af6072c2e4921d0b92390c72385cb05c60cd428583bf0796481c29691fd27d20e1c2fb866120fe2a545b792230c961a84430885b105a1f4c30d861d0ed550f68108a4701b242c490f86f90e0a1bc437f83cb0a5a198418382d102ca4efa1cfd435073d1e2e3c581dca1b31e143ee90d89bf707746fd8268a8770b440fb53ef948e09945ac4f2d9e5a02d29f4c69b245247f48d4c0392d893ea60e08f789e5b3e6479682011eb33d642e48fa89e5b3e642b686a704863e6410382511e5a172480f91a70af6142c1d091fd00720e6cb6287cb0d364ffc1a9830b04293cb63538f99085f081c1289229204246a41d091ff1e5a484c1fd842f21614f9e517826515c54ece5e2826514b94e4e574826315c54daeb08836ea5df302413182eb17aa078c5f4522585da2b92907d1e10b92477a904c035202d481619180a52a4d479e191822aa34b0f2c90f519783723de28cac7070e0a0a0c140831f01f206ca8b5c09d04ad44de0848fa4a1472ba41338a2e9fbf042409b4fdb89ae0424a784fd396be098c5ac495583ae078caf349518e360d5c2e4895112aa16cc13081bd17a60dbc0f187c50f7a30445f387f1099218844168577018e172421285351d3220dc41d876f286619dc2ce4fc78212) (ReplayFast.packedGroup 6 0x2db438b80fb07be0e8c6a881051f7e2da426b8767103a063c3f5842516c103ee27783bf01f53efe0dd81b714a51d9e09b87630ece20848128bbc81f71c1c38286ff0912049c769844d01f6040412a82e09e5b015437880db06fe5144ad083810a4e47241ec804916da354664b8b628f3f35447df879f245525468048f2c8ecf180438787610ece2134434893b8d661b943224937958234ca3cfc29b055e473a3aec60118651cce37886ff05fe19aa2ceca6b04ca2f422add0d92895036e06d8f2082271c4c25894dc820f10a423940db81b6167402a85210a4e301c57a8077185e1bc437f8721020e30d433582fd0cd2121c17187332a55041e39082f71f8e3ac206dcf210b3a01dc02a85210a4e165c37885b30dfe172c85180db04ce1c7c3ae81070cd60b8c532811182123ac2083d0a30372099c03b8f370ab657a4aeb9025287a063c08b881d14ce1fac21283a307b2384206dd0a30b9601dc37885b30dfe301438e80db1e6e19ac17e82e312a1036e53080c7037e1c7449d89370d4e57a43cf9025193650f42a9881d1046078c3f593ed040a34cc06d82e3011a575c75881170222044c083952ca16b0454a95455b85c6156c102459d8b3a3c825dace97176942260d082e0a0eb04546ff5073894a127c0ab9496a0571c648135029a9fa34ea431c84d10c5409e0dd8edea04b1c7426b4ff18e3a133a7dfcd51221d354e6a991088b3b01542908207041a0b8c7f88c0715ea16747df4ff19b960154290820703c6094410682e3287a428c08a8ff104ce1c7c0dc8a65021234ec3b1882109ae29aa7f8c11506b6172c26481d70df2298406381b71f4a042409b875f0f521cf4161813f04da09bc1998bec9fcb180c3224f6d840e078c182820c9ecb16ac61b4edfacae0b226e5c6a714da35167b68c06906b20d4b3549d9a7c604a24a8ceb12a5604540848c78908b188417786488f3f1c747b284d68f37090c0fc47998e2a469a3a1c0fd0365156e2ad939315ee078c912459d866a1bc476f88448ab70bdc97742c58a760ec20f9c15d02aa113205ac0371cda016c3a1405580aa02d40f9879914da0b1457a81b700ee15b427684eb0de21bfc2e08c1104861e6c1ec855b040a19c40f18c3517ce57a4617455b818e01dc2b6850b0b660b8c0fd8d450b3a036c74587770eea50cc398855a8b3b1d549f687eb0f86108c21285792cd620fc41d879f286609acb0b859c8f3715b428583c307b20f3c3cd93d90eea1cc46e5479b808a00f487542c58a1602d402a81f30f3215b4536820703ae083417184ed09d61704608825103c62f9c16282430f363a2c06c87730eee1dd49ff94330e62396c814855b8ab6214e26f859e8f3702d402a81f30f32142c2b6820d040e075c27684eb0b82090c0f1879b180e29b41718c1104a22f9c16294611fca42dc73689d90eee1dd426f94330e6216742b0869b1e2e25423cdc2e306ce0bfc81542c5818e090c2d9879b27b21dcc3bb877527fe1e74398826b058a036484490250ab6022c26f8216858b0d6c26490b921f6214c2ad85610846137c299871b0fda1fbc10a87ab0dd60c441624df1824e0b7a3ccc56d09da142c27585c104861e647f885c91a8a09446f88e8b0ee61dec9ff87d31cb6518a6f8c3cf083e43a26a2c50b1a8a3a2c3b993f307860f3c20f924d28964da26a2c50b216a0f0c1e790ef1a8a37c4a254ff18f32142c7f8803d27b21dec3e983d9079e0e6c9c0479989da13ac3cc85c09fe30f6487a4d45a7b23a2c02290e894c735143b94799848615b410382510f311e6e01b803d1fe11e6628583a1083e38049ec87730ef64ffc3e987990b92518c72d90e88f3349b4875907501b24c4a2e5cbfd04ce298a0f9c055016a07cc81390730b9615b41b3850b0de2090c13583a10f321e7c3cd841f27e620fc425877527b20004020924f27fa167c26f855b03ba49ac128924ca49f4e2c8b1940502e6493c0fd837aa0e715b41b3850b09d6083410382e305f20bfc0eb907303f2090c815caf514da2f9c61a826b036e0b2408a879b0f5a1dd43b393d9006e0104099502780aa02d40f990270ada13ac106820705f241cc81581f8a0e71c1c38286f100d601bca7181c3286140ae285824304a20e84815841f0b9241cc935502b8a160e849b9841f24d94096815825120494dc637c86f124e70d2436d476d85ce2a0a0f9c055015602d40f98077204e301c5368af5037a304406380db27da1f0c61782f12ba61f2461b83350ed9409e81385c9079e0f642b6850b083e4dfa813c50b0742107c1ec938083e701542b680b5040e4dc46038a6d04c22f4c128927328c207ca78bc3351e2d07ce28583a107f6409c9ec877b0eee1f4ca198dc103e5409e01b8045204d51a6b1a8776a8c3142c9fec57b0b3e210c42593ff0efa4ff49ec5273a4e629b4603826126e54dc62b682070a161a9c12894610b924dc4814803727b21dec3e99463874237049355371a8c217242b686a7048641ce28583a107f64dc49ec8037008a41ca9b8c7730ef64ffc3e988531b824dc2a30c56d0d4e081c128946124e749cc8158e6d0ef61f4c1d08dc124d95186353824326e7142c1d083fb26e64f64022803720e94dce3b9877b27fe1f4c4298dc126e5512e29d95e2a88f1d74602543d97b6099c52e5413a2fa0a5c98553ef8f361dd49ec4fd39fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x180c7b2489983c6049ca0d85cb8be60b822bfc1e3092f0bf41014095812a511c04a90a3012a125c2e5857e8baf0b9c5ed457f8afe5774a1e82e70376409441087ab0e3a53bc2eb82671f52299c14995a68b9702542e584968e830e4c1c7847c8baf04245ff45cb8afe06ec38e8ab9287a192c08a82e3226e53ba2bfcab903c60bf42b78204892f15fc24b95dd012a175c0dd871d29de172c24b80950bae1494a1e457f8b66090c04a849708da15fa2ebd68b1cf5172e0848c1c8aff3cdca1e82ef03761c742618f370b9650f431095e906b60454812902729de208440e81c90ab6016401a88650fd620b4699842100fa3f5c32285d70afe22643a085550aa61dba24bcab903c6025437f84971be23cdc47b8948892f02541718497129306ec38e8f371292099c7d48edf14cd25260dd90251042219438e8c0104b63e9224bcab905c6078c2de85bf00aa1bfc093849705c124de0e983930be6142224bc1bb0b96409440e87eb092e29847e38fa904f20cdc52f449783a6099c699893d074614242f98ed2812b2ae409f809486272ae409fc1c32bd902561898ab90fde04fc5798c0f17ca30c450995dd14d62bcc2d9862106b625244a6809528e230ca09fc31315721fbc2d984c30e3a24dc6128af718262fa408b81bb06b6189c26b8821103a201c4168473084e29bc26186f90b66031c64d873d07c2125c09f84a7185524de38e831315721fbc49b84c30df216cc5758ae5145e2bbc1ad811d0c4206fc06384d71936208440e83e1100e20b439e8473092e04fc21384a715e124de18986f128de2ae43f786f105c6149438e81bb2bba53bc26b882110ca2f8430f95df0c920ab42e48bd88fdf0be4ad087ed83c6209a189cab906260bfc325c6f10dfe121c2b7867086270c4c37f8ab91dea2bdc6188be90e3a045417382b118390c4e31d8ab90dfe3bd4772864b15e6303c5f28a1314d6188408a835b09921c5c37885b3018e06dc69987ed0fe61fbc3d587690dd637fc1898c8317e9192e7728ab90dfe3bd45ee8aeb15da28bc49b864a97bb1c5c0dd84d71042207443287eb17ba3f941779373a04e57a4ac18fd69fcb2f74171852497bb29746998bdc9dcb1c5c55c86ff1dea11b4121855b1dca2bcc5f28a130c420b2460c87a910c23f92772c46d0486156c37f8ab91dea1bc4a37871705c63b945728aed0c42192c30196389dcb1c5c81381bb17be2ed4301882110ca070c32385c91dc94da646488cb0a11253e4a5894f0a113bd617c8ef4a5df0bb47eb4ab995723c82936c2ad244149ae14d91ca9dbf2ed44108865022e577c15694ee84b7045c12d95df08b653ba370c1250905192e8128ff1037612c4a388af88c8f192c370864695732b2c5b485bf00aa2d8c55c857103763b7c3788b6b16c2291c812881d0fd634cc1d1926d16ca045c935946ea4db1bc437f848708fa120c2f3810f0cda49ae171926a9dbf015476f4fc79136225c2844edf91ea23e4a434ab9a8e22b2c5b48b6300aa1bc437f8ab91dbe19a433882e305f618542f38fc70902043c935c1bb16d61c747ed4edf95963b7c5b68acb03762d945b7861f0f0a3a7276fcb6d04863b7a55cd26b090e2b2c5b48b63037616f42df80550df21bc42d988f516d62d8452388f916de1c748128c9b0a12207c1f0884d157217dc33085e706f6514419a81972baa129c5b3526b95962da45b1824309122db476fc1bb176a20743f5882110021c642368b6b16c2291c5b78d33096217fc1d1855b1dbe2d6c7698427021211a255cc6f10dfe2ae433582e31f8f2dac7e38acaa49f054c226524d81a606ca8d3c6010e32469a912c4b9094940263109008a393180c3008baea34f133c410881f10ca213432286e5291d465e1a486d6a213028411444d18376045426850fb8cf60c5287ac865109a24ea877c2f7232d24ee300893aa1d70cf47ca50e983763a742ff86e5197142e60a984bb094912f625e9510a16f1b94358486390c61912804d6151e0d3d96a0886449e5b0b8c1064bb58e32135a50bc821100211a2268d4f109a11ae609382e081f755e435c405581f6015457a40db823a11ca02ac0db142e03ec02a85270a421ccc57b8717145e09945718f2d15ca188457584c90b2e2ed42d58af8976b1bc42d9860129c6320c19a90b915cd285e07d8aca942730c41778be48ebb0b9c29240fb81f61d745da8c9900aa149c29080db17721ccc692862105ce04541ad8abf19ee285c50985b30b5602546934bb580aa03ec3ae81bb17ce04541738c1b021253bc3898f648ebb42dc37880db176a0dfc19a80550a4e1484804873301f6165c2d98c3117ca303c38b86210992320ca388bf50eba30cc85cc67b2c2a50ea85bc6f100aa165c06d80fb0a4e14848048733176a3b9638e837f066a51441718ee517b306ec29284d7103e2134641947117b22fac300867b0d65402607d80db00aa148429386f10dfe2ed4a2882e3060e19a42438fc79f7e51045b4871d09ae20843b181371707045408b8b8281f713b427585c1176a03ea796c2f91aa3078c1024bb58386036a55cc6f10dfe1d9e17d866a81f71bc406d837f066a568402a85970df20fe420685ab2a2203ec3b381b717722ed45e04767957e2b1c8ce8ab881f73cb437c8055081a16ac37880db06fe0fe4a88833528a20b8cad083810a52148429385970b66) (ReplayFast.packedGroup 6 0x52069548a83237151fe38f85d0a81b50348934641a5164b1c32092caa8c30704a23c72109ae5134a8345cf8e3e173a609d4c91826526aa20c38f071a0f7a9e0c21b02a20d1419850e98a8a170283ac7a51a713e9682e80d921bd17ee38c85fa9e271c6478985b89bff37fc6f1c18b062d315611d831d04812ed6a4082671bc52ca62ff84b12b6521ae300886b2ba52b9ea68948e939312144e4486b90d6191a563c86b0efd2a660e8823683bf01840ef46a7acb608ea13bc095153a1bc404a8e0714622a645208abf0d4e52045948277158e43a4a3f4ac7867a511a13bc6f1012a381c5188a99157e2904a4a86a71652149453993d30df205441a295cf065e074413b8279158e060c0868049048235e4931820c958f1bc404a8e0714622a6455f8a41292a1a9ca408b29068a180438c81b709525374410881f10ca21343bf86e52aca1ac2353c1b70de2381c1338de3176a208440f8865109a0bd435396849533025454c8a9d86a21be437884bf28812a66a4a86f1012a381c5208a9f157e1bc47038ac514622a74563833515312a7654e8edf15592b1e3788e0714622b9c5398ac518aa2b1c19d8a99a1d22a6262ac6f11c0e4f4c37c81512b9e088419781d10b1e09dc13c82410b5a14249e08fa495cf1bc47038ac518aa1be43108ae70efe21843d4946120e92b1e9e68a8c94e72b1c53950b7a16e1dfaa4fc20d05a2081aa4ac0c101295216b42947fa8fe3322a40cde304c231d2a3fc26118c551de8a092d9052e4752a31c1c109ad5186136826f151a05441a2832e958b2b14550540587b25012a23c33b194130ee42686b0958f30ec1338ac6a88316bc36d543d881e1b6a9f3c7070e0a4f9ca7281f8a8770bd451841e18e3207829e1c10108992a7e9e18a9f05ea28da9e1c2f105e6290a61dcc3b19011a76416869d0c85378e672826518bd2a269938a838a3e107a162c061058929ce5418a73151130ee1328c3a98d31c4c6f14c558e361c5c54e48bb9176098c4544ac784c2310a539c26314e52b165408263158d2a6654b826314f129ee62a8a9914f52afe5628abe98ab3154132826119a1078630f81e0958b2b14133944098ab31541338c68957f50f455f4ab594f22a5c1318aac95332a641318ab4958b33741308c6c948329045628ce304c231ca562d3c3293d2906a1d8ac48e771cec03f4a31948259dc51b8263146151061328c5894832c9c5208261160550f653e8263153550ee9e18a9e8e871c1c38280f90e8512d625a9110a86317a414154138e321c6c66e5411853244f2594cb292409501699f85c926794ff629a8e98a61b10bc4a6829726192ca61798b289ecf145c7b353e780de3ee29d9d41324394e4e9c1829925e14c3698585c926194dce2c7822ca4c74f6c1034b2985e22d54594826316091e8e3d187bea26f357c44246e18e821b82875c23b04820d14116502783a208ea804d4830a8a0f7a7f2d23d048a498a7dcc7070df21c143788fb88137026c04c81b2863f03f418f827e9faf09bcad34fc7814a06ca7dcd4a303f13e9629e8547040d3de60fc82049ecb049c49b82e09e6f068c1994f17822e187c77bc2f5129135162ff8e7a99b31e8c69c4ab985de2ae215bc1150c420ada189c1d1039e074c66c42c98fe21f1204ac313059202549b58a6d027e351277ac4410be93b960df84d69dbf12c48754e7b822a18847b24db38c1e4f22612c2dd05b6048c0fa4c1382b208a25f0c71317c11d7e3af813697bb1be437f827917ba0b82573c2f72ba618046d94ab983762ed4a638ab885930c4c53682c915cd30465e3833717912b9e04a83131a8904ce03b813295731c649b94197832e0dfa164c6f128e2538c641833505922ae457b42c98de2070ca2894e3066a320ca3883130b6630bc1648a2f15da2be457381bf096219ec30195b285931c6417182c905f22d8c8748b6e97f30efc2424be18376042425896ce97bb06841994bd983763a72577c4ad2b652bae2c285b0957330c460e8c3917f2181433d8cb8859306ec55c8c1f05922faa55cc4c30c0243a45ef900917e10b2608a82c892ab073c0e982da9133531c3234733877e506a353c71d0bfe12c412d86470dca1724358464b84ca2f1a189c0950d4e4dac18982ff0dfe1bc42b786710ab70f64106446d89ee13f42e04313812a4f9c04a8ef708da167438b81bb0ab60c4c9d9455b812a1bc49b586a705f251ba236cbcb04ca2992189c11505de0b26310894884b71c3c2ff8644812b025457a82c900aa2ae404a825b185e306c2368055012a254c4ab948715721bc437f856f0cd218241898c3688db025461782c900aa2ae412d8a6d037e254c4ab94870de21bfc2b7864b0cd20b8c17f86091e2e3de460342c9812a2bd402a8ab9012a096c5368c2f037e306c4a98957290e1bc437f82c91846045c2b78109062630dc30487330cd6301c171872129dd0c4e0848095184612c4b68831305e2301a164c05515720254243825b985e306c4a98957290e0b2457a8c1114da031c2d98c35037e1c6426b881d0fd6109441088650dfe11b46118fb904b511b661a8719048611b444c8be70ab6409a164cc11185e29b406385b3186a06fc38c84d7103a1fac21288210f56254c4ab94870dfe2bd41d18c3504862554244846d0ab60b245f385cb824e172c769494da2fe17248be49498212)) (q (ReplayFast.packedGroup 6 0xd8c13f4d759c3e0cd410782370f1702ac72743559d52001c78e8db11d1220d43c58d4d00b20d5411a8d992a525b7c70f478b9d523c746d8883506c60d941af8d750f162d645e48bc504023bfc1758ae28f1736c400382351b32387cb4b803d0f1535d678e8f4f06aa08d46cc8e1f007a10c43bd87511b325a5c05943559e3a387c6ba8f5b06aa0d841b194df2ce136c61188e048f171e2c0308d6387923cca3c5ce89000e1e2c41ac007048a3a2239cc1b9037a28fa39ac1cb01161caa1ffc2e714e503960728e40826b036441a40e581ca2a0c2058f4c81cb0ffc7a680e507ea3e22072c1351ac60ffc7a680e50a261ce2072cdb1011a04d46b183ff1e9a00f40e393d90e6a0394777473987aa0172072c77b077a3dc41c3873501ca1ce403083d501211cd61ea801087ff04d46b18db1007a147c9ec877b0fa60e741ff8fd12d2a3e8422c801107ba3eca1ffc46308ae37d4b4d8fa0826b36c401e8ec101b20ffc7c4808d015e04d439a43ffad863a4c989851f0a323d341ff8fcca1eb0914b6f4135899a016402d81349ddf0abc7e840e581ce039477796b31f41217e38a82f310be1f0487a87be81f71c4c07d56e3946609bc51a56e18bb210f2b6fc08b0f175b7c26d84d90f16085ab6fd3d914c61dcc26f93ff042d41d62898e6d2aa61e02531ca6327b137fe33d826f05d237fc31088610efd37fe3d487b11bfd1ed683a87b4adbb580ca269604adb712bc4374d09a8820544a498d0902fd5b660cc9450adaf18b423e4ff3902220127f4c3650b7e1c2a0adcfe91fe60a647f1415782b6055ab6ac2fb06f55b4e2f285e71b6d5b3e0ae8697065d16261c885270b115b2eb0e85e70bc606ac240415782ae00ba35bc6b706dd546e0ae951aad9312e424f56c78d1e1a4c28456bf890e33e2b5ece991d55000e26484c500055ac622e8fb08b13162428456af807e59fc3f0839aad33367c69f83c71b552056b4488152d15000e3ed87d70fca1f2c1f48003073559fe26484c52cfd5a3622e968b898a130c35484b2ad131324262857907cd593626484c72c995a162188dbcacff02341f45677898a131c0738438902b501c40a567381ee00bab36c7d72c5d086602d83aa81274ffc049821902821caaabcc4bf2af15986392837aaae715e41f655158a3e4f6223ad0252ae611d2066c0cd2a291e4e1b1862f0e151bae38e84c30f2a51643c98825109e1bac26a86a10ba14f169e281f8acbb597415782992269597e31a8482997b0c9465e565da20e0a6c8e353efa7de0962b2cc5ed0501595eb2b89ff0c0628aab2bc6050c0227f2b21c2590dbe03440fb45eb8bde17ac38556398c621c2c2f78484a3ef114c8fb521788ae485ab1bd4032cd54fbe067822a84d74fbc13556358a8607dab0ec5e50bc61c2ab08c65f20fd582633c84af0d611ece3d98314ab631c4c25886050cf63c46ad884ce9e1b3c4478681b2ac0f18ac3148508aa1306f4a8480deac0b099ca4754fda9fa523aafbc5632bed580e38e8ee4abef15a4a2a55e78e461b52a21c2f72885578e846829b213d57863048ce8a85b50b496e548582fa02ac6b54b7b8c5a120a524ca4916f629541308b9c956b521455a55cd8a921c2a8e4d1c92b991a9e353841a949357841338263149157865ba8265149d4eae228845d2755019eb05802f29b6019c12e55cd975a18145e155bf973e295c1338bbeab77073c12f55b5837a54baad9c391071a106a64ec33b067a3272aabc1bd06e139a67348e58aa2b16ecaab9515049956969c2845526f1568e293967f0b6156862f38446ab3729945ff82671835563e5ff833717e1535ea6b92a8ab1b3fc495592d108c644aaac4c45f254d561627584f50b61560e95592c108b244aaabcc3510b5e1b72ab4c5870b61378e3e087bd0f561ec46f182c6aacb03040c1555f815608f2a8ac7f10f290246048805c86db1c7ca8a836c906b016c2e4850d106955462bc8e72aa3b1c743898ce49d5b145c756488189562202782c58f1e0948a628f9228a92b165ca4a54138e2e504a2e5c6390b9553962dd951ca907146474544bd8d1612f26f8c6391be101ce2a680729cd704847354e678d26399aa20c3492b7503261c580c891bb132446e40d78992035a8d2d44129054026a20900880d301a48d24f659eca506aa66d1b925960abc89454b9827653f41b54817902e1f3a885d10b29ca444a885c45708c6442aa06d4cd281a52e27f8cff1225e11748914ff188c2117c95841478e3a051c7f85533aa66523a64ac115022e3252a7dc71d29f61742a90d521291d550e76984889e0b151c782553d96be2b2c17b8b6caa67215c2e7552faa42542aa96cb5f1f522da2a93c45d0739548642b947ea9ff11742289080a457146c9155145a286452c22b9144a9f3147496b54f18a264ef2914c5170a2248a29c5c5130a32147c9c5540f8a8e07d299cd40f0a3a147c9585325a64a118c22c9338a64b4cb422d9324a9df17642ed9040a9d753ac7ff900508ae4032a75d4eb08c6116484054eba0ee116c83654e588b248623fcc7f91ba9535e96584632251534622f839ca99b52e422d8463254d52de8fb910708b64802a59d10d025e476a9d1d381276e115c9d153c38be64f0aa50c0411ffd525628b946484130f5c1044e7b85de39ea8bac71d037653fa8afd17508ae457aa47c71f06e5) (q (ReplayFast.packedGroup 6 0x47ce8aa91f3055e4d8ab20d64105563a0ab20d64122260a54880564185260ab48e956318e1612742f5844cabe3596c20d55bbab7605eaaacd559177156ee0a8968e97eb2fd470f8be4ab2f164c192822c9e67597479953afa75e2472907c2f1241d55c62938668aadf12c45ca555994a609945bc552f871e0eccb4f8aeaaa5316142c3870aaa432424449826111f5493604d924caa2b2b341328a2c9eb73d6c1bf53af9212099c4494f658c723d9207dc60501f54eb629387f8a7174604886829922714cd6152829d26b94c962d685a90a114c4ea4385090b161b7a07dc4b101f54b663918670a45732f41bb870aa453042455a51ff83361bc436f51cfa3f2485422c910ca2ff0bc476f5145945a2b4c1338adca267048457550f58dfe1bc433850f1a71648a48ff850d23f93f46304860b0a113f361a5948c9f8f1c9c6fa4fc196560cec58b4c8199020b9c1728b269e4730247918c349f771e3412e4fb584ce2e527d9cb7d04ca295a7d7c6f904b1320658882f119013e868bf8463276d3e6e878845721ed3e26886921b01ee52aa2a4c5490c5a0eda1ffc3ff14613e0634d8f3c95d718b4240405580aa2baa113c58b044d3dc611895c29ed3443c14991ce9e3b13f478e4f5b83360972222c38f0766048424084450a113d56120809d04712c7e3758b1e844f046c11380a104b9085e01f808b015e1d2c3a993ff0faa085c26d839a9e9f4f3ca144f4d8e5a15c499e4f3f8b1608cc69848098c3e045c2da80c70846202423946b98c721ae279cd283052e44ba21ac4351cc53cce5b892009e4f5a4c6e24f1d843e21fa77fc33b04de4394af895a68867016c1c587d70e5610ccb17435586aa52d209ac03302693b9e29586149d1f0a6415582af22653a0e741829705524bb2741d157052244fa734c1e304b938de17582632a4136a627684fd0c29356e52c8267174107669d685c9275d06be0ec8da9035e102c0ed41d99d7607647dd8e37007a001c1b0836529061dcc3bd93ff0ea237ac747965b2c923e020ecce37035e076c0ec8f27000e0d841af8e830da20d4c11a8da9007a39a403080591ed20ef46ad4e839dfe3f02425c5a310961df4a414deb848a396a0ecc1d91d0637ac14987fb1dcd076674181d91bd53a0e7418e369d9f03040c04e8386c20d8ca6f82911dcd39a60038db11d1e43d475d41d9855a3f020d7c39503b206bc6d481731ad506be0d78fbb03b236c47478e37008a39a4a8a41d99c6e076477382911e4d1fe62f3861484e7117474141d986c20d8c3fd8fc1055e537c6f541af86c20d8c78e8fc1035e398477341af9c6e06bc05583951ad60a440b98f26835f06bc747857b0a2e0e140038da9007e022c72c874b27fe371472d81c904e609c43b781d90e5506be0d78f27052238da0d7cf1d1f820d941b0965b1d9e36a43fc8deb0a2e00fc0d581af033a06940be8f33051a3c32799c6d32c223ed4308863b1c6e4f64b188eba8ff33e0478e8fc10dfa06940bb84a51f5e586c7cd848d08a21fe278ece371dff0d841b182af053237aca6f8ee68f5709bc96c4315899a5562161c26f104220743d587b1062e0c540c5820f0586075c12c4eef8bda0a1a76dc2672a5d3b5e093863928520b840f183089d834f8c08647e7a8820cbc348861480fb016c29d807d0fce561a754c0492ce51ffe1ad81150ed111aea6e846b0ffe207a749c0c72a31126ea6e956f09353a261a696609c9f0a6c8e04e418a225a42375c1c30dd62cfcaf68ad49c6313ac27b86148dd72bb451c947116821baca9d8b1915aa1fbc5868e1f867637fa375cb3b1c0e1bb40e1834b06f22cf431d947116822bfc1ae85b704ca2b5417c86110c022c34950862106761bac58c957128e5381639396d4844b08940508fc69beb0bec31786709b3309942db8d8b8e3a5a9cb014d7ba64a45126bad3c31da535362b2856b0a112fb66c58d7a93b327640d94b71acba4be414b9164906b562c058478b8a2248aa3a6d327266a11648a344f589ea13b42b8472f83a256ea1aad41b0f19085631782dc83bb1cbc0ee41db9d52001c6ba8b711a9a01645f6874d1dae0d547aa878b1d1215ec41a8e1f0a3200dc9ec877327fe4fcc10a826f03b535d65f6874d1dae3aa43c5883506aa3d541b0836306ca3d3c2e48c4b04de310a5b8cea90f1620d41b083651aea08045b88b729aeb387c5f6874d1dae0a2c77f4b718f162fb43a68ed71d5220d41b1836504de2dc25f6c78b17da0d54acb4d6381b202ba3c5ce1f1d521e2c6cc8d7501b235346fa836506c2596c79c83551eaa15e400394831bb21dcc2e493f31e9e512c6b14df586ca0d84b2d8f3906aa3d543c58d990af23aa46ba82651c3e376628c81f1290535d63c58d9906ca0d84b2d8f3906aa3d5470f9483007a304676d877a8f17387c767878b1e392fb61b08ea9182237645f6826106ca089c27e8363044a00941438ed714be09bc52e4bed86be30441b18bdb06c22fb41b2822709fa089401282871ae937661b28c1106c62f141b0822709fa089401282871dae09bc5e34c119d520d841b18365106a2f1c5e28c1129be35d2608c36306ca2f141b08bc71bb230446bac26f1dad30461b0836306ca59043fd8f3f1eb6116c5e543559d520d841b2835f06aa35d47028835182135d670f835506c20d946ba8e890b1608b40128e3106c2) (ReplayFast.packedGroup 6 0x1cac1f583a72c4d23f61c691f90fd300fc02190ab02e644321f6c391241a160404b8393242a0e348fc87d30fd20fb4246921b117a0e6c1cb803f239e05d485548bd8a2e103490f489b9136255c1338265058624b2459c03d2dbd07c601b851903e24f621b4c33506d208fc451c72706f5227e9ff9474912b14d421a4845895a5b423a0c29925951a762da89e68a0f2254283838f071a0f7c45e856f21922864772882110ca06fc5118551072623ac42289a31da6281417a81e08b9b3e3c03f4507912a141c1c694808a0f0e3c1c683df0ade43242a8850727a6173445c826512fd17362e68d992c06261c410892d10ca1a7430c861f0e8225da34ec6490c860b8c74486011315173626188ad1182227c2da835d1136228c93f8821103a208c43288510b9a192434e82e31d122312451c6190c3e1d044594507871e0e4c1618267118222e40e090251042219497788a31da622cc2838890912b0e3c1c683df0aa2246c44a891f121a1c740df90251b3216d441188fd10a20b0c13385d2927b1bdc376866c926b1234b2541df8a76077a485c38d07262406a6a9383230211649d248ab8dee1b5a283c2f703c10c6e4d58ed3141108fe49a89cf0636274c11f89d7121656cc4e585972dea141a18dc23f097e275a11fc9590976272c49e89cf0e2622ac0df94dd10464fb440e87b128b20b0c4b780c5120208fc28a86ab09860c6c1ae838313a64f4c2db85991a6e51cc06f882d0bba00cc02c8539285e3c9a4acc959120124f64e784a9095a264a11fc935139e1c4c18d88ab037e537440f884d0d6a0cd440e9459058625bc480859713a651cc49e820f047d25662cb95b3126b030449e49019202271a482c8d9106124064e789012b5a272c25687130636133c40f884d120924064e78713063612a44e38901120b181435849018952273c389887911b320942674507858625bc2db88ab27a6241218dc391072619ecb7842c38636141c48082b92a2e12a41c88393126a54ec7e694711c0e0b8c37686f10e4e3c6463488d91446286c4df8cb309aa0cec16148d99c3e236429289b8926b070c28182b9005a0a0c47c94712bda25744ac8e1f126a24c61a096e492433a3c74149018636141c4808920924b0b4c0fb492191aa1fbc4634905837e53ea480d4712a2e2414490892512021fbc498490192021c3c0db838f07263b4c4888f17121d248649087ef027e269a490c8f9120b54ec25491a70fde2414281802d2a760a1425491a72d221fbc490850309e200b4a9d82850952545c8d396910c1e1fbca578925067618041a591f520d605d474151a79356263c0e18e0706960cec1bc899f0e4e0b8c8d389a6924b26ac3f78924adf71bfc12c56f9822e54aa472c8e52a362362b7bc34d0b5e0902b53c38f0726045408b9697933e3b4c5015517aa2e22e2afac8a31da622caa8bc8ad09920e441c9951711460d6cafa88c10e32188445e85b524fe207441686751e3222d433c84bf118957d63938e071135545e3f78894a933489c14b9310a4ff38d444845078a0e0c6a864d0c914361c7451150c98e2e1c6450c50bb9c3e267a72bc1c3069e526212fd3df04bd31a651389c113d6284451588f1135616d438b8359029213240638685036e395a283c50728e231a493f95ad0386140c016802309e213e400e90bb03ee0e0430690c8a17731a401495f509e213fca3885b10a0e56b4281838d07221854a8b90bb02e6106aa8bc1a3038600b400e96a68a0f545c17185f728e249fc63495ad005a00a427f838d003a0e3c1c996570e4e0bec641810d0a0e08acafa825903521bfc24280952b1a26c44f8899713fe3bfc4f65517a8e2070ca2887272cad49fe63481c328e257b4b2b850309e251c40e195ed0c1a56b4016801d2193043485dc38d0726250c9d4895d095e251a634c0c106965a5a4e4c50309e218524e2d27f25a20a648dd49ada19242ec14c909c92170e441c98faa90df16d420041978e4a0d0c0cb949a88df43e484380d925a10c6e1c9839106361be4437849f1396274c455893d138a16cc37f80c7071a03049e08a9d083626b44eb859706b21a140a48711139e06fc264838f072657e42568c691d2e207419a880f105a4f8424c846f139121be18d89d3115624f437c86ff138a031c264838f072612a44e781bf09aa2074414880f09764f044e589c7135a0d640a4886f12161da2a3dc4870c5a1d024c9d5ad13950c6e455831b139d242e08789c8863706fc4e9893d12162714063838d0722030418d84a92b5a106c4e585af095a275a18dc0c10e3a27142da838d0722537440e881f109a0c6c20d84bf0976275c4e589c70cf21814a3d8335067608f410d89ac86371ec406089c50992165c2d7840d13ae56b44e586791d2e0cd49ef951704ba1b7c4d681e3041e0d640a496150636264c160873cadeb12ac4e356c987220e4c34596c8ade712ecad656f1935a19e4a8d89caaddf4e9c22c9182addb4e849be845727615bae060841aab5b054cad656e984ce51faa91c1c106723a5a125d56d2a46092ab73c38f0726045408b96d4adcb4f5ca7156d5932e3b4c4f65693805a0074b4980c112855a9e086817ead3f0aac8e55697805a0074b49c10d03055a4617d862f05ba06641c045ef8bde111ab39c33916511ece33d87b2ace3480499682a322c9597652982671735)))) (q (q (ReplayFast.packedGroup 6 0x207439e89a3018a126a216c4a90d02130c387867b08591a0641982c30d021fa44b848338cf60704b3947ff8636032434e90ba8ed326ac38788cd105e219412d82ef11cd1a0e34e831b01921da43418a031356282c4cf80db1fe65b6a341c31b01921a743b486831c3e266a3b4c9a701920c6c387867b06b217444fb899705db276c46c87c5106216ec4ba82c306720bb234ec38f07263b4c24481ca8d070c6c064833b110219ec59481bf11690c6e1c18a1f07061a0c064831b13fe0d6426187192de62844255869d103a20b44f585b5144d0bb617687c88d3b134c0dd88f08d070e441c986750d0a3c645084383ad920e0a33fc38d072216bcb7545d181920e3c1c985d0870703241c7839321920e0c4fd8a19141a22042558a051da6268c33f84cf1042219434182c3130616ec4f246838c420bb432285f72af2255a33fc38f072622045028ed31346188434284c3095610b61ac890487074324064842d1416277c261853306b216d434e882d0cfe1a0c2da888b0d3625741c1826711690e0ea31882310a207041c184010ba6154c3b4469d903a518c4ae442da1920d64064838f072613143428149085a26ac4fb88cd1062202c34e899f1da6280c21495f311cd1a7626290c9119a03244d588331172267447381b70ffd036e21480da885b4324216849a8ba3187c31096d489371a142628359019222c444089930c42126c416881d24fd126e2da88ac885b052434284c506b203240df9603103a10b430f8859093510b6b01881d098a03241c78393085a27b476989970c42126e41685b513b510b6b01881d101e06fc262869b0956126c24c842d0d3a226c44485d10c4220b42da89dc8ba3580c4118851103a0e0c446882d0ba25aa430e85790ed31554a10469dac0620a440e81bf071e0e4c34e888d105a1864242810f0ed2031c4ca488d8b6a265234ed603103a06fc310882d0b6a16dc4b882c305da5b72340c5b50b76260a299c38f0726187c310897688cf500c3c040c99412286c261888d0706288c864869d1402207441194590fd64fb44288681105a03244c388c1037e51cc65180c504ca36642bd80df0a1a14cc2ae89e7106e53943eb876f0c4658ba064ca1b140220748648a230d3a20a43e3882310a24fb43f5882110025bcc50789fd111a0b0c4f388c1038212ac13396052dd255b40638d3319365aa406f853507c60f94286803300b61574a048435106e04bc06484668d0328044118851103a1fac50d89fd2de6283c2558a230d3a22341c186790d0219f44df82c313ce230413396e91a665aa429a850d284126feb798a0f0d0a26fc5008a1b13fa12ac511888d130e28ac11f8263299e0cd461d4a2b930e5bcc5078685137e19e45158a011446286c4468343187723041c1811894130d5c1ae82c3130d280650d89fd2de6283c25590c9099d15ce2b9946293af395c11f431b871e0e4c30f831a93a70d041f649cf867a0bcc3e449cb87220e4c41696150cf224324e3c1171a75235628184f109fe13e41c783930c3e18844708ed311a926ae1c783930c3e1884b4b49a7898e1314500499d818e278a472c391072623924cac38f0726265476989dc93270e3c1c995f49317050ca7b45b98e320e3c1c986450b720c6e310831a92ef2804769899c92df30ec40f495da8e208fa4acc5b51db5251e8d68a83250d24b61ab835d058625fa486ca0b2a3626e247ec71f04c6174a466c5b513c522f613382650586233244dc26704ca226a44fc72729c5226e16189768fd316dc4f247999f36439a283c62f05b510fe161897487db054419543eb898e131421f436985560aa48c041cb86d20cd40e58503005a13c427f84f907220fb41a48351069e12f425f8285129e251c11f83eb05163e54255894287db140c2788615066a141c03b802d003a0434485894313fe237c1f6834b2dce0b8c3cc823e8f9f4c9c3c7c28b25e10fb6281802d071a0e441f682a505164c3c9cd9383050a3704185831d0f96227c93743ed8a0600b41c683910b024c9c1428dc106160c743e593ff07d91606a1592dc87db4ccca3a926486d3072c1b483ed07264d541c6934b0a0613c430a84bf26b21144b4943ed805a00749ae82af021a45421f5c39107264c24982848d25f90da60e5802d003a0e441f58369055204348b643eb805a00741c982a9021a45ca1b4c1cb06d20aac1548503005a13c400e84bf0c2a04348c04369871a0e44ad68369091a251c060841b0b5e282c50884b12d250da61c68a8326f9072e01484ff07220e4c90692150396468c1f591ed06d208a411582c32a360cf44a3895d091a12fc90d43698396468c1f68393242a0e44906838d23f20da4855808d01661d2c3a994070faa0e6c26d8009117a486a1b4c1cb23460fac1f691ed072248341c691f90a0613c411991b9243e145c2bc839b2d8a1f3c34d86ab286648842cf860f085e197c1b491da87db0e348fc803f215603041c691f90086443401f90ab072648541c8920d005213fc115951b128e12340ba921a87d70e348fc87e923720fac0e591a3072248341c691f90a0e0f6c1f6823111350fb690f842f1a790fae1c683931219072e1c79203072648541c8920d071a47e4281802d0706072c04b858107da1e3ca3a830b050a472c18691ed11fa0fac486d4ab243605dc8e743eb81de0e643e594070fea) (q (ReplayFast.packedGroup 6 0x57b442b81d30df2068c19986ff062606a438e87af040e01dc1e1848310b21494aeb81171331216685a89a48f5f15441e0848310b226944de8a07204a1ebc7eb48598a4a07844cc4857839e1c6e1ec83d7040d19fe20e81cf03a2582c12b86ff0de2066c18989a10cfe2744a2895ed05c623a42928a208cff107433f960b0e360ce44a98a9d144920ce4478525117d1fa625888ae8ed30cd427c472f839e080cb23807711b657a42b789d484bf073c0e884bf153a030412f471bac161bfc18989a11f520bac474467f83a6073c0e8960b04ae1be479b89ba857b0c4415e82bf28b5183630c82e08ba3031ca8445cf8b9e215cb5045cd867224ca2ddc1d303a20cac19681a30df21cba281c1bd12b113fe19c9556883b1074494443f8b2e409a20ec43f2af21072278d35f23de0a64973441d931210744b584f112ce0ce44c0889d12f639bc258897289f3030454c443f887e1414279861489e3074c0e8834507d910fe1a8843e883b24a420e8989069a10fe0e885af0471107649484f112c213e421f841d12ce14140e984f30d360d2c137861525d913c627881d3039e0b6c16c86ef2db113e620e8967067651c44c4443fa8e226243008985087e17dc0e993c9069624a2278c2f911f510fe17f88fa883b074c0e889d28727150c0ff94a6871b193c32c870a858714dc289855c8563147c28891bc847f1bfc3788668839718ac2a7410b8086042a09bd3d125410476a77904b0bc24202064cbab1f6a2942016c12f206900a638f9500804706e4a7e8d3a803b072c28184f109fe13e400e894f019210742dd83d9140627dc4738117021222e40db81370ec61f04b02891b0586008c11f401d803a01dc2dd802d01921c7420e8945128600a4465402d8b760474161823f0046032438e841d118e24444878029822e0ac2011c029004613e417f843f03f216e200ec1cb083a00a4016838d003a0e4c1ec810d0b9a237ca758661209e414c22c8ffc8b9b032438e841d2a563ac408496e6823b032420e81c11f520474b6e833d066e23141a388a6871f0bfc744411da78e0e3a064c029123e15bc064802309f227ec50c88eb023a0b0c11f81f905fe081208ec0c9134616ec502811d083a17321c7c41d0a6503260648029071e0bec11f83931da610744758a05143227ec08b85cd821215ce39096008a671c842b940c991d60e3c1c98ed3140a045c06481b9083a28643908fdb13f510fe014872706f60cfc29940c9805208fc39382c301925364b6c825a819303242b7802881930834014823f0e4e072c3178503005a0f74335843f0a0613c4064861481b7189c06d441d883a2244465841d11d622f446f82e3005a0e3400e83930b9a08fc744810d139250322e6c41d11ce23ac45e81bf288e107446f84ff09f216ec278850311c200b400e8393021a0cdc14f88e50852449a2ddd47b005116e62b7820a8a6700a4281802d087f0a14b48441d883a0b8c1788fcd047d10b60639524883b107417882c2883b00a420e94af0ade0b8c178823f07b200a4393802309f237d47bc441d85c600a447c83838ade083217bc6f90db1096e31782de82930d041bd40c9883a08fa014c02904b60d2406484bf2d250326014825b2882140c01684f1003a0e3c1c98613021a0a0caa1890a805310fc01481bb0192096c0a489b107065b244da84ab09a620843b18fdf087e096c06482e305ee275a1c1c43f0292045408b8382805314cc16181491372096c01484ff097e19fc2164533917210fc0db96a7019226ac4fb871b05ee252221fc25b097e19fc465441d868659821c8c0390b99096e2dc8a1f04b610fc06485ff0e1e16e42e884c90a0613c43068149071e0e441c989b9125a26aca8d8a0b095e58243f4887113961074299840d273d096e2dc843f02920e441c9825b095e243212dc769087e03242ff870f0b721744264814907220e4c4dc892d1356546c50586790d6a21dc43888651396096c2dd897f05e60b0a3b4c43f019216e42e884c90d46072c419892d133e1da450c4833871e0e4caa147e9a72a10349cb45b9819210fc2dc84b1093620a43e3882110ca0524281802d139e08fc3f482830ffe24c44c747ff8c420ba412d47e9871e0e4c769843f0a0613c4306802d003a1224086890a8b73595c21f814901920e441c989c12a362844255849b104221942dc82f511e1174621f80c90ba217fc4f545d1887e05240648391072627ac4d789e30e1e546c26184b10936277c410881d103e209433c880710ca203c42696090ba2265430f869d885211cc0c594f68ba31c3c1ad86210c8620c42e189e4887f276c21f89ff07260e440a489b12a3627c433c84c501921c3c2e889f7095a126c40e88290f8e20b42dd8975139e0b0a21fc35706ba10fa341c45727210bb631082ec8d0306ec73d4533871a0e441c9936f2732115c9ce449b8e32133a216c2292ac10e0e1c7839313663b4c4c7431b8dee1b62186c1b71cf505263ff814906360324186869d1c3e265a186c0c906361c3c33d850309e20e0c306830b005a00a427f85ff096220cc34e82c3050e08b49889271061a3c42176c2ef17b1052625480c906361c3c33d83590d3a05242e889f7132e130c1764149895212ec341869d01920c6c3878359071e0e4c3ff84c310660b0c21686190c4214cc24289650292043c46a81bb29ba) (ReplayFast.packedGroup 6 0x71446484ad0d42592caa688310fc6186c41c47b78f6e009c19a825f06ba07140198f271cb219ec3a5883101260652475c599037e20943ac87f12bf2037c06e80332a060234a0c48e9804e270c1a5893e91cf1f14472c8252c05238612f82bd04ca22dc013833528c122de12f82bd0b6e009c19a88b704ca031447089cd2b6a54642cb80ab204e252a470c0270696252a44bc0270696225a46fc61f05ea1dfa46dd6330ab92366897911d053243fa46bc02706a2225a15ec02711ae236415e48d7804e235c4e888d98696254a46bca1511ae28940138335299e12c44fc48d7804e0d444a941a5834a0674a4248d58a461852038c0711ad123462b485630a1121fe43f817c919b224c0be47b58f6a43920c7d1f50536471209dc18f0275232e0df8b28919306fca6548c781b200dc6089482918b11f47088631050510f6073843c91830454b0048bf8cf212b4416881d2a8122f637f86f10cd50dae08482f1022e40a41b548bb809e588a45cd0d903bd15862a181cf0a46195ca0a961d0b2614222afc56109b2157a45ac5452b9922c61798ac72c2d007600e9312915f00747e848ad803a4c92453c01d2b5d229600e8f1c91430074754489d803a353244dc01d2d8d055e00e815680cf00740334893803a559a448c01d2bed223e00e9606911b0074a8f488b803a35e2444c01d1d71221600e8eb691030074a43487f803a55fa438c01d10fd1d5e00e875690b30074a354185803a061242bc01d28a920ce00e93ea824b0074092402f803a00ba284c01d0a111ebe19d90e48f57578c859478b84a208ec04a47699c9e46aa39cc29725011cbe0dc94b889ff1c5427f46a38b6e23f2306c3352c81173626696ca8a730704b6e42eb8a0a0baa15fc505057d149639094628a031a2c91242738a3609ca27cc51f0f1510fe0e08738883b06f4b02437d8c52578218bc7212a390c4600e824304be536a187c70f12750ade17482b685d718cc89b414585ea0512160c7192bc90afe31988848423151c9f34027804e51c410842bd84be0af4130826513a10af645d825e84230744280821084934a5c2289292842308441be824904be0d740e981cf03a2225c4a98939018a16dc13281bd0e3e542c92a92311d4a1ef418783110e7a0af4416810f0c1a24ba124c1d303a2009ca6484f912650846013947104920cdc160824903a6074401394c904be22944dd8261037a16dc4998211291e0bcc17282be858309240e981d1004e53243d742bf931a14e44de42118f8621443e2875904be0744a3f843f1ce104ce19b8132832b0c5c108831882670b943d54027804e074c0e884f912b604cc1f685248267065416084f912b60afc099850509e6183c3b4841c82670b8c0e782fd125e232408a833d0ed2574c0dc837d0b9a10743e082970cbe1d8c0998206857f0b0427c895b0e2a065412f835d03a6073cb238551119206e43978507125e254c17585b704c6523c4199533245e3a8493a87bd0d460afc41645cd84be073c0e885cd235d20ce12f81cf03a23f94942441d84be073c0e8841c8ed30df412f81d3039e07449e882990b9b467c12291908a73074c0e782fd0a0d10769509245048a499a1bec25f03a6073c0e8925d24ee091491b42c1804e092627c8938832b06540138908832b0df4013825f06ba090c0e981cf03a2248c481841d0e2a548444992311d4a495493b80c5037a13fc124830f0f8a1ef40ca9615021e0b0430c82e111fd14962e68938883b248c19c890286fb074c0e883ec862700fc72c40278a720df4189892f03a607444e9825f0486009c20e4313862614140e984f32792228c307431384be090c0e9802703a20c4c4e98857083b0304b4743138a72149417f84f30a0a183c3b4825f062609940e981d113a6107430092a0883b074cad589bc8627074c0e8841d117e37fc189476983a607445108e1f13a626ea292c53906fa14944d4472f8a0a074c2798db286fb074c0e782f905b60b64377819906f91496477867f14520bbc2928a1c8cff0bfc45145bb8386558a29cc8f5122e097c0e88893123a248c13281bf0b6e070c29c8d37087e53ea29cc4a9095a244c0a98ece887f165caaf4211842214e220ec1d303a20cec189c9d31149097e189894b0626107412f867f1399097e12f831313c2252c45b81bd142a16d47498edb015610fa12fc313083a0cd42dd89b71066273419c894b04be2872189c31310b21cbc3b448598626224c0df885912124ebca234769883a1da4484485986261cbe39788f49067107419a883290af256c19d89329067073c0e8960b04ae1bc4ab547af866e240a3b4c3350b76240c19c88f504be248a397c41d0cff582c27dc6f11c0d0c4e18981cf09f63ea4171820307b6591a27dc67f062613ec0e0902510461c740e882672dba511c17183350e5e140449f472f90a24fb40e785b5286e174c03b95808a0308e42088a9889f71da444b4333902e0e5a189c67f0e3a1074b0586ff06260ccc4c8872f11b61074b0586ff0626264417181cf060a15bc103807721690cce20e960b0dfe0c4c0e881cf04ae066c37894512bda0b8c199883311410cce0e881cf083a095c0cd960b0de257b41bf81d30df2068c19986ff062619fc28284f30a0213ec0df87af11ae23444768e1f11de0d349b447af83a2073c20e82570336582c378945105c6))) (q (ReplayFast.packedGroup 6 0x204c2658e1c9027098c77e863f1e511fa651982e5146d1bce07a870884c702b40728263109e1fa4131884f054a0a7479885df815a05dc0724263902602441318e3b05c61c040d685df05ba17a414e86f3015a03943698f288bbf177c6f782a31c75204e17180ad01ca204c34f884f0da621ac151828b0982373c43cc523168921ae4098dc3109e02b407282e30d3e1b4c38081ad03ae0b7c435828d1c2a17a4379c6f30e02184446a867090d70b8c34f80ad01ca213c369969520fe1974260817905460a346bf8e331c2a00ec2f486151d1a0a042958e4d063a388c705845900bd213e4278e53054e370a427c2a3054a380a409c2e30e0206b40eb82df015a03942ef8813054a0a740bb8f309027177c05680e50fd3394c15081771c39177e17180ad01ca1e1c0bb85df1c2a0a2470e469f8d3e1fa46e9829d1bad1fa615182a91df91a7e70c869f1b851f260608dca8f6f0b9c63f44cb89963cc41488efa8e430b2c18344cb85320aac76a409f899613340099663013e37a2007d573001e5b822edc5d90bb61c84719475b8af215ec71796c31c151c86b598e148df7148cabb84f70ae10dc62b7861084c71974a5441958cba3c32056c6fb04c606542578371015a0cd4254819f034e05f405580c114d6303c619834f180a3a4c61746fb86e2098c056810502e65a6c37d8351069e204c6028da700221c8478582f115e51c863908c310cce3e72390c6031f3a18fc7d646fbad3602b40b9810504c606542578371099a30cc3f4834b1b4e004437d8f0b1f3a1c1633384888df733841788b52832b0dc405683350952067c0d384cb184e03041a5835102fa33542658d210e2a041426584cd1a2e2d2c0dc819486e3098c05684cb096212ac1b886fb185a0d2c66d46fb86a20d3c601437184c612ac056833506e20d447d484cb05e22bc21b8c263095612c4056833509963ea41788b4c84c702b419a84a9033e069c2658263182e03041a5817d198a04141b846858382187c45843718996340c39081c1099a33f40ca8b3884c702b419a84a9033e069c37d875b04c6307c060834b02fa33341b882f116810dc666684cd1a0204143e487c10ec6271c5a04263815a0cd4254819f034e0d441a78c0d17fe098c0be80ab14ca031ca8c8c1a84c702b41a88335069e2ffc2668c150df61d6c390834917e21a140e087b717be1c140d68701020a213c16e826d285e1ec43de8c1b06e2098c5e5959316c5213e2668c1505c61f243e08763138e2bb23adcc1906a2343a37dc0ad066a12a4266819f034e1a6c2568c1919fe030455d834b02fa32a466386fb1dfe323443581050eb6213a435c1ad0e020b84136942f0f621ef4ae98b3a8eb704140eb82cb0eb602440088d7f1b7e0a646c7475b83fa21ac71d875b10ef197c308486b8cce0c22427c1b1035a067c0d38d931e1a0f5c00846fb85e22cea056c4a9033e069c265818101821bec05688311073307c2568c16906312c42558c2c815b069c254819f030203040568813899a132c6108c2708523062056c6fb0952067c0d3817f2d3606040608f2510260fec20880ad0d5e30ca409c4cb184d1fa626684cb1a3634842148d0e8f772aa42588abc8df712a40cf81a703021bec37984110db51ede31382e504de378c1b7475b8eb63f0a3cbcdd30982199c6f7475b85323ba23aac1172c011a8e0dd82f51e25027e7d682af1c65004e04f80131c05027e04f89ee8257016402d812a8d432ef43008bba8d3b143c2898e528cfb11342f386870db1189617a886a8b4721e43dd8877100e1a7225ac4b5055e504224cc5a70b56223a249c01728911246023957a88cf119cb17442d918a048423f43e38a46197c597435d855e44c215ec68b2331092e3a58e58838b39b43b9877527e61cc477882b911b5065608b80c281bb1ae41824097a52246b414c92748127009c19a825f057a16dc45b80970d42099406280dd012656d4a8c95070f8a1ef43e1875928b221444099473032a1a8a06ec1bf018a099438e85b70fe61fac3cb875b109e51cc06f80dd1946174c0cac0330af614342d196831091024e15e80970d421d5445b81bf04be09942db95031a661894200825f04960f8c1f28389018a09940e2819509aa232469b8c29103a00cc02d850d0a6a203c2d19421108619f404984330931065612f824b037e09942488493032a55b49f68823204906561c481bf04be0314132871d098616dc013833506ba3664812842d0a1a2074019805b28b21ec44168f27032a0932125c3e5037e0314132871d0b6e51cc125879528b21d6442780df1946174c019850d2d55189635082bd012e1d54a8188b704be099438e85b711ca1e5442a94731946174c28686248eab009c4f489c3069a24fa350c09711ae230a312d64b280e4fe204bc2bd116e097c0138335012e189413187e9299d189644b88a8812f22dc0df82bd04be238404b82650b6e100204bc25f04ca16dc062871d11d223aca87825f04ca03142db81bf11d61e5412694730b32166c38e84c3039e154404b87f30eb6037c06e807700b21edc1038886812f097c13280c50b6e23ac3ca824d28e616642cd871d09860d740e295031a660e2404b806110621edcab68d370eaa12b4350882d2a9a189431188b89063097c3ca94732a06025c1c48265018a16dc12685370b32166c38e84c306ba) (q (ReplayFast.packedGroup 6 0x42a035c36504b21b7c035898280ab561402a9642930f482c8f149858e4610f24c1c1ad03ed10b6a11842c930326048fd84612401260622f8463244d250e4a193ba92ff117c409497b9026118c9d447b78f6e2c922c3c6f72ae2161c3488508862b0c5431a850892ef4bdc14b9162916f4e2c45b926b244125d627e822a92e70ecc2a740fb837603ea4b8c1bf11961b9474e496b895e33524b3cab1155e2a1470f8a8e92cb12ac2588cda8f771eec25584ad156125860dd8a3692bb22bc45e495b91363bd2366c6cd021525664ac845f08c24cb24acd32908c64d0a4abc45d2291254e8a4934308b64cda4a7c6370c6614224a5c89b02af055c252425f8e46090c12f86510aae22ba2c8c591021525267d09380928b194432d810a9287118c2309386927f089c12c493b8b16142249cc3d9047d04e60848138926747e4886845f243524be06c90aa818710fc06148959aa63ccc44a895082530c0c0b5816102510c8e19180ec925b1b04365810a92530c14492c6550cca042a491c88f0cd5247e2a788568a97152c492491d8c0e24da48dc7230dad245e0fb8893106603b2489c1a3033605fa488c6f70dda19aa487d103055a478a094c12901d9243699082af2281242e447819e92131b1426040cba33e47bc8f491c523d647d422e893527f6032a482c4c10a11240e2888f4291ff0b2cb2848fd88da222a47dc2a723e923e60d681f891e303d401748dd8d521abc950476991ba1da23fcc52b0ff123be15182a7238123b644d84e891d713f414048e9824a1212472c2a3054e4882470c0f9025123761578f3891b7049423f48d7807a3d82462c5791bb1003e95992330a76003a415c2af26b91cde1f182828bb30aac148930689d316441f9448d913612921c4d1b922520a5c93e400fa5924afc95c9233258a4b2c0e485150af20e2424685d9105613a43f28737001d230e15482ab225d22de9c582af052e4c3a45ac2a9223d22a614e828b24ed225e14b82a325b905560aa802e910f00cc6b148838c0a12c49d8487f9c6a5134a21418f9242063c882415984460564a9c86de90db0c749e7486b80de01ac0764859820217cc77041b18a1e4fc2032c06500c606c2241c48316f65512427c48102420432409c813109e45e422e915a909f114422991649027457c8c347978d1a0d0c36c407380e6594417e94288f27029407647678c5e1d9a3adc1c302a20d040bd470b8c5a121c338470587860f642414071a966406a008c01100e11c06008957a89230044248456180221582369c01111691a7e008887e871b00441c6469d8022596231fc0112499181e00895288bdb0044b1845eb802248aa2edc01113b115f60088ec0844b0044112457180223bba2abc0111fd114fe0089638899b00446a0409b8022026a265c0110bd51306008961c892b00449e2443d80221e4a21dc0110a7d0f8e00885ec86070044ae3426380225742109c01128cd06ce00893be83630044a1c41ad8022528a0cfc01110b104b60089414825700449f1410b80221c2a076c011036503a600881cf0d761b142d394a30a11039632e8610815b1dd4398966a813f13bc2b8409181ce1cd2043c4f70c2501761a5830880272bd43ae8be68023004405680e502ee06c40098091013e021c0748e531b8604ac333805d0d3a18ec07683cb1c4503b607680e708b634bc2ed80ad01ca3a143e587d10f9a1f5c3fa88410e6210f421d86070aae19e4388810b07b20fdc6a48e2f075a04b424a88dc825752a40d840e981d206c415782630f2e52a2074c1ad03620244266870500260f8c02e8e03033e52ec74287d50efa39b46b983d90361021e0d8819f00261334043857d296a0f141e3830300ba130426580ed0d3a0abc02083bb07c652ec4368e091d99021e009809f071606c40088e530bb638a40748dc3078a0f1c22d80e700ba352434e812b006a021c3e5886d0776388a043c1c90e56021c07681c927e61dbc3958d570eb6084c1218e4d1ee2382a2bec0131bc20abc7bd44cb802635cc1578d4287c7004c7af82af1bb906c600880ad01ca06c40bb8dee8363004c7e182af1c75004e0088091015a03946e38e3b0022024405680e51b8e06c47a48011012202b40728dc70da6004c29586150bd23ba20d8c1b1002202b407280911b8e5a547ce84591d2906c600880ad01ca1b4c0bb8091002613041f18dce835b02b420380e4802306c40d68091015a0394265857d0022130431f81751b5915f60d68091099a0aa46838f28899706b42658090836306b429180910cbe004cadc863f1dd106b60d68e531e620aa47e18e03012202b40728175295236fc3338010835b024426681ad03621c1479441b19c3a0abc6eb80ad01ca00440ba8d96835b02b407282ab055a370c0d6801102ea35fa0d6c2ab012213343828e3a834f03d4b5c419f884e5a54b4d809e8123098c0488f1b033e3bf41558e18833f098c0488f1b015a039470c82af02ee374a0cac0250455024613180131da202b407281ad0e02065404881d705be1e1c34f8e190da62d142958a831e010656291826300263b440d881ad033e069c0ca95b88027098c00982950522394c70c84cb8c7e38ea009c26d0996220c265829704c63864265810504da02b407280131b8e15f22efd2291461132e1368263015a039426585df1ba61304b0880128997) (ReplayFast.packedGroup 6 0x1c9c0e1849106fd1e0e2018f2108165202032c3cf00ca0c1c3c1835f08061244a46478388061e0c0608f208f0726d40328307128d124e6ba8488855b0a1423684cc80cb0194042c0c1080501a615690fe80cf2a0c5b8406580ce124c2018363008e0214248806900ca26d445a44938f06019e20180470926287c0334783861201a62018363008e024c2498a1f010a1244419806300ca538c0e182630dde1e0ca5293cf00d21224a66497f824a12041e3848481fb03e407e497ba8360f1c769440388060f3c50a481392f6204c230897e990b18bc3344b7b990a2b4a567cacf05ca2b4a50cc34b0305285668383c307b60f6450a8a1916f61c9ca374b7b8c7634ea50cca1507b2341c50c8b7b28e218425bdca1916f6325a472c8e52681325e5b68b63192e2b2a5bdce8916f64724472c8e523012dee8e49340943345144da80c90212451a50aca151a821c9c1ec83db1f8e0d9c1af8b7b143e124c6838d432862381c328806726d602540188243128a1304a4b8d4527664c3460d8a19239d351629386070d7616c26a1c23f0e6e22da6a0ca150c760f641ed8d07078634ee8a280c90212457484a916722fa4434b37843096f728541ec84931a0e0f0c708862d16f60c040cc81a90e4e0dfc703936b012a17ac36f4a1585c60f640498d07078601dc184830706be384469d86110e4a34f41a68a149a7b16bc4cb86bb1a790d361a682409a7b02540854d3b87b20f0c1838e1100ee271c18482e30dd62eb45d495d9174d34be2e493809a43448c22891269a374aa4894845f2589345ea8693ce9843449461092b6889b2decb6b81a10bce11349d64d098552336a683c3d9079e520267ec05f24a5336e14b9276969b149c5a64cb3a35e3a549494bb38eaa2eca651c7d51d5932167d48ada8cd71c8c3354b41aa2a2b72511c6d1275907560ea8b41144531f6151828d2355275654189fc91df23bc50345918e4a27522c6c58d0b21271e4e388b698d30d2c2dd4c3b88862baa616c27b05c123be47790ff054a44ba610c2af23650ab615691c091e723cc5654c1581f62e82226c5010899304607a93c89387270c8de4bd98aae42bc0d949b5936a0bc417a8b9e8e8346e43a0927c975f4ed414c930a971b1c9c7034b8b98aa0a125a9c5930b1e25125a6cda90b61270e4e1912c91b30d8c31786068ed31da446c4adf808a2b7a5a0c1d51ab2117c9dc4b2f8e461b624c1c3631305288610f8a20965303b4127825a944b01145124067812a019c9b54b0f990a53dc63e4973807e25ca56fc03d0082424a563c6f70dda19a204fc4f7013d2af622893a4953b2a745ca8fa917512a765c58b9506722eba54cc40d2b192a3e96592a908ba4b12542c4ef0b6128aea01962a94533ecc5df4a2791020972512c03f2139288e9c68461270928860f7850885370a6c93b4a1f803252b250eca1d05520a4489d4a1da5d20a5c8a94739a25a1ce48de4a1ba4224bfc14b916e9433144c1354a1596da2b2c5b495d916c9284672c80b3011a4962074c5ab01d1168e25785a2941f06ec7ef42ef8e1e0bba00ec093003928360dc8a0c82730bd409c48a7ac16229a452c4ed1149017e01f805e910b024c4424871812621c24edc5f113b5056606781588f2f1c943cb47e781060204049802e835b075c0d641ddaa5e2dea0e4c1c903b90bbe1778d448bd70d7c2f544e782a21f9a219c4e7086528362db8e3694170d246844a09867656c2503d11f235a0abc9484a0585520aac8a548b5a50a22d48d64a0381a603b2500d37d270611848ae49ffa22e0a5c91c49fda24646c414b927893f746b488f829724e927e695891b1055e448a081c5e9020527de1558295239927c65cd82f115b526ae16e895510650b664d581cf05b127be11d8c55045925fe22a897f26f522364aa888c93db0bd466549eb85e60bc459f49e9a3b63a5499347b78f6e0bc41728b0e81fb03f407649e79ec2556ca1f46b78e2a1ada3f9cd0f19520ce466347a78f4e1fca4f2cc71188231bc70f8c4893c74dcc00f8fb8888b00ac222497ba75225ec9bb881292df1c4c4b794dc91ef23dc57b82f11811277e9938a8323b50c5618a810a8ed304143b4485f867a217a3a1c74304fd27761f182e08207179c08149db86420a024ecc86b03e9275e260957693ab1a2c08549d38df21b6a4e8c46308b64d224e6d5ff089626620d6c00703591cbeaee872e86d706e41b549cb895e309a359c7150d6654d4ae949c9804e06040c18049112502a60d080a91065271e225890093870abc96a49c1822a2f82422ccc3198e2c7c6668845198926fe59c8b3b095a2d024dece9717311a7e181869e92e7010c84646358c6a25ca4ddd1b125620a6493c49b989d6539a4dbcbbd28c22e824dacad305e62b7a14dd2a1053644824d9d1af25420abc89049b1808643fa4d7c51929f126ae4a782dc814b02948f3449182de12424d4c94f05c126864d08202876b0ed42228e6a934f1a5434888d0934b2e3433d8bbc8c931c5c32449a38a36147ca4a922c8c1f130430749a18a8612524cfc6ff0de219b2191cd2d033d08961918224933b223c334499b8c0e16c24ccc697232912460b28490932f16ac2d3894e932b0bfc10649938996525a4c8cf4f2835263eb2882068ecf1c9c3b3498d85f208324c4c1ad09291b36b3282828d871b0c3664983929e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13940bb85af1e020d1419a80930b2e0b8c180969d0a960ae40f785ad0b5222b48d28d9d07f20ed40188f0b228a032435980fb1ab63ea467246b3a28a0ce46ad86051b1e269435943399a4e33746588339087e1ada785d339151e26ec4d6839d1423562c5084f01861218441828207059622dc1848207060a078c0f4949f06c605ac0b084e5140509f60f381e5115a09f44444eff840e0c2277ec6911159085e237927121f2085c9c44efb9d2a470277ac3110dbd3bbeb2883de9dd346ec54192aa9dcb1394086883301ea0b82616c87104ae06a461683109db73b6c1ef4ee18f9a1cc40d84b1b9f820cdc19e8b1a812302443e54ad995c22b642568ada8b8317040854edb8c0e43a40854a159d2a28547664e839d062a0c76642f78de20bda50ace95142907168f29241269a071482f431b8dde0c6a76ad4ab2435048e7b282e102464692768ce290901058e0b6816301d93b3e5ca8ba314a25ab45d54e3385520aac8b241c58a6e33c40e245c1835a17026a6ce331a9a4d62766d1e525c60a649a845f1a9be185c2f895ce9997060c0138449293a054c27b84ef030212340ce94531d712abe666860119963444557850319dd3b0641982e09d6f1a2c2f74cf189f21474289938c999b33346898cf10a062ac2729d1f515064d42711ce231ca63ada75cc4cb29393ac69d58eb0957b2af4b764eb7a3ee4802758d37908a64e32711d227242e47ea6a4d3b9270a115c9d34cada9fe41b42299076992750746db4c8b991612b46494c9d993a333419b8cac957b2af422e8e22957b2af49c14cb5896212ac05f85f11b6e259419b8cb49977352419e8337197535369ae845d269534766a68cc6970b2e1456d8bb9173604540114339895e0ce455b8cf50a063472657c15309410ce619c84af195d25ae4b58ce09d5352c47694ea58d1a1a724fbc9f727853a869108a83270527deb2993ce89e327dc2784e8fa926537a2ecc2910bb20aac22892f89cdf27dc7378e8385220aac738ca8325f139be3068e5388ba114490c4e4fa0460a548084e4d8b5e184271dc03f2cf124d61cc87cb0faa501c3a98e3b214e42a48568935213538ee72c80b3011a468271bd423031d27de4fb922705224c42717ce2f1c6738cc14a969e9c674c3c14892209c5f4d74972829923d938a637b86ff0e060c52711c45326e9387636985089c33323467f8ca91dfe340a70ad34b150647b26d9d1d118b9167e6d9859e9b9f373c17382f517d1382e5ae8b6f16d215c65048b62832b164c19481950ae1129e44d84a69c1305dca604e039cce36742844d23896212ac6914dff8c023ea45d04df5a0be03648704def90ae1b5a1cfc39f0b411e4e0508792844b442411244cd81ea133259fcb3f05e62c7a07ec02101a603f26f4d319247a413498f91d50a6e39b4aa9948a9bc72e6c19e8bbc9bc33dfc5af4ddd981614cc6194dd794b2293c19c8a4c9ba72da42998b5e8d534a8494f86a92535373e57282e915ed370e83780d921cd36fe5278fa914a5255e4ac914312ae452a6d9d435073502a60d480a89b5b2d7ca308b689af32e2419d8ba08c8721843214d75834601d26b9c50700ad35a66b482a5051e40426b4d04b0516408a6b1d2db23ae0a649964d5981b2435a577d46927b12b3e98c8a8323a927660d689d882672d7c5ad813316b9269e6b98d629173074446a478da79635646b492a0805b4a2c01691288e6f3efc437466d8b4e14222c7c58f0b2604b232bc673234919362da8cec8a8357aca2b8d3283c306e4a47402995962dac0f080290f0a41548ed933d1cda2db45b487730fae1504b17932f07722a222a0c1bb0e2e3c5c5b141e180521e142a88b6d16d206ec3968f4d298a150491f932f0eba078445c4581932e24b2161c537086900a631d802921ea51f46bc933d20aa476c73690750eea4cbc39882c3247e1e347e389850b022d7a23ac3a308e9015e9078ace80532da456581bb005223cc6ba8e570e4e18bc33685f706be2dac47a85690aa22dbc02b812d2d2217a44408b591b32291a02bc8f50ac615a433a89a711362d745b3833b15dd00a65b48acb03762dac2b185690aa241548ed80570bee193432b802916be395c5b788a302920cd45ae867b19722d8a014c1af16d623d42c0819f0b660254014458196d22dbc76f8b6280af06bc49e899f26821604157914701ea015c5af8727087a1cda02bc2af0a3a0aac38e85390186015c4234da78ad223526cbc86b2a250e060e1838091ab195c326819f098223526c9c40920b5363e5cd8fc7170935fe14791aa9af323cc393843d1aeb2b2c1738b5a9ae74cd48f682a12441243648691d49ad30a948d74d63a3b64c6c1559340850b03f41424d59a7964a12196d5ff28465b3a0aac32d065e088c0aa4d57852e4b8a6a6c33d1a1d1a6632d84c10d312a1627e8a849a93327c19d8ce09a8b425c14b90d09a87442ca5b4701809205b40b18700923f34b448f4d41a72647e269dd0cd053243b254ad0fd152a42c250fca1f23f5325e33484cb11a12dc65ff80d51831287e9c4829925e51a6634c8944942b0aac14892f88c1b480414a91c6831f18340c748b5943a47c23c1c71d0e22343a0b8d351055e45320b3c6c50d76260a042c17102ce03b2032c08500c9100e0b7816501d90196032840307b21e0a248cb950a662ea2201c40306be) (ReplayFast.packedGroup 6 0x4acc9639075206914fe59e8a3904ce2c7a265cd2b19ce099c564446fa54e4ac422992aa8493560c22a958884674afc22892a8838b00e40218ff482470a548e040918122092409182330de21c1c37c86ff1db6121c330863b0b16083c17190e9038a29241fc840d08da41cc7748447167222520a3c533028e2e72119c309049202440e2cf05040d048e1fc80910492094410385bf04361be437f85af0b1608cc11881d105c616b420688ad0996048c3308487153a5594a8884491c4617d454181c51bae32ec1558cb508dd048e10385bf0dfe08fc2f481230601132e124809104a23bfa222c20705fa5942124c3f9088a14fc1df84cb049210340488a49046608c410781d105c62254184863b0cc2199424381cb0586332c456961907c639ba124c445099614fc0488231041e10345248ee903ae001c52482e3112a0c243308665090e3fc475c969d1cde0922265c40d012208cc11884cb14434f7c12e4a1f8c22472472944cb8a7e10342d68091088a16bc118821b05c62a741b281d106120c04330866505962884265894b9d06388a29fc4450a7e0ce244acb77172a2eac73c8a508a7f024411982310a7e1a4612e81a3033610340c0453f8122086c1ef84450b5e08c40e8945d0a9a103445683550bce353464e80c9026d1116048820703ae001c2d7823304620b8c22288950a7e1984243892505fa10344a5950d0d220ca4223818f1d0604147118845156a14cc68e8cb292975a3cb3384e5031d14fe1df81d10e52075c003830509120b440f5853f115922562228091040e075c00385af046207442cb821b03ce078c2d6840d115a0c143308665124a1a74265889b1d06388c4a544458122081c2d7858b046608c40e8859707be19cc2a6889505fa594410d85ad081a0edc447844504fe4f8470181dd1a9a252e64e89a5026d2256048820707be15340eb80070b5e08cc11881d10e5218447cc88ff2ca20b4c45b8edb09ca3bf4b4740bd816e02f401747fda5523a548dc47b58596599a0eac2931a1246aa048c411012106c61558e952561062e8d7929d205e4a543fe8e6c81f70b4c18240918122062c3308e4c812308dc04881b100a21ed4103894b03aa0cd42cb82e30b5e03ea0eac18b077e08dc04881b100a21ed4103894b03c6103440981d510b20c1431d889492970cd40498597156a079c0f285af0b5a10341fc894b068a26923dac23703620144048833503160b8c0648a49077e16b4206881303aa1ed442c844128451ed66a98f3312a214d421a8dbf1506180c246c0d9216506c611b834506a205840bb8091066a165c17181b1040e2aa407d81e329be123207dcabf14623ea407d87b4891b08dc19a8091031605dc0b08351068a06c41038aa90126078c0f385ad07f20c1424683bf0c76121c2248e231c0233c454193d90eea1cc47118cf11a96287c3c08eb09553024c2cb8ab503ce26942d683f9091906c60c5823702c205dc04880930612032452483010c76090c15c85ad07f20efc2438a991c46152c7008cf115064f64b4e87730eea4fcc3988aa9042e35240d8924a95533ac46568ef120ea491a54cd49d089213dc246454b9c462a0c6a58a1f1d6241d465640918a96062c554820715323f8499c8a91077e1da44fc8859070a3a541ce91b72336403c87f809123652aa654c8aa894232a0c4dd454b846e0d141a88177066a0b8c2a58a11279e2a744db8e230c0a2c5a2a5c237031605ac0b084e5040e075c003886b0a96280c0698305090e04a22a5c237031605dc0b083511dd20fe42d68207068a0cd4049859705c6078c0f38305091a0efc31d84870892152c59cceb1195a388c83a8b2395064a8a2a5cccd0d66152c70c4b19a3822c5e54192b0942308dc1a8833507f22c5c1cc4a0390d60b445014399937626b45128a1107312c5e4db89bb0c0a2c3e54191c095530b8c2484aa185fa0372048c05b0121037606e84889523427474a90c085874a748179293058648c2543c309133b078c10347b5976a2a8232bc1a302f7066c0bd4441adf630b20c5c5af046e0d14780818b0882195c71886510d4a196c2f287b5040e0bf44b5c67303f1195e45b93cf12022ad4a664441831601442d782371e0211042938e31275a194432b820703ca10348d28da115d5195e1808c2d2836195a220c23f0dbe068c0cd840d02f9062e2d782371e02062c22047b586020d8c76d44418672081c17e8eee86732924a40418b846e16bc78080930b5a16a40c5825904ae08fc2df81a901a207748d2418b8b5e024c11b8f0105c60cd41a2817702d616b42d4888f06ca05840828597031617dc352865b0bca5b4c26081b317b216cc087949f076a52042208339150e099c64f8cd50f6a31fa220c3171f5258045858b170f6a2c8a1dacccd0d6626942a58cc706da342a0c5c23702d605841b2886b0b5e024c78082e3066a0d140bb85ad0b52223c1218105158e0ed417e81e729be22b44ce85f50e1a03dc0868031084e165c8d283f908823c2c4d2818b06722a1c133896b16323382543ca8715222b0c55b86050f69062e5548dfb103a58047d4880f031604544b28b0e95532aa42588b198c0a085a554cb35148a2cac2818b56934b3334359854b0d6f331c68582671555152e8ce854a8d6733ac5548cc50a0634122a5cb19163e548c59c43b5846e05ac0b0836510d6)) (q (ReplayFast.packedGroup 6 0x372a65aca6b185e099c6024cb19b961e32441c883246932b629f8c9798322f7c8158c1c95332a645374c91852a46aa54cca99181214e46184c8b83c637c2319c4f70c663092546c265151930b68f18a8326592a66692853319c528168f782a526bd2436a5f95ba91f7243454c8a0511f64412502c2a1053e444a486c90d121f28144874bdd936a287c5894bd98dde38a25ded28d24a642f494892871c7609ca5dac5ff2b7d2ce69ee931c943f287cac88d512b3e1bdc37f858b0ada260a562c3d107a6083254cc2a3053a0a948ab4a59995a41c250fd59103c6087410182df010620ca50cd43b148120ae1ec83d704190da6415836924da4432415d151105647b24eed499230d272617e820704a23ee249cd1292596118496248c1a7b61da2441d115055e463a41ecd5b1781116e960912b08b64b423ddd17b2762116c9d040e181c24b32390c40900e91c262248153153113ee55a84fb0b9d143e0f2872089f7220c55f44f9896211aa1c5c7bb143d038681b91bb20ea4ad203ac07501c209ee1008064847f448466d91ae839305ac0b08212834b33c427c92010a1e47f2070c1a509f607240d280e10b5e11b474641c980ea019403a81a501c20f6411f8277290103862d681a500ea024c440824313ba16bc03281fb11820384206827b0bce184431d866108220fe40e4919323f2487476a853710790726541937526ca439c924936d071614ec030803d011a072213dc27b00ea24e40d2427b834a01d403281fb118216b4049888107b21c24182827b116d1c2637c86ff0e11069603a83d900ea0694032483d8a2220f20d2c9dd1392286472686510cb601d4206809303f6153c45681a5098128664e48411081a286403a806503f62724208840d158a18ec17e81830462096452c4ac580ea01940fd89dd139216b42d480930b5e0c143948363129e153c45683e3116d27264ee8075012616bc171806503f6272417f82fd039622b459c865b09820d940ed8ac517672a0c7074b3980ea024c4ee806503f627240e588ad0b5a16a44478ac70e13012438496230beb03d42fa49c99392024c1a58b38939301d4206841100ca020404980751672070c4e44b3980ea01940fd80490b5216b4182894f1dc92c5e4bf8488958b2afc55a8a310b9e27045394ab7a3763a5495548c181061f9c10e88c094b32adc55a933913f2270c58c8e9514b20e5a55bc901284622da557d1f925e20a449a54a599dc2463a4eec3c300e926e68b0829725e924761bb872891fb0414b0048ed93f2185c4dd487796fe2f041328a588d23290430085cf976a2b12048d077053240f203ac41101220f5c03a45cb8332121203ac0750b9602443318e068b9702442d785cb28be10344dc892f14b2294c4418a508b97024403a81fd0696381c0e186f10b961034aaa45cb8b96195ca5f825d2d1d172e27286912d1d132e3088e2e80fb01f424443b5955e0e663028603099501d60488075078a16bc33387290a42122418481fd0ace0c1406e83630c722474769407d8b960c12036c06d01a501d604880750b5e01f443b823111da1484180866311b20ed4049865f0aa2234419a830106c6165c171839907c616cc47e8bab0b9e2e5247ec9dd151d0e663b48177151e0fe41cc43b5949209644388bdd076923b643b82310126024403a830106c601f433186530cbe148416588fd0a861da44dd84e502ee28940b0816b1e16365c4768bd893bb05dca6b48fd80fa0244331807506022364165887706c62924049865f019222dc32986630cbe05dc0b0816b157a407c64b4877a90208dc03a85af1492086c1dac92f159101f618480758b5e024443b80910ade02442d781fd00ea08c42d4807d0a420d14182872901260ed49e782cd1da2520455f8a4114622ad453d831703763c5a1dac6b9116e05dc55b948080fb14842cb82590a7a095c0d482590df216cc37f8871066a0b8c182844117ba0b84028893702ee36dc55e83b480eb02442b785af0c2201d404885af03fa0c1401382370b1614844a787290ace22b41b18027081a4f8447e89dc80eb02440fe83050ace148411b858b004e253c15c821d043610341e0956527be4f8403a82e1126e21cc55e8031125e01f2587d08508ae41f203ecb0f1d2a49249b2807d20dd2c3e8c9920300fa406a13cc94f04f24224a4d4ab784ee2ad455e81af1d711d0eb33869d04aa1d0a24ad07701b243b2193c35f05f212541034091864e0d2c048492fa902370c541892f20350c9e208832712cf1034ab244939da6345c24945318a6239ac13f48c18622095a390c25111110c9e0488b8d081a0244aaa8327081a16bc04885bb09ca184470393df2d1e1bc412e872109e2259c4604a1f956e2aaa460c8c114a5259e3dd88c1a3923a0c50f91c1091a393a193c09105f20d7c11b82071182185ca6f953b27aa0c9c0e1886a91830244498809105fe16bc308809105fe0be420685af05c6081c0eb81051c0e16ec386896709e22c3c3758c9111823432587cd231a5212bc68f496792ce13c458b8b391376180c5874b178dd62ecc58b8d0e976740ac6454b399d06180c85980d92045259e4b384f10f762ada58bcc8d1c3e32a2564ca4d14a229645048a5295872b245704ab7958612bc55b498f85f2263a564cbb317792aa692b8e952335191638c8644912b3fe414b902c8b7f) (q (ReplayFast.packedGroup 6 0x55c39384cb134e287c13e86df1dea14240d1819b275a17a40be810509f632043db9481134a0bac7c48a8305164bca27dc9471816436c4d244cb876a0ce42b7809300ea18cc1fc8147041a020c1028235046219bc3528e310bd215cc4b543b58c22051c2658177046218cc390834b081208d419a8597012613ec5ee8bbd076a30b227dc4fb2901132e2658633028e1c842048e4d066a165c049840d11de13ec1da8bdd185918ce31983388d434214821829920350dae26184c7099233ca19cc06509960ce41e6836b29021c840a38235228a24bc59c89de89970d2c0a3436b87ae0ce603284cb028e0d141a8834b0e4208c419a85970b5216b420483f9081a1a841b590f507be4eb41aa825906710dae0a3834506a20d2c39083350b2e121c9d68ac9195e219c54e8c0b16f622b45cd8bb11772099c1b548ad9f522592350c093122219bc4919511090e1c3456486a110cf27c40df8867228a03241788c1490cf26dca3089bc8d432a7461689590c0a2b0a265c14706a218440a3834b0e42103420489b506a208d41188335185a2ef43508dff2b7d051e2d78146871722bc447855685b34c748ee829125bd05560d681f8828f10240a388670ade1c84451809305b20d9426589a7041a08140408083115a179c2f285e902aa104411b8251071a10346098aaf19390bae1c5826712c90b6616c81470e42132c04988670ade0834102808311aa07ac45684e505d523562b7820d0102081471881f890cf184426542d985b2104cab242d9828e1c8426585271b5218447468e310ade17a4433820d040a020c4b582d905d6066405d890c90cf051c319c721105515ce31780a8828f10242658e8d0bca18cc2f488671c6218449d6806506ca1c84293809312ce030411b81470ae6141c0f6941b04a223548d245738c22228c02b89de828f18440828e8d0bd21794451863b00ca0d942cb8487071a19742d982510a0e103402b81471bd245146bc8de3170615ca319c7210996184474688a30bd218cc5248057250a46b41489274934f159c0f38204927b08141ed82028d631c3c35845bf8b7e46e2384cdc325511a0e962908301b243ca091ca152356048c65944cb8996269a2fad2c108ae4b42265c7210b5e23ec206809311462e14341866f127a14842b185a9115a223c2fa870909962af2384c0c90f191a0e5c28065090e103404988a30c760f2c1df83d7122216a42d6841107f2248ca8887090f1a03245248e2314b21a0ca9f8a83071628146ac4b8590563042326ca5908de10d43264b3985e2293a0a3c057020a5b4c5c284910a6625940a345f5809e22ec2fa810c940b281466d8e5315b20a941788e231729281659c8a0505420a749134c1393be4b9414591ec955f3b545418aae982315bc3374c0ba3ba2a0c99446839c4629646a4907526ce1a0c9ca4b2d91f602fc9e44aa9ab8a23ea513c093144d2a861a095548b230d7c2c84a99824230ea452c093114923c60e988f09277074449d4917839e245a45fc4c5117d161e376858683bb121c0ee4a918072240a326ceb12599053e326836c8197104420489a701a2032c54881c329c61bc420693df029e1b7c9b59480952301941848028934f10240658075134d053eaaa8181029e046a510c75d17bd24de60d8a650a823032265c937279103460688411081a032c4d382f90386060ca388e8f09952836272811a8c1b183457c40d181a2104420680cb134e0c1450680951b96078c5104a0d8196282e2049480926b2cb4676887f19dd24c62688c7a8e131c24277949c87c732fc664886f198d03462088237081201d42d7809301a2005c04196a3041a080c2b38f05115a3f3439483e327910346204807501a121ce6058f53186d034606888fa8e6f23ec30b93c88e372bb45ef8bcb17fe283460d467d86f647fc1bc45bb97ae29c41328c3689272dac5658b690e6e2d82111d01d2046117480b41b1979214cc5e8401dab0a2a1400e40cb8822032c111830703620d7c66a81c3091210340c193df0b7604ac24983bf1da5124ea588a850e4a19f2111d48d03633354065830901e73c843c640d198220432065cce30196104c20b83bb2d7222ec24493e101e6121476981810dee1bfc38181c312522b12065c0cb28e2338c0d881690172057c0258493019606c467181690172012c25f82f719aa03445058f3e81a355849e48cb12b8a21cc06895c88363032ca3881b084130f6410441b1819612fc9ef82f719aa338c11182e3060a06c47348c1327b61c6a0d8d5c91b9624c499c81b1196524c66e58b190c062a620d8cdcb15222aa40d891b1072e2894b3c4223897e4f8418d93c901ea32c472a95c50be2088c1eb87e70419183661c8beb0eba30ca249c30506c6124cb5b8a031541124e18281e32d6e0372065c411019508a6498811a81970fe41ec840d105633545428ce304520c1430b85bb038655540c0814f02363a0ca588e230926032c76644939c9e183401c8934845310341fc83bf1056335467182f919ca162c24484e509263b5c1144ce58912124c76b83ed1b963a0c5fd91ae99c71034208818299c338dc4094cd588123352249c493091133562d7807519aa52344da91c918590f1e1e383c50419336e14e8e231939335603a882a815302a416e4ccb812a24fc6e54c138b16304ca9b4195832a042a662c09504b2) (ReplayFast.packedGroup 6 0xf0c2068157053622dc18ad62315790bae6178c3515ea576c5f342b187b201f214dd59b0a7e307460c82f9144109e615891b10a264ab2114c1570ed21394b1188da82af384421640d1828e015403e80d104520f6439181570d760bfc3288255290108a603e83d901a2051c0d781570a4e184c48480952901055e02a807d07b203440418147081a51c40ab959b0452271a0abd1b925961d0415796b72251034603e83d900aa020c0408201028e024c542827905fa0bfc20883f9081a3a345638157088e2af4acd80d084f3051c542807d07b2015404180810b2e0b8c20883f9081a5674065833504f20be41a9950d088e2af4acd85ac84f32474ace830506ea09e4a4e8c83157a132a13cc0931199085e27e85e70d723b440cc96b4834b0a4488e414f812a39a46e54123834a29ba068c59705c6034419a814f1dc5034654282e30306041430b84f101a2527465740d1908a26fc2998c951a1634743c180c280fb051c0688527024601f417586130bce13f436786c50da20154049829b06c60be469e941b042e4aa494c92c5257e09e4228958e85d71aec362852700aa051c049856f05fe194430483df04aa3aec27d429b824651c418241b58b4e0c5203ec12301a21b143688527077e198430985e30bce06d403e4255812a372c1b2810a80fb01f4244830505a212120dac37f0b961222068c055024603442b7825507be33a4316862b036a081a12ac12301a21c8c02a82ff05fa15bc0a382e3090e195420682eb0536081c0eb8007064a1b04496816102d62624435825502510c96391856f040e075c0038607090e18ec0a3859701260bdc75c85ab121614bc0f3864d0e350a6e243856f028e165cac6820703ae001c14d8335125a3b8c2d9836d198e45d458f429b8e460bdc597868d1d6e1a7414d42eb8e460bfc17e80952b36372c19283650d0e1b04175429ba81a563c14d4325812a372c1b2892484530254acd8dcb157a0d9407b844b13261b2c71741b58ce60eda0a7c14f198e2a5c0df83e281a30344091840d00aa0b8ca3881b5151e08a211ac93315062802068c3d702460154068820703ae001c11a84e528e205840b58305133a280a11ac3d700aa081c24483bf0246103411a88c105f21e5c2988768846b0f5c02a820703ae001c24480d1024610340a38095036a24b417c847910260df210bc1fd089d06d60a38dcb06ca02540918055012603442c08304834b56dc61a4123828e2a147468147081a0fe420880550b2e085c11a856f040e075c003832502460cd41a9950d02a2069454783df0ce60e8c2a486690e1a24da0d2c05505fa15bc31d8147150a165c2438447034a56342378617032a27120d2c1a505c6333477186b311da28941cd87cd0e6206d40828845029f3ea40a741b5938606d4b1583e31d2e16a2091c217046a01542b7820703ae001c1929481042e051c206823500aa15bc10381d7000e0c9417e8a85090e338c30b949d1296048a192c05505fa15bc0a3840d07f22a14acd8095064a2af456394232a2252c445b43258c7619941df8487124a0bac1a98321064a54342a094b10a950bae67086171d72252a11ac235042e051c20683f9150a015417180d1060a08a41a98a8f2b1a54341df8ea9091108d60a382172b360e640a38dcb00aa0c144ce83d71d4108a62cb80d1066a16b210bc147081a1044ac28a8500aa0be417f80cb06ee0dd411a861709ca08a4641816105fe0be4265860d0c0a3a841eb83270486085c2588bf5186108d602a82ff01960dd4206841101260bac24a81fd078208d224ac0510126081c33988cc85d7051c02a82f905fe032c1bb8411081a0f5c10381d7092a56341754495995a18341a788130c0a1254a1189dd1506117c88945ad8b5a10fc23a8cc6836b06d40be45ad9dc60f8c7d489350a062aaa2d4cb3b19fe343c64695312ba515ce37286b08a83204ca118447031e27341a94475837e25821a7ca5d14de0d3c517437d992e2bb21a7d02b14d50bae64184ca80ab0bac02a866705c6154432f834f028e3c842068a8f1d9d0d3e175809300aa199c329866306fa2244331865f069d0df62908147035e266a02ac065028e0bac02a84750cc20df435d86d10ca2196c293809307be13ec1af83650ff63f4c7518e9b0522383a27dc6071c3911d60a38a851d1a01521dac37d19d218ac2d583b4832b117422892c280ab0bac02a8723032a2b1c6428301069f10341a786d8832b0bac02a814705c6121ca388f21081a12440ca83351b590656ac68723165e534c343868d0bde02fc71184f10bb204da02ac1470b2e103402a81951e42019454783df074613ea0cac2eb00aa2b1c0a3840d07f22a1417d87270cd218643169073088e2af4375806517560f7c5d48ba717063efc23a4055828e103454282eb0c760b8c24383d9077e01547908de1092226dcac68605293a4adc96a85350c9901562cb849305f6199432a965526d6025402a8925032a15040c783251c15150627285eb29c513ee5d58ba314a21e0c2a044cb97be307460f8e1f17e10bae1758308876b024c33643398da2568a175d471028e0bac1bb827c85d7051c06594712b4509f66418e0a846b01446d0817d1aea23320a3c5af08120ce40a383b50ade01d410680830102024c2d685a9111e081411a8231066a165c319840d07f219bca3e90f50ce2)))) (q (q (ReplayFast.packedGroup 6 0x832015c02b1dc91116222820c92c30d9459448bf8e2622fa3a1d6690e85075619a81d48c6313dc31848b98a4622e20b3c52702cd256e25d80c118d125668508a8321ad252e0dd954084632a1c18242258b1608c46d88224908f12fc9ef4657855e4e3220cc9130832195a336c66d22ca2a0c889466d879a19b4897884708164262423d18b108e10248c648478b92143406c803313ce0fd48b8471780b6211a336c3cf201902b602d80370cda4f644239075015a06dc3b987172d0e59b2354c28b014d18c6318895a8b5f1be46db8d848b5b1aa42d785ac926f05d436e49238072248a46bc6ef0dee1bfc0c248319506076a055c40b03b602ac5418d3490130a6474d46cd85123a6a358c65f0609105e20b80548d5f58f40d745f19062272c619415782ae112a2d0c2530475152e0468e5c865705442f8832a883f38c4a7043c9a0ba0a6481d435b86b60d5c5ed41c989521ac2058c0ab048102be3c0966b075a58bc4049680814f4a0c8e9893725f2147c053931708220fe486a869f2605029e8e980af247624dc97c8eaf0eee50cc3bd87d30ea21dcc9ff8e9507920fec1fb90d5262237ac366845f24c24c1c89f81d1014e07242d0854b09be3abc3bd8751008a147c058954b04ca002c53141c99df21abc97680b101b2412c0e488a08793474c49b92f91d5e1ddca198e95083e4c549818e7d0792103c988845f0d5e44fc0b992ec8793474c057923b1d5e1ddca19851f260650fc3bd87510ee64fcc86a88d7118e0994825944b07924bea49bd1d3081610241fa90d5262e4c0c462c5190d3d107e8e9841f25f2102420583f5262e435498185c91189107e54191d2815f474c94180af262a107c2e49317081239c220fd1d3015e4c54289841f126e102498b493792960fd4981857923a6376449b494ba3a602bc98a8513083f107c97c493788164352057d283126e43544a580af2095235e86a88d723a5252e0ff8064926f474c2058e70815b144c0568e6c926b144c02d866c925f18bc33548d791ae4c0a057c0af262e0364497840925f124be8e9851f27d102be06c91d3006e1464a41877b0ea202bc00588468b3f145c2cf49238b92143454884df0b3d1d3e045874f016515ee2bd8e7291871c9479040699366230c034491d96de3c8448e8b5d0cf6291c2cb8b69037e070c49194f5066a19241bc492396d22dbc48fc4b116c52476208840d15410616085838d2aea061248dc595083524360468e7d2ab6552a484cdb305e60bc45824905aa0a51ca47ccb3f13d627b2476c0270e4615942b58dee9133226471a48eb887e0dca44ec609113922ae37788aa91d3051c12041719c6605c2470c51915dd2376346927291b7372c3b440a59a62029240bc6d5105e1a24343889c814b02940be45f5ac3652c434386d488df205c1ce419588de06542fa48d5a51e42f467e9286919b0814032482f92221b5234fc03d2c9e3a2a294c03d006e3f9a279ce592ab63892040c52900aa148441780810a4e148433788d48103149c290866f09e60d7c0e18411081a236c46e80810106032c466889309ca018c34f48dd8fde373c39648db8a4e148433787850e59235647b872c89d713bc2758d14905f083401448118dba32f4af34807822a0b9c507480580ca00a20c6c61f0cf210a4af98805100e2044417818d29ed23061788532916b1c643898c38915b01d42f7402b803600ac086486784fe0a040128974909735cc4da484595be25ca406c231096d1ede28e851f26591e5e31688e88e77284c579471b88ba3a52386cefb25611c1686d933a8db31bc44e9432d86820cb236bc1fb00c91b362288de48d6717fc44c81128d4b042c167869c8cdb00dc39d4663897e060a031c06301a519361e580548c93102402a462b8c5630ba31acbf9091118ce25f86dc8c573ea460345d98e3217622f7c34b048117ae08582d311f1176638e8c348b9b20cc18245878e46161c752891a82e305c48f245cb89d613bc36641b58d961b040da45458a8a514a061c71f018516ce0ab88e08b5f1ab446e92d68b5b4b3c35592d089d31b54a60891e83bf077c81942bd857a13a436a45a98cba1bea2c3c6f10df21b5a2c0ca830121152e28c884a8a8314ac32d8b53120914c635c95fb076d1456a638648885b15ec21644f1a2424a5c22c929289af268410644cb896a4c5c9168297231912564d1946488eb0fcc27e80be810f13ac043444d8d2e1132227cc1928c22ffa226d5952bfd111e697937e885b145440643e39aae47921ccca1d1ed222d21bec07504750db64d791bf0a1a46f2193d04920420a6484542b185624062192d39f24260a6498042b1a07e0a6483c429b98aa23ac4f74247887e11d210bc43f042e06dc54d4229971e2dcc1328a4c80fb2974537862100fa28ba10bc43f08ea2c92090c71309ad03465b38b69095a2dba03eca6b048e29ba02ac093028e015403e81fb01a20ac411482170c5a0f0c382812107f2113210bc5272b4656e430986d10d8a085a114c2b10536034402a807d0106024c1e182288537034402a807d03f608040a38093012a18d4158829b064a0bfc316865b1996161c12a43258536149c158805500fa08040fd80d1028e025431a80932b461b142e6866c8537051c04a80d100aa01f40fd829b05fe18b46e5825d03521c1214dc05500fa0ac40688083028e) (q (ReplayFast.packedGroup 6 0x13242638f351ea20f6c6a7805b07561f7c3be8993a90638824c7c3b907823d424c3c9251e8e0ee41e78f6b1aba04d475e4925924a261a4a2c91728d924964a288b30a365abc01f88b9131e3e4c7bb892508ba0fdc7e5498f8a365abc01f946d0f961f443eb88192c9a3d8c1fb968d1edd261e4a2803f1172261c1eb83d91ee63f546b3946d288a08624c3c8b30a365abc4c389898992130c67649459166146cb5783bf128a22cc4c3d6b107ee3e0a4a2c8b30a365abc01f88b91c921f447de8f8310325a2c1fb8fb0925b1f6c3f283f92cfe3cea494ca2b2c9924967248917a88a5932485c4c5098612f468148d788ba118c6f948b391663f7445cc4c90986051c60748b39ca222cc5418f5c843313242638218916722cc2058dbc916722cc1fa8f97118e3b2a459cd7111660f6c7ec48b391660f3c7ae48b39c365a14459840b1eb922ce45983fb1f2d22ce26484c50af20f9ca0387cb1b811f861cd87e12d11225e1e683c1128e256443580d9112e475c8ec8f6723c1225e541932b264621f628c871690d7413c418ca83202505fe0a8834102fd202620e82c91a6508966d482248e9b1d348e7828b112e44e23fdc831156a202457f886b0ff61c9c40482e328dd21ae1788c5290631fec09f8b7690132024629883106962f2a418c7fb1012227c62948098a6631823fdc7fb18a6318c53c88090a723182404c7fb18a60bcc63247fb95fe2f2c5bb8c6518c23f3417c875d187d1cd617882e5161917ae25f8d2c83d707ac0f488570bd5116e8dc92c92186231495c445388b61cd489384530cd913a604a86df1b950a9e0f382a6877b024c10383bd09d10d764c3835d0cda0a5c053435d85320d723ddc0d910f91e4e4c987bb0cda114c8b947718596276a39ac45b08aa11849614007800e263a36dc0070db51c1e00388d68afb001c2be4703800e1e4a0c2c007030906d600381b48b0f001c2c346a5800e1a922f5c0070bd50c8e003832289af001c26b4541800e150227dc00709f5170600385c082c7001c0b144cd800e1332380c00713ad1bf600389d88deb001c6d34285800e0a12369c0070e011b3600388b88b1f001c2c74085800e0212201c00708051636003858c8d87001c496460f800e183a357c0070d8504a600381288d4f001c494469d800e262234cc007128918fe00389248c63001c4854607800e21aa2fac007122d004600380108bdb001c369438d800e0e322edc0070d391586003863e8ab3001c3034537800e17b2279c0070bb5026e003809a8983001c260443b800e10ea181c0070605084e0038212833f001c0cf412d800e04b2095c0070255042e003810a81db001c076437184ce51821b2c20d06e20304072802886c7001c1288560844f117c11343618c0619b21afc28b054644d2156c2a50cd903f600382ad004a03f215dd0ff224a44b47fc80ab01590a9e9f78a2681d3001c0744295800e59d4069857c85130a4c14a424b843608e2122c735049508de36a868b0be9089600386990c21082e105914d08164244105914d044a455488288c507ea453a113c45d0cd90896204914d04172a0c88241db853a0a2414f9100835f00f428c84f28357444487f85c9221d02ae28c851325a501863189008800f06ac030800703ae02ac10383d3035d02ae10582250156076c76440ab81561abc74f41db9c1e1dc440441ab879a0182055c36106c606ac74d8e6103563a6c3b880ab1b9106ae1458e0e81570a9c7644061835602ac03040b18c421912030c23701620d941b080612cb6001c29b81db0a220d8c1af82270b920c1431d8559107e20ec3be94331d5e1a9a113c061000e075c1b08707048a01d4113424581620d941b080612cb6076c2888db91c961a7c7c8406180c20b8c11b419d828e08ea030c06105763a1a030c007048a0aec0ce8d911c2e0f0c45980611e050aee37e86f50e060d7c1be8254846f02c42a8800703ae23340ce420b86ca0d7c524419d8162154400381d706ca0d7c1058a488163067405882bb015623a2058c237033a076c1b083651cfe596c75980b12a6e587c7628d870a2e1a7c70740b1815602c4358c075048102c675180b11d3e1dc436640b18d6201d40588d6a846f083c0ce81db015608dc15d8bb28d633724751829f1d3d06764d2819d06ca0d7c524800703ae0d8c49e856f2c7d1a9ea1f8e2a85770d941af8dca833b0674112cdc9044a1fec76482af1c1d089674d82971c1d06764d2819d035720c4707419d8dea02ac1af87030dfa09540ce84a906c20d940d580750d4d06ae1af83651492001c0eb820307ba06ba0cec19d0ee205dc71e8fcf05323baa0cec7710156076c003836106ca05dc4d182bb1c7a3abc3b9877b27fe1d440ce8fc91bd657c4748419d835606741b2822506263a4215dc1db06c60d7c4d78e951c261ac40038e1705760d8c1b2835f14e526be0ed836306be11440d7865d2c7a58ec5898f08934b076c5418e44934702ac5f649a18bce58a223bc4772d490a5614a866c933727449ab49938f76118422a93a491534a143c691af11520a8cb609120849b16dc126498f85fa276c49246db8a12215c30386da92eb03245da883c8c6344cca0d82828a0b1414318494b8962252a4b9c2fd00c921161ca884492d709444f14217848e085a4b3c9c9041925561b18a02815325540544965931e) (ReplayFast.packedGroup 6 0x340c8812f08aa06820c8c0051e8e06441d887f70fb208641ec8d4e8323041476c80f5032106862078f4a8327593423c8f50832300343c4812f801a102c6ed4005801a0014228812f0313103c7d8412f800a114409783b10fee1f640ab412f825e08643eb87cb1cc6003420783331f8a3bb4291865d2b7104be1ec800d081e3582002c0050f961f5c0974005898a131c00287f70fb204be10c964d025e055e1ec83d707d504be6ae83db1f6d003626184c9098a33d4006815707ee0fe41b5812f066633b40c481911be611446f38ded088611dc6ef819307ae37da0c8c4c3099233b42628cf506d604bc199845f08b23e7c7d8844308ee3dbc1eb81931f890626006812f1bfa117c7e54157898a130c2648cf502a604bc1ca8333097a12ec25093ad083500360ab83330322179ca4e8437001a04bc1ca84c9098627840a98189083612942938a232b3a1a4c9f081dc82af0ccc0c885e7293a10dc0068105025e0e5426484c30d16140425c81a103e6106cb60852714461b142d380e9004e2f6428482e109f6597c0ab8c868323003421b812f072a0ccc0c48fab093e106c2f28e8c831312ec21b400d8992130c67b81d3077e0dac1d9800d190e131467a83ef13c204141998b31031222bc67d82e71e1e064466082ff174906460c8833d0185074e26184c9001a321c2628cf507ee0fbc1f889e106d6041409783950666055c0e985e71662062431688d10dc201241ef41898986132467c83330bee06243718e7a82af0ccc2fb84c903121b8c2618487166239ec67c400d86d600342418e10801b0fe41b581570d7210ec19985e7098a130c2648cf507de2784006812f007e1534284850b07361f2c9ff847d0a8a3c143c582431d8e396c740447d8992130c2628cf506660dac0ab843b093a50a46768699096510ee3998ed283a70ccc2fb84c503121b8c261847d2dae11fc37b81a10946347c73d8b4a82af0fdc19987872d8210ec2f4949d2c36120c0ab83c1024e52f413681d3020a17dc26486e3098626241f78cf7154a12cc7e388af198233ec133833d2aae1f043d28b3105e20aca259c4c309921ba40c481910dc633e477b8b3089071ba4264818903221b8c261848719f22cc477b8988887757fc21bc4c9098a130c67a4193801a04bc01f8944825f10dc21d836b1bb60ccc2fb86e9099213140c481930dc6130c67a8153154a12ec0c1817d19ee0cd459881c31982099caab87c50eb2037c0978f471b9a5afa21dc437087612a46d0833307720f2c1b5852b090510ee21b8407001a37cc01d83f51f0e59fc21cd4172c9110de006843708720ee41e18d4f131e39b4710443987721dcca03967f1e76263c26484c307f233dc4c38f56886f0ccc26484c5098610dc79a83cb07ea101c67a836b2a1a3844b608ca5190e09bc76e4437886e10e423c87df0efa10ec4968f5688f308641ed8d4e887710dc4c94439886e3d44b2687db0fca59fc79d87d7106e14d41fc96bd1ead10de26484c308120fd41e683cf19ee0fac3ed87e52cfe3e347c985c91d690faeb2682191acd003600684b31b35001621b843909ba00141ce43b18bc203bc1f5400d9b5600346dd851707ae36d46c485c9076258dcb2643b1ad3236ac1eb8db51cc61f2c3eb8219077e367a006c6ad1aee0ccc293800d07621b3c35d86d10d8a36bc01384511b4a59f42f3962908f2367c36d843b035a36d46c18511058a000c1fc8da28763003419985270d5a35dc1eb8db5081a36bc2288da50bce5914b14863b1252367a006c3330a4e00341d886ad1aee0cccb3e84872c890ec61fc890a801b0ccc29386ad1aee132426284c71b4a26943e587d7280e1fd421b8dd50872138c27085d51b1a00341f381d32b725b041d88da30b12185432c868d0bda367a356cdab0fa21ab46d787e11b3e20546cd845f08ad205626483cf1a7e10241fa83ad1b76368c3ed87e52d111f861df8daa8d5b1ab42038d9a8d5b010c6d586ad0fa30f5c6da46ad8a2210341fb8dbb0fc2368a22bc9171d090cce22b8333124a12ce1e58daa88af102c199c9251166268c19984571b363d2c2308ddb1c420aac0b98f1e88df5a2479d44578666268c492845711650cce4d18815066600e44de88d711720fec2378fcb135e3e1a237c8b30a360e743e8881911721314261846f09661ab40b98f2e91af268c40a8333007226f445988d7137e270c1fd83bf1365270e45c88b31ede11bc7bb48d7917222cc6f9846f1bf920564d18925117222cc6cd8f571e9620541fd8f3a86670ccc6a783d91e8d0cce4d188b306661174b5883d91ac10cce19989a31172235c7e58e3f008a26bc4e148d791ae38e41ec8d4691af22e4459804508de35b41ec8fbc866722cc28d89a3124a22e46dd8daf08ba0cccb45445788ba115c46b8daf1f3e012cb1149c387f63e1a237c51b08dd26fe10c9445283d26f6459851b124a22e46dd8daf08df11bcb4549b3917222cc7de8ded1f06010c23189afad9a5a224d1c925117222cc20783f71b76366c6d185792d12501c3e58843283e268c6bb49a59bca35f24d1c925117236ec459926902ee3652162c4c9098e0b124c3c5c91d55249645c8925130e0f2c1eb83bf07b23d5c79a8f511a9e04d4755498791723ef449284c9098e261c4c789a3079a0f3c7b98d6700b60eac3ed87e51e2a0fd47c649a3931e))) (q (ReplayFast.packedGroup 6 0x254a388b132522494c2048411250e42f428d967a80c7570403184bf001e00f4ac981e329820c6c1a4893e81171c8c40b4063897e003c01e808b00c61c8c2b7882e80c7018c1a4947116260264a6f800f007a027441589de813b2b14a164099a8e22c4c00795c1097e00f404c8ac511de3c8cacd86032681026650389572b35022ea38808b1626003c03183490d96176c04985ab036a1224a16408b80c61b0c049849880c7003c25f803d0dba0c6c065856f0cd5003e04c864900c60d44007809d011600f4a3884bf1a5a028c0cd8f9904b9028e0be8f9901c50266031809d28e20c141a88dcb06920cd40458769279e0b3c1668099097e24e42274099813a18d2031c00f0116198a007c08b28e2028c1a8834902f203cc9e7800f2b36102c409400f81460d2407980d3082e05e404e808b007a51c4205849513f20fec00783c10786498a007d3cf08a60e5c3e593f31842003c9ed8882801f075ca258243279e0264031820707ae003a079c08b0ed2028c0bc8351013a022ca388f2308163ccc541959b13020d82069c0a306a20274045803d28e2100c18282cd029e1da2051c4170c65028605c85cc813b027432680a1076a0272050c56f0079027601e8093013a15ac2b28653097e0c8a04ec03d013a195405180d3014212fc391809301e60ef2050c5eb007a0bf439180a109de0a04319833509da142c05195c1013a195404582e328e21abc3b4879f025634c4a48862b0b922a5425a83250d3e48b2095c4e90346066c205817c81a717aca3895c1007a022c39180a105fa176c46d40a3aaf2027432a8723014200f404994711c86028c6e580950c7e067c3438689054d028e04e8e430caa00f404980d3097e028c079c1e70645034e04e86550e46028401e82fd01160b8c049947101a609fc2c387b5279e00640128335040e503403b897f15da1cbc5ff40d381161da2051cd2d04b20974067881081431a348cb409d99d212fca60408b807a024c324809d0142028c0458ce881470284324863302c205ac1a484bf2af20274006803d28e20c14069841b292203cc051804903f600aa079cd2d03fa09646e594808147028c303820681a71924a388305014255e404e803d009e00ac0fd81fd060a081c7b68dcb05961d02050d47101420c1406988bb09120eec76940d38c9212fca3880a1060a18cc0b0816b0692027400680930836034c00a801f0c0e588c7608e6508e9034e3248633097e00341ec841b28e20284182816102d600f41eb80a39eda527c07680a301a5028632484bf001a0f2c20d872309ca0af204ece091155022e476856b0aca194c0bb8322807b04bc01e8417025e00f402a812f025612fc9ef86c10d96027401e81a90336068c0499471009e0c04b5b899702ae0b8201ed4712b8223cc79095c1025e04ac0c4834901421b2c04e817701e64a3492991ad252242f4045803d01661d4c3ea8273250e025c02780f5099a02fc188846c831303cc423812a81e7570404e947102e603ca095c09d03120644097864d025e0644a388301061218bc3918559013a024c6748521097e04ac36189830c624f84343868d0eae02fcafd412b82560bda0c8d5c128e223cca3895c103223c8404e91ad252242f4929851d01161e3418185832d724a1a0c8d5c128e206441a480f2832304bcae08a0d01390286050811a8313012c0b4857c82af06cc37e412b813a05ac097812b2d720152097d5c128e23c84ae08b63013a04bc319817728e20c24a608723046e06541e683cb19d104be319809d001a5704a38869b069204bc39188c32a7a46b4948928f217a00f428e81af24a65244944854b281504be04e81772982570404994710daa04bca9e88910cd504bea3895c1066a54b205bc769059623ba04ed5c128e23c8404e95c1016e306204ec09d069204bc9e78768825f12fc22940b7a8e257045ff95c1013a0cd4a8387bd0f621da41a48bf1066a09b49e7942f1cca305a04ed5c100d251c4790405384923484ac1400d82e624da005d34323ba0a6496f4005945e06ec002800b10420034a388a70801b134c25482b9095a29a41968e1f14bd002e38c81bb056d0016530871903760adc410852480071c9c19a837e800300040068005000600040028a831c4d001600283bf150638e2002c3bf001a102c7a3400388163cd2000c001000a000c1f540058002055c00283a3001a0ccc26484c7008e04bc0058fa31bee179ca4e80f70126384400182c507560ea473a80530a5e00bc0fc809d1dea02dc04a8ec280175934001c00b02ae00341fd8002825f002c0008157001a3edc22b845f0311002e000812f1ea2074cb264001825e00040d087e30fb2064a000c00d07f6055c00080039f061f6c3f284c9098a000c26d83e6800300341fd84c9098a131c10c83ab0752002c00084d907361f2ca0383e907b635520abc00502ae00340c883fb1ef906460028157025e3d04006819108223e9a0c8c4c9098e145cb448003280e0eac3e5922282af04bc0ab81911a9e08640e9c7db0fca0686006841107f611bc7ab419182ae04bc006841107f63d5c79d96890fc61f64b2683dd1ea1055e0ab8511032259320abc1570fae1f2c6e08e471ba20cca0c8c00d0fae000c3e58dc107f638b2097c40b00190016006840b000a04bc0c88dda825f04bcb3b87f70fb200140c9412f800a) (q (ReplayFast.packedGroup 6 0x42a0c2c461268105f607a8fee82f313dc2f281b303f105be3bd87510625059e3c5827682cb18144db4157a14a424c14b90cc800b001452e4155a21a118c9104133848208ec1a281772be104be5378a5d000a29aa096c037294104ae24691c08223070453040fd85460ab204dc04b03d2049ca14809b11e103eea4080fb2156406c8fc921f240603647b340fb950641bc9c08dc310fa4d92074c51b2a4d038e30586091102261206ecf2104962922066d3db1dfd029616782d7040502869be8a832435022e2b79576810f2a0c8df4055980230147898c08805700442a4400f805651c4ae0800f1e42019401ec02905c6374a007d4712b8200ac00783351e4236b2007d4710056570479094710056570400789b51ba5003e01e8723001e12fc46e400f805651c4007916b007a1c8ca2795c111522fcc25f91bb053a4a3201ec00f0da21aec36286cf0056570404994710822060c9f0805506020c244c288d904be22bcb3a803d281e5b04afd4055801e1b44367841127c2060c01580650a4e1aec36295c1012651c401481850b0a0154304838b01d200f412d96c10265015600786d10056570403280290a4e51c424495b928525104099402b810e003c01586d10d9e4f7c05080550dfe1b7c007802b0d9e1b440c1805528e2178c37f85270d761b14052808b0c2659d4102843d02a902960498651132e0c1202ac00f00561b4436780a12ac24f8435d86c52b8251c40858095014a179c30496d301fa122424283c707760152052d5c1001e00ac35d86c5021602542ac86d10d9e060c05095612d824f84293809328e214244458547040a081cafd83050cc2589473280fc8143003c01586d10d9e4f840c185270126162c05085e90f0e03d449d8167129e5ae42a3805505bd0286015858b2b825104272822a810f1044015405f9cc2018a000c0010319014e000873c808f0004416402b897e011cae0800f0bee51c401580a1010e014c19a83490d921c04085805f0c3201dc05280e30d4a07ec06e8388814b23dc10b959b1e46504c6e68c0502222ba2029d5c1014251c447b800f2aea00ac25f8047012655740c1891300a6372c0a784e91bf20c1469894410bd250c4a1195770c2600647b68b170e59014e050802b097e011cae0947101c6018c4898183001e55d4ae0947127b656e412e852b0eca55844fb8052810f5704a38800f2aea021c04986bf0d1a215c0c189130a5634c42748063279e014e029958f089d028601584bf008e5704007809328e21c8c305860911ba028435f868910ae0a9c6e580a505fa176c03140a581261a2444e86f70149028625f872311ba003c015804728e21a64096838d087a176c05189df29024c34640402b81420b8cae0800f008e51c401581d703fa07ec047944101f60c147b682d305a2372c095852b290218d4b0d89a10d1612f408583e103621b240668bef17fa0cdc0c5412bab8251c400780a1005607f40fd804701f63db46e5830505a20b4c0479441097e024c30981eb0bce5b4c364863501fb4b145f9929881f707ec0fe80930c76182c32886990cc2067c47181e71b9616fa015c0a109ca59d4ae0800f097e011c04994710056081c04188a10fce5adc078944101f6182c328819f0786153a07dc0932aea0c1406e822b135209642958dcb0ffa03ce11992c4805712fc023800f012651c429185670dea184cadc95750e020c142f186c9135200ac02593e081431394b3a95c1001e12fc023809328e202846e5959b134e03cc101820504120f5445086f511ee1c12079d5c1001e011ca3880a11b96269cacd84e52cea12fc04981e301e6083445080fb0c16067c38380a30e0a3b546408a83088d03ee03b88f7280a0baa079c00f0f0e5104ae0809328e2148c1c986f511ee184c38088972da61b2416c8bf308162b3a050d5c1001e12fca3880e30e462374b6080a1158a4a2c069d27d051646e2050d48128e2570400780e30cba156a02fc20d040e1a6407d4047808e14f400785232b82025437886ff012612fc9b880a1079a0f5c20d858d292214242f385af09ca4b2486192a924b6014c02f40a1897e1b640b98335008e570404a947108160f5c68d844e808f011cae09471041a028407980472b820254a3880d281e7011c37f80a590564b62050c0950de21bfcb1083d311ee4a2a023c00f097e57040238095012651c405280a107ea0f2c22d40a5812a341a050c6f10df2081c0d686ff083616344578f6d28a5011e25f95c1012a1be437f800f012651c436c937102e605bc05085bd014a097c1828f6d03c6011c7ac84411d8214ac9e7897b00a612243fe40a18db205bc0b280a1040e03cc10840a1a6e21b640b786f101fa57040b28173001e0254a3880470426158405083050cc20e22050c09305fa0282079c207293e026c4aa4099813226c48d84099808a0104891408b825a1c02031c23f03aa069487f400faaf212fc007403daac21394ae1400f807a018c00794711b9623ba01ed4710132024c01e800f0116018c6e580e38146034e47b894681470f341e7820c813b23c44d5409981321a341a48b2f0195026603194711b96003c01e8093081224f44158a8f2b1e4a642d386cb02c205ac36085c1132e1a72031c00f007a018c0f1893c80c7003c01e893d001e018c01e80990ade22f204cc06304a212fc696800f2b82) (ReplayFast.packedGroup 6 0xa7e64f8cdd18fe330469c87a71a650a3e1338cb71a4e326469c87a32ba507e654b8aa3155a2ac451c95d30b6a0b2421040e9853e012411f820d0222012c0748a8b022208fc024820d0096051c074829f03f20d3458941f9822208fc024820d002a080c2a181f90096051c11d821b01d20a7c00c827f0092012c308812b836635a406c812b051e427a14fc23f00920e0a143cfcd022108fe11f81111f9a013c0888075022208fc02585ee847f0c0411f42738c160e2a11fc23f00ae097e02481110096090419a804f04be36fa124c00f0491097e43580d912b10926027861112ea30b211fc147022108ce4568fcc823708c46e541118222046c02ac0551b95044602480d10406075c10685510236372c65a81e3019e15bc79185d910f6044208dc0d1042620ac109804901a2083404a811b0466080c0f185510062048e09182f503a908ce3938e052d2210f419084cc823701240688213041a15bc00a804901a2084c101820d0a8607e40eb804b02361c9411981b1150a12dc33e8617069e0ce411f42338096012410980d10466083208dc015009203441098203041a150c0fc80950096005ca28837b0336046c36f423f9b9e039211bc3c101f5046e068820d023608ce6e78896823706c408d83431019084e03e80d105f20bfc002c12300261674002826515c61d745e241918322380480b8033214906860078da880772b7c852803b220d042e24383b68047045c01140d79e8a035a045c08b0edd004e6178013186901f60688055001e0bfc17c810b03fe0b8c306807d034230bc5358c3117ca2bcc3888621036e045477b41a1916a12c42678821103e1d8c432884d0962068440387ff15ed06865f38be90b9242da085cc1d18322f7c3ae8aec80ab034402a8f2302220bf40678115196a0b8c007887317c2566a02ac055001e21ca067c21314b9015631d869b0e520b8c02a80d1012a0c140a781e31dae18e406782590216164c0d040558c7632d430080550d0a299c1338c2280ab29840df80548223428c57a407d81a207fc03e8c33185e29ac60c8cb518621c4417c8be515e60424186407d83fe0b8c03e8c1d2b362264375407d916a0b8c068811105f2183425884cf00fa20840df87630d662bdc4038be8822321cc79186b3037e044210cc3c107ae03ea109cbdb04ce2f9a108c70f10c61ad2104c341190609b49eb41ff9de61cfa0f9d29d048203420f5c20b28ee0a8c14691c483bb17a40078614816700cc395874b0165073e27594c4833b18ec21a4185801e36020a6c25b00ad0466308819682070464b0140bd85420a7c3364031a3b62a2401883cf20a900c6018933d079a277a018d28b00624cfc05e83b912464c9a05ec031267e154403b932f07be04d4a1240318b2e00c44ef408b8c3619dc2fc870f008e3c1a018c409267d002e00583cd07ae27a2005c00b011600c405e81011af610544a940bd80160d72045c00b072600c444b835d020235ec209895280170084b1a808b001605340814031832a12a40c283d112ad002e037800b05aa0f5c1e085b2801702f400581ff006216942b780e9112e047e00795a281d3051c44b40e581ca3e9406c90cb05324282072c3c9202502f62d283d7285900c62d28031001607fc2d2800f06c900c61ae81732791002e05e854300de07dc16a811f0b4a06a40cc806501ca15f43c4819d23c646b48098031009e42846b193c901b205dc005883501d1039605e854300de07dc16a85a506ba16a48ed40bd8a8601bc0fb82d5023e16940e780e5033a06544fd829701a202f4032903b219603645288109145906762a1806500de07dc08f95130b4a1e2400786110cba0d8c0ce802881cb150c032806f03ee0b542d281a903324f2404b835d02e605dc2be800b009e358c3db80e508ba3e949f490de81cb150ca61806f03ee0b5408f95130b4a1e2400781dd01a200a4072809683bb3f340a380c90476025c1b181dc83d305840b580ec83bb027c37d80970f1a051c07a8173171507161fa83de808701140e240418086010490441d595ea28bc5718d9915e5074e55a8a410bbe0d8207fc0ff249d06d615482ab0cd906ce15286a8806b00ec01a8fec8363148410641ad8be220e460c41a5818208ea0d0c329045506560ca83cb228d06560ca9102833f1b2426041959506450a0bfc1c302fd03465b48f21032a068479081950e4e320c565819f03762dac38e8b5d001e2d9c5b780d10f721eba0cfcf21032a2b2c0dd80650e4e2dac0cf8b65034a00a417182fb16b606b43d68fd719062d720d6c71d2a9d069679081950e4e069432a946e834b3c840ca819f16ca1c9c04a810b284e164433a8b5d16de247c19d83591e42065456581bb16d61c74a6e94f5103a1714023862703430e045ad419f96d6025479081950c5a164448e872702161a4c34794270e3a2b2c03288f5090e23440148a991f8e0b8c1438b5b022a23f498641978c0a19b20cad36b1e4202540ca8b5d033e2dbc3468196833f067c5b58a4716d2580c4108865037e2db430087850c8e397c48f896e833f06545ae8b69148e06fc5b6936b1e4202543728675032e2dbc3c285fa832f1c940cb834302163d6cb3082d7060d06565b4800f0ae22dba02fc05f00d1064e1558c90832300fc01c80451fc50636007861083170b945724107822e041a0c4c6bd0d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c19f8e05029e481c3bf81390c8e187403d890283db003c5e0401f802a007c0f6888c836716d438e8c9a82bf4f3462582611525053600d96b68293172404d4125a45a05249a282a3024a19b20a4c3cf07b209ec9de938f02922524b074149a71e09ec9de960f2c4a4e8a092c1b3034e2a0c9c7410f8a3253c2009c5ff0cf21884108400395ea004c6118c2f0376000c38c8f171835000e61a810f0e4e30bc0098c2315ea045c0928c3700062fdc0a482e30299000e0878af5185e049461b80030cf6057c1738be716d615bc75f876682bf2bd40098c23022e05365f08c1a824b51c40874003821e070c001410f821e0494603410f980e30bc04d815f299d004e57a801316d502e6ad495d6802730bc0a68c35013621fc6038013185e053461a8e35103a516404d887f180e29b40dd8e57186e02e460d82ed1d3a2f9c30c86e7024e0b7c64581d7021d02e605c814d829a15bc5b5414d985e026c60d814d0e461c9c61b8c0702d30cf4ae5414d9836121c617870b05c6003c61b84b1129605344108c070ec63f1c4038be6821f17745e9409b813630ba05cc2f51869026e068809b027e301c7ba81688137306c05c80d1186a176404d82e3029a301c17c8af517ce180c0848680813729b461a8af501a2026c55c8be68137306c61a80b915ea06ec269882110ca1d8c14a82a7180e176406882f50c06283c0848f17027219140878195184601dca4681c302ee186416f809b20ad0a9e1b38dca852b30d414a82f302d10a560688c070fde2f9c55c8af482d305340afcc1b017312c405c414d9f2a049619e80b9801e30da025c2f5029d00ae0a689b4804f0304008800d0816520401382ff00a9009e008807d0f920be40024011801a05a40af8065024a00ac20580b902e6009c02596b707be0044183962310660d54298402b824a01940068b43001a057c0b4804b00225adc3c4962301e244cc1db8355005657ec18087270cd2003c7184125852a003432f81730096049214ac04b02e6003404f800f29e60496b5b8e2e801b049424480c10172105c330800d0cca05cc0ba816900960dfc171829500fa16b46ee4125809604940b480b90529049602596b7090e0a9c2438173004e05a4025837f0dde1bc46fc81252c4618d2153ced706090a1e587906e84e7577ca6384d283eb0d2c0fa425f847205cc11d423f8c0a12c474e86e512dd08f66858ced2d5a331a017c02f03ca229a01cc039008a403a009c2f9002508ce39182728327064c9e8422d8a32359205ec0bd121d00ee422803a825b01140964001895e00020aec15d08990866171884a83a307442a041f983f2460c8b0845122ed07e6ad2845f2ddd053e0a78bba82cb005cb5b414f96da05945cf81f9001e2f0c0a78cab299d05965df800f17860d2c7e68a57037e05945be80c112b61c845db823d2bf2083c48241f9ab7e059451441f5818223a20b2c00f178654ec5c88a091759053e5cf833d178504ae007835282231044a1e40ed801e2a145a680551b96034400d93c90e6e03d4188814e80eb0e8c6998b3480333e149024017828e01d402588e906960124027801b002e006410681108033012c027800f002e184403a88e902ee0d2c00d894711f20f5c5474017809e006c02588e902ee01d41a58335025615bc00b8057128d005e02588e9066a0d2c1a2816102ee01d411d812b0ade158c0b58019002e00540fa822d12c2049c2b18015076e0f5c076412b809e006c00780491dd208344a389f128c255bc4db4075809623a40b5817702c20d2c007804f066a006c17181f9030a01d411d812b0432121c33382331632059424842338092005417e8207049e13ca10cc04b009e01d4474804902ee04ac0fc834b07ae08c20fcc04f00365202095c23b068a57c2088c9b5128d03b6024804f009603ea04bc097036635fc8e040e9949a2e241338b8e80370444027801b00ea006c074812b05fa18bc17d82e30222013c0258019002e0414120823b066a003c099834502c205dc0b5821f228a20f420d80c901da0fccaa382e1021e2f845cd80c3177103b6168824f01d904ae09581110036013c02581f901d201244ce8075043107e600d8309009604440f7c1470bdd04ae088804f009608fc00dc111028e006c088804b01d2013c00c84f70c6e2e2c16d81ef0265006e00d804b022200645c5804f047609042f981771926246a00dc0490222012c11d81f901d2006c14382330c5e309410d821f025607e412f412ba28a27c41788b89149e04ac457883d049328240644233850e07e44da828703f209220fac23b09fa087c5c581f50a0e13d20fcc1110092013c025820d028e0862074c1f901d20444027804b04650a866858267198d0a7e66782671a310a3e1338cc2846708cc182423f80ea04ca0fcc23f0ade03a4088804f00960df4024823f01d20444027804b002e00544b381f9088a0f7c31f95970d6107e600c8111043609fc024823f040e093c10f80e903f208fc088804f0096005c00a80750d6214b40bb8129110a106c28283f283f3003c00d80150222086c024823f040e093c0f3896701d20bfc171804f009604142fb81850d32089444d815300ea1ac4285833502d605dc09483df01da106c1d1810f08f60f8414781f91daa2a0c9f490e6851f0a3c38483171506580476a853e851f0a7c133828f169d) (ReplayFast.packedGroup 6 0xa7465c41218df21bdcb3a809d03ed03964f8819480df069400c88bd01a201bc12c825d043606a412d8057117a0344554822f01ca537c2ed81210e4620f2037c1a5003201bc497883d117a18bc00f80d1013a0694090406f834a015c068801912224f0403780c101cb01940728313149d01be13f828100423e2a00cc06f03461c9ca28819b04ba00641eb899e83470f5c17b800f107a034403782c5133e096412e820f0346066c0d48961042e045407482fb04922e6a17dc2bd04ce292a17bc3d70a46003c0378b45043200c2090c121228901be03781a59f9a0342037c0d1028e01bc1b181a483d3051c12f406f81a2051c03781a501a101be068821f05ee0c6c068824f04a2087c10e854309de0bec41e914500de048609080c880df006c0f4816b00de17d218dc0d1028e227c06e8f5504720d8c59688fb27922aa4314801b003e23c218cc4e521d50c4e08a8267001e20f45298edf01910c468a28115029e0c44189800f10790c464da830900ca0344527831107ae416406c80c121b90c464da830900ca045406885c9028e0f2c1df831123c10c4e0dc86250b92217a188c115029e155406881470b92451418489b526564cc482d8e950c060424056408d811a12b421c9572825b2c941338a3e813b005c44480250139010e736955304c10106021812d00810c3e1489134853757bc3da4087810e4aba049c093053500be049802e81c7024c071430d812626a2119c09304650c1e04984a68603024c4ae42fb812618c217bc09311a10bae04988ae85cf024c44d42e58126224a170c093111d0b7e04986e085b7024c41942d98126142216bc489006100d6320866f029d002616b905f001210248344009a05e0b640f985c90a1a0b5c82f82db1fda101c1fa906520c215e4a1f88431092501c3a8800920c622ec10580352c910b6e16d840b20bd0b6e80a82d903e640bc20890691d5e1ddca1983fb2aa2418216cc3cd20be0b5e541901485a30a8c10542cf852e082a05cce3510464fb405c42cd95ce5502164c735163e0b9c63c4293841a0342045c599011507ce8f882c9253a0fd49a98293079e419c0f9931f0c924d8446391f085270a4c87141f383e60b3479641f3859e07cc149c40b05264d32167c2cd082247c4204934d0a3e419c8718e8b0ef61d441fc9353011a221c94e42cda3e20f3c164ca8326990a1610d828485272a0c8f841eb8a5607720edc1eb03b60654154829323850a6e328865b0a5606242608da91c621422087c51d021d088614d823b04421e420bdc21b068a054473b832b02f50b1610d8faf27810af613782e5066e1eccb0b42ad9c6a207c426882110ca0bd419d8601061e172444c42a79336082a0aac15523f10a864a69128852b4e6c87b88c5244109c61a0832a84c31434a0088e0848b15e429a83870a1a1dbc02d8387280e1cac219898b2ae507c626f81f0847b005c478421185fe0be430641f9aa062b0426a4133867a2b82039c0c504ca2322006cdcb002e0434b5b800f01e2173c006807314f6045c0998be1157d04ce171821507fd01ce006800f0b9e372c00b814309ca5adc049879700e62afc35c8a7307fe2702006c217001e173c520870f1b96050c00b96b702120bbc78b8a7314f6506ca148ed30c9200341dd8132832f065c00785ce832f042430280a10d36372c55f821702be0c5c258894b141211ac8bd8427105205041ca83d70f8e07e4ae98147084e57fc8c285c9090e335a0afc4b10c0a285c4a54143802e588a0a0c15f188e2a340af8ca08247051c06841218212065a08fcad505e22e5207dc6490481006600c83cd07b60f041eb80df0242047c07d41218052051c07d401987b60f5c06f80190ade030401440d38546457200cc3d701be00c409083cd01be0f5c2918551298a1844069801929022c4c0f1890904ca2a7a069ce890e4a56e4a2880d302461fb46e7412187b6037c49e80df07ae00a44da8e8929d104661a588a281bf197c0c640418082441a059cfff052e40f2044c3f510d5014e0078b3b017e331c02987f31a1e32a455582a1015227cc4fa8089018e33b2044c4ff0f7a1ec43e287590cf606f4a8c80df006601e408c8271016609140448318823357f487d81410489014e60c814701522aac05f8cc70e3e0a8459d82f111d61ef4a2c80530ff651cc10783452a91014e05f80531a3a0d1c60c4053815202fc663871f15560a8459d82f111d61f143f887bd037a0d5c4f989f50c76046408b823d19da16d42818e93018e17446998423074e1434046803300a61e0441b94070e56050cab94119815202fc663871f15560a8447587c50fe218ec11e8ced0a061744699850d08cd02fe5c681c32bda2d8a054cb3d1a1602a405f8fcd000502fe05f8d11155a06dc0078d1302422084389811505f20adc64740bf827e0452054ccc905e2003c689833d1f51028634d81188103192400781470386514439395a3010207fc472408183860de4a288727001e051c54286ef100a05cc0508177154202fc0a3880501060fe404084b70152373c01840a1801e102420683f9028e06c4ab49511035a028208fc1470ade047a0f6c23b198900460e1817f0022524a08acbab15ba07b41088b87022a0b9c5f08bb8842307b45d5860515ba042452a81b71772252c3898821105213e43b188650f8e574c5ce8b6b1412)) (q (ReplayFast.packedGroup 6 0xb8c09b823b000604aca3c86150a5603ccb12961b01ee54344cc8283038a0bf41d18b61148e20245af403d8186003c308863b1c62009c0c280df0c9259f40658065007a05dc0b0816b01e604dc29581a9077208ec2f880e0807b090401e40cb8186003c308818505c60bf43c380cb02ee05b406a81770952003c08280cf25310356061813707d9033e65d8b1b062e03543aa89308197003c30882fd2cfa030c328865b2cea061406f82e301e614ac02796b90c2a0b9407883cf01964a640b580cf040d032e1ca8217020a17dc19a817d19762c6c18b875509f214cc66940c3801e18443288185020a0b8c00c801b027e588c427819f066a05dc02a83450342085c308801905fa0b8c06180cb062e3ea46688755164d032e0658d27196e3264b098cdc8187085c06f85f705c606ac065812d192a5224061876118fe336464f41ab8c920b8c0d581d91f5212c459541ab862e1924171875503b23ea42588cd283430414054878300a614fc3aa828f154d067e01381938c920904098417d8a56069c2734137801e184471881370a56013c0e886150afa094c2364137830a5202086c2af003d02f6120800f021a04dc068809502fa523497080bd1b962fec07a801b005f0564017417d848204340988136821b003c120810d0b7621cc03e948c821b0904043806902fa04348e0417d801e307c1558193213a5adc02791b1121a11748da83f7237504de034808703421aac086c0b501ea04340278b188263084c02a411782ce067a075c85b04460e5a06bc3d90c92009c02e40b5832604dc055c291014d017605585f7055601744d690bf034e05dc860871b218901760558299010e146402e81a70d3e0fd493d405d81560a941eb8947010e520c3ba87310eee50cc15585f70a322a0c95689bb252605dc77480eb10ea231492b84df254a05f42ae93e5040e18ec02e40ab810e02ac05a8b1907ea231495e40b5830a0f2c05a8a83206102d61eb820d022a14a4541808729061dd4398877b0e8e1dcc1eb8519255a170c05a88c5254902d61eb92ad250e3a9c1f080b5077e4a8a05ac7d7038e016cb179681075a02d408b8131018e035c05740ab8a52021c28c8fe727b21dec3e983cb10b64302043c08701560fd495d40aba37e06ac0e490c701561a7a0e4c40b010d06c617c8341050106ae1eb92c883530b9c25183fd060d0696ac381de834754f40688dd2834346fc8d786ab2381066e3018289014d025eb5b8096832f01fc083c3d900610226157819480ff20c48278d93202620c4827807f08163faa03fc089118a4142000c70f0c3e041c00085a32c12200c2e1864280b30164019807f0e9e1d120bcc3452d9d057e17e81e3119a15fa0aecd8b204a1b9c28a4123832e28c2090c2ff00c9042e38c827281db04240af40e9803256fa072c1252115038e13b8010819f181c0bc40cb853e2aca000c70f000102fe00781a10c2208ac92a889f17f502063258a5e803b02fc5ff4013828e19242cb8081002620ac2494013801e051c04d80e504ca038c06880810c92165c07481b101da06b400e84892b46032c19a80130b3a2f3c5eb81bf1d2d004e0a38a852b0a24ec06886490b2e322c43881d7019e30cc6188c270e76004c5f240cf837e033c085902b17c63a5c5f5410b98563a5c61c40cf95f23a5c578401d828e034432481b10136099c24385b9021600740f1819b2bda32d410b887318022ff40678c0306b616d431388be8217051c04d82650c92165c6e5859d179e2f5c45181bf066a3a5a076c1472b0a2a14068864901d206c473382d881d30f6404040e581020f640a38a6b145e06ec0688649036219242cb800f0b6212dc5388e6714d23a5c19a948d01da106427440e3828e026c06886492b36299460c80bf04ca30743fd87ef17be2ae429f4081828e282c07180812b35038e2048a0b01c61034072801b0469039618a823481c7051c0078b4c81bb005c08640c98fd20bc43b6409d9eaa08f2037c62d05bd01ae5419160803f470454192b107964b2a008ca492ab22d0400c814f1c6a207c426882110ca0bd408a801f01a2003c7e688770c020ab43bf864704521b942e481c90021015e50487fa803f03441a58a488033006400f8a488033007c00c864901a2015c1a280dc80af007c007883d022a03a4124965c8057179434a82d8803f2e340684019803e01bc00c91450192042401581950036588cb3a810d001e03c4718810b15d60eda015c01901924514090806f00ae0bc4071883d1736034450493c101d1006600f80190e4e51440cd83bf21ea3f1c7dd401f824201bc068802b003e0e34128812304be3f34090806f003e193c32c8557071a16f48a280c902120064180883d032a03941788a0902be121c5cb80e9084e10a40ae8b98803f0484032806f0032034487a83df0a56051c08a806b0c5e007c4c2809d168a4c32035c52b00d61c9c0d1406ba1ea19c4035821f05c1068e02b8030805703447e680d100de45140d1920f0056086441381a90bd20a1412b41a381a222940378121019208cc41e8313058a0694074412180de006406886ed0df20484452825904ba086c0cd81a928a203a406481a303960bac41e802b062606965048b9a834700641df947c8243003c03785e500321bb42fb80d11d1a107c0908fcd022a19d48a2883d019204240ca81ab01ca) (q (ReplayFast.packedGroup 6 0x2174b16863d1c8202bc1c8804708e206dc3af410b87ae46f41e58a83255900fe3ea8753007e592202ec013010e0f641e5840f00ba06448d8909d1d5a1f543a983f72c9246d2006cab5001a28c2081cdcb010d03fe3c58206811b01e4b56407f822a00047d48dbf1a662e92019c9b5061200cc34d8001087e585c3e28825029e180407f8e352cba0452019c06500021c5421f8013034626d48a2807511d6021c3e288250fe20304184807f217a00cc0818b5516662d44a81808d29b9040e8a2869b136a0c2430080ff8c224a42074c297208500065cd8103000203a45d084ad1732042c6bc40e9ab822d7a000c00f022a293c00083e103f22e4a000cba101fe2e640748ad3025a045452784d5104220045ca85ff00020bb42348b971702109c21d40ff82060cd40098b5f018203fa096cad302122e52081cb5f025a004c52780e90472040c5c4800f174219ec4658b948207083c5af8a4f022a086c0818b74825b0d145c48115149e03a40078ba10cf6180466f8b9481d32e545cd80e91712003c5048ba081d303a4085cb9b0d2e293c08a90b917260f840d940e9801e2e845698115149e2e6c5ca871d1bf6207440787eb173212ac0db80e9120e2e4c0fc886f085630a469983e50a1a01ec3c08245106d040e482960281ef175c57440db852a4eda067c0a70eb5032630085fd080902fe01381732919029e0538341004e5232058cd43036a0a9a053c0b1014e122406440a78682029c06480cf01a2121c05f40c9819e201405883410191033e1a0867f291a032601380a7026202fe3088068814f0d0c0674075947e02fc0078a4501b628dc19e8075014e45142b7815f01923e542588a38814f036c0078a45146e0cf40538a3880eb003c52280db00ea28e206dca2f171a02fe5218a3f00da28e2058c727190501d65188075146e029eae58a3e80eb0cf451b406d8c0618ec03680bf00ea042c213844b014e0b5c05880db168e04dc59082f915ad036e30180bf0216109c31d806d0896029c16040b1816228ea053c28d001e184405340b18c3e1914434880b08e6003c0c38e9d148901d605f87190c0618ec03a8a3b14662a2caef82d710d22184182880b0f52036cad38a3d04da03dcb7140758c06003c081807510420ba443280b0821718ec05f848900da04140078611018f24042038792817f003c085815327864f3c0368105017e12ec0bf40bf8c76180c0368611021604ec081882110ca031c03a815327862004213816d08ca12c409680be82db04140098395044e12ec4a1851702da0efc9d8416d844e38441ec9395210e016c1c841538c0604ec081882110ca031c03a88290f8e06fc31d861100da041438c80a7033650a4146897106de2cac17c8ae0827701b40828a45027620a43e389cf146e282451a814b82fe103c3ad413b948a12c424d410b8e32180c21d807505d202c443488250206291425884ce820706fcb01811316ad01d65198b11119e234c58a81371412040c585406d8c06003c09d806d048e134c410881d1052200443287eb0f8e11a40638427021601d452289cf146d01d603a89cf16162c9c76983a31a662c7203acb5700ea2c52096c1371655042e31d800f00da122430186110cda04ec12384d31042200423484270e3211ac1ca8abd02ea05f2036c6030c76003c308866d021601b42448a3b145e256c51e844921a501b6007810b148a04ec301863b0c2219b438c806d14662a2c70f86210162052c51a8861030e1ea410482c680db070c2728127099e28244108a351002098c2348427145e3b4ca9d806c8217180c09d81bf09a6208443280c7025a2c44007880108d2109c31d86110cda05b40bb843b025a06fc09d860302162d1a096c603027606fc269882110ca031c38c846b070a05bc5048153119e040e5848ae5067e040c09641538276180c0df84d31042200423484270e3211ac31d800f0c2219b40b6817502a605f61ca8013276e1e6401f83f72736328c3a9964882df180c09d81bf09a620844008469084e2194063881d0fd618ec00786110cda2c540b6817700ea2d24085c10b05c6523203ac0751da505b69d881538876122209dc00f096229145ab8137165607d457c413785e614e2096d53b15f5031e17480b080f3031c2da871f04ce06f41ab87c50f7a1f0c3ac87f110a250dc21295eb00f214d42cd85992b32157433b8837008e1f5c31183ae822309942db879510aa17742e981d70aa2081207fc4bb02a6060c25088bb083503de1a096ce81e7048c55a408f8b92023c2cf40e18cae458206ac2f527e9033e392868d0221016602c824c819706e41b987c10ec604eca84402382120bc401140c384be093c1018667040d02fe5ab81090151023e26f8902807b2c8c8d9401d801e184432d801d171a0bfc13e401d803a05ac01e80c3001e1844013864905c604dc11d812b16e206b45b1899905fa1e1a00ec00f0c2200f402986490186009c17182410a66007201ec03d0196033c324800f0c22194401380cb0482030c32d863b2cea037cb12961b117603dc2f380ff01aa106c29b849d017e0cbc198808f12ce378416140bf89ca003c5fd80bf217e00240f991af252605bc73640d58bce35ba067c649030a003c3088651004e0904061941b09021e1c0cc80d517f64a62065c16b02c205dc061800f0c22009c0c280df0c92) (ReplayFast.packedGroup 6 0x9ec02e806d013501e61ec807701a6065a02cc6f300972a0c1ec8013010e146404c93d90ef61f4c02c804b01be4ab400787750e620f0c9518f3d0f01012e541804a80e7040448080a880db31549e7890101523a5402ec0e10b92458c157812480b302644fc94d70739015e03b835f032d012e03b81970546448a019c29d05a100a601482a907c500a6187820a800300040fa8b690066247c5238001001e00a41a08e0a805301640008033001e382c0e1811509aa20743f58151014e033c0c08105000a1b4c01482e32da22d9402584d116b5012e08a8e11074634cc5b0403983862aec0538aa08067003c00081f516dd00060078001003200cc41e4001801e00e46f180591182000201cc059001e01744db8dbf022a000438f80cb00f6518448a89190372542c3e188510f8a1fc41ab807f174a00e42818e93009616d4b24859b00f214d402b4039822a00e4529405d80b20bc4000405980da0164565800f15c254ec568867b00e6053c56d805d12b62b6419d82cc80e701b45c68aca80db0004036800f026501b68a2800128c22b6a02dd603104a044202cc00f03ea008c03a800315e62be402d826500b234da02dc4b115d9016606284d500e62074a2c805928e5015e045874a8047008c036809701022f2402b805a812f008c03695c1179101b6068834100b7020402d809700da19fc057802301822f22057c081012e01b40098023017209045e440978046025c0078c5e812f016c33f80970103008c62c80af01ae0202057cbd101861fec0118c5914fa016c057867f16020be406a81b702120bbc62040c380463164068833f17a102be0118fcd18b1008e0118367015e2afc01180c305e203ac0f087c10ec60354089810b021e1f02089c1390ff5043e01180810046030c05780eb01aa25e44be87a505e206e41ab88b10c4a217c373861d0aaa022c3b98e6d028a1fea085c33d010103560578c6e8103003c0408c708187008c58080af801e0202011c00f0046042c06a40239602043c3fd80eb01aa099c007805b05e20424011841d0f821efc3d2884d18e22f44633833d0c0a0accaea826d18d605e406180af04de3102087c7fb01d60354133800f090e042c580802318cd042e07583710a720cf41788b0681ab003c53e8a8101aa01d202bc34500ad03ae0758c752b82000a075cb0318da03568bf87fa80af0344061805718be0cdc02b80d118be31d41b88a8080af015c06140af85fa2642040c081015d034606880d5001e31c206bc05b18e20e3c5e840d581aa025e04b800f015d035600780d100b60bfc7e68bd681a31a6c02d81c301aa2f447e695ed01a103560e1805b2bda01b2068c05b05f22792061cc4b0186313453a8c49012e04dc62340c3801e313c62480c3188e050419e94cf09621fea061c05b05fe04645e340b98cfe016a057c06d18ed020604b808100da317c09b8c74812f01b40078b07010201b40078719037e016c71a8821012e0be415b8c44812f3f34007806d17ad0206036800f150101b60368a5b00da29fc0fa8a770102273c3e28825018502060e081f514ed01b6036808103ea2f52040c06d160a317463982f10a7101b6040806d012e2c0c43f8c5a812f01b404081bf012e25b44b48afd1c6a208440e88650fd6242446f80b902ba17ec2aa85530dce186c20085990ed61f74b168d3318a1025e03689090a7101b604081bf00b6025c300806d1c6a0bd4351875d113217ec410881d017215542a986190dce186c3d287eb080216640578bcd178a24ac493812705f21dbc16e877304da39b415a81090ff502be02d8fcd05f2258c4af876b0fba30f4b168d3280db01b43fd40979606000c02d8fcd05f2310c17687fa8103020404d81f5010228c462d833d21dd020613380d11042207c432884d015e17240408a310d361ca40718691055a025c06a8141095a1864a138c56810303444108865015e06fc2e480811f9a0b8c11f87fa810304c4571948d055a0d0404040d1837e030e08987fa815f1a6c0578691015e242432340af8c02191c17182f51f9a075204bc6010ae6035203ec18f284602c202ec1bf037601d202dcb7900220174000805b029e21fc5664065806200140ca405d83ea2d6202dc7fb00b60004008800f02d22dfa02dcb8d16b1012e2da93f6805b15bc032856f0032012c1eb802d0ade006402588ef001e0f5c2b483cd00b62d1430a8b1f0bce1d3202dc56f0032012c477800f07ae15a41e68367168a18544fd85e70e9a047a025c56f07ae00a400b8019012e15bc1eb80290ac6004c025858f0d9a030406e82410606168418c404b8ade0f5c0f48028807b043c9ec4039aa062e92002c3d7009600f401c80d10ab60be417f8005007200f4068807d0ab5012e01e803907b20f5c02a8292807b00f40f7803d008f009c7e6403d808e20ac01e4047807a011c17e83d90c9200e42439675001a009c06181290481011e1ec803907ae08c4006403d80720064188403987b200e408583d7041a012c1e583bf007a2a0c4a3903120ea011c49a404b87ae00e4106900f235a042c1e583bf04f246c48d9853500b610d41c880478c76012a01cc10b00ba0f5c08282e30c92007406b808706da47048dd8e0d29da0f6480783cb077e46c48d9803901d611748d4853500b61f2c3ea87cd073e138c2bb85790aea1f5c3a487310b8e)))) (q (q (ReplayFast.packedGroup 6 0x184731805c80c3001c4fe89770af6497a02cc045000a010440d877b0fa6016414b806100972a0c02540618bee144c17180ad10b600141df915880b30114002804110361dec3e98513000e0164025805d9ff653448224059808a0014020881b0ef61d44541800713fa055c3dd913480a7001c033404b800e01140594049800e01148028297208100f60038045201500e60038045027900d6003804501d2401a004c007008a002415482911ff500be003804520020a5c81f4011800e0114350885b2725002e00382ab0155001e000800b03d60044003800b079a0114106898d005e03ec0988069080e00e4a6f402f800e002c1e68045041a2634103837706ea0d043a140078002001c008c40b0015001e00581eb00160f34022820d0c92001c1208003017a07cc0d380690b9247ca003c00b002207ac20580068023069c005400780160f34022820d040e0b2c3248fe1007a1dcc9ff80070256004418581310069001e003800b079a0114106820710b20b2c324822104763154127827f01f202143c980a900160f34022820d0c920a8415783f501b5001e00583cd008a08343248fe1007a1dcc9ff8207059600bc0958011061600d404a800727b500d6043810d22323714847402f85961dc43248221047609443534015801e3b9a008c31d10cd002e0008011002a002c324802f01be01144ce8e610496508c00e813121e2011402093d90ef61f4c01a82a9225a3fe47319122806b13c4659402f8022002c324802f006a009c05e80051c2900d61eb8368805f00bc00040338b920452017c00b0c9200540088045133a081c0f28035000a537c0138159017a23c400d929880170004008804b00260054022820303ca078c0178787286200cc005402f91f61e3455480f5013a006c04a802e806b01f402c4015800201243248011008a014c00a820701be01740a68027017a00d202ec045040e037c03e8069092e017200ac8590596172c0ee80b101ea5adc00a829a80bb0be40e94053809219240088053003a01740fe8061004e02f2030ce950c92007424a8045001232cc920848f004e37d202ec04900a60014022820711fe0f7a029c0490022014c06f80599d2a05c2029c045008201243248011040e43c447f93d90eea3a5439880530552448c8ac916327fa4582029c1f319664d3c9fe9346809300040088045001e523410680132b7a372c43c878c806b2a0c9494011838e012400280590f0e537ca11831d002200d4171800f02e605dc138817b157a0c14001814d15da25045328c0d17fe307c31d808d03c100d6008804900b2537c18e94230f0e0014009817302ee09c40bd8abd2b360b2446a401180920164a6f831d28461e1c002833500220b8c0bb8271068a2af455a8bff060a000c53296a111ce014a008c04900b20c7c30b8787000a0114008816b09ad00460088035005a027a02cc0010092004c022800f02e601643f781e30406125c00e81652d7607b40ff8b1880b3011402481731c0205dc00780050026016400e82f9092a4f643bc884102ca040c6e596bb151e2adc74a870d0192495c0d790c080b301240b5817702e605840078045014a001400980f50406357c16a805900ba0d04b6093cf2a8e2af40d6868314c90176022820d009205dc0b9800f000a004c03696bb005a372c47b8a8f11a9016611e870304bd0126000804900ba037c02c800f008a081c3b8861101be01141038b37004221642f480610d31017602485e9001e011402e800080db003c2f4804500bb01ec1064059809206141eb804b808a083400040498092012c0988a8313f1012e0608a830092192424a804b13f20174036807300b207f400c81ce80e70114384848e80db0f5c02ec0490c9227e402e885900d6240422380a880d70b2c3b8806b06ea0ddc3a1833f026101ae165864902620df462a896b0d4d017602282070001016692882af222d012e0228fff055e41da024ca8301fa0224b38404580b2012c00e8005008a012403b8197053a0a2c972404b80b2012c0228049004e4f2202cc3cf0092011454180288097012403b804b00b2001400e8197053a0f3c70a4059808a01240ed819300c5012e0228049279202d4324827b048202f40f98149024a0a6497540458de60f3c024803300b201dc0cb80df008a07cc154806a808b012c024803300ee065c1ec801300b2017403685c900e601147578e950eea1cc42af82610c760282039c04b00b20f640098049006601dc0cb805d22b901b60098a8322c5017606f90f100920aa482387750e624d6c2e481151e5607ec92140598de601240da83cf02e20f64abe8e9480af003c3fc4049879e0f6402b804900ba007402c8e9502ee0c5202cc3d900b2015c02e801d1a81017654183d900b201dc3c7819680af01641ec801300ae017445b80df00e62a0c4bb89b900da05242e4883f107608bc3be9433103608b4b06407387b2004c02b8059116e037c878805d00764f643ba8731150601b687889771372172408a8f2b03f627fa02ec05913a9015e02c8a8300ad01663798a8300b201b403c805d001e1844000806d00b201e402e85e9036225cc32d86511cc2276c1a2825480bb004c039827b00b901ce1ec809b022a02ec03987e680f700b4a79406d80b201e4036800f002618444b981210cb6194473089db18aa0952036c3d90026) (q (ReplayFast.packedGroup 6 0x44003801900160f64103800d028e1ac4035803a801700340508007028e0132003c00d0022001c330804a800f014c0238147010e007c03487690016103c1178007085a00e2005c053283e1f2c3fa846306fa00dc436800b01ce5b842458595007e006a006c01101020014006866f0a565ae40078e3100b2008400b80250c2a0afc05181f6801b02040088027012e003400c8147079e005c1208023040d025e02480818796004404080970146006204bc011010219bc295800f028e2d14019808d98fa011a040c3cb079e020402580c10022196c007852b0c2a13040008147015601fc20380a48103102c00082070096051c0408859018e0132040c79f0996254404681350772354a008c0810022026c17189b5011f341c106408180220b8c02c8061936a00545894059840a0002008c011028e00ca008c309060a01840a38011002e0074b5b84e5001a097c01382db0482008c02c83a506190046184830500c2004404783d9019a0274103818f014e020416981890c210046060801100c2051c04783d9019a027401d907f014d023e0088061028e003c30880a1009b01cc0544011828e0044205824080230c241828061009a023c1ec809d040e004404f404d845e013420a83a1014e005404b408f801e18441e780ac807700ec3cf8f33011e132a056c0cd116d0186030803c806b063401a4061801e0c141848611006a0126002804a806b02dc68382068067041c01e804900c208340194023806a008a055c0ff00450036121800c800f001ca7640a7848603ca052c243024502860038154813f090c0e9409d8462008a04dc2431431026612185ce812f11040114095800e473a049c007126501c600380708123090c2ef408d800e1eaa044c0071f1102161218dca8103090c071407f84862ad203ec243146101ee1218abe80f31fbc0114073800e10ba036c8890045019e00391bc80c7001c7064061800e477a02ec24f0045016610f802280af08740114053800e46c2027c0072219012e00391b88093001c8f04047800e43fa022c0072355010e003900e807b001c8d64039800e466a01bc007213900be003918e8057001c8d940298436008a00dc007236900560f18022801746dc003c007000100261218eee800f0114004820d07ae0f3454180070f9d00260038009002a002c1e680df1d05002e003839903e600740054015802a05cc014401580520054002801d0092006c00380450056024474a9623050d00ae00a8649005200740248009005612540038a83005e036438b83c11a9500be0038d3a80572a0c00392f505324e32014c015000e00a40048007150626e2014c0df00cd005600a8005003a00241e68007175d0056205864900120f3401580070e7200a400a402b800e4622014c3cd0072001c46383f5143500560038d44802319243308d81022e0052004c009002219240038037003a02d40988047048100460048649002200a4002801d017e0d9c2898551000e0114700804910360f7c3bb89650f3a090c13582690b922a5406c8326805300bc008c0090796004405f801d005207bc0984029800e1d02008c3cb00120ddc02c840b001214ac2a88045132a081c32480110262059cb7b860e8023001c1c440098c92001c008802b001200747414009800e0114031892100520024020804b1d5e010c3ba85c90e6200f2015c40b005500de02580370085012e14882ce8087001c97582a9227900de0048e6d0eea1cc40038063006e24842e4803d8abe3e04021402b8022192400380fb0056007405a800b02924bac14c936280570044022855101f6001c03189211b9602540c180931ed90046022800700a600ac01e801d0b0200742898e6d0ef61f4c0084049800e284201ec02b005f192402580450082206c3ba87310ef61f4c0038e6313fa01744bb402b8056009c01588bb009e00740228551040e144c3248007005e0a6401e903902b604740729081086217240a480ef0ee61ddc3ba823b006a1e84a198731287e41ecb2d830b04ea0ae4b28966b056100f6015802f05320074029801f007a19249db403d9cda1dd439887772866144c2e488531d3100be029803d026200ac02780450aa2081c01780358c9208ec12783030a1d00be029802b001a00f2015c40b005e04ac02980590a5601142a882070c9200d40f3802b00920a5c02b80ff0d323db202bc5510c9217dc03640498c92000c2a88007261a00f6003927c806b00bc0298649008a372c01a829700e63fe201ac007008a0184816402f8816014c02c80450aa2081c324823b005e26740f3825103a20c12017c0451fc2206c3ba87310eee50cc3b987a100a6016402b8551040e144c3248035052e01cc01e8ff900921724a1f85e101de400cb2d830b04ea0ae4b28966b005d01ce0228fe110361dd4398805300b217dc03983b90a260b8c056864900ba45a2039c5510c9201b6171804507720aea01ac03500c301147f0881b0eea1cc43bd8751000e49f403087bb219d0186003913d00bb17240f88e9880b3001c45b4053808a154400283cb00a6198402e811b0796016202ec005008a010440d877b0fa6001c4fe8e631129016600280531b8e1984022804110361ddca19877b0fa6144c3248059045e017414b80611cc60e7401e8ff701423892030c00713fa25dc2bd911a80bb01140208513000e) (ReplayFast.packedGroup 4 0xf3432480050cce0f140054011809600241df83cb000a019c0158535002200d4182401180a60f640ce80428013001c004856f11ee00f2006c00701ee0bc40c5400783ea001c1ed8017000e0034016801101360004030820280230034008810500c9005e02480118022001c006802d07ae01c48a2807d040601840184011800e003401680110ada005cadc808d0079005e00688ee8023001c006802d136a00f2006c00704f6001c1eb81470182001c1e682368017010424a801f008e014c0178c2108c60e7429d87cb27e60c1415c81a4800f07d40088007000a002c337800f1c6201640068673002e5adc06e80f1042a1e6c08281470066097c164805d02c60222005c007000a0034008801d158e050c013814706fa1ac40bb8db71235001e00880070016006410683d900360244027401b800e00440058019041a0f640a3803300b200540398c808017001c004c08f0001001e06080110016001c00c800d0012081c00c808300ee1ac41be800f0cc20bf417183c3068a006c04a8427004201f404c80ed00f5008633080950106015c03795a10976024a00dc217041e02a429f807f0d6e1e0c02b96f900de32246618d01057a329a004c00d06fa0044005800f1c621984003801905fa1b5c339800900a2259c0368029044a2a648d2400b8182))) (q (ReplayFast.packedGroup 3 0xc2005c003000a008c005871100b5002e005800d05ea00c2011c13f0011004e02580058012000c009882b000e021c2cd82f905c6001403183d70386052c033805f0b860ddc1ec83bf0796010c103802b0082014c3a183870a6a0e6c02284350f96073404540158012395c00a400980120002003c00702610086003812e803f001c1084003800e000a00ec0070c19006e0038dce8033001c5234017800e299200ac007186500460038a6e801b001c618400b800e2bca004c00700120154003800d001615bc47b8030801b0f5c005c007001201540038009010a081400a800d002600ca004c009002207f4100804b01be) (q (ReplayFast.packedGroup 1 0x60118000800700040048003000a003c00f4003800600240118005002a1c7402d8079001e0072002c005000e004a002c009000a008c00580790036) (ReplayFast.packedGroup 0 0x60064004800300ea0004008802105f20bd40328109002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36004 : (runProg 6 (evenMask 217) (s36004,get4 s36004 0) p36004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h78 h82 h88 h90 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z6739,(R u1 Z3 1)⟩,⟨Z1016,Z4676,(R Z7256 u82 82),Z1016⟩,⟨(R u102 Z1958 102),(R Z5367 u22 22),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2978 26),Z6166,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u100 Z177 100),Z3884,Z6873,(R u100 Z177 100)⟩,⟨(R Z1283 u90 90),(R Z4812 u72 72),(R Z7498 u88 88),(R Z1283 u90 90)⟩,⟨Z2238,(R Z5605 u120 120),Z2238,Z2238⟩,⟨(R u63 Z3138 63),(R Z6295 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4204 u20 20),(R Z7040 u82 82),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z4962 u76 76) u112 112),Z7610,(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),(R Z5842 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),Z6456,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4358 u120 120),(R Z7166 u44 44),(R u78 Z721 78)⟩,⟨(R Z1657 u88 88),(R Z5236 u20 20),(R Z7761 u44 44),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,(R Z6610 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z6762 u82 82),(R u65 Z25 65)⟩,⟨Z1057,(R Z4722 u120 120),(R (R Z7286 u44 44) u82 82),Z1057⟩,⟨(R Z1998 u40 40),(R (R Z5404 u22 22) u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3025 63),(R Z6195 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),(R Z6905 u82 82),(R u65 Z232 65)⟩,⟨(R u26 Z1301 26),(R Z4858 u72 72),(R Z7521 u88 88),(R u26 Z1301 26)⟩,⟨Z2343,(R Z5660 u120 120),Z2343,Z2343⟩,⟨Z3185,(R Z6355 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z551 79),(R Z4248 u20 20),(R Z7084 u88 88),(R u79 Z551 79)⟩,⟨Z1480,(R Z5006 u76 76),Z7642,Z1480⟩,⟨(R u113 Z2568 113),(R Z5865 u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6496,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4458 u120 120),(R Z7194 u82 82),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5267 u20 20),(R Z7833 u44 44),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6068,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3553,Z6660,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,Z6812,(R u1 Z43 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4748 u72 72) u76 76) u120 120),Z7343,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2121,(R Z5439 u112 112),Z2121,Z2121⟩,⟨Z3086,(R Z6220 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4044 u72 72),(R Z6949 u88 88),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1357,(R (R Z4899 u72 72) u112 112),(R Z7553 u88 88),Z1357⟩,⟨Z2401,(R (R Z5728 u103 103) u112 112),Z2401,Z2401⟩,⟨Z3212,(R Z6388 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4287 u22 22) u106 106),Z7107,(R u15 Z630 15)⟩,⟨(R u78 Z1529 78),(R (R Z5041 u76 76) u106 106),(R Z7681 u44 44),(R u78 Z1529 78)⟩,⟨(R u113 Z2623 113),Z5956,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,Z6547,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),Z4512,(R (R Z7214 u82 82) u88 88),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5311 u20 20) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6102 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3616,(R Z6686 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z6831,(R u1 Z104 1)⟩,⟨Z1190,(R (R Z4788 u22 22) u72 72),Z7422,Z1190⟩,⟨Z2155,(R (R Z5490 u106 106) u112 112),Z2155,Z2155⟩,⟨Z3113,Z6250,Z3113,Z3113⟩⟩,⟨⟨Z406,(R Z4098 u76 76),Z6982,Z406⟩,⟨Z1393,(R (R Z4936 u20 20) u76 76),Z7577,Z1393⟩,⟨(R u49 Z2515 49),(R Z5749 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6418,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4318,Z7134,(R u78 Z703 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5200 u20 20) u22 22) u103 103),Z7730,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6015,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3433,Z6570,Z3433,Z3433⟩⟩,⟨⟨Z943,(R (R Z4634 u103 103) u112 112),(R Z7236 u82 82),Z943⟩,⟨Z1871,(R Z5346 u22 22),Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z6136,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,Z6713,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3721,Z6745,(R u1 Z7 1)⟩,⟨(R Z1020 u82 82),Z4692,(R Z7263 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5371 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2992,(R Z6174 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z199 1),Z3950,Z6881,(R u1 Z199 1)⟩,⟨(R u26 Z1289 26),(R (R Z4835 u72 72) u120 120),(R Z7504 u88 88),(R u26 Z1289 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5632 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3152 127),Z6310,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4210 u20 20),(R Z7044 u82 82),(R u26 Z475 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z4979 u76 76),(R Z7623 u44 44),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R Z5846 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3262 127),Z6470,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4366,Z7170,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5247 u20 20),Z7765,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6047 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z6616,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,Z6790,(R u65 Z30 65)⟩,⟨Z1072,Z4730,(R Z7290 u82 82),Z1072⟩,⟨Z2084,(R (R Z5409 u22 22) u120 120),Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z6200 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,(R Z4006 u72 72),(R Z6911 u82 82),Z244⟩,⟨(R u26 Z1305 26),(R (R Z4884 u72 72) u106 106),(R (R Z7526 u44 44) u88 88),(R u26 Z1305 26)⟩,⟨Z2348,(R (R Z5689 u106 106) u112 112),Z2348,Z2348⟩,⟨Z3194,(R Z6362 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),(R Z4254 u22 22),(R (R Z7090 u44 44) u88 88),(R Z562 u76 76)⟩,⟨Z1491,(R Z5010 u76 76),Z7648,Z1491⟩,⟨(R u113 Z2573 113),(R Z5871 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6516 u44 44),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),Z4466,(R Z7200 u82 82),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5294 u20 20) u106 106) u112 112),Z7839,(R Z1786 u36 36)⟩,⟨(R u102 Z2789 102),(R Z6082 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3572,Z6668,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,Z6816,(R u65 Z63 65)⟩,⟨Z1142,(R (R Z4769 u20 20) u72 72),(R Z7357 u44 44),Z1142⟩,⟨(R Z2131 u106 106),(R Z5450 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),(R Z6224 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4058 u22 22) u76 76),(R Z6958 u88 88),(R u15 Z315 15)⟩,⟨Z1366,(R Z4903 u72 72),(R (R Z7559 u44 44) u88 88),Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5735 u106 106) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R Z6398 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4297 u22 22) u112 112),Z7114,(R u15 Z634 15)⟩,⟨(R u78 Z1536 78),(R Z5046 u76 76),Z7691,(R u78 Z1536 78)⟩,⟨(R u113 Z2634 113),(R Z5964 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R Z6552 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4532,(R Z7218 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5316 u22 22),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2872,(R Z6114 u88 88),Z2872,Z2872⟩,⟨Z3620,Z6694,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,Z6837,(R u65 Z118 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4794 u22 22) u72 72),Z7445,(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2159 u44 44),(R Z5496 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3118,Z6262,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4110 u76 76) u120 120),Z6998,(R u1 Z421 1)⟩,⟨(R u26 Z1398 26),(R (R Z4941 u22 22) u76 76),Z7585,(R u26 Z1398 26)⟩,⟨(R u49 Z2524 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3242 63),(R Z6432 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u78 Z708 78),Z4325,Z7143,(R u78 Z708 78)⟩,⟨Z1617,(R (R (R Z5204 u20 20) u22 22) u112 112),Z7738,Z1617⟩,⟨(R u100 Z2687 100),Z6020,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3445,(R Z6582 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z951,(R Z4646 u103 103),(R Z7240 u82 82),Z951⟩,⟨(R Z1893 u38 38),(R Z5350 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),Z6148,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3668,Z6718,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z6751 u82 82),(R u1 Z15 1)⟩,⟨Z1038,Z4708,(R Z7269 u82 82),Z1038⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5394 u22 22) u103 103) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6180 u82 82) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3976 u72 72) u76 76),Z6890,(R u1 Z207 1)⟩,⟨(R u26 Z1293 26),(R (R Z4845 u72 72) u112 112),(R Z7511 u88 88),(R u26 Z1293 26)⟩,⟨Z2303,(R Z5636 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z6334,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4232 u20 20),(R Z7051 u82 82),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z4988 u76 76) u120 120),Z7629,Z1465⟩,⟨(R u49 Z2544 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),(R Z6476 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4426,(R Z7177 u82 82),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5256 u20 20),Z7783,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6054,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,Z6622,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3771,(R Z6796 u88 88),Z35⟩,⟨Z1111,(R (R Z4736 u72 72) u76 76),(R Z7309 u88 88),Z1111⟩,⟨Z2096,(R (R Z5413 u22 22) u112 112),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z6210 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R (R Z4024 u72 72) u106 106),(R Z6915 u82 82),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1310 26),(R (R Z4888 u72 72) u106 106),(R Z7530 u88 88),(R u26 Z1310 26)⟩,⟨Z2360,(R Z5699 u120 120),Z2360,Z2360⟩,⟨Z3198,(R Z6368 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z582,(R Z4264 u22 22),Z7095,Z582⟩,⟨Z1497,(R (R (R Z5032 u76 76) u103 103) u112 112),Z7658,Z1497⟩,⟨(R u49 Z2595 49),Z5902,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z6532,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z4488 u106 106),(R (R Z7205 u82 82) u88 88),(R u79 Z755 79)⟩,⟨Z1791,(R (R Z5299 u20 20) u112 112),(R Z7845 u44 44),Z1791⟩,⟨(R Z2801 u120 120),Z6088,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3589,(R Z6675 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,Z6821,(R Z87 u82 82)⟩,⟨Z1168,(R (R (R Z4777 u20 20) u72 72) u106 106),Z7361,Z1168⟩,⟨Z2141,(R Z5456 u103 103),Z2141,Z2141⟩,⟨Z3101,(R Z6231 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z343 79),(R Z4070 u76 76),Z6968,(R u79 Z343 79)⟩,⟨Z1375,(R (R Z4925 u20 20) u76 76),(R Z7563 u88 88),Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5740 u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3221,Z6404,Z3221,Z3221⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z4301 u22 22) u120 120),(R Z7123 u44 44),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u78 Z1546 78),(R (R Z5052 u76 76) u112 112),Z7696,(R u78 Z1546 78)⟩,⟨Z2647,Z5992,Z2647,Z2647⟩,⟨Z3378,Z6559,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4542 u120 120),(R Z7225 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1858 100),(R (R Z5323 u22 22) u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2883 u40 40),Z6122,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3637,Z6700,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z6844,(R u65 Z129 65)⟩,⟨(R u26 Z1241 26),(R (R Z4798 u22 22) u72 72),Z7485,(R u26 Z1241 26)⟩,⟨Z2204,(R Z5505 u112 112),Z2204,Z2204⟩,⟨Z3122,Z6280,Z3122,Z3122⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u76 76),(R Z7022 u44 44),(R u65 Z434 65)⟩,⟨(R u26 Z1406 26),(R (R Z4947 u22 22) u76 76),(R Z7592 u44 44),(R u26 Z1406 26)⟩,⟨(R u113 Z2528 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6438,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4340 u103 103),Z7151,(R u78 Z713 78)⟩,⟨Z1630,(R Z5209 u20 20),Z7745,Z1630⟩,⟨(R Z2695 u120 120),Z6027,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3467,Z6588,Z3467,Z3467⟩⟩,⟨⟨Z964,(R Z4656 u106 106),(R Z7245 u82 82),Z964⟩,⟨(R u102 Z1906 102),(R (R Z5356 u22 22) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),Z6154,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3686,Z6729,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z6755 u82 82),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R (R Z4712 u112 112) u120 120),(R Z7282 u82 82),(R Z1048 u22 22)⟩,⟨(R u102 Z1970 102),(R (R (R Z5399 u22 22) u106 106) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3018,(R Z6188 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3987 u22 22) u72 72),Z6900,(R u65 Z221 65)⟩,⟨(R u26 Z1297 26),(R Z4853 u72 72),(R (R Z7517 u44 44) u88 88),(R u26 Z1297 26)⟩,⟨Z2318,(R (R Z5647 u112 112) u120 120),Z2318,Z2318⟩,⟨Z3175,Z6344,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4239 u20 20) u112 112),(R Z7068 u88 88),(R u15 Z524 15)⟩,⟨Z1471,(R (R Z4995 u76 76) u106 106),Z7633,Z1471⟩,⟨(R u49 Z2548 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),Z6490,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4446,(R Z7186 u82 82),(R u79 Z743 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5263 u20 20),Z7804,(R (R Z1734 u36 36) u38 38)⟩,⟨Z2755,Z6062,Z2755,Z2755⟩,⟨Z3545,Z6628,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R Z6805 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4744 u72 72) u76 76) u106 106),Z7322,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2105,(R Z5417 u22 22),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R (R Z6215 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R (R Z4036 u72 72) u112 112),Z6944,(R u102 (R u78 Z282 78) 102)⟩,⟨Z1341,(R (R Z4895 u72 72) u120 120),(R (R Z7541 u44 44) u88 88),Z1341⟩,⟨(R u102 Z2382 102),(R Z5703 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3203,(R Z6380 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z589 u44 44),(R Z4270 u22 22),(R Z7102 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R (R Z5037 u76 76) u106 106),Z7677,Z1504⟩,⟨(R u49 Z2609 49),Z5930,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,Z6538,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),(R Z4500 u112 112),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5307 u20 20) u112 112) u120 120),Z7850,(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2820 63),Z6094,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3596,(R Z6680 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,Z6826,(R u1 Z91 1)⟩,⟨(R Z1177 u88 88),(R (R Z4783 u20 20) u72 72),(R Z7403 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R Z5460 u112 112),Z2145,Z2145⟩,⟨Z3109,Z6242,Z3109,Z3109⟩⟩,⟨⟨Z365,(R Z4076 u76 76),(R Z6977 u44 44),Z365⟩,⟨Z1388,(R (R Z4932 u20 20) u76 76),Z7567,Z1388⟩,⟨(R u49 Z2509 49),Z5745,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6411,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R Z4308 u22 22),Z7128,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5193 u20 20) u22 22),(R Z7723 u44 44),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),Z6008,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,Z6564,Z3397,Z3397⟩⟩,⟨⟨Z936,(R (R Z4621 u103 103) u106 106),(R Z7229 u82 82),Z936⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5340 u22 22),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2920 49),Z6130,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3644,Z6707,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z146,Z3878,Z6855,Z146⟩,⟨Z1274,(R (R Z4806 u72 72) u106 106),(R Z7491 u88 88),Z1274⟩,⟨Z2218,(R Z5601 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3127 63),Z6288,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4192 u20 20) u22 22),Z7033,(R u65 Z446 65)⟩,⟨Z1425,(R (R Z4951 u22 22) u76 76),Z7596,Z1425⟩,⟨(R u113 Z2532 113),(R (R Z5833 u103 103) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6446,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4353 u112 112),Z7162,(R u78 Z717 78)⟩,⟨(R Z1653 u88 88),(R (R Z5218 u20 20) u112 112),Z7756,(R Z1653 u88 88)⟩,⟨(R u49 Z2706 49),Z6032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z6596,Z3493,Z3493⟩⟩,⟨⟨Z969,(R (R Z4662 u106 106) u120 120),(R (R Z7252 u44 44) u82 82),Z969⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5361 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2966,Z6160,Z2966,Z2966⟩,⟨Z3701,(R Z6734 u88 88),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z6740,(R u1 Z4 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4680 u112 112),(R (R Z7260 u44 44) u82 82),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1959 102),(R Z5368 u22 22),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u26 Z2981 26),Z6168,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u100 Z183 100),Z3885,(R Z6874 u44 44),(R u100 Z183 100)⟩,⟨(R Z1285 u90 90),(R Z4827 u72 72),(R Z7500 u88 88),(R Z1285 u90 90)⟩,⟨Z2240,Z5606,Z2240,Z2240⟩,⟨(R u63 Z3139 63),(R Z6296 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z455,(R Z4206 u20 20),(R Z7041 u82 82),Z455⟩,⟨(R Z1442 u90 90),(R (R Z4963 u76 76) u120 120),Z7611,(R Z1442 u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z6458,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4360 u120 120),Z7167,(R u78 Z722 78)⟩,⟨Z1659,(R Z5241 u20 20),(R Z7762 u44 44),Z1659⟩,⟨Z2724,Z6039,Z2724,Z2724⟩,⟨Z3501,(R Z6611 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R Z6763 u82 82),(R u65 Z27 65)⟩,⟨Z1063,(R Z4724 u120 120),(R Z7287 u82 82),Z1063⟩,⟨(R Z2001 u40 40),(R (R Z5405 u22 22) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),(R Z6196 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4000 u72 72),(R Z6906 u82 82),(R u65 Z233 65)⟩,⟨(R u26 Z1302 26),(R (R (R Z4876 u72 72) u103 103) u106 106),(R Z7522 u88 88),(R u26 Z1302 26)⟩,⟨Z2344,Z5661,Z2344,Z2344⟩,⟨Z3186,(R Z6358 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),(R Z4250 u20 20),(R Z7085 u88 88),(R u79 Z555 79)⟩,⟨Z1481,(R Z5007 u76 76),Z7643,Z1481⟩,⟨(R u113 Z2569 113),Z5868,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z6500,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4460 u120 120),(R (R Z7197 u44 44) u82 82),(R u79 Z748 79)⟩,⟨Z1765,(R (R (R Z5285 u20 20) u103 103) u106 106),(R Z7835 u44 44),Z1765⟩,⟨(R (R Z2778 u22 22) u38 38),Z6071,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3564,Z6663,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z6813 u44 44),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z4749 u72 72) u76 76),(R Z7348 u44 44),Z1129⟩,⟨Z2122,(R Z5440 u120 120),Z2122,Z2122⟩,⟨(R Z3092 u44 44),(R Z6221 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4046 u72 72),(R (R Z6954 u44 44) u88 88),(R u15 Z302 15)⟩,⟨Z1362,(R (R Z4900 u72 72) u112 112),(R Z7556 u88 88),Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,(R Z6391 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4288 u22 22) u106 106),Z7108,(R u15 Z631 15)⟩,⟨Z1530,(R Z5042 u76 76),Z7684,Z1530⟩,⟨(R u113 Z2624 113),Z5960,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,Z6548,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4522 u103 103),(R Z7215 u82 82),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5312 u20 20),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2860,(R Z6104 u82 82),Z2860,Z2860⟩,⟨Z3617,(R Z6688 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,Z6833,(R u65 Z115 65)⟩,⟨Z1191,(R (R (R Z4791 u22 22) u72 72) u103 103),Z7423,Z1191⟩,⟨Z2156,(R (R Z5491 u106 106) u120 120),Z2156,Z2156⟩,⟨Z3115,Z6252,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z411 1),(R Z4100 u76 76),Z6989,(R u1 Z411 1)⟩,⟨Z1394,(R (R Z4937 u22 22) u76 76),Z7578,Z1394⟩,⟨(R u49 Z2518 49),(R Z5750 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),Z6420,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u78 Z704 78),Z4319,Z7135,(R u78 Z704 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5201 u20 20) u22 22) u106 106),Z7732,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),Z6016,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3434,Z6571,Z3434,Z3434⟩⟩,⟨⟨Z948,(R (R Z4636 u103 103) u112 112),(R Z7237 u82 82),Z948⟩,⟨Z1885,(R Z5347 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2940 113),Z6140,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3663,(R Z6714 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z6746,(R u1 Z8 1)⟩,⟨(R Z1021 u88 88),(R Z4696 u112 112),(R Z7264 u82 82),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5372 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3002,(R Z6176 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z3954,Z6883,(R u1 Z200 1)⟩,⟨(R u26 Z1290 26),(R Z4836 u72 72),(R (R Z7507 u44 44) u88 88),(R u26 Z1290 26)⟩,⟨Z2295,(R Z5633 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6312,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4212 u20 20),(R Z7047 u82 82),(R Z481 u14 14)⟩,⟨Z1447,(R Z4980 u76 76),(R Z7624 u44 44),Z1447⟩,⟨Z2541,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6472,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4368,Z7171,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5251 u20 20) u106 106),Z7766,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6050,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,Z6618,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z6791,(R u65 Z31 65)⟩,⟨Z1074,Z4732,(R Z7291 u82 82),Z1074⟩,⟨Z2086,(R Z5410 u22 22),Z2086,Z2086⟩,⟨(R u127 Z3049 127),(R Z6202 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R Z4008 u72 72),(R (R Z6912 u44 44) u82 82),Z247⟩,⟨(R u26 Z1306 26),(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z7527 u88 88),(R u26 Z1306 26)⟩,⟨Z2349,(R Z5691 u106 106),Z2349,Z2349⟩,⟨Z3195,(R Z6363 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z573,(R Z4255 u22 22),(R Z7091 u88 88),Z573⟩,⟨Z1494,(R Z5011 u76 76),Z7650,Z1494⟩,⟨(R u113 Z2575 113),(R Z5872 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6520,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4468,(R (R Z7202 u82 82) u88 88),(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5295 u20 20) u106 106) u120 120),Z7841,(R Z1787 u36 36)⟩,⟨(R u102 Z2796 102),(R Z6083 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3575,Z6670,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,Z6817,(R u65 Z66 65)⟩,⟨Z1153,(R (R Z4771 u20 20) u72 72),Z7358,Z1153⟩,⟨(R Z2133 u106 106),(R Z5451 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u44 44),(R Z6226 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4060 u22 22) u76 76),Z6959,(R u15 Z318 15)⟩,⟨Z1369,(R (R (R Z4921 u20 20) u22 22) u76 76),(R (R Z7560 u44 44) u88 88),Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5736 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R Z6399 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z4298 u22 22) u112 112),Z7117,(R Z643 u14 14)⟩,⟨(R u78 Z1540 78),(R (R Z5047 u76 76) u112 112),(R Z7692 u44 44),(R u78 Z1540 78)⟩,⟨(R u113 Z2635 113),Z5968,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z6555,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4536,(R (R Z7222 u44 44) u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5320 u22 22) u106 106),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2874,(R Z6116 u88 88),Z2874,Z2874⟩,⟨Z3632,Z6695,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,Z6838,(R u65 Z126 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R (R Z4795 u22 22) u72 72) u112 112),Z7450,(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2162 u44 44),(R Z5499 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3119,Z6264,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4112 u76 76) u120 120),Z6999,(R u1 Z423 1)⟩,⟨Z1400,(R (R (R Z4944 u22 22) u76 76) u103 103),Z7586,Z1400⟩,⟨(R u113 Z2525 113),(R (R Z5818 u103 103) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6434,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z709 78),Z4326,Z7144,(R u78 Z709 78)⟩,⟨Z1627,(R (R (R Z5205 u20 20) u22 22) u120 120),Z7740,Z1627⟩,⟨Z2688,Z6022,Z2688,Z2688⟩,⟨Z3460,(R Z6583 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z952,(R Z4648 u103 103),(R Z7242 u82 82),Z952⟩,⟨(R Z1894 u38 38),(R Z5351 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6150 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3680,Z6719,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z6752 u82 82),(R u1 Z18 1)⟩,⟨Z1039,(R (R Z4709 u112 112) u120 120),(R Z7270 u82 82),Z1039⟩,⟨(R u102 Z1967 102),(R (R Z5395 u22 22) u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6182 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3982 u20 20) u72 72),Z6891,(R u1 Z211 1)⟩,⟨(R u26 Z1294 26),(R (R Z4846 u72 72) u120 120),(R Z7512 u88 88),(R u26 Z1294 26)⟩,⟨Z2304,(R Z5637 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z6336,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4234 u20 20),(R Z7052 u82 82),(R u15 Z517 15)⟩,⟨Z1466,(R Z4989 u76 76),Z7630,Z1466⟩,⟨(R u49 Z2545 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3267 63),Z6480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4428,(R (R Z7183 u44 44) u82 82),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u20 20) u103 103),(R Z7789 u44 44),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6056,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z6623,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R Z6797 u88 88),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z4738 u72 72) u76 76),(R (R Z7315 u44 44) u88 88),Z1112⟩,⟨Z2099,(R (R Z5414 u22 22) u112 112),Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z6212 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R Z4028 u72 72),(R Z6916 u82 82),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1311 26),(R (R Z4890 u72 72) u112 112),(R (R Z7534 u44 44) u88 88),(R u26 Z1311 26)⟩,⟨(R Z2369 u38 38),Z5700,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3199,(R Z6370 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z586,(R Z4266 u22 22),Z7096,Z586⟩,⟨Z1499,(R (R Z5034 u76 76) u103 103),(R Z7662 u44 44),Z1499⟩,⟨(R u49 Z2596 49),Z5914,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,Z6534,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R (R Z7206 u82 82) u88 88),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R Z5302 u20 20),(R Z7846 u44 44),(R u100 Z1799 100)⟩,⟨Z2806,Z6090,Z2806,Z2806⟩,⟨Z3591,(R Z6676 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z6823,Z88⟩,⟨Z1171,(R (R (R Z4780 u20 20) u72 72) u112 112),(R Z7399 u88 88),Z1171⟩,⟨Z2142,(R Z5457 u106 106),Z2142,Z2142⟩,⟨Z3106,(R Z6232 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4071 u76 76),Z6969,(R (R Z349 u72 72) u103 103)⟩,⟨Z1376,(R (R Z4926 u20 20) u76 76),(R Z7564 u88 88),Z1376⟩,⟨(R Z2477 u44 44),Z5742,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3222,Z6406,Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z4302 u22 22) u120 120),Z7125,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1548 u90 90),(R (R Z5053 u76 76) u112 112),Z7709,(R Z1548 u90 90)⟩,⟨Z2652,Z5996,Z2652,Z2652⟩,⟨Z3380,Z6560,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4544 u120 120),(R Z7226 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1859 100),(R (R Z5324 u22 22) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2884 u40 40),Z6124,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3639,Z6702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z6845,(R u65 Z130 65)⟩,⟨(R u26 Z1242 26),(R Z4800 u72 72),Z7486,(R u26 Z1242 26)⟩,⟨(R Z2212 u44 44),(R Z5506 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3123,Z6282,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4189 u20 20) u22 22),(R Z7027 u44 44),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),(R (R (R Z4948 u22 22) u76 76) u112 112),Z7593,(R u26 Z1407 26)⟩,⟨(R u113 Z2529 113),(R (R Z5824 u103 103) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z6440,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4342 u106 106),(R Z7158 u44 44),(R u78 Z714 78)⟩,⟨Z1631,(R Z5210 u20 20),Z7746,Z1631⟩,⟨Z2700,Z6028,Z2700,Z2700⟩,⟨Z3488,Z6591,Z3488,Z3488⟩⟩,⟨⟨Z965,(R (R Z4657 u106 106) u112 112),(R Z7246 u82 82),Z965⟩,⟨(R Z1923 u103 103),(R Z5358 u22 22),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2958 113),Z6155,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3688,Z6730,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z6759 u44 44) u82 82),(R u65 Z22 65)⟩,⟨Z1051,(R Z4716 u112 112),(R (R Z7283 u44 44) u82 82),Z1051⟩,⟨(R u102 Z1975 102),(R (R (R Z5400 u22 22) u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3019 63),(R Z6190 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3988 u22 22) u72 72),(R Z6902 u82 82),(R u65 Z225 65)⟩,⟨(R u26 Z1298 26),(R (R Z4855 u72 72) u112 112),(R Z7518 u88 88),(R u26 Z1298 26)⟩,⟨Z2319,(R Z5648 u112 112),Z2319,Z2319⟩,⟨Z3177,(R Z6350 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4240 u20 20) u112 112),Z7072,(R u15 Z525 15)⟩,⟨Z1473,(R Z5001 u76 76),(R Z7638 u44 44),Z1473⟩,⟨(R u49 Z2549 49),(R Z5859 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6492,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4448,(R (R Z7188 u82 82) u88 88),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5264 u20 20) u112 112),(R Z7811 u44 44),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,Z6063,Z2764,Z2764⟩,⟨Z3546,(R Z6654 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,Z6806,(R u1 Z40 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4745 u72 72) u76 76),Z7331,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2107,Z5432,Z2107,Z2107⟩,⟨Z3071,(R (R Z6216 u44 44) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4038 u72 72) u120 120),(R Z6946 u88 88),(R u102 Z283 102)⟩,⟨Z1343,(R Z4896 u72 72),(R Z7544 u88 88),Z1343⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z5704 u112 112),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3208,(R (R Z6382 u44 44) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4271 u22 22),Z7104,(R Z590 u44 44)⟩,⟨(R u26 Z1507 26),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z7678 u44 44),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),Z5942,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z6539,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z765 15),(R Z4502 u120 120),(R (R Z7211 u82 82) u88 88),(R u15 Z765 15)⟩,⟨(R u100 Z1846 100),(R (R Z5308 u20 20) u112 112),Z7851,(R u100 Z1846 100)⟩,⟨(R u63 Z2826 63),Z6095,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6682 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z6827,(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),(R (R Z4784 u22 22) u72 72),(R (R Z7406 u44 44) u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z5461 u120 120),Z2146,Z2146⟩,⟨Z3110,Z6244,Z3110,Z3110⟩⟩,⟨⟨(R Z375 u40 40),(R Z4078 u76 76),Z6978,(R Z375 u40 40)⟩,⟨Z1389,(R (R (R Z4933 u20 20) u76 76) u112 112),Z7568,Z1389⟩,⟨(R u49 Z2510 49),Z5746,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,Z6412,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u22 22),Z7131,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5195 u20 20) u22 22),(R Z7725 u44 44),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6010 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3399,Z6566,Z3399,Z3399⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4624 u103 103) u106 106),(R (R Z7233 u44 44) u82 82),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5341 u22 22),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2921 49),Z6131,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3645,Z6708,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z152,Z3880,Z6862,Z152⟩,⟨Z1277,(R Z4807 u72 72),(R Z7493 u88 88),Z1277⟩,⟨Z2230,Z5602,Z2230,Z2230⟩,⟨(R u63 Z3128 63),Z6290,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u20 20),Z7034,(R u65 Z447 65)⟩,⟨Z1427,(R Z4953 u76 76),Z7604,Z1427⟩,⟨(R u113 Z2533 113),(R (R Z5834 u103 103) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6448,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4354 u112 112),(R Z7163 u44 44),(R u78 Z718 78)⟩,⟨(R Z1654 u88 88),(R (R Z5219 u20 20) u120 120),Z7758,(R Z1654 u88 88)⟩,⟨(R u49 Z2707 49),(R Z6034 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z6600,Z3495,Z3495⟩⟩,⟨⟨Z1004,(R (R Z4664 u106 106) u120 120),(R Z7253 u82 82),Z1004⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5362 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u26 Z2969 26),Z6162,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3703,Z6735,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z6742,(R u1 Z5 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4684 u120 120),(R Z7261 u82 82),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),(R (R Z5369 u22 22) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u26 Z2984 26),(R Z6170 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3886,(R Z6877 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1286 u90 90),(R (R Z4831 u72 72) u106 106),(R Z7501 u88 88),(R Z1286 u90 90)⟩,⟨Z2241,Z5607,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z6300,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4208 u20 20),(R Z7042 u82 82),Z459⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4964 u76 76),(R Z7618 u44 44),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2538 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6460,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z723 78),Z4362,Z7168,(R u78 Z723 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5243 u20 20) u112 112),Z7763,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6040,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z6612 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z6777,(R u65 Z28 65)⟩,⟨Z1070,(R Z4726 u120 120),(R Z7288 u82 82),Z1070⟩,⟨(R Z2002 u40 40),(R Z5406 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6198 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4002 u72 72),(R Z6907 u82 82),(R u65 Z237 65)⟩,⟨(R u26 Z1303 26),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z7523 u88 88),(R u26 Z1303 26)⟩,⟨Z2345,(R (R Z5683 u103 103) u112 112),Z2345,Z2345⟩,⟨Z3189,(R Z6359 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z556 79),(R Z4252 u20 20),(R Z7086 u88 88),(R u79 Z556 79)⟩,⟨Z1482,(R (R Z5008 u76 76) u112 112),Z7646,Z1482⟩,⟨(R u113 Z2570 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),Z6512,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4462,(R Z7198 u82 82),(R u79 Z749 79)⟩,⟨Z1782,(R (R (R Z5288 u20 20) u103 103) u112 112),(R Z7836 u44 44),Z1782⟩,⟨(R (R Z2779 u22 22) u38 38),Z6079,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3566,Z6664,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z6814,(R u1 Z45 1)⟩,⟨Z1130,(R (R Z4750 u72 72) u76 76),Z7352,Z1130⟩,⟨Z2125,Z5442,Z2125,Z2125⟩,⟨(R Z3094 u44 44),(R Z6222 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u72 72),(R Z6955 u88 88),(R u15 Z308 15)⟩,⟨Z1363,(R (R Z4901 u72 72) u120 120),(R (R Z7557 u44 44) u88 88),Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R Z6394 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z632 15),(R Z4292 u22 22),Z7112,(R u15 Z632 15)⟩,⟨(R u78 Z1534 78),(R (R Z5043 u76 76) u112 112),Z7687,(R u78 Z1534 78)⟩,⟨(R u113 Z2632 113),(R Z5962 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,(R Z6550 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z811,(R Z4524 u103 103),(R Z7216 u82 82),Z811⟩,⟨(R u100 Z1852 100),(R Z5314 u22 22),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2863,Z6106,Z2863,Z2863⟩,⟨Z3618,Z6691,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z6835,(R u65 Z116 65)⟩,⟨Z1192,(R (R (R Z4792 u22 22) u72 72) u106 106),(R Z7429 u44 44),Z1192⟩,⟨(R Z2157 u44 44),(R Z5492 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3116,Z6256,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),Z6991,(R u1 Z414 1)⟩,⟨(R u26 Z1395 26),(R (R Z4939 u22 22) u76 76),(R Z7583 u44 44),(R u26 Z1395 26)⟩,⟨(R u49 Z2520 49),(R Z5751 u120 120),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3237 63),Z6428,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z705 78),Z4320,Z7136,(R u78 Z705 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5202 u20 20) u22 22),(R Z7736 u44 44),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2682,Z6018,Z2682,Z2682⟩,⟨Z3436,Z6572,Z3436,Z3436⟩⟩,⟨⟨Z949,(R (R Z4640 u103 103) u120 120),(R Z7238 u82 82),Z949⟩,⟨Z1886,(R (R Z5348 u22 22) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2943 113),Z6146,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3665,Z6716,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,Z6747,(R u1 Z9 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4700 u120 120),(R (R Z7267 u44 44) u82 82),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5390 u22 22) u103 103) u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z6177 u82 82) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3966,(R Z6884 u82 82),(R u1 Z201 1)⟩,⟨(R u26 Z1291 26),(R Z4838 u72 72),(R Z7508 u88 88),(R u26 Z1291 26)⟩,⟨Z2300,(R (R Z5634 u106 106) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6314,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4224 u20 20) u103 103),(R (R Z7048 u44 44) u82 82),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1452,(R (R Z4984 u76 76) u106 106),(R Z7625 u44 44),Z1452⟩,⟨(R u49 Z2542 49),(R (R Z5848 u106 106) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,(R Z6474 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z733 15),Z4422,Z7172,(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5254 u20 20) u112 112),Z7767,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6051,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z6619,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R Z6793 u88 88),(R u65 Z32 65)⟩,⟨Z1075,(R (R (R Z4734 u20 20) u72 72) u76 76),(R Z7292 u82 82),Z1075⟩,⟨Z2089,(R Z5411 u22 22),Z2089,Z2089⟩,⟨(R u127 Z3050 127),(R Z6203 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4020 u72 72) u103 103),(R Z6913 u82 82),(R (R Z269 u14 14) u38 38)⟩,⟨(R u26 Z1307 26),(R (R (R Z4886 u72 72) u106 106) u120 120),(R Z7528 u88 88),(R u26 Z1307 26)⟩,⟨Z2351,(R Z5692 u106 106),Z2351,Z2351⟩,⟨Z3196,(R Z6364 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z576,(R Z4256 u22 22),(R Z7092 u88 88),Z576⟩,⟨Z1495,(R (R (R Z5029 u76 76) u103 103) u106 106),Z7651,Z1495⟩,⟨(R Z2593 u82 82),Z5874,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4472,(R (R Z7203 u82 82) u88 88),(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),(R (R Z5296 u20 20) u106 106),(R Z7843 u44 44),(R Z1788 u36 36)⟩,⟨(R u102 Z2798 102),(R Z6084 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3578,Z6672,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z6818,(R u65 Z68 65)⟩,⟨Z1154,(R (R Z4772 u20 20) u72 72),Z7359,Z1154⟩,⟨(R Z2134 u106 106),Z5452,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,(R Z6228 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),Z6961,(R u15 Z320 15)⟩,⟨Z1370,(R (R Z4922 u20 20) u76 76),(R Z7561 u88 88),Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R Z6400 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z4299 u22 22) u112 112),Z7118,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1541,(R Z5050 u76 76),Z7694,Z1541⟩,⟨(R u113 Z2636 113),Z5990,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3373,Z6556,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4538 u112 112),(R Z7223 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5321 u22 22),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2880 u40 40),Z6118,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3633,Z6696,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z6842,(R u65 Z127 65)⟩,⟨Z1235,(R (R (R Z4796 u22 22) u72 72) u120 120),Z7451,Z1235⟩,⟨Z2189,(R (R Z5503 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3120,Z6272,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z424 1),(R Z4114 u76 76),Z7000,(R u1 Z424 1)⟩,⟨Z1401,(R (R (R Z4945 u22 22) u76 76) u106 106),Z7587,Z1401⟩,⟨(R u113 Z2526 113),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z6435,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4327,(R Z7147 u44 44),(R u78 Z710 78)⟩,⟨Z1628,(R (R Z5206 u20 20) u22 22),(R Z7743 u44 44),Z1628⟩,⟨(R u100 Z2689 100),Z6023,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3462,(R Z6584 u44 44),Z3462,Z3462⟩⟩,⟨⟨Z960,(R Z4652 u106 106),(R (R Z7243 u44 44) u82 82),Z960⟩,⟨(R Z1896 u38 38),(R Z5352 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6151 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3683,Z6720,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R Z6753 u82 82),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),(R (R Z4710 u112 112) u120 120),(R (R Z7278 u44 44) u82 82),(R Z1045 u22 22)⟩,⟨(R u102 Z1968 102),(R (R Z5397 u22 22) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6184 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z3984 u20 20) u72 72),(R Z6896 u44 44),(R u1 Z212 1)⟩,⟨(R u26 Z1295 26),(R Z4847 u72 72),(R Z7513 u88 88),(R u26 Z1295 26)⟩,⟨Z2313,(R Z5639 u112 112),Z2313,Z2313⟩,⟨(R u127 Z3165 127),Z6338,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4237 u20 20) u112 112),(R Z7054 u88 88),(R u15 Z518 15)⟩,⟨Z1469,(R Z4990 u76 76),Z7631,Z1469⟩,⟨(R u49 Z2546 49),(R Z5852 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6482,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4440 u103 103),(R Z7184 u82 82),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z5261 u20 20) u106 106),Z7793,Z1712⟩,⟨(R u113 Z2745 113),Z6059,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,Z6624,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R Z6801 u44 44) u88 88),(R u1 Z37 1)⟩,⟨Z1122,(R (R Z4739 u72 72) u76 76),(R Z7319 u88 88),Z1122⟩,⟨Z2102,(R (R Z5415 u22 22) u120 120),Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R (R Z6213 u44 44) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z273 u14 14) u22 22) u38 38),(R Z4032 u72 72),Z6929,(R (R (R Z273 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1312 26),(R (R Z4891 u72 72) u120 120),(R Z7535 u88 88),(R u26 Z1312 26)⟩,⟨(R (R Z2373 u14 14) u38 38),Z5701,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨Z3200,(R Z6371 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z587 u44 44),(R Z4268 u22 22),Z7097,(R Z587 u44 44)⟩,⟨Z1500,(R (R Z5035 u76 76) u103 103),(R Z7673 u44 44),Z1500⟩,⟨(R u49 Z2597 49),Z5915,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3322,Z6535,Z3322,Z3322⟩⟩,⟨⟨Z758,Z4496,(R (R Z7207 u82 82) u88 88),Z758⟩,⟨(R u100 Z1800 100),(R (R Z5304 u20 20) u120 120),(R Z7847 u44 44),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),Z6091,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R Z6678 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R Z6824 u44 44),(R u1 Z89 1)⟩,⟨Z1174,(R (R (R Z4781 u20 20) u72 72) u120 120),(R Z7400 u88 88),Z1174⟩,⟨Z2143,Z5458,Z2143,Z2143⟩,⟨Z3107,Z6234,Z3107,Z3107⟩⟩,⟨⟨Z354,(R Z4072 u76 76),Z6970,Z354⟩,⟨Z1381,(R (R (R Z4930 u20 20) u76 76) u106 106),(R Z7565 u88 88),Z1381⟩,⟨(R Z2478 u40 40),(R Z5743 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,Z6408,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4303 u22 22) u120 120),Z7126,(R u79 Z656 79)⟩,⟨Z1553,(R (R Z5054 u76 76) u120 120),(R Z7718 u44 44),Z1553⟩,⟨Z2658,Z5999,Z2658,Z2658⟩,⟨Z3392,Z6562,Z3392,Z3392⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4546,(R Z7227 u82 82),(R (R Z887 u20 20) u22 22)⟩,⟨(R u100 Z1860 100),(R Z5325 u22 22),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2912,Z6126,Z2912,Z2912⟩,⟨Z3641,Z6703,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z6846,Z139⟩,⟨Z1261,(R Z4801 u72 72),(R Z7489 u88 88),Z1261⟩,⟨(R Z2214 u44 44),(R Z5507 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z6283,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4190 u20 20) u22 22),(R Z7029 u44 44),(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R (R (R Z4949 u22 22) u76 76) u120 120),Z7594,(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),(R (R Z5828 u103 103) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z6442,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4344 u106 106),Z7159,(R u78 Z715 78)⟩,⟨Z1644,(R Z5211 u20 20),(R Z7754 u44 44),Z1644⟩,⟨(R u49 Z2701 49),Z6030,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,Z6592,Z3489,Z3489⟩⟩,⟨⟨Z966,(R (R Z4659 u106 106) u112 112),(R Z7247 u82 82),Z966⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5359 u22 22) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2961,Z6156,Z2961,Z2961⟩,⟨Z3697,(R Z6731 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z6760 u82 82),(R u65 Z23 65)⟩,⟨Z1052,(R Z4718 u112 112),(R (R Z7284 u44 44) u82 82),Z1052⟩,⟨Z1989,(R (R Z5401 u22 22) u106 106),Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R Z6192 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3990 u72 72),(R (R Z6903 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R u26 Z1299 26),(R (R Z4856 u72 72) u120 120),(R Z7519 u88 88),(R u26 Z1299 26)⟩,⟨Z2338,(R Z5656 u106 106),Z2338,Z2338⟩,⟨Z3182,(R Z6352 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4242 u20 20) u120 120),(R Z7082 u88 88),(R u15 Z531 15)⟩,⟨Z1478,(R (R Z5004 u76 76) u103 103),Z7639,Z1478⟩,⟨(R u49 Z2550 49),(R (R Z5863 u112 112) u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),Z6494,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4452,(R Z7189 u82 82),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R (R Z5265 u20 20) u120 120),Z7814,(R Z1736 u36 36)⟩,⟨(R Z2775 u22 22),Z6064,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3547,(R Z6656 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z6808,(R u1 Z41 1)⟩,⟨(R Z1126 u88 88),(R (R Z4746 u72 72) u76 76),Z7332,(R Z1126 u88 88)⟩,⟨Z2108,(R Z5435 u103 103),Z2108,Z2108⟩,⟨Z3073,(R Z6218 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4040 u72 72) u120 120),(R Z6947 u88 88),(R u78 Z290 78)⟩,⟨Z1355,(R Z4897 u72 72),(R Z7545 u88 88),Z1355⟩,⟨(R u78 Z2384 78),(R Z5705 u120 120),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R (R Z6383 u44 44) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),(R Z4272 u22 22),Z7105,(R Z591 u44 44)⟩,⟨(R u26 Z1513 26),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z7679 u44 44),(R u26 Z1513 26)⟩,⟨(R u113 Z2621 113),Z5954,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),Z4506,(R (R Z7212 u82 82) u88 88),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),(R (R Z5309 u20 20) u112 112),Z7852,(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),Z6099,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,(R Z6683 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,Z6828,(R u1 Z101 1)⟩,⟨(R Z1180 u88 88),(R (R Z4786 u22 22) u72 72),Z7412,(R Z1180 u88 88)⟩,⟨Z2153,Z5462,Z2153,Z2153⟩,⟨Z3111,Z6246,Z3111,Z3111⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4093 u76 76) u106 106),Z6979,(R Z377 u40 40)⟩,⟨Z1390,(R (R (R Z4934 u20 20) u76 76) u120 120),(R Z7573 u44 44),Z1390⟩,⟨(R u49 Z2511 49),(R (R Z5747 u112 112) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,Z6415,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),(R Z4312 u22 22),(R Z7132 u44 44),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5196 u20 20) u22 22),(R Z7726 u44 44),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6011 u44 44),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3420,Z6567,Z3420,Z3420⟩⟩,⟨⟨(R Z940 u20 20),(R Z4628 u103 103),(R Z7234 u82 82),(R Z940 u20 20)⟩,⟨(R u100 Z1864 100),(R (R Z5344 u22 22) u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2927 49),Z6132,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3649,Z6711,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,(R Z6869 u44 44),(R (R Z164 u20 20) u36 36)⟩,⟨Z1280,(R (R Z4809 u72 72) u112 112),(R (R Z7496 u44 44) u88 88),Z1280⟩,⟨Z2236,Z5603,Z2236,Z2236⟩,⟨(R u63 Z3136 63),Z6292,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4196 u20 20),Z7036,(R u65 Z449 65)⟩,⟨Z1429,(R Z4955 u76 76),(R Z7607 u44 44),Z1429⟩,⟨(R u113 Z2534 113),(R Z5838 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6452,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4355 u112 112),(R Z7164 u44 44),(R u78 Z719 78)⟩,⟨Z1655,(R Z5220 u20 20),(R Z7759 u44 44),Z1655⟩,⟨(R u49 Z2712 49),(R Z6035 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,Z6607,Z3496,Z3496⟩⟩,⟨⟨Z1005,(R Z4668 u106 106),(R Z7254 u82 82),Z1005⟩,⟨(R u102 Z1955 102),(R (R Z5365 u22 22) u103 103),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u26 Z2972 26),Z6163,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3706,Z6736,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R Z6743 u44 44),(R u1 Z6 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4686,(R Z7262 u82 82),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5370 u22 22) u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2986,(R Z6172 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z194,(R Z3907 u20 20),Z6880,Z194⟩,⟨Z1287,(R (R Z4834 u72 72) u112 112),(R Z7502 u88 88),Z1287⟩,⟨(R u100 Z2276 100),(R (R Z5628 u103 103) u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3151 127),Z6302,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4209 u20 20),(R Z7043 u82 82),(R u26 Z473 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4965 u76 76),Z7622,(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2539 113),(R Z5845 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3261 127),Z6464,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4364,Z7169,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5244 u20 20) u120 120),Z7764,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6046 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z6615,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z6783,(R u65 Z29 65)⟩,⟨Z1071,(R Z4728 u120 120),(R Z7289 u82 82),Z1071⟩,⟨Z2083,(R (R Z5408 u22 22) u112 112),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6199 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4004 u72 72),(R Z6909 u82 82),(R u65 Z239 65)⟩,⟨(R u26 Z1304 26),(R (R Z4883 u72 72) u106 106),(R Z7525 u88 88),(R u26 Z1304 26)⟩,⟨Z2347,(R Z5687 u106 106),Z2347,Z2347⟩,⟨Z3190,(R Z6361 u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),(R Z4253 u22 22),(R Z7089 u88 88),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5009 u76 76) u120 120),(R Z7647 u44 44),Z1490⟩,⟨(R u113 Z2572 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),(R Z6514 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4464,(R Z7199 u82 82),(R u79 Z750 79)⟩,⟨Z1783,(R (R Z5292 u20 20) u106 106),Z7837,Z1783⟩,⟨(R u102 Z2787 102),Z6080,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3570,Z6667,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z6815,(R u65 Z62 65)⟩,⟨Z1141,(R (R (R Z4768 u20 20) u22 22) u72 72),Z7353,Z1141⟩,⟨(R Z2130 u106 106),Z5443,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u44 44),(R Z6223 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4056 u20 20) u76 76),(R Z6957 u88 88),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z4902 u72 72) u120 120),(R (R Z7558 u44 44) u88 88),Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5734 u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z6395 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),(R Z4296 u22 22),(R Z7113 u44 44),(R u15 Z633 15)⟩,⟨Z1535,(R (R Z5044 u76 76) u120 120),Z7688,Z1535⟩,⟨(R u113 Z2633 113),(R Z5963 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R Z6551 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4528 u106 106),(R Z7217 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1853 100),(R Z5315 u22 22),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2870,Z6110,Z2870,Z2870⟩,⟨Z3619,Z6692,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z6836,(R u65 Z117 65)⟩,⟨Z1202,(R (R Z4793 u22 22) u72 72),Z7443,Z1202⟩,⟨(R Z2158 u44 44),(R Z5495 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3117,Z6260,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4108 u76 76) u112 112),(R Z6996 u44 44),(R u1 Z415 1)⟩,⟨(R u26 Z1397 26),(R (R Z4940 u22 22) u76 76),Z7584,(R u26 Z1397 26)⟩,⟨(R u49 Z2522 49),Z5752,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3241 63),(R Z6430 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4322,(R Z7140 u44 44),(R u78 Z707 78)⟩,⟨Z1606,(R (R Z5203 u20 20) u22 22),Z7737,Z1606⟩,⟨(R u100 Z2683 100),Z6019,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3437,Z6580,Z3437,Z3437⟩⟩,⟨⟨Z950,(R Z4644 u103 103),(R Z7239 u82 82),Z950⟩,⟨(R Z1892 u38 38),(R (R Z5349 u22 22) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),Z6147,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3666,(R Z6717 u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R (R Z6750 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z1023,Z4704,(R Z7268 u82 82),Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5393 u22 22) u103 103) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z6178 u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3974 u72 72) u76 76),(R Z6887 u88 88),(R u1 Z206 1)⟩,⟨(R u26 Z1292 26),(R (R Z4842 u72 72) u106 106),(R Z7510 u88 88),(R u26 Z1292 26)⟩,⟨Z2302,(R (R Z5635 u106 106) u120 120),Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z6330 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R (R Z4228 u20 20) u106 106),(R Z7050 u82 82),Z512⟩,⟨Z1464,(R (R Z4987 u76 76) u112 112),(R Z7626 u44 44),Z1464⟩,⟨(R u49 Z2543 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),(R Z6475 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4424,(R (R Z7174 u82 82) u88 88),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5255 u20 20) u120 120),Z7768,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6052,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z6620,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R Z6795 u88 88),(R u65 Z34 65)⟩,⟨Z1110,(R (R (R Z4735 u22 22) u72 72) u76 76),(R Z7308 u88 88),Z1110⟩,⟨Z2095,(R (R (R Z5412 u22 22) u112 112) u120 120),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6204 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4022 u72 72) u106 106),(R Z6914 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1308 26),(R (R Z4887 u72 72) u106 106),(R Z7529 u88 88),(R u26 Z1308 26)⟩,⟨Z2354,(R Z5698 u112 112),Z2354,Z2354⟩,⟨Z3197,(R Z6366 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4262 u22 22),(R Z7094 u88 88),Z579⟩,⟨Z1496,(R (R Z5030 u76 76) u103 103),(R Z7655 u44 44),Z1496⟩,⟨Z2594,(R Z5886 u82 82),Z2594,Z2594⟩,⟨Z3319,Z6527,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4484 u103 103),(R (R Z7204 u82 82) u88 88),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),(R (R Z5297 u20 20) u106 106),(R Z7844 u44 44),(R Z1789 u36 36)⟩,⟨(R u102 Z2799 102),Z6087,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3579,(R Z6674 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z6819,(R u65 Z70 65)⟩,⟨Z1167,(R (R Z4773 u20 20) u72 72),Z7360,Z1167⟩,⟨Z2135,Z5453,Z2135,Z2135⟩,⟨Z3100,(R Z6230 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z340 79),(R Z4069 u76 76),(R Z6966 u44 44),(R u79 Z340 79)⟩,⟨Z1371,(R (R Z4924 u20 20) u76 76),(R Z7562 u88 88),Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5739 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3220,Z6402,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z4300 u22 22) u112 112),Z7120,(R u79 (R u78 Z646 78) 79)⟩,⟨(R u78 Z1542 78),(R (R (R Z5051 u76 76) u112 112) u120 120),Z7695,(R u78 Z1542 78)⟩,⟨Z2645,Z5991,Z2645,Z2645⟩,⟨Z3375,Z6558,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4540 u112 112),(R Z7224 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5322 u22 22),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2881,Z6120,Z2881,Z2881⟩,⟨Z3635,Z6698,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R Z6843 u44 44),(R u65 Z128 65)⟩,⟨(R u26 Z1236 26),(R (R Z4797 u22 22) u72 72),(R Z7482 u44 44),(R u26 Z1236 26)⟩,⟨Z2203,(R Z5504 u112 112),Z2203,Z2203⟩,⟨Z3121,(R Z6276 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z426 1),(R Z4118 u76 76),Z7006,(R u1 Z426 1)⟩,⟨Z1404,(R (R Z4946 u22 22) u76 76),Z7588,Z1404⟩,⟨(R u113 Z2527 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6436,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4328,Z7149,(R u78 Z711 78)⟩,⟨Z1629,(R (R Z5207 u20 20) u22 22),Z7744,Z1629⟩,⟨(R u100 Z2693 100),Z6024,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3465,Z6587,Z3465,Z3465⟩⟩,⟨⟨Z961,(R Z4653 u106 106),(R Z7244 u82 82),Z961⟩,⟨(R u102 Z1905 102),(R (R Z5355 u22 22) u103 103),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R Z6152 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3684,Z6721,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R Z6754 u82 82),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R (R Z4711 u112 112) u120 120),(R Z7279 u82 82),(R Z1046 u22 22)⟩,⟨(R u102 Z1969 102),(R (R Z5398 u22 22) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6186 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3986 u22 22) u72 72),Z6898,(R u1 Z213 1)⟩,⟨(R u26 Z1296 26),(R (R Z4852 u72 72) u106 106),(R Z7516 u88 88),(R u26 Z1296 26)⟩,⟨Z2315,(R Z5640 u120 120),Z2315,Z2315⟩,⟨(R u127 Z3166 127),Z6340,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4238 u20 20) u112 112),Z7058,(R u15 Z519 15)⟩,⟨Z1470,(R Z4991 u76 76),Z7632,Z1470⟩,⟨(R u49 Z2547 49),(R Z5853 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6484,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4444 u106 106),(R Z7185 u82 82),(R u79 Z742 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5262 u20 20),Z7796,(R (R Z1733 u36 36) u38 38)⟩,⟨Z2753,Z6060,Z2753,Z2753⟩,⟨Z3543,Z6627,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R Z6802 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4740 u72 72) u76 76),Z7321,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2104,(R (R Z5416 u22 22) u120 120),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R (R Z6214 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4034 u72 72) u112 112),Z6943,(R u78 Z281 78)⟩,⟨(R u26 Z1314 26),(R (R Z4894 u72 72) u112 112),(R Z7538 u88 88),(R u26 Z1314 26)⟩,⟨(R (R Z2374 u14 14) u38 38),(R (R Z5702 u112 112) u120 120),(R (R Z2374 u14 14) u38 38),(R (R Z2374 u14 14) u38 38)⟩,⟨Z3201,(R Z6372 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z588 u44 44),(R Z4269 u22 22),Z7098,(R Z588 u44 44)⟩,⟨(R u26 Z1501 26),(R (R Z5036 u76 76) u106 106),Z7674,(R u26 Z1501 26)⟩,⟨(R u49 Z2598 49),Z5922,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z6536,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R Z4498 u112 112),(R (R Z7209 u82 82) u88 88),(R u15 Z763 15)⟩,⟨(R Z1817 u103 103),(R Z5305 u20 20),(R Z7848 u44 44),(R Z1817 u103 103)⟩,⟨(R u63 Z2815 63),Z6092,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z6679 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,Z6825,(R u1 Z90 1)⟩,⟨(R Z1176 u88 88),(R (R Z4782 u20 20) u72 72),(R Z7401 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z5459,Z2144,Z2144⟩,⟨Z3108,(R Z6240 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z364,(R Z4074 u76 76),Z6972,Z364⟩,⟨Z1382,(R (R Z4931 u20 20) u76 76),(R Z7566 u88 88),Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5744 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3225,Z6410,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4304 u22 22) u120 120),Z7127,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5055 u76 76) u120 120),Z7722,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),Z6000,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3395,Z6563,Z3395,Z3395⟩⟩,⟨⟨Z917,Z4552,(R Z7228 u82 82),Z917⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5326 u22 22),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2917 49),Z6128,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3642,Z6704,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z6847,Z141⟩,⟨Z1273,(R Z4802 u72 72),(R Z7490 u88 88),Z1273⟩,⟨Z2217,Z5508,Z2217,Z2217⟩,⟨(R u63 Z3125 63),Z6284,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4191 u20 20) u22 22),(R Z7030 u44 44),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z4950 u22 22) u76 76),Z7595,Z1413⟩,⟨(R u113 Z2531 113),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6444,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z716 78),Z4348,Z7160,(R u78 Z716 78)⟩,⟨Z1645,(R (R Z5215 u20 20) u106 106),Z7755,Z1645⟩,⟨(R u49 Z2705 49),Z6031,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z6595,Z3491,Z3491⟩⟩,⟨⟨Z967,(R (R Z4660 u106 106) u112 112),(R Z7251 u82 82),Z967⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5360 u22 22) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2965,Z6159,Z2965,Z2965⟩,⟨Z3699,Z6733,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z6761 u82 82),(R u65 Z24 65)⟩,⟨Z1053,(R Z4720 u112 112),(R (R Z7285 u44 44) u82 82),Z1053⟩,⟨Z1990,(R (R Z5402 u22 22) u106 106),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R Z6194 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3992 u72 72),(R Z6904 u82 82),(R u65 Z227 65)⟩,⟨(R u26 Z1300 26),(R Z4857 u72 72),(R Z7520 u88 88),(R u26 Z1300 26)⟩,⟨Z2342,(R Z5659 u112 112),Z2342,Z2342⟩,⟨Z3183,(R Z6354 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4244 u20 20) u120 120),(R Z7083 u88 88),(R u79 Z550 79)⟩,⟨Z1479,(R (R Z5005 u76 76) u106 106),Z7640,Z1479⟩,⟨(R u49 Z2551 49),(R Z5864 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),Z6495,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4456 u112 112),(R Z7191 u82 82),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R Z5266 u20 20),Z7817,(R Z1737 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6067,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3551,Z6659,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z6809,(R u1 Z42 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z4747 u72 72) u76 76) u112 112),(R Z7338 u44 44),(R Z1127 u82 82)⟩,⟨Z2109,(R Z5436 u106 106),Z2109,Z2109⟩,⟨Z3082,(R Z6219 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4042 u72 72),(R Z6948 u88 88),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1356,(R (R (R Z4898 u72 72) u112 112) u120 120),(R (R Z7552 u44 44) u88 88),Z1356⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R Z5725 u103 103) u106 106),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3210,(R (R Z6384 u44 44) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u103 103),Z7106,Z618⟩,⟨Z1528,(R (R Z5040 u76 76) u106 106),(R Z7680 u44 44),Z1528⟩,⟨(R u113 Z2622 113),Z5955,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,Z6546,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),Z4508,(R (R Z7213 u82 82) u88 88),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5310 u20 20) u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2850 127),Z6100,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z6684 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z6829,(R u1 Z103 1)⟩,⟨Z1181,(R (R Z4787 u22 22) u72 72),Z7413,Z1181⟩,⟨Z2154,Z5463,Z2154,Z2154⟩,⟨Z3112,Z6248,Z3112,Z3112⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4096 u76 76) u106 106),Z6981,(R Z378 u40 40)⟩,⟨Z1392,(R (R Z4935 u20 20) u76 76),Z7574,Z1392⟩,⟨(R u49 Z2514 49),(R Z5748 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3229,Z6416,Z3229,Z3229⟩⟩,⟨⟨(R u78 Z702 78),Z4317,Z7133,(R u78 Z702 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5197 u20 20) u22 22),Z7729,(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6012 u44 44),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3432,Z6568,Z3432,Z3432⟩⟩,⟨⟨(R Z941 u20 20),(R Z4632 u103 103),(R Z7235 u82 82),(R Z941 u20 20)⟩,⟨(R u100 Z1868 100),(R (R Z5345 u22 22) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2929 49),Z6135,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3651,Z6712,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3883,Z6870,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R Z4811 u72 72),(R Z7497 u88 88),(R Z1282 u90 90)⟩,⟨Z2237,(R Z5604 u112 112),Z2237,Z2237⟩,⟨(R u63 Z3137 63),(R Z6294 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4202 u20 20),(R (R Z7039 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1438,(R (R Z4959 u76 76) u106 106),Z7609,Z1438⟩,⟨(R u113 Z2535 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z6454,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4356 u112 112),(R Z7165 u44 44),(R u78 Z720 78)⟩,⟨(R Z1656 u88 88),(R Z5221 u20 20),(R Z7760 u44 44),(R Z1656 u88 88)⟩,⟨(R u49 Z2717 49),(R Z6036 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,Z6608,Z3498,Z3498⟩⟩,⟨⟨Z1006,(R Z4672 u106 106),(R Z7255 u82 82),Z1006⟩,⟨(R u102 Z1956 102),(R (R Z5366 u22 22) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2977,Z6164,Z2977,Z2977⟩,⟨Z3708,Z6738,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36004 ok36004)
