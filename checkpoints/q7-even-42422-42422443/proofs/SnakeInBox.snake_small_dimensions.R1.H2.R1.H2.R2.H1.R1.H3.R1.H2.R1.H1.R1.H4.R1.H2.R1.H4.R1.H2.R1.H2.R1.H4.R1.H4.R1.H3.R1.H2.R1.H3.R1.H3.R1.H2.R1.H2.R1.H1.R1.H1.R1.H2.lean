import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 738671705165299720) (lf 57349)) (node (lf 1843361) (lf 8855301925681393827856) (lf 8117459195324550135844) (lf 1843361)) (node (lf 1026930679425286276) (lf 12214501430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 1062954524816015372) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885902347) (lf 3309929) (lf 129749620686856) (lf 2885902347)) (node (lf 11068532865973856010252) (lf 9150422815860589019164) (lf 8707691962986127622194) (lf 11068532865973856010252)) (node (lf 50033618214931) (lf 9150666030031676768320) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 990896932388569124) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 102265520603180) (lf 882782499758440460) (lf 12013723795)) (node (lf 3557072917) (lf 1008908577555300396) (lf 8117540285406610391122) (lf 3557072917)) (node (lf 136904298930377) (lf 1080977167783460942) (lf 136904298930377) (lf 136904298930377)) (node (lf 8658067517) (lf 1004423675128807474) (lf 8658067517) (lf 8658067517))) (node (node (lf 85835946946058649289785356) (lf 1008926174237950042) (lf 8117414150532183326740) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 981880382318870574) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764448) (lf 105015306240008) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3187075) (lf 909835982755938374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3260743) (lf 846766893925957640) (lf 1204359)) (node (lf 10773348927598900822020) (lf 131951059927056) (lf 6936741474914936373286) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 864793388674187322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722662957) (lf 882810540257738772) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 80999653353768227677749252) (lf 3342709) (lf 6272631652368769122316) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 846777891995222072) (lf 8781505959233624260750)) (node (lf 6241820755) (lf 119860189937748) (lf 6241820755) (lf 6241820755)) (node (lf 2023543) (lf 882810541465698342) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 13422198819) (lf 6567779561946705330196) (lf 10537312389)) (node (lf 135801968418983) (lf 123158724870188) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1008923970718318676) (lf 138003407855771) (lf 138003407855771)) (node (lf 1139548160517701820) (lf 1004418177973239864) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121508719763613) (lf 8043483056850111528976) (lf 8707836061681529323540) (lf 121508719763613)) (node (lf 106115557187741) (lf 109964048203828) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 115455096930312) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 972888576562495562) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 828760191729549320) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8855401004873196158992) (lf 8707836071577133973542) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 9150666026733141884986) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 1004423673115541524) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3154239499) (lf 89620667195420) (lf 8117315066942334484492) (lf 3154239499)) (node (lf 63225878454323) (lf 8855401011470265925660) (lf 8707854095871248138296) (lf 63225878454323)) (node (lf 47834326425623) (lf 1135043458961997944) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 860285396771553322) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14564139159) (lf 981886984287633466) (lf 7748380189865518874644) (lf 14564139159)) (node (lf 16711622839) (lf 1135020364117164076) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 8855446079352376918102) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 1004418178241675324) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1116971880478507024) (lf 7453250307880231714852) (lf 221199)) (node (lf 1564859) (lf 13825065012) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1004384090159480844) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 115455701016658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 972880879511109640) (lf 4765048839)) (node (lf 1053937981793255562) (lf 1008892084880769052) (lf 846770195413827626) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 927847081992372288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 1004406082002976804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 1134996725959720976) (lf 7231952416195958210572) (lf 18143082815497)) (node (lf 31339638579237) (lf 426028) (lf 891820485338775620) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 131955757547606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 122606955855914) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 123158725419104) (lf 7969795161945964691476) (lf 10537361555)) (node (lf 102816351084699) (lf 1135039055815114796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 122609103093823) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 909834889686761540) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 1134986279256490000) (lf 7969822192339821985828) (lf 1826967)) (node (lf 581699) (lf 138546787287092) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1004410478438940684) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 1062972122370768988) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548869) (lf 3506497) (lf 828743699054886920) (lf 548869)) (node (lf 303139) (lf 927851484065415184) (lf 909817291662245924) (lf 303139)) (node (lf 47834057990151) (lf 9298086854736732602422) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 738671709124853780) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3244397) (lf 6567707499954620760076) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 7600923335263932383260) (lf 846774593460338738) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 1638484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389550133) (lf 90166933577764) (lf 8389550133) (lf 8389550133))) (node (node (lf 14161436819) (lf 10939433004) (lf 8117477196528920117260) (lf 14161436819)) (node (lf 30239992635415) (lf 927847081589604396) (lf 1062970465587101788) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 8265105228598277226574) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 114852675792889672121417788) (lf 1062954527366152242) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 1080987066810892384) (lf 7969876226739257507860) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 9298239972726016966702) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 103360468844552) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1004421477447696454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3195211) (lf 990882084149297160) (lf 1597579)) (node (lf 1368103) (lf 8043708236831480463376) (lf 7231925408891845099558) (lf 1368103)) (node (lf 13490503876) (lf 9298023806540972556346) (lf 13490503876) (lf 13490503876)) (node (lf 110016824881924623630630956) (lf 1004411578487455764) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605188) (lf 3539321) (lf 7231862344203410636812) (lf 9887652997286160605188)) (node (lf 12953444497) (lf 123155772080156) (lf 8117450199120411656248) (lf 12953444497)) (node (lf 5704933397) (lf 138551887888468) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 1004411579695415334) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 138549404860468) (lf 7305649324896429572116) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 13825065004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1008926169741606996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 122607895380024) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 9297861653864642740240) (lf 6272640672762163413028) (lf 121508719730829)) (node (lf 105565801365660) (lf 963875879145439284) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 122610042732552) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 111063493050442) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 990889780730806280) (lf 13221601413)) (node (lf 1515685) (lf 8855446040869469945872) (lf 6936777505910978658346) (lf 1515685)) (node (lf 1053955576127045770) (lf 109964048367680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 1062930883168428052) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 89619861700624) (lf 6936741460621285212172) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 9298167905236374257692) (lf 882808888037507132) (lf 92487031319406406334308386)) (node (lf 103367511432038389123694614) (lf 123159127523406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8120901689) (lf 882810541734133802) (lf 8120901689) (lf 8120901689))) (node (node (lf 14564139169) (lf 1135009371618508858) (lf 6789167512429386874900) (lf 14564139169)) (node (lf 2039993) (lf 131948912214060) (lf 2039993) (lf 2039993)) (node (lf 12839492374438441861148) (lf 8855446081551400173658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 990896933999181884) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 900815592649768976) (lf 8707628904894762926116) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 16107044916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 860278797688422412) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1062972121699680338) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 945863679390810120) (lf 13355901063)) (node (lf 24741897609229) (lf 819740897712701468) (lf 8117459198623085019178) (lf 24741897609229)) (node (lf 6510206993) (lf 963875879145603136) (lf 6510206993) (lf 6510206993)) (node (lf 16175194349) (lf 891817740586237988) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 837759151358033948) (lf 8117396131735627300876) (lf 9731956877)) (node (lf 33538661834773) (lf 123151745187884) (lf 8707809066472044118084) (lf 33538661834773)) (node (lf 66526426882133) (lf 131956025983066) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 1004403883919212594) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 1335380) (lf 7231952420594004721684) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 11677368366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 105012755791880) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 945863680263340100) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 8264961079325340647440) (lf 7231970443788607258660) (lf 2214830097)) (node (lf 1630403) (lf 1135026961187029044) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 909804096918732812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227955) (lf 666609712007053320) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 945837291111350280) (lf 155659)) (node (lf 1351843) (lf 1080973871396290576) (lf 945846088681275428) (lf 1351843)) (node (lf 12027736550504384708614) (lf 1116992771199762486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 860280997248581652) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3285391) (lf 7305577262904345001996) (lf 11476885643)) (node (lf 11745452175) (lf 9150449837458353291292) (lf 990889781536456754) (lf 11745452175)) (node (lf 981902380672499858) (lf 16107765872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8120999989) (lf 1062972118612672548) (lf 8120999989) (lf 8120999989))) (node (node (lf 46732801187861) (lf 131952334995500) (lf 8707809035685718540300) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1008911876090232876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 9298140911126400680014) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653533) (lf 1004406083345154104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186381) (lf 1135043456478969976) (lf 8707754996888236507156) (lf 103914386186381)) (node (lf 68723839311901) (lf 100061195714612) (lf 68723839311901) (lf 68723839311901)) (node (lf 843843) (lf 122608700391432) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 108858631249990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3490127) (lf 846767993437601800) (lf 872488965)) (node (lf 56628540137479) (lf 9298086833846011674640) (lf 8707691956389057855526) (lf 56628540137479)) (node (lf 1663051) (lf 12482936890) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 945860935041040404) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 702640716170477700) (lf 3391869) (lf 8117306059743079727116) (lf 702640716170477700)) (node (lf 1974417) (lf 8043708243428550230044) (lf 7969903268128231079992) (lf 1974417)) (node (lf 5973385285) (lf 1135024767264325718) (lf 5973385285) (lf 5973385285)) (node (lf 16577880279) (lf 972882534013272102) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 12215148598) (lf 8117306064141126238228) (lf 1761431)) (node (lf 35737953558581) (lf 15033172012) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 1080987063388209236) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 882808887433527356) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 837748699420786704) (lf 8117315080136474017828) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 1135012667535654964) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 12818645000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1062960569982378058) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882795696851353733) (lf 3277145) (lf 909828284765110280) (lf 882795696851353733)) (node (lf 58827831894059) (lf 9298239956233342550032) (lf 7453313361573549899818) (lf 58827831894059)) (node (lf 5302214727) (lf 1135017070146060352) (lf 5302214727) (lf 5302214727)) (node (lf 16175194347) (lf 860280998322323492) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 8117333081340843999244) (lf 11745222795)) (node (lf 133603213631667) (lf 95661001654316) (lf 909830485801779260) (lf 133603213631667)) (node (lf 135804250415303) (lf 14362001492) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 1004411579963850794) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118759605141654) (lf 1008911880586788928) (lf 8117333085738890510356) (lf 118759605141654)) (node (lf 94905178124558541550665770) (lf 1117010363385823276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 9150666047623862812768) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 103361073111100) (lf 1827007) (lf 1827007))) (node (node (lf 1564833) (lf 9297942718657935556624) (lf 7305712384087305895972) (lf 1564833)) (node (lf 11806492703664705568800) (lf 981897974504865844) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 801717705861644300) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 118754235899992) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3195235) (lf 1062958370958917640) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 10469408796) (lf 990885383489945642) (lf 59926403964941)) (node (lf 184724396556304) (lf 1116998268757901376) (lf 184724396556304) (lf 184724396556304)) (node (lf 942163) (lf 909817291058266148) (lf 942163) (lf 942163))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 7305757406889440149516) (lf 3422724115)) (node (lf 3557187605) (lf 864791188308672556) (lf 8707854102468317904964) (lf 3557187605)) (node (lf 1549304248956297302) (lf 136354475212896) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 882803389875388466) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 16644333688) (lf 7969822183543728963604) (lf 14698373275)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 81370235961352) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 990899676537126980) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 8855274904083629555728) (lf 846766896878944292) (lf 6509830161)) (node (lf 1459221260487139394) (lf 900825490804703286) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621357445551800420) (lf 972882532268441612) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424567) (lf 801717702841434120) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 747687700647411720) (lf 1204357)) (node (lf 1351717) (lf 9664364560) (lf 990882084955062308) (lf 1351717)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 1004403881905946644) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3539313) (lf 8117234002149041668108) (lf 1155085)) (node (lf 16040452239) (lf 109961632448540) (lf 7453331383668640809016) (lf 16040452239)) (node (lf 48933972369477) (lf 1008919579651211342) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936103172049240148) (lf 1004400584578973734) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 10182981059645083369476) (lf 138549404860460) (lf 8707854071681992327180) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 1638444) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 891813887665029176) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 103914654638229) (lf 900805697044971536) (lf 8117513229723985657876) (lf 103914654638229)) (node (lf 68723570745373) (lf 109963645501492) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 111063492804616) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062972120894373958) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 882798990016725000) (lf 1409392645)) (node (lf 11745419399) (lf 1080943082922999824) (lf 8707709970787567370278) (lf 11745419399)) (node (lf 12175256455500754599946) (lf 138550948364346) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 972858889748545556) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3383707) (lf 6789149493632830849036) (lf 85771571798148)) (node (lf 32439284441139) (lf 1008892084881096732) (lf 8117540271112959230008) (lf 32439284441139)) (node (lf 6241820693) (lf 1080987069293920352) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 122606687420454) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 6567788569145960087572) (lf 14429642887)) (node (lf 12953526455) (lf 113255335444524) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 1135043453861691476) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 909832140706365500) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 927820693310373904) (lf 6789167521225479897124) (lf 270359)) (node (lf 516155) (lf 119860189937716) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 129749620613128) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1004421478253002834) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 101162049536008) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 864776894657429532) (lf 7305757423382114566186) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 123158187999296) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 860288694903832612) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 1008885487810928656) (lf 6936777489418304241676) (lf 13892968591)) (node (lf 1089971177395601554) (lf 100059182432300) (lf 8707836083671761879100) (lf 1089971177395601554)) (node (lf 135804116066455) (lf 16643981396) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315055288) (lf 1004421475568648234) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959660571) (lf 1638563) (lf 6936777493816350752788) (lf 3959660571)) (node (lf 103916399648923) (lf 1080987063388209196) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 122605479125012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 1062972120223285308) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 927820693310439440) (lf 801730900605157412) (lf 1564827)) (node (lf 17248559293) (lf 117653516222516) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 846753702135431180) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 1062972122102333528) (lf 3375405) (lf 3375405)))) (node (node (node (lf 145136608681988) (lf 3178857) (lf 1062964968028782600) (lf 145136608681988)) (node (lf 59927477723149) (lf 8855256896282189807644) (lf 7231952437086679138354) (lf 59927477723149)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1004418176631062564) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 10939170860) (lf 846753702739410956) (lf 10134659219)) (node (lf 3825639445) (lf 109963645501484) (lf 8707854103567829532742) (lf 3825639445)) (node (lf 15101272279) (lf 138555109113976) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 909824987639660594) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 1008919572671741987) (lf 7231970434992514236436) (lf 33537319477261)) (node (lf 68723839311931) (lf 113261375242286) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 122606552645640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 122608700686404) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 7600923328666862616592) (lf 8117450188125295378468) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1004423672578670604) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 945832893064773640) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 747678904554258440) (lf 90117)) (node (lf 15100813457) (lf 9150449830861283524624) (lf 8707755005684329529380) (lf 15100813457)) (node (lf 1026930679425286276) (lf 123157516910646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 1062926485121916940) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3342697) (lf 6051198665889813790732) (lf 5033517067)) (node (lf 1433647) (lf 9297996768450533867548) (lf 7231970451485188653106) (lf 1433647)) (node (lf 63228026183699) (lf 9298239982621621616704) (lf 63228026183699) (lf 63228026183699)) (node (lf 1126035163082014898) (lf 990882084351082532) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161207443) (lf 102259078152236) (lf 8707745985290935238668) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 1116994970222805036) (lf 8707854110164899299410) (lf 93089501971846011145191444)) (node (lf 15101272265) (lf 1117005965339295822) (lf 15101272265) (lf 15101272265)) (node (lf 8389501021) (lf 105015306682418) (lf 8389501021) (lf 8389501021))) (node (node (lf 85837127663781805736280084) (lf 1080983768276009050) (lf 846758100785922068) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 9150548926545760272430) (lf 68723570860077) (lf 68723570860077)) (node (lf 9445746397716005191840) (lf 105015708942344) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195139) (lf 1004413780866187334) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3293511) (lf 882795691481792520) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 136349106503696) (lf 8707628905994274553894) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 8043645209526441345082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 882786897200971796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 6567779557548658819084) (lf 9887580933094851559428)) (node (lf 1581231) (lf 10469670940) (lf 8707709980683172020280) (lf 1581231)) (node (lf 51132995624981) (lf 123158724870228) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 882796792805621798) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 1335348) (lf 6789140490831622602772) (lf 85771907383428)) (node (lf 135801968320663) (lf 131954818023468) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 1080981565829988436) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060608667254972) (lf 972878680957845560) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 103914386137229) (lf 8264843985735028801552) (lf 990873288862040084) (lf 103914386137229)) (node (lf 139101174472891) (lf 12885426228) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 122609640030216) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 1004421477716131914) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3227987) (lf 846774590507466760) (lf 4630814725)) (node (lf 1368229) (lf 9150548910053085855760) (lf 8707854085975643488294) (lf 1368229)) (node (lf 120410416439435) (lf 9298239979323086733370) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 105013293416468) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 10939293740) (lf 747674510937079820) (lf 5301723147)) (node (lf 32439284424723) (lf 8855419025868775440412) (lf 1062950674377801784) (lf 32439284424723)) (node (lf 103367511432038939215151174) (lf 13825114190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658034793) (lf 1004403883382341674) (lf 8658034793) (lf 8658034793))) (node (node (lf 12416458901) (lf 1008908582051905594) (lf 8117315071340380995604) (lf 12416458901)) (node (lf 16711622839) (lf 117653516222508) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 9150593984532266614870) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 972882535489667132) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 1134986279256424464) (lf 7969759141945038684196) (lf 778267)) (node (lf 1564855) (lf 688180) (lf 1564855) (lf 1564855)) (node (lf 827461) (lf 860277698176778252) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 122609640210514) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 990895278289027080) (lf 11208351879)) (node (lf 1053944578863022218) (lf 1116978477548273692) (lf 8707709972986590625834) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 8265069192104676802624) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 882810541331480612) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 89620667007004) (lf 7305739392490930634764) (lf 1140957193)) (node (lf 31339638579221) (lf 113254932578348) (lf 7969939303522319876164) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 136353804124246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 1062954526829281322) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361547) (lf 131954818441328) (lf 801722104512135188) (lf 10537361547)) (node (lf 138001260109979) (lf 1135043453861691436) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 122609640030271) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 909834883244310596) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 100065222246416) (lf 8117396144929766834212) (lf 1564815)) (node (lf 614467) (lf 1008923970718318644) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 891789698409218060) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 129755190755432) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3522881) (lf 846758097832804360) (lf 90119)) (node (lf 319523) (lf 109960827142160) (lf 8707773020082839044132) (lf 319523)) (node (lf 12027736550504854511682) (lf 963870381587464246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 1004392886789505044) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3260781) (lf 6789068428839538032652) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 864776895999770652) (lf 8707709977384637136946) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 14362935382) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389599333) (lf 122606553202724) (lf 8389599333) (lf 8389599333))) (node (node (lf 7748434236364146507923) (lf 117658683621420) (lf 909804097522712588) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 105558753935404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 1062947375842844722) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 1080987063388209219) (lf 8117450179329202356244) (lf 86322065875085)) (node (lf 68723839311925) (lf 837769590141796404) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 122608163454984) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 990900776048754758) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3244363) (lf 90166933094408) (lf 1335443)) (node (lf 30239724199943) (lf 8265069165716397735952) (lf 6936804525309719674918) (lf 30239724199943)) (node (lf 118760746303684) (lf 13423296570) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429734148749317144620) (lf 909832138022010900) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3187075) (lf 7305649320498383061004) (lf 86321394720907)) (node (lf 16174669969) (lf 136349911810076) (lf 882806689014251576) (lf 16174669969)) (node (lf 51133264076869) (lf 981902379933450326) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 1004413778718703654) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 138546787147828) (lf 7453223277486374420500) (lf 1237139)) (node (lf 9076653869361651826838) (lf 688172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1080983764853276756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 1062950674377728056) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 783705503087034384) (lf 6567788577942053109796) (lf 6936696433977169445004)) (node (lf 138551351550138) (lf 981890277923356724) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 120959097602056) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 111057654505546) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 1062947375842476040) (lf 11074183301)) (node (lf 12349391012) (lf 9150593946049359642640) (lf 8117369126630537445418) (lf 12349391012)) (node (lf 1053962173196812426) (lf 1008916280579457088) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 1062972117538930708) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 89619861766160) (lf 7231889365801174908940) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 9150666010240467468316) (lf 8707746011679214305340) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 131955220676686) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 882798991828877354) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402580) (lf 12886237248) (lf 6936741465019331723284) (lf 101165808402580)) (node (lf 1531963) (lf 136347495596076) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 9150593986731289870426) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023615) (lf 990895278490615868) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 95667175669776) (lf 6789203550022498926628) (lf 1319067)) (node (lf 11806492703664705601592) (lf 16643981364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676901) (lf 1004393985764278284) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 990910678095855704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 107759119400968) (lf 13356032135)) (node (lf 59926403964965) (lf 837755296490618908) (lf 8707755008982864412714) (lf 59926403964965)) (node (lf 7583948817) (lf 981890277923520576) (lf 7583948817) (lf 7583948817)) (node (lf 17248952557) (lf 891802892548751396) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 864780749122306076) (lf 828739304229896204) (lf 10805715085)) (node (lf 4094074931) (lf 131948911951916) (lf 8117540277710028996676) (lf 4094074931)) (node (lf 66526963769431) (lf 136354072559706) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 860290894866645042) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 15033172003) (lf 7305739396888977145876) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1008901980485484590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 76972189384712) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 1004418178778546244) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 8855256889685120040976) (lf 7305757420083579682852) (lf 4362346525)) (node (lf 1663171) (lf 1080987063388209204) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1004413776973873164) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277107) (lf 738667307118723080) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 990873288056143880) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1117002668415320080) (lf 8707809048879858073636) (lf 1368227)) (node (lf 118211393167559) (lf 8265105215404137693238) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 1004396185324437524) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3375473) (lf 7453151215494289850380) (lf 13624369291)) (node (lf 16040452267) (lf 9298023790048298139676) (lf 8707854092572713254962) (lf 16040452267)) (node (lf 1089988771729391762) (lf 16644636792) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8120868917) (lf 860280998456541222) (lf 8120868917) (lf 8120868917))) (node (node (lf 10182836931262867980292) (lf 136347495268387) (lf 972854492306014220) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 1080969471201902636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 8855446074954330406990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 882810542673657912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230797) (lf 6420169578360718196752) (lf 7748542319452104507412) (lf 121506572230797)) (node (lf 33538661785629) (lf 1008906378532012084) (lf 33538661785629) (lf 33538661785629)) (node (lf 843811) (lf 108864469516296) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 122608834904134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1062940778772611080) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 963849490866536464) (lf 7231970444888118886438) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 123157785346106) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 945837291984273428) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174300680324) (lf 3416479) (lf 738667311682322444) (lf 79174300680324)) (node (lf 16174817425) (lf 8265069172313467502620) (lf 7969939296925250109496) (lf 16174817425)) (node (lf 5973385237) (lf 1008926176720978010) (lf 5973385237) (lf 5973385237)) (node (lf 16577880247) (lf 1004421475300212774) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 981884785264377910) (lf 738671709728833556) (lf 12282159251)) (node (lf 66524279136309) (lf 16107044908) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1117015860944044116) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1004410481660166204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 864770297587662864) (lf 747687705076613156) (lf 8117414155484147122316)) (node (lf 138551351550108) (lf 1638452) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 6980100104) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1062972121162809418) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3293529) (lf 945857082320945160) (lf 1105927)) (node (lf 58827026554891) (lf 9298275985030361579536) (lf 7969822195638356869162) (lf 58827026554891)) (node (lf 100949364644899552838074382) (lf 113262583201856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 1004396186398179364) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 109960827002896) (lf 765688909446594572) (lf 13892706443)) (node (lf 133603213598867) (lf 819750793317302316) (lf 8707773033276978577468) (lf 133603213598867)) (node (lf 119311441649815) (lf 14630469716) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 909832139498405930) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 118759605141652) (lf 1080969474624847936) (lf 765693307493105684) (lf 118759605141652)) (node (lf 94905178124558541550665754) (lf 1008926169741606956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 9298240000213807661152) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 122608163815484) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 864770297587728400) (lf 7453286336677250744356) (lf 1826977)) (node (lf 12953559225) (lf 1008919572671742004) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 1004400582834143244) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 122610042863704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188959098322862084) (lf 3228003) (lf 111057654333448) (lf 1188959098322862084)) (node (lf 33538124849165) (lf 85767544537116) (lf 8707854088174666743850) (lf 33538124849165)) (node (lf 184725470298128) (lf 1135012667535818816) (lf 184725470298128) (lf 184725470298128)) (node (lf 942131) (lf 1004413778584485924) (lf 942131) (lf 942131))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 7453331359479384997900) (lf 5570207763)) (node (lf 4094107701) (lf 12214255660) (lf 1062957271447568452) (lf 4094107701)) (node (lf 1549304248956297300) (lf 138553498501216) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16846315739) (lf 1004410480989077554) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 16643981379) (lf 8117396136133673811988) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 13423198254) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 122605478772744) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 1004423676336767044) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 9150422809263519252496) (lf 8707709969688055742500) (lf 6510092321)) (node (lf 1459212463387459588) (lf 864791189650931766) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621361843598311524) (lf 972854491702034444) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506487) (lf 828739301008310280) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 765702099425329160) (lf 1335429)) (node (lf 10773132750418740527108) (lf 117657408552976) (lf 8707854084876131860516) (lf 10773132750418740527108)) (node (lf 8486466157489772093634) (lf 9298276005921082507318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 860290892853379092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 3178869) (lf 666609717644263436) (lf 24740957888523)) (node (lf 96218744414351) (lf 1008916278163537948) (lf 7748479288848530505784) (lf 96218744414351)) (node (lf 5973385299) (lf 1080977173689270350) (lf 5973385299) (lf 5973385299)) (node (lf 13724936103172049240116) (lf 1004403883113906214) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 83418980840616371454885892) (lf 11678277678) (lf 1062926485121990668) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 113263120072748) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 9298239990318203011150) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910140) (lf 1004411580903374904) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 121506840682645) (lf 85771570872336) (lf 945837292588253204) (lf 121506840682645)) (node (lf 95507501207548606221221916) (lf 12482723892) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925349) (lf 111057050353672) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 945866978798223434) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 945849385739436040) (lf 2483134469)) (node (lf 15503581351) (lf 1116971880478834704) (lf 7748515307749944885286) (lf 15503581351)) (node (lf 12175328513094792527882) (lf 981886979388637242) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957302051044) (lf 1004421474092253204) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1171471) (lf 3408255) (lf 6936723446222775697420) (lf 1171471)) (node (lf 30240126951443) (lf 1080949679992766492) (lf 972878681561825336) (lf 30240126951443)) (node (lf 5704818709) (lf 1117015866312949856) (lf 5704818709) (lf 5704818709)) (node (lf 9150697582724241866934) (lf 1062954526560845862) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 109963646361658) (lf 6789149498030877360148) (lf 14429905047)) (node (lf 12953526455) (lf 1008919572671741996) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 8265123247394833252438) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 909830485197799484) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 79170474704912) (lf 6936741473815424745508) (lf 270351)) (node (lf 516151) (lf 123158724870196) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 129757338238984) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 990907373118521426) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 1062950674377408520) (lf 4764803079)) (node (lf 102816082649227) (lf 109961632120860) (lf 7748479281151949111338) (lf 102816082649227)) (node (lf 131405532684431) (lf 131954281152576) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1004403882979688484) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 1008885487811190800) (lf 8117369110137863028748) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 102258474123308) (lf 990895279094595644) (lf 1089973376418857106)) (node (lf 9076798002144061571270) (lf 16912449620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200232120) (lf 1004423674591936554) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 6107144219) (lf 1638595) (lf 7231925398996240449556) (lf 6107144219)) (node (lf 138001394393267) (lf 1117015860944044076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 122606687084582) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 891820491177246788) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 79170474770448) (lf 8707664933691781955620) (lf 1826971)) (node (lf 17248559289) (lf 119852807913524) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 1004406080392364044) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 120953259155548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3211625) (lf 1062968266563715080) (lf 1138699)) (node (lf 11068316684945203691532) (lf 7084387479601361141788) (lf 7969822200036403380274) (lf 11068316684945203691532)) (node (lf 50033618231379) (lf 8855446067257749012544) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 972882533879054372) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 4496719916) (lf 8707709956493916209164) (lf 10403094675)) (node (lf 33538661720085) (lf 12482723884) (lf 8117513259410799607882) (lf 33538661720085)) (node (lf 136903762043081) (lf 963883575726997582) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 945860937054306354) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 1008919572671742019) (lf 7305757411287486660628) (lf 51129505521677)) (node (lf 33539064504365) (lf 11677630510) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474265) (lf 105014500835336) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248821441) (lf 1062957277017636932) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 864770298930003984) (lf 882795693897973796) (lf 15100813469)) (node (lf 125907571875973) (lf 1008916279908368438) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742795) (lf 105012756545548) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 990868890009567240) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 765693303332175880) (lf 155653)) (node (lf 15101075617) (lf 9298023783451228373008) (lf 7748542328248197529636) (lf 15101075617)) (node (lf 125357547602052) (lf 131953610063926) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 1062972117002059788) (lf 8255266859) (lf 8255266859))) (node (node (lf 9597722763) (lf 3178861) (lf 6124985642184786214924) (lf 9597722763)) (node (lf 25841409253391) (lf 900825489059872796) (lf 7969840214434912895026) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 9298276011418640646208) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599347) (lf 1004423674189283364) (lf 8389599347) (lf 8389599347))) (node (node (lf 12013756563) (lf 105564055535660) (lf 8117459182130410602508) (lf 12013756563)) (node (lf 1499191) (lf 109964048203820) (lf 1062964968028962898) (lf 1499191)) (node (lf 16711950553) (lf 1135020364117213262) (lf 16711950553) (lf 16711950553)) (node (lf 8389500989) (lf 97863514972210) (lf 8389500989) (lf 8389500989))) (node (node (lf 85837127663781805736280076) (lf 1135026963804553306) (lf 8707709960891962720276) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 122607894986760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 945864786217418822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3342663) (lf 945846087204503560) (lf 1204363)) (node (lf 15369281669) (lf 138548129792016) (lf 6789203551122010554406) (lf 15369281669)) (node (lf 119310502125765) (lf 8265006138411358617658) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429613) (lf 1004410478975811604) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 6789140486433576091660) (lf 9887652990688889487364)) (node (lf 1433745) (lf 117658213859356) (lf 7748515317645549535288) (lf 1433745)) (node (lf 5704933445) (lf 131954818023508) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 1004410480183771174) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 123156241842228) (lf 6936714443421567451156) (lf 1237015)) (node (lf 7010591510958326464662) (lf 136352864600108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1117010363385823316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 1004423675531460664) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 8707854076080038838292) (lf 121506572181645)) (node (lf 139100906021021) (lf 927847081589604404) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 118760074313736) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 990902975072010314) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 882803388063301640) (lf 10000375941)) (node (lf 12416508069) (lf 8265123208911926280208) (lf 1062940778773151782) (lf 12416508069)) (node (lf 1053962173398212802) (lf 13423345728) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 81370840555540) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239495) (lf 102265520676922) (lf 8707610877302113878028) (lf 3154239495)) (node (lf 63225878470707) (lf 8855446047466539712540) (lf 7748515319844572790844) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 117661569302606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121032793) (lf 860290894329774122) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942549) (lf 1080966176089964602) (lf 8707610881700160389140) (lf 14563942549)) (node (lf 1581241) (lf 119852807913516) (lf 1581241) (lf 1581241)) (node (lf 12839492374438441861204) (lf 9298167937122211463254) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056383) (lf 972880879981101116) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 6862972500923845558288) (lf 8117333094534983532580) (lf 188431)) (node (lf 1564847) (lf 14630469684) (lf 1564847) (lf 1564847)) (node (lf 827429) (lf 738667311078342668) (lf 827429) (lf 827429)) (node (lf 3309861) (lf 1062964973599031378) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 103361072824328) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1134992876326191132) (lf 8707746001783609655338) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 882795693293994020) (lf 7584194665) (lf 7584194665))) (node (node (lf 2214731785) (lf 89620667072540) (lf 7748461250260765179916) (lf 2214731785)) (node (lf 3825639475) (lf 5637570604) (lf 8117513256112264724548) (lf 3825639475)) (node (lf 1777753) (lf 138552827412566) (lf 1777753) (lf 1777753)) (node (lf 8255266907) (lf 1062972119015325738) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550643867) (lf 13825064995) (lf 8707664924895688933396) (lf 12550643867)) (node (lf 138001260044443) (lf 864786790262145070) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 118760074371160) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1004413780731969604) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 819734302656217104) (lf 828752498369429540) (lf 1826959)) (node (lf 680003) (lf 1008926169741606964) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1004411577950584844) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 129749620686943) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 882786895388639240) (lf 155655)) (node (lf 352291) (lf 981894679593959440) (lf 7969939285930133831716) (lf 352291)) (node (lf 12027664488512300269574) (lf 1008906378532257846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 860278798225293332) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3309933) (lf 6936642381429482881036) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 8265006121918684200988) (lf 8117450195821876772914) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 14631370842) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599317) (lf 1062954526426628132) (lf 8389599317) (lf 8389599317))) (node (node (lf 1220629) (lf 119857706909740) (lf 8117513225325939146764) (lf 1220629)) (node (lf 65424633159703) (lf 963875879145439276) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 1062972119552196658) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 1117024659922944112) (lf 882786897804951572) (lf 103914386186389)) (node (lf 35738221912093) (lf 864791188308672564) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 107764957872136) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1004423676470984774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 1062939679260966920) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8855364976076177129488) (lf 7969822193439333613606) (lf 56628540203047)) (node (lf 14497161414) (lf 1008916280176803898) (lf 14497161414) (lf 14497161414)) (node (lf 13429788193594314407980) (lf 909808494965243924) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321394720901) (lf 3219847) (lf 7748371178268217606156) (lf 86321394720901)) (node (lf 1581201) (lf 138548935098396) (lf 8707746009480191049784) (lf 1581201)) (node (lf 6241853525) (lf 1008923977697722454) (lf 6241853525) (lf 6241853525)) (node (lf 16712130775) (lf 945860936248999974) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 837769597188259894) (lf 7748371182666264117268) (lf 1237127)) (node (lf 9076653868811560468630) (lf 14362001452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1117012562409111636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 1062972119954849848) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 79168327221264) (lf 6936723459416915230756) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 1008911876090232884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 120952655151112) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 122609103339594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 846777889042399240) (lf 13221666949)) (node (lf 1400875) (lf 9298167898639304491024) (lf 6936804527508742930474) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1080973874617516096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 860278799299035172) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 7305676342096147333132) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 9298239962830412316700) (lf 8117459208518689669180) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 136353267253326) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 1004410480452206634) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118757994446996) (lf 927847087293972544) (lf 7453250299084138692628) (lf 118757994446996)) (node (lf 33539064487979) (lf 138546787287084) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 9298239996915272777818) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 1004423675799896124) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 8043564121643404345360) (lf 6936777502612443775012) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 16912449588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 860280996711710732) (lf 15369543845) (lf 15369543845)) (node (lf 3260711) (lf 990910671653404760) (lf 3260711) (lf 3260711)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 1062957271447273480) (lf 891803995751956615)) (node (lf 33538124898317) (lf 864776894657495068) (lf 8707809052178392956970) (lf 33538124898317)) (node (lf 7584096273) (lf 1008911876090396736) (lf 7584096273) (lf 7584096273)) (node (lf 140753663541484) (lf 1004411579561197604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 10940022812) (lf 8707691942095406694412) (lf 87970662170764)) (node (lf 29140480991253) (lf 138546787024940) (lf 8707836088069808390212) (lf 29140480991253)) (node (lf 66526963769429) (lf 138553095848026) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599019) (lf 1004406082942500914) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 15033720928) (lf 7453313349478921994260) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1135002771930906670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 122604941836296) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 972885278027612228) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 102264245534736) (lf 7969840206738331500580) (lf 6509830173)) (node (lf 1728707) (lf 1135030259721961524) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 945832893937762316) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326259) (lf 747674506507681800) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 81370839941128) (lf 1106053)) (node (lf 1400995) (lf 1135017066924834832) (lf 972867686445547556) (lf 1400995)) (node (lf 127007486189767) (lf 9150548930943806783542) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 860285395295158292) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3457393) (lf 7748299120674179547148) (lf 13624500363)) (node (lf 11745419407) (lf 13423050780) (lf 1062947375842918450) (lf 11745419407)) (node (lf 1089990970752647314) (lf 16913072252) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389435445) (lf 1004396186532397094) (lf 8389435445) (lf 8389435445))) (node (node (lf 10182981046450943836164) (lf 136350381572140) (lf 8707836057283482812428) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 1116998268757737516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 882806688410271800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 702640710196887568) (lf 8707773011286746021908) (lf 121508719730843)) (node (lf 68723570810925) (lf 1135007169977434164) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 108858027065352) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 1062958376529264710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 828755793682972680) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 981863889644453904) (lf 8117414160427787976742) (lf 10847144912192639614982)) (node (lf 50033081278475) (lf 131953878499386) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1004418175557320724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771571798154) (lf 3539325) (lf 8707601870102859120652) (lf 85771571798154)) (node (lf 131954281660560) (lf 8855364982673246896156) (lf 8117513249515194957880) (lf 131954281660560)) (node (lf 6241820741) (lf 1117012567778066522) (lf 6241820741) (lf 6241820741)) (node (lf 16577781975) (lf 1004423674323501094) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1116992774085738550) (lf 8707601874500905631764) (lf 14429642899)) (node (lf 66524816023607) (lf 16643981356) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 1135030259721961556) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 891816086688284732) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 109960826814480) (lf 8707610890496253411364) (lf 8117414157133615890572)) (node (lf 1564735) (lf 113263120072756) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 14966128648) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 972892981051457618) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 972878680487821320) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 85765396987932) (lf 8707691958588081111082) (lf 90067113590792198824411146)) (node (lf 131405532717255) (lf 12885590080) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 860285396368900132) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 10939924496) (lf 8707628891700623392780) (lf 11745222791)) (node (lf 837769598262853778) (lf 837765192095219756) (lf 7969939299124273365052) (lf 837769598262853778)) (node (lf 135804250415255) (lf 15033172052) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200477880) (lf 1004418177033715754) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 8707628896098669903892) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1117012562409111596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295962) (lf 9298276029010826690656) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067577) (lf 1062954528037240892) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 109960826880016) (lf 7969795170742057713700) (lf 1269911)) (node (lf 141300197728441) (lf 1080977167783411764) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1004403881369075724) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 1062968272133914712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 145136138895364) (lf 3309923) (lf 990907372917112840) (lf 145136138895364)) (node (lf 59927477723173) (lf 1008892084880834588) (lf 1062942977796407338) (lf 59927477723173)) (node (lf 1513271053890732048) (lf 8855401031261475225664) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7986896947) (lf 945860936114782244) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422773267) (lf 1116982328255512604) (lf 7969840193544191967244) (lf 3422773267)) (node (lf 31339638464533) (lf 1008906378532012076) (lf 7748542346939895201862) (lf 31339638464533)) (node (lf 123709622509769) (lf 136355548954736) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 891817741525762098) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 16644595832) (lf 828743702276407316) (lf 1286173)) (node (lf 35738222026797) (lf 1117002670428586030) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321753) (lf 105014366601224) (lf 6510321753) (lf 6510321753)) (node (lf 17249018049) (lf 107764958167108) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319069) (lf 9297996761853464100880) (lf 7748515306650433257508) (lf 1319069)) (node (lf 1459221259480481796) (lf 8265006136212335362102) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361844068098150) (lf 1004421473555382284) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522871) (lf 846753699786227720) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 801730896981164040) (lf 1597573)) (node (lf 10773348927599370608674) (lf 119856431841296) (lf 1062939679261524004) (lf 10773348927599370608674)) (node (lf 7896134315035445444742) (lf 900825491073138746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 846758100181942292) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3277173) (lf 8707529812508821061644) (lf 24740957921293)) (node (lf 131403384971431) (lf 1080973872201596956) (lf 7969840217733447778360) (lf 131403384971431)) (node (lf 48933972369429) (lf 1117005970708299854) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918085474065219636) (lf 860290894061338662) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 10182981059645553156100) (lf 102265520603188) (lf 6125057704176870785044) (lf 10182981059645553156100)) (node (lf 135802102669463) (lf 13422460972) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 9298276019115222040654) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 1004413779926663224) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638221) (lf 7600761199080276983824) (lf 8707809040083765051412) (lf 103914654638221)) (node (lf 95509714830349899919687724) (lf 102260219002932) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1990885) (lf 122609103093768) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1004418179181199434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 93465468026888) (lf 4630618117)) (node (lf 12282290311) (lf 1134986279256752144) (lf 8117450189224807006246) (lf 12282290311)) (node (lf 12175328519691862294538) (lf 9150593969139103825978) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573168874) (lf 990896931314827284) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3154255887) (lf 3506559) (lf 7748380185467472363532) (lf 3154255887)) (node (lf 63225610018867) (lf 1116978477548601372) (lf 8707836081472738623544) (lf 63225610018867)) (node (lf 1761367) (lf 1135030264822464608) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1062940778773078054) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 12483584058) (lf 6936723450620822208532) (lf 12416376981)) (node (lf 136902151184567) (lf 1080977167783411756) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 9150566962934502342742) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 945860937725395004) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 1008885487811002384) (lf 7231889378995314442276) (lf 778273)) (node (lf 516143) (lf 131954818023476) (lf 516143) (lf 516143)) (node (lf 893029) (lf 860268902083624972) (lf 893029) (lf 893029)) (node (lf 3178789) (lf 1004423677276291154) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3244381) (lf 882808885621522440) (lf 2617368583)) (node (lf 837765199679471754) (lf 10469343260) (lf 7969840210036866383914) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 136352327729216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 860290893927120932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 801717706465624076) (lf 1187857)) (node (lf 8929061901273685835922) (lf 105557411659820) (lf 8707854098070271393852) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 119861129461846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 105014769811498) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 113263120769102) (lf 7305712375291212873748) (lf 3959644179)) (node (lf 103916399583387) (lf 1135030259721961516) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944732) (lf 107764958093380) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 891820484734795844) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 1008885487811067920) (lf 6936804524210208047140) (lf 1237135)) (node (lf 9445602264933595545760) (lf 123151745450036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 882810539720867852) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 122610311299164) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2885787659) (lf 3228009) (lf 120953259130888) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 900822190524940316) (lf 8117396152626348228658) (lf 11068532865973856059428)) (node (lf 47834460741651) (lf 9150593972437638709312) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 972867685841567780) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 100066497314860) (lf 7748515293456293724172) (lf 12013707411)) (node (lf 4094074917) (lf 102260219002924) (lf 8707854105766852788298) (lf 4094074917)) (node (lf 14564384969) (lf 981897974504915022) (lf 14564384969) (lf 14564384969)) (node (lf 9298289549712696230074) (lf 1004418177570586674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 1080977171206242382) (lf 7453331363877431509012) (lf 33537050976269)) (node (lf 33539064504349) (lf 123156980039726) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890961569) (lf 122606686879752) (lf 123709890961569) (lf 123709890961569)) (node (lf 9482761497348356702400) (lf 1062957271447494724) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319057) (lf 7896071233846752313360) (lf 8707745998485074772004) (lf 1319057)) (node (lf 125357748953282) (lf 1117002670965456950) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742763) (lf 76972794044428) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 76972793364488) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 801722100888010760) (lf 286725)) (node (lf 1335331) (lf 13422952464) (lf 8117477209723059650596) (lf 1335331)) (node (lf 1630279) (lf 927841584434233398) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3195245) (lf 6272559594774731063308) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 105563585773596) (lf 8117414167024857743410) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 13826064462) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121114677) (lf 105014367158308) (lf 8121114677) (lf 8121114677))) (node (node (lf 14161240211) (lf 1335340) (lf 8707754992490189996044) (lf 14161240211)) (node (lf 31339772796967) (lf 12885426220) (lf 1062968266563846232) (lf 31339772796967)) (node (lf 16711885001) (lf 8043744299713359953998) (lf 16711885001) (lf 16711885001)) (node (lf 8389369917) (lf 122607492726834) (lf 8389369917) (lf 8389369917))) (node (node (lf 85837127663780156267462668) (lf 1080987063388209187) (lf 7748515297854340235284) (lf 85837127663780156267462668)) (node (lf 35738221977645) (lf 9150666020136072118318) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564909216) (lf 105015977410568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3252619) (lf 1004418178912763974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3162443) (lf 972867685371379720) (lf 1335435)) (node (lf 125355399856260) (lf 927820693713305616) (lf 6936777503711955402790) (lf 125355399856260)) (node (lf 118760746303684) (lf 9150449853951027707962) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429788193594314408036) (lf 891794096455729172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 6936714439023520940044) (lf 9887652997285959254020)) (node (lf 1974447) (lf 119857237147676) (lf 7969876246530466807864) (lf 1974447)) (node (lf 46734814781461) (lf 136352864600148) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 891817740720455718) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 131952334995508) (lf 7231862348601457147924) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 138551887888428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1135024762163740756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 105015709335608) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 1062930883168501780) (lf 121508719730837)) (node (lf 139101174472861) (lf 105558753935412) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 118753631862792) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1004423676739420234) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 909824986230177800) (lf 11074117765)) (node (lf 1515687) (lf 9298140877041540218896) (lf 6789203553321033809962) (lf 1515687)) (node (lf 981897982089117834) (lf 927851487286640704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 122605479460884) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 6789167508031340363788) (lf 5301985295)) (node (lf 63225878437907) (lf 9150593952646429409308) (lf 7969876248729490063420) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121032761) (lf 1004406082405629994) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139157) (lf 1116994973108994106) (lf 6567806583544469602324) (lf 14564139157)) (node (lf 16711688377) (lf 123151745450028) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 9150666042126304673878) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023663) (lf 1004421476776607804) (lf 2023663) (lf 2023663))) (node (node (lf 516111) (lf 7084333429808762830864) (lf 765702103586127908) (lf 516111)) (node (lf 1581121) (lf 15033172020) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1004392886252634124) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 1062964968028889170) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1062952873400696840) (lf 11208417415)) (node (lf 33538124898341) (lf 8855220867485170778140) (lf 7748524317148222898218) (lf 33538124898341)) (node (lf 7584096335) (lf 9150512907644345892928) (lf 7584096335) (lf 7584096335)) (node (lf 13577380161132323242088) (lf 1004410480049553444) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 7969822179145682452492) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 117653515960364) (lf 945863680867319876) (lf 33538661834789)) (node (lf 53332287348821) (lf 123159932829786) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255266875) (lf 860288695843356722) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698127515) (lf 13825761358) (lf 6936804515414115024916) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 109962840145966) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 129755190755423) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 945863686705791044) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 7896026197850478526480) (lf 8707691955289546227748) (lf 8191210140627507527822)) (node (lf 1614019) (lf 1080983764853276724) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 909832137485139980) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 129757338239080) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 909808493555515400) (lf 548871)) (node (lf 417827) (lf 1008916277358231568) (lf 8117513238520078680100) (lf 417827)) (node (lf 12027736546106338197510) (lf 1080963973643927606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 1004393986301149204) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3342701) (lf 7231790286609372577804) (lf 13624270987)) (node (lf 11745452199) (lf 8855301932278463594524) (lf 8707809056576439468082) (lf 11745452199)) (node (lf 1089990970954113218) (lf 15034024032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599285) (lf 1062939679261450276) (lf 8389599285) (lf 8389599285))) (node (node (lf 46731190509573) (lf 123156241842220) (lf 945832894541742092) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 981890277923356716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278171) (lf 9150566958536455831630) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067049149) (lf 860290895269298232) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 8707745989688981749780) (lf 121506572230805)) (node (lf 68723839311917) (lf 109963377033268) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 107758515421192) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 108864469794886) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3342667) (lf 828753594659684360) (lf 1089541)) (node (lf 56628003266567) (lf 9150512881256066826256) (lf 8117396146029278461990) (lf 56628003266567)) (node (lf 14497161412) (lf 1135017069743407162) (lf 14497161412) (lf 14497161412)) (node (lf 13429788191944845590572) (lf 1004413777510744084) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 702640716170477700) (lf 3375485) (lf 7969732107153134878732) (lf 702640716170477700)) (node (lf 1974465) (lf 7896134290838605381660) (lf 7969885253729721565240) (lf 1974465)) (node (lf 51133264076821) (lf 1117010368754810966) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 1004418176765280294) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 864791194952532022) (lf 7969732111551181389844) (lf 1499287)) (node (lf 1515577) (lf 14630469676) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1135026961187029076) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 882810542942093372) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 819734300642869264) (lf 7969741127546529169444) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 1080969471201902644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 122610311200776) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1062960575552520266) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 882806686598234120) (lf 13221798021)) (node (lf 32438747504683) (lf 9150666003643397701648) (lf 7231952432688632627242) (lf 32438747504683)) (node (lf 1695823) (lf 1117002671636545600) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1004393987374891044) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 7969759128750899150860) (lf 13892722831)) (node (lf 102816619585683) (lf 9298275991627431346204) (lf 8707755018878469062716) (lf 102816619585683)) (node (lf 119311441748119) (lf 138552290541646) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 891817740988891178) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118759605059732) (lf 981890282822516800) (lf 7969759133148945661972) (lf 118759605059732)) (node (lf 94902964506261946789871642) (lf 1008923970718318636) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890977949) (lf 9298276025712291807322) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 105015977771068) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 7231925407792333471780) (lf 1319055)) (node (lf 11806492703664705601568) (lf 113255335444532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 129757741613220) (lf 860285394758287372) (lf 129757741613220) (lf 129757741613220)) (node (lf 3309863) (lf 118760074444888) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 945864778902454280) (lf 1188959098322862084)) (node (lf 59927477723179) (lf 109961632186396) (lf 8707836073776157229098) (lf 59927477723179)) (node (lf 184725470445646) (lf 1080969471202066496) (lf 184725470445646) (lf 184725470445646)) (node (lf 1990771) (lf 909832139095752740) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 981874339434151964) (lf 7231970430594467725324) (lf 1204243)) (node (lf 3557187621) (lf 837769590141796396) (lf 990899677141106756) (lf 3557187621)) (node (lf 12691900407449987498068) (lf 131956428636256) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599003) (lf 882810542271004722) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 16107462768) (lf 7748461254658811691028) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9297978763947629002798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 105013292728328) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 1004421477313478724) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 837748701165731856) (lf 8117414159328276348964) (lf 4362346513)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1004418175020449804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 765688905285599240) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1062930883167813640) (lf 1138821)) (node (lf 1466531) (lf 113259361976336) (lf 8707836070477622345764) (lf 1466531)) (node (lf 113812943986823) (lf 9150593966940080570422) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1004400583371014164) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7969660049559096819724) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 927851484870721564) (lf 7231970454783723536440) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 113263120121934) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389304373) (lf 860285396503117862) (lf 8389304373) (lf 8389304373))) (node (node (lf 10182981059645553156114) (lf 136352529055788) (lf 990868890815528972) (lf 10182981059645553156114)) (node (lf 101717107957927) (lf 1135012667535654956) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 9298167932724164952142) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 1004410481391730744) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 7084252365015470014480) (lf 7969939277134040809492) (lf 88521223348365)) (node (lf 68723570810909) (lf 864793387331960884) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 122608834625544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 1062958370959122502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 846770192460890120) (lf 4630585349)) (node (lf 12282355879) (lf 1008885487811330064) (lf 846767996390572070) (lf 12282355879)) (node (lf 12175328519692063694914) (lf 136351925076026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 972882532805312532) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3359103) (lf 6272640659568023879692) (lf 85771370446980)) (node (lf 1466419) (lf 9150512887853136592924) (lf 8707809059874974351416) (lf 1466419)) (node (lf 51132995510293) (lf 1135026966287581274) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 105014501376038) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 6272640663966070390804) (lf 12282159239)) (node (lf 66524816023605) (lf 16912449580) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605909) (lf 1135039055815114836) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1004411581171810364) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 9664036880) (lf 6567806592340562624548) (lf 270363)) (node (lf 532543) (lf 13422460980) (lf 532543) (lf 532543)) (node (lf 860261) (lf 129755190755336) (lf 860261) (lf 860261)) (node (lf 3408159) (lf 972892974609006674) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 990893079265738760) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 837755296490553372) (lf 7231970447087142141994) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 117660629778496) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004400584444756004) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 6789203536828359393292) (lf 13892706439)) (node (lf 1089973376620322978) (lf 109962840096812) (lf 972880880585080892) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 16107044948) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708208312) (lf 972882534281707562) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1946378251) (lf 1638435) (lf 6789203541226405904404) (lf 1946378251)) (node (lf 103916399648939) (lf 1135026961187029036) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135155868) (lf 9298276037806919712880) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 1062952873400983612) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 9664102416) (lf 8117369123332002562084) (lf 1269903)) (node (lf 12953559201) (lf 1135020364117164084) (lf 12953559201) (lf 12953559201)) (node (lf 7047274567) (lf 860290892316508172) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 1062968266563772504) (lf 3326251) (lf 3326251)))) (node (node (node (lf 145136608681990) (lf 3342691) (lf 115455700910088) (lf 145136608681990)) (node (lf 59926403915789) (lf 1134992876326256668) (lf 6936804531906789441586) (lf 59926403915789)) (node (lf 1513271053890732048) (lf 9150548936441364922432) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7718199347) (lf 945846088077295652) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 8117414146134136815628) (lf 5570453523)) (node (lf 3825639461) (lf 1116992771199516716) (lf 945864780378947654) (lf 3825639461)) (node (lf 136904298930391) (lf 138554572243056) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 16912449571) (lf 8707691946493453205524) (lf 51129237069837)) (node (lf 35738222026781) (lf 1135017068938100782) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 90166329114632) (lf 6510321697) (lf 6510321697)) (node (lf 17248952545) (lf 107759119622212) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 105562780467216) (lf 7969876235535350530084) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 990868890211549196) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359035) (lf 882782497342062600) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 828752495148040200) (lf 1138823)) (node (lf 10773348923200854310916) (lf 123154966773776) (lf 6789167522324991524902) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 105565599039546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712109) (lf 1004406080929234964) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957888517) (lf 3309941) (lf 6125057699778824273932) (lf 24740957888517)) (node (lf 131403384971407) (lf 1135017067730141212) (lf 8117414170323392626744) (lf 131403384971407)) (node (lf 51132995625029) (lf 117661166649428) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936099872574701620) (lf 1004406082137194534) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 10537312403) (lf 105564055535668) (lf 6272631656766815633428) (lf 10537312403)) (node (lf 100617327796375) (lf 117661166649388) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 981902372551442516) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 945857083193573432) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 702640712344371216) (lf 8117540251321749930004) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 1135009369000722484) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876163) (lf 115461539381256) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 972888583004946506) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 1062942977795899400) (lf 2483200005)) (node (lf 15503646887) (lf 8265105194513416765456) (lf 882796793409601574) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 9298167921729048674362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 990873288258060308) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 3539327) (lf 7969741114352389636108) (lf 5301739535)) (node (lf 32439150206995) (lf 1134992876326518812) (lf 990893080071340088) (lf 32439150206995)) (node (lf 48934106587207) (lf 1117024662405972080) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147497) (lf 1062972118746890278) (lf 8121147497) (lf 8121147497))) (node (node (lf 14563860629) (lf 927843788759089210) (lf 7231871355800711905300) (lf 14563860629)) (node (lf 1515703) (lf 1117005965339246636) (lf 1515703) (lf 1515703)) (node (lf 53332555767837) (lf 9298140915524447191126) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 945859282216828988) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 1080943082922672144) (lf 7305676355290286866468) (lf 221207)) (node (lf 1581247) (lf 138551887888436) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 666609717040283660) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 115461539561554) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 909830483788398600) (lf 4764917767)) (node (lf 1053944579064422562) (lf 85767544471580) (lf 8117414162626811232298) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 138551351017536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 846766896274964516) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 1116982327450206224) (lf 6936804511016068513804) (lf 9346855575561)) (node (lf 33538930286643) (lf 13422198828) (lf 1062952873401057340) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 123159664394326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 93465468461098) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 13423108180) (lf 7748434233061047418900) (lf 6107389979)) (node (lf 138001394393259) (lf 1117024657037197356) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553499295900) (lf 122608834625599) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034785) (lf 1004411581708681284) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 1080943082922737680) (lf 7231952429390097743908) (lf 1564823)) (node (lf 565315) (lf 131948912214068) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 1062970465587028060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3260777) (lf 1062970465587003400) (lf 5033271307)) (node (lf 11068532865973856059404) (lf 102265050841116) (lf 828760194950823986) (lf 11068532865973856059404)) (node (lf 50033483997203) (lf 9298167925027583557696) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 1004421475165995044) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 100060054863916) (lf 8117450174931155845132) (lf 14161191059)) (node (lf 4094074901) (lf 981886979388424236) (lf 1062960569982451786) (lf 4094074901)) (node (lf 16711885015) (lf 1008919572671791182) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 972882534818578482) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 136347495596067) (lf 7969840197942238478356) (lf 51129237020685)) (node (lf 68723570860085) (lf 136351119769646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564942040) (lf 105014769303560) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1062972120760156228) (lf 3162371) (lf 3162371))) (node (node (lf 1581217) (lf 8265006115321614434320) (lf 7748524313849688014884) (lf 1581217)) (node (lf 109964384813188) (lf 113261912113206) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449960523) (lf 122604942589964) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 1062926485121237000) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc19d815091131ba40af83528ca319443a9487b8ada0f0437d87528803013420041b58d02042416c41b38366072c0da48278b2e4eec317481b85e212ec078811a8fa716ec11047c9a63e01cc3cac7bf0f1b22b43ca478784121e1617e827504451e0607e85eb808a068c091421fa57617ac10f824a8c53016c03a421fa0aa17ac8f0938f0b66087c2e492bd0f0a4c7c3e0878711121e743de87810fa64e1495885fb04121e34929808304b20d2c31486ff0e061c1495c929d0f924f0487347c9809206a42af80b9075e080c3bd86308c5317ec33286288f1b41542f591e1271e16cc10f85c9257a1e1498f87c10f0e22243ce87bd0f02209c9c292b10bf60f8c2d0859b26d2439c03f93c5014e10f431792b902ea142c37f855c8f0b16842cd826b270e4d9c929421fa0aa17ac8f08209271e16cc2d0859d254e1e143c6822106020bf41779171253a49ec07e82db05b20d5c09d9253043e439c02281a30f911e3682a92a7271e4e1495883e30b661f143c6881707e91f260a881fd01711e162cf85990f0a415495385eb23c24e3c9c292b107c616cc95785d710361e043e4481b84121ef4407887904420fdc34985f28f934154957805b271e4e1495883e3103611449a4478580d610bc21045eba0aa1734953938f270a4ac41f185b30b964af41fa88130f0e22242fd87850bd6189a3c2c5b320aa4e3c9c292b10b964af42e692a707c60fd4407878110de20443c2887b2726082c2ec93b90d0a17ca36dc6f10ea51b5e36d87370dad17ae9d285cb257a41542e692a7271e4e1495883e30b660fd4407878110de1f242d0859d04864e5491685eb00b208d49dc83050ce64edc16c927aa74b082c9c953958b6641549c7938525620f8c2e692a707ea20443c2887b272a17ca9c7c037006a4e94953538d8ed61c629c2d38520aa16cc2cf859b271a4a9c2e685c923c24af4224938f21ce01249e58209263e088413a8301016e4a740d19170a79719942cf859b270a112422787bf0f0a20d423993c981ba02ca9c7c44f04ee4c7c3df8785106a4e3a9dfd3a70f814e5e9b58626a71b4e341f7842f19114e3e071866508e54e3625d84b5094a45c495c92b301fe4e329c2c5b327924a9c9c290550116439c018809524a64e3c2d988170f1a1f149cb92bd0b964c7c8f05397901e1e0443787d327924a9c1ef808b21ce0254929938f041a01ec01285fd277e4e5c93d53c9a0aa022c8738031012a494c9c7807b0b6617348f093c7a63e1f043c3879d27854f16381862ea78700c49e0c0e301494efe2d0859d04b20d2c16d538d8b3e1674252938ca77b165c9ddc885115621ba9dcc3e30bf6165a9dbc6710ce64acc084927aa76b082401d827704454ece2fd862aa763082417e826704454ebe2fe82710c554eb6057818b032e079a9d5c3f50c5e4ea640993a7914622229d2c5cd23c14e8e382869ea74319942f8539f83ea07fc1d4539d83fa05429cdc8170f1a4e663e2931e8f131e2444e869ea72f187410785b30ce6173c2cb93958bb24e4e121922ca7231ae409d8328a71f09c413492bd0b9647829c6d2b30a2a12529c5c8271156203a9c4c6650c554e1e135827724a60224873421f807a083413485c7043d4e161ef83f5006e41529c1c5c3008212ec1fc45ad8b5a16742025381895203cc08d537f8b8a0c04111537d8d7204ec26f537b83da07242bc87b5117221929bcc7c30f4f22443d35377809210029bac6ef0a514dbe04480ae8c6315ac2c3462d87d64dba2c5c6310b1618b29b9c143027a079a9b8c5fb0c5d4dbe30c809508914db634e858f0be54dae2c685f0a6d302249b3c28f04c103e607d80f903cd4d963f388ab1135001e2ec80070be64d569aa87c8a6c7197c23053458ae2197c232472384de47121ffc3e707fd1c8639087350e450026004800326894d862b884608fa34cd40f347918f221f429afc7cf1047218c411533fa67e1f4a9aec8ab104d4d6e1f38404a6b31e0440d4007800e00042ec8232a6af206c9aac8ab10f147062fe85fb23814d4e45587d2a6a30094091534f903a20a29a6c13103cd21163c48844a697002400093498bae103a9a3c78510f51fae3c487ea903b1e1440e53458bf610ea201c3e708054d0e3179341904e4cfe45588848f9722b43e5533d81fa048a416c78d10594cee1e983a88fd322ac3e447d58fd2228c3ea53398422089a320c5d90be504e607f8122826b04d409c802c8c7b19042cd863ca66f04dc099802ca66b04b4095802c984b1bbc0b38528838f071c0e086e106aa1c243fb88b9115d0f3e1db83ce984703f416c4b0f84260a6c12e4aff961e0e1c1b98aff160214c457e4b0fa66a308c1bd8b0f0a622c42611cc250a62308a99acb0b26670dec6105331947628dc2758a32a65f07340ea81b0a65b07d40978150a657058c0b3844aa6531cf439d818f0336079a993c1cf03ae06c2992c2fd23c54c7e104821ea63b084c2d282d104814c6e98e931f26354c8e86c82ef214d4c76179931ca6431cf439a816506d54c7e17282f723994c6e98d931d85d60bf48e5531ba3ba0bbc93b5319991e11b4503531780c6019c0f35315867e04bc0a75313a62613b42748d3aa627352c2738d3ca6230124202530f808a048a986d30d261e00c401a9082a61f4c34800803b1fd14c360198039007e3faa985c1f30799) (ReplayFast.packedGroup 6 0x22c242bc8b310ad1fe645987f88fb722cc3ed4873917221ca3c7c8b90f1d1fde45c87f69123224444e485f9122217a428c89110a11ff644887fc90bb228c42e4837914620da415c8a310551e76451879c909b22b44264835915a20d2437c8ab10dd1dfe455877e907f22ac41f4733917e1cca43bc8bb0e6521d645e873290e722dc399459790e6165a438c8710b2d21be43785968f7721dc2cb47b990ea165a0e4c7bb03911ed63dc81c88f1f1ed40e440138f1e004a3c5c78b00251e0e3c180128eff1dfc0094785841216f43c2548b809a4d6a1a7c3b9069d0d4e1dc835286ab0ee41aa44c38ace130a262c567098913262b384c8898f159c26344538ad2114a21cc3e3087110f61f1843c886f0f8c21b448987ca12222bcc5630af151ce10a9472a8db0f9ca3654698ada51a2a31c1f328c551561e09454a6eb15b49ba45878ad6161aa14c3bf28514c461f39310a8770f9ca1d54098ade5022a15c3c1285550de1f69436a70b1d9c9c254038c0e500a9e5c3eb27954f361f593cca7b31a049ec538f87d64e3a9c1c3df27054ed62e093b491130ee4444539587d64e52a44c0490b5910061f38400a6ef0f9c9bb4c258aa23092150c3c5054111962b8846484bb085412e4261842a098212fc21504bd519e1f593108a4b15b429243fd87ce0ff2226c3eb0899111e1f58446888b0fac2224c23842e308a22fc57108bd11762b8845c88c715c4231432787860c9a195c3c306550cb61e1832c891f0fb4247436f87820dba1b4c3c106d10d9e1e083668483084c1204263842a098a587c08d161d0b5610b82d485b3085c16c449787da125a248c3ed092110861f4842089c715bc27144e18ade138226fc56f09bd0c961e1832486530f0c19442dd842e0b7216bc21705ad0b6e10b82da84cb0854132442387d2108a20fc3e9083d106e1f4841a883b0fa420e444987d61122225c3eb089512561f6849489b715bc26d44dd8ade13721eec3bf07b9160e2b585828a5b15b429645298ada14a2293c56d0a4d14ae2b6852aa6570fac99545818ad616022bfc56b0afd16162b58584a8cb0fa4a33543586865192a0cc3ed28694e4610a9418a6fb15bc9be41b5842e06d2918c3c32721487e85c923104e2487a3dbc7b70391521e29e9444a90b06340f3548380820fdaa40c0f3184d212e435884a8fe3229c3f8547f80c6079aa3ec165035551ee34e947987ee51de40b889ea8eb03c461354738522023413054718f52227aa37c5e50da951b62e48404a8d718cc31a85b0a8d305bc9ba546780d6179c21140d181aa034401643f787be0fdaa32c3c30d5e04bc19454638ac61d9c2bc523ba476126c25984b1230d48ee91d84a9094a462291dd19709764b8a249c3ed09254506a319141097648eaa31c4a9094a44faa30c38d28bf14fca22545d83d60ddc0c1c1590305516e25492e4a8b312ec25492e68f671d7c276853f289a07b44368183101a1ecaa22c1f32889144e0af86e908f6144aa2bc1fd029551563788368a8a715bc2b58508a8a30f0c0978324a89f058401648a5914e2292a26c56303da14fc2bc544b851e097aa24c7370e7e1c62613c3df008204649fc83f689271a042494a81984e2a44540837514c5124e0848492a88f14e429f8d4aa88b158c3b38579270e0f3a613cc27162a0ddc5815443808a4dbaa20c56b0a0608043b6858286d70f041b5543f839607540a547d78ffe1f5aa1ec1d303c2052aa1dc04f080950e60fa81d5035d50de07f8494a86b15b42b7848ea86717942f087528597083c165543183ea052a613c381071a309aa17cb5108f62d52a16c3ed01fe124aa15c6f106d519463b58650a8531dbc1ee542787da124aa12c5d700b6508e2f9942180ea507e440879990c61e6233ac0bd0519176e2ed86750616165c11a879110ed0db61e0836ca83b0f04378836ca83705940d854198c32025413154178b7217ca12ac20d00fa0952a0ac65d0cb216c21f9c3df07e5504e106807d04b1161e3bb8586a823281c54a809d1631503e525809d158d50362dc83f6a81733a467b853319dd502609884dea80f00f41fc5405839607540a65403841a020c12c42278422089a1fcc5bf07f1205e4318816a803072c0ea8150a7ff03cc01f830109524dfc9fed37902311ea643187a8844f011c11353fb87be05fc9c1881b27f320643d5c7ff0f5541d625c84a920e94fde2d185a50df94fd6088818288c315ac0678460a7e70efc3bd820507b94fc63bd8584a7df192c1de80bd05154fb63ad83cca7d70f7c2df83f48f0f16f401a8786a7d301f49e153e78b7a1c1431753e58b8217f4106807d276a095c9f1d3530f794f861f485710ade108a9eec77b27b94d9633984b301e21a7c9b282cc8fcf22ac3f353df9662188c67953dd8ad608142c353db819e03b20a9c5bd23f9053e0a781cd02a54f66084849686270eec18953d7806e0fd49eac07127a71e344085385876e4e129e8c03707e94f3e1f4806501b2108a9e6c08b088d4f2e0b38163088d04d62b78135005a05840f353c188da119c50b47df91721f7a9ddc1d103c603b29dcc8670f5f22cc3d753b7826205429d2c6ed0dd616c205cc6110cc102d605a801701714e560458448a7271bbc2a8871ea6c715c406c9362a71f022c2255387901221a64358868a70b07cc1e85367808a03e4016527b825e)) (q (ReplayFast.packedGroup 6 0x40c0f34975878205940f3497381ae1954a8e497182ca0db23e8c5030805188668184691475176e98e950a80bb52bc9f6805d2ac9132611b82a0869f04a435394df10090176ac381f727da56242b880cf054a0ab4a9e956b015a02ac4b9897516fe31744b88b351926192c0f9952f2a0e55c461b861f0c42093c1ba9579293633ac4028801184a059c42487df0fee11e4144828b00ba07040e2834f0bb61324231874f0fa1132620384130992338aa97c2610cae54baac4d4af19e2561c2338cccab0f4fb467a4a2f945e354452784691a3128be517846d08d63452517ca4b08ce28baac2c65f01b2118aa3bd4770d3155460949550ab07038c9985581aaaa4c6aabfc2b52afb07e41d38345285155d61aa9575079d55ee0f99579849e0dd4374815f293655de1aa95758ff2200aab9c0892add5506aa0880caae302641568cf5186e2dfc62e87d9166955be30782608fb3192c1ba824f04fe1f643ee87df100e0a2c0dd94a0a7db0ac49f65507874a541aab6c1f329354fb6511956b055e0a9c0f884692ada1874319866916fe333462e8b35017a4fb461b824f06ea526c40088030fbe1fdc3ed828b04fa1cac1a882ef17954fb637883a527d955b6ab584690ed64f14666556ba95e33c29f6c165283a558c9f68260aad3093c1ba827f0fb21f743ef880705161c941e75565aaca288aab3c16528555596678846d19e94fd60ad853927e9558e0eb947306d9558609486a703921fcc1895559aab205ac16a555f80b208d2aacc1b52ab20b5aaaec61704c5556e39f86b30d7250b429455598cfe14a2aabc2b911111fd609487f4aaab03f416a47f58ace0ee435382b906261fd439941c7849e071aaa9c24f27dd55463538312aa9f05bc295554d8e6a1ce429581d726c1552e3fc87e0aa9304c49d8554787721fdc3c78353024a0adc194554583ae14aaa78d4f10879550e05287a1103155062f9953fa68e2042a9ec1f727b554ee0fd94eaaa73033c32a841308c554de024946ca9ff0f04a7f553588261172a99d17f09764b1aa98d3ff0af154be30c9360aa5b178c210552b8eee5372a94c7772921549e20b845eaa4b140c9ee55238eda5242a60c26104ba1864a605521856218f2a8fc5cb2671547620b84628e3f1c7ca8dc7410cd954663b694dcaa2f0f3c0c295158f622022a89d4d507ed544609884e2aa1f19ec35d4135815a04d2a76c15929d954360b08163005953b61c294ecaa170c7c16c5509868a4fcaa83c16528395416053862f2a071e8444755018d621d4aa7fc6f506d653f633d8752a9f7193c14554f983f2506aa7bc04b267153d62f994f3a68e1efaa78c82d0f7153be37c836ca9630e44a5854ed8dc20d52a75c7770b0953a6307825ea69b15bc9a654e78eb653961e794e38e12227440154bd824252f2a70c24f06a9537e42484c6a95f1db4a5754dd84021612a6dd347110d536602483fea9af0884a6ac7c71031534e0ee814aa9a34cdc19554cf8df614b2a66c55f0a55532e3538129098d53260978328a98f006416c54c58b3a0b62a61c04501610b4e37a816905a60dbaa60c1710a551ede3d787b6a97f433c13b926ea93f1f7c3fb949f051552f608f802c859f0b3c19254bb839e07740a654b9825e0caaa5bc4150b6152d62e483fca96752741e754b18eb60f3aa57c1fb0aa61612a56c1670a5552ae2f38420a953075c07654a7a77e18baa46c2030b0922be44987df0fee523414541c78dc21c240e388af0fbe0a2aa52c1710df614aaa51c1eb29431d941e7549f8e560d52a4ec7a310110a061e782810fba201aa4dc767079d52669dc8184a92f04340a6549582b20612a49c08b016d22664058898a92308042818630a91f1dfc407548d83820d52a3dc64f0519512e4228814a81b07740a853ff913a219a9fdc8170f711f5e3eb87baa7e302349f6c09526c14fa63c587b8a7cb072443a53d78caa118a9e8c5c328f54f1632a866ca763104c27053ad8eb215042bc53ab82121a0416d537f8fb609f29bdc0150042048a1fac5b507e94da602293aca6cb158c9bd534987be4eaa2edc20b0bb54c2e1079364917f0f7c9eb47c9806a1f2245ec5bd2789144e2b285128ddb00dca0646518dda194245dc213289510161f584048ceb0ef433a48b98ad64fc245bc3b727d922ce10493fe87f30f7c1fc48b184ee4f92456c3df27a122ae02093fa914f09c49f448a387c24d2244bc03f26fd21ae2e293b08fa708243e9481b8082206a431c21526d1086e104821a87a30edc1e8428b877a0a2a12cc20d04b1095e1068256887f0f8c21f440b87c2102a208c3e108210c561dd8314846b082c11a4233841608ca146c3bd05190a1e1de828688770f8c21d431187760c42187c3bb061d0d461dc835085130ef414442218412088210ec2090439088e1048222859b083c16642c9841e0b22418c3b726150f361db83cc87970edc1e543c9876e0f22406c3df07e90fc61ef83f0890f0f94243440d87c21032207c3e1081d12161f2848489170f94245480b901a202a3fac80d0fe91f9640687e4839321ac0e447b190d61ec23ffc86b10611e8e43587a280271ffc00947c78ffe1f1a3d0c7ff0f411e6e3ff879a8fdb1ffc3f6478b90c61e2a429c86310a520ee431883a8f3f218c3cf4895912e22523eec8970fb91fbe45387ee9093229c424489d9166) (q (ReplayFast.packedGroup 6 0xaf416083f91cc63a1cb058e551dce2f2c36286c71cf639640a38ecf1c0d3b9e39e874b048e1b52767c4bb28e939a601f958887f30af41608eb12bae3d6c6c6803500b65622160d60b0582582caeb83f91cd239546ba803700b60bac72e95ad0e2e3a0425a8ed307ed0af615e960b0582575c1fc8ef51cd10fe6b0582ef05ee091c77342c19cc60bbc77742bdabae0af47ad8f751cc6175c6c6803504421efc9a385f30d8e091c78942bdabae0fe43398f271f0a39a415e95fd0f8a205c45642bdabae3e5415e82c11b3217f477d8ece9f0b3ac477ad5ff1ae90fe61fc8e871e06010cadc96131f7d0fe6aeb8faf1cd23bd47ca80432b723e1425282210f8a205c1fc4fafabd256e47d78e8d1f8a010cb09c4a52c23544c1104fafab72175c1ef83c107860f147588e750ce212947d782410b46169416e802501fa09947038e51008208342fe93fb07ed3ebe1ef83c107860f14029801f00420b746ba85a90dda09944078e51041a3eba758c0431d620882b07c4a72a2558362538c26abd3575c7778ef51caa010c3e995e91b01582e1e083c3078a0b5c16a85a500420902793ce871b62010c45688190f8e091c11082e11e4d58260448264ac0f1e5498f560580fa0292b00d3470be12fbe758931e8583010c1ef9601041e0f043dd87c7263e09ac5f793911afd0af602183df2c02083c21885fb17de0b0415e87bb2c071f1c98f5601abae175c6c94bef8e8a0f043a783c3078a58042d1861b0482007c12e42c180863ac411142bd87820f0c16082bd17dd58061e083c504d6097c6bf55ff806e016cafcced3101957a601b8f089147228c0398f8f88d617c2784c05b0f293bee1e083c51dc7186404a82649da720643cd80749d8335ecaeb83c107860f14af485990b66166c2ce85cd0b920904029801f0042099416e95f907820f0c16e83c504ca3b4c77a8e551e063b0478483e10bae082401a85fd04d64c7c3de935910de10443388efa9da70f041e282650e9e078c7c78ed31d0e3f8c76e803505de17f4231822108921ef47d4935d08a2020c21d4ed387c219cc10783c1078a09942eb95ff26b221bc7d788a31dc6113c2fd84491da557fe3de88790be257f43328e8cabfb00d417787d29f5f175c1f08fae9f1f0f041e282651f1e39a47ca8ecf0cca00d417785fd04d61f4cafdc7c1274e18aa7d7d35910de228c30385fd089e11247d755f99b6e364c6d88d751afe36042fe83e10bae0824135867305de21bc3de821cabef53cc2f855f58bfa21baaf9c015080557c63d4811aabdf181c21d55ed80324d6aaf5c7bd044157a66bd81df03a24d6c02695e7848e052aaf2c845104153d62dd94f50fa5578e17782208f2b1e5403a55e18f2a4c7aaefc569018e0722aeec81d0f05576e07882ed26f13bee25e94271df557663c587c4abaf0f0c1e295d58bce01ac12055d3807e0bd49bc55d18b46007c12055cf8c1a4e3aae6c01f0161572e315888f0f8e0872ae4c7bd0f8a1f049ae879f274e10ec052846b0c55571e03f95c58f8a1e7c053440b8bae102aae1c515271d57060718072ab7f020c303843cab7b1c5c0d483aeab770f041e2860f28da005c13255b987820f0cadbc1090d020b723eac003000a09643ea82ccab6b1f943994ebb83be07440a54e9d87820f14ad44e9387820f14a744e4d83460ea26bdce931af639340ef81d10492052a74bc5cb044d3a4e6bd8e4d00963a4ca8f8eba9d273a4c1e183c12aaa3a5c3a2873d077e1874ada8e9d0e360bac3828bb114ee0ddc5cf55b59d2656ce1e083bf07513a4e1e183c12aaa3a5c6bd8e4d00961d1439e83c5077e4ce42cd85cb04be3aec74995b3034e1c641d555b38c3a1d141e0873d1d3a1c6c1758705069a2e7aad2c07d014d3ade1a685fd28253ab63ce87c09af73ab474b82ef1af53a869b084229af73adc2dd8d7b1d42010c3e98eb18f8a3a9e40b880c9b9306949874d7b9af6372475d95a51d6e16ec3a7873d03a200d43e987c50f7e1e649a38e0d00ea016c75384251d6218c4336866517d613b45ef4e0d8cca17da6e4d46d009a01241e081d103b20efcad98dc91d3a1c5c0d683a89b9338346e481d103b20dc40be827303562952ad9ce0d1b920f040e881d9077e56b474e95b1835605f4ad7ca6d14d60de453b55ad87820efc1d555ab8d8a2f2aad4c08904b94de608c93790fa55696a5a95a4ab4f175c02d8410ab4b3aec75b874f0e7a19b43328bbcab474de411055a18bae505aacfc66d2b3b0f141df82b4ab37132ca164ead87820f0c16a81b52aaa03bc7568e0d09520c0401f85c527fa0882accc7a90231565e44887c2916f0e2c45b559587721b844394c9b99362e841bc8b9899370dfc1c58c1c9423284464d8c9908d6283a64dc46d08ce2822508ca11193611a465c539b80864e6c1f854fd8cfe53f2ac9c6e10e11564601f821aab1f1ddca46558d8406161a3d2c77f0f4a0462ac5c1310299562603a95878f2a0882abcc059006e01d49e983f2aae305c437d8528aad70324065802ca93b52741e848b9840a22e22c1c1fb0b0554f61018630aa3b172431c550b8d4e04a418a48778ff221daa6fc7c70f75526e2e383f6a6cf022410a9366997f32fc2338c9ca933119c54e53ed83da056c29a93dfa93215e2961d3df19dd33ae36286c9258530de09d84e296ff05840d54103820e) (ReplayFast.packedGroup 6 0x4e6e2ec955ea687175c2f94f3d8f961e0a79cc31705b13c0e13b82ef05fa458c8c182db06960d5c8a985fd263e4f8ca094e8180224f0a26ec13109b930de35c8c369ceb010c1114e6f80fe17ec9a1843a9cb300ec01a8ff69c8703dc17382cd1b7a088a71ec0452c6a048a718c7cb0f7d38ae28a94369c2b2244166881b070a1a7a3d4c5c700860882162c3c1077e56f2089c2c50f52044c7104e118b8a19cc11082cb1b7b1f9c3de4113968a3bbc07882df05da00fc1e083bf075205d40898fc52b451ea616282df168a1ea46de8b451b9e381e17684bb1c2130ee3c788008f5338547038e1518761ea425d8e428f530af42ec87a9096a38f42e3804307be0af4105867305de12941108e310f7a21bc2fc86072b8638aa3d4c5c700860bb407882210f8a1ea4ad981750225386e0f595169c2b386c7818e150602396270dce1b1cdd38462e380431c2139be1778e431cb3171cb074e558b8e010ca6b4e1b8b8e010c1768e1184422d9607893fc8237568c08d48a98b8e010c98f47518b8e4e6a1fad51304450b1616f8b45058a3cbc6eb8e1b0ea23d5402185c71dd60bb411087c5102e0f7c1fa8f4e8ea3386c02185c71dd603c417682210f7a1f1440b8d872c123b141ef82bd041601643bf80831e7218341fb84a7096e3cf4ae18f48858b0b7c5a281d103b21d446ee8dcf1b7a06ac02185c705ce22a411187bd0f8a1f1c3d482c494d30af410583c1078a3952162c0f107be29a47088b65069a0b146e64b65878212ec5ce42c5857a082c1e083c5077e0b141bb8b651cab08b411587bb0efe17e403d82649c2303c408948a984ce09d46e68e931c011d4616f8b4511521d441338e108ea32d1477782e707823a743a88ec89c233a747644c218c1a18fa454c3c11152384470a82e7173a0d346104e1187820efc17d8b9d174e0dd457248a99152381e25d8e149b3f17f431748a9915230ee25d8c219d3a3842454c2e70782099c3a8c34d15b5126640588a885bf2d1472a8e630ea20b7c70384bb1cba0ba40788e631f8a309a16fcb451cc6370c16f87511cba396472a83c3077e367c0a38e7b0932308415c837317e5308673181471cf6126472e83c1077e30841c38afc8933011424c84ab1875367e1e087511cba2d1472a8e631b860b7c72c8e9d1ca20d345cc8b81828e10ba44fc2bd04161d1439e83c3078a1c1438d8b6d104e08b45ca47a78ec20f423a8cb451caa398c16f8e590f4e39d46e18b8107821d441df83ab0752068c0d48c251c0e3a0444f8e8d2b9e39bc178850d17b5227e3a2873d0c3a1c623d3cdc31b3e370c5c080f12be2227c33982f10f4d590e40c87ab022957c63d483c1077e206c7dfc17507511e9e2e1804107820efc34f86ff075e05d408d87a7102a0fda5c0cfbf094e126470381471cf50b7e6e18b811caa57c472e82df057a0c1c1e083c3077e2e2c5c6837515b157c62528fbf9cea0f041df8fbf1d0206a41d44fbf896e367e70380451b3d29a61e083c3077e2e2c5c6837714d1367e0d18138987739d474081a502712e062e18e551b862e047038c3b07820efc16f8e4d1cb930ee15e830707862e425c0ce5501e20b8c6134b459b3e3efcb218dc32b720f041e183c5077e0b54aaa82d7003203bc01285a904ca3944af883ab1cea398c70384a70e8a0f043a8873d078a0efc1d481a9184a3a0438c95cf1cde143461d8b81049e2d12af8ce751cc6381c25380410cde397417f96452be23b9c74656458dfe1a7c44f80b70f5205d49c0564387820f0cb20c2d505ae58ce00c96318b3a4ce2af8c4bb00820f041df82ff0e0a4e8c5cf8bb1113e0ddcaf84fbf8b6e170c7ba4d9f84323f14b19962f1b3e56e47218fbf008658c2b1fc019004a02cab1ec5fd0c5558ee00f80b2ac73006401280b0ac6f0064b1ac025016d58c61809630ac67367c7ba5631844212a407993fca74712a433893a29dcf1674773562f87860f04aaa4d9f87820f0caaa8d9eac5b016403a4f61894a3b4e363869c9b3f3d84adc8d9f1c621294769562b8452092a769c04307be0af46b780591da61bb2b07c0432a261f4a6cfcf610602367a08cc0f30231367e02182bd0fa656e4b078d9f00b239a27b0c3c107863d84aaa83011c413d86adc8f6707ca377415e85d904160f041e183c505aa555416b80ef004a388433785a9007e12a413287d31d921ef441f886f091217f4303850b1ef6573c7b0560987820f143079608ac5309dc98f48bd8bfa22f2b13c50d08794d3e02d934eac0718acb01888eac4b175c9d055c18f8a1e64ae056238bae016c332962180e6587ea0f85f0ac3b37741348ec8ac371b2c2f95619885a100a9a7c451081d4d2e3cf93c29f5317f42fd8edd1df63ea2004c45100124d3c9a5559f8e9e1cf4acf4de79b9a3bec6f356178bae17c2a6dc5fd0b6a175c33285f129b618aab0ad34f0875228e02d85d711453bd60218ef4ac2716a4132560b80fa01fc7648efb1ec14f5617b82209af700dc9ea83f6857b35ec12182bcabff208c3dc55e9806e3b4aaebc5a30c7d57461e083c3078a3b0612f95d104b90af676082bd1f8b3f142dd85b91cc53f167ba85c71d0d0af676082bd1af53ebe0d383ae8c6f168c31b4f958cc618f27c2c5990b4618ea7adc7070d3d3c9e30693949deb00dc6ba4ee78b5218fa1fcc03728490b0628a848e857b)))) (q (q (ReplayFast.packedGroup 6 0x37fc7f3856b0ada19c47948fdd2a6e15542ab96631ef21bfc0ba81a51ea6170c2528e4705fe0104b45811c9e533b847d6850d09423ca2695c4671a553ca62b5856d0ae234a467e846908ce28d41588d2a9d17143424f8cd2897f038c2288a2882ff3b847d6807f1fce05fc7ee96972cf23f0cb5296a91ef21294745803d0b860fdcb4e880f1e52051c25f8fd29d1759e47e196a91ef21294b348e8b0b8a00ecb5383f6ad531724a4556a780761714b3c8fc30ce215ac2b68819102a1f1c44882230d3e09cc37f96711ea55a96b3c8fc3198a15b423e84812d4a051c7948bdb2d3b0bdcb4e56a58ad615b4694873b0e923f4c36984eb1a5912fe2b8856f198a12fc7c994651d72082c7708fad07c61dfc02c8db4ad2f0264ad1c56b03a6076c2b685572cc606aa455c56f0ada12ec2548f791f8651b400c849082ff3f9c0bf8039007a391c4558f7882ff05fc45595a32d2d590e1e983b2ac1f169416c55a39dc23eb47bc84b50e86583a455cee10b920134b3c8fc3080612847d6850d0ad615b42b88d2919fa15d42288fd3084a3e4a0bfce4702fe12e44558f790b9250ec74585c50602568c08e48ab897205fc45593831e0e2064b4787ab1f8603cc08a48bd84e222f2770c56f0ada3b847e185712c8611340128490ac873b847e185a928313b862b685711dc24f346ff4ee1ad3e3b84b338fe704e2590c7ee96a50e0612845a656a5acce590cb51c7430e761c62b21d6431c8e599c2b5856d2d425a8c3a1873b0e355a8e2b5856d0aa95a860d38556ad3f15b42b880950c321132b4ed6691d15590eb2196671fcd590eb4e84a72d2a3de2253c03901e60f942539643280d5a760bf8fdd02ea5a6e2b5856d0aad5a6637f8558ad2f59e47e156958ada15c42238445002e166c9ad569391221a62b48c35707555a3e2b7856d2ce95a361ab83a8ad1751c434f54fb818e53eab43c7430e76522c0d385c90e3521364268810998b5a1c158856f143615bc2b8968b08d23312b45c56b0ade337ab43c56b0ade337cb43856f0ae2119c662568980e2028c3ce8796ad0f15bc67056858dd221dcaab568380b222fab40c76507955786af08078acff20643cd8628acfb15bc2b6866f0ce237bc07f8496acf7198c31c566bacd637fab3cc56f0ada59de07f84909c2b19cc07883f7101e206440a87e70f563852b3ac3ed27b159ce38b9671834e1562b37c301044159aeb3585b9101a20643cd966eacdb59b46f2566f8ade15c46b6862900ea379402c966da8ca372ab35c0430082371c6e096698b9653dab33c56d0ae259963068444acc715ac2b687170aa9539637d817106d952ae3ad86df29c9526603594aa952f526454b46db8ed61b6ab30c33f065554fea9f85f0a953072ca54565f8696098ab2ec0610465589e03f9626acb709dc44b565984d240fab2bd65705de0bc48005657a00e0c0480e55c980fe17ecae4565585b6594e2d48262a7331e7c9cc565186ae4e42b27c7470cd91046243800d082120b613b882ca77b4ef49c4560f88f214bcb07564d85fa09cc111564b8e2e56cab24c5010b0d591e3778524ac1f1494aeec50d19a556f613488b2ab67183c31f53c38c1e18ea848c28f2add405635a85b09e7316ec98f4f038c1a1122740c3010fa536f630c844a905b16d4b1294f3263d11fe024804f009a00bc00c8017002a17241fd8c89095211fa3ebcdbd059902a607180a88c3f01fc052447f8b3a16cc23f91a72266405484d8f0304ee4ed43e287990f3e426c07193c3001601ca23fc3e508fe405c8008fe904ee19c43eb93b50f821efc9d393472b7917be0a4814103cd11fe2ce859b0b661664848847f105a166c2d983e50ce23ce4895844b0892142c740827104f256cc88f9125223a098c130820b0bb201641a583570506448411980f70f9a1fa43e587eb10f221c4166861f0d2617ba740c44f0ce21664aee95bd110a3a0444655dd889e21e44408e81a6b220fc3cf94d72252108425e8e81091556f62d986650b161a342fb51918aaa059c2af509382ce14b279cc277263e1f143cf8f3900164f0a79cc2772b824c7a416d135232a19c4416844b08921ef43e2850b089e4d6441f879929ae464421084bd0916038c006807288ff0f9403f847f226a19c4104882d0f7a1f9c849858d0c0e455479c916505de03dc166877f06960164132828f22893ce689a882d0f7e4d1c3de87e91e724e6c18282d89e7317cc8a286c71e7245da849c82d0f7a4d74104867100fe0f9443785d72322107c227843a92af1d849f2482dab7a57f48b2447fa12619c423f935d105a22142fd83e512ae1ee42ec911d2c6a56ce138911f278f0a3c130447f8bf601fc1f29003087a113c23d847f083e44a42eb805b0822255caee509380fe09dc9e350918b3616cc2cc909d210656cc3de87c50f821e649d390931e124242849c7e92c1e20fc3388421097a58d4849844b0a165916245800d00e958d62fd9388ac1f09ac843826105060a3cb04d0852be3176402c8232ab6716742d987852bfa4c7c846908904d656cc84355bda63e09cc134918522aa56ce1ab82daa7fb0e9416d500380fe17ec21d47d7841216742d982ef05fa0bdc803900b20120b6416d831706960d5c80190050bb217f43eb93fcaa2f05d42ae54d78bae016c207534f8bae4d3a9fec5fd04e2504a9f1c6f10e35) (ReplayFast.packedGroup 6 0x389425a85b7007a0fdc407935d00fe02640e981db035a139402f84510871017e20484b50b6e00f41fb88151122203c9ac83e31ab215bc2b0856d0a1a144471a83ed27b2385c107867302f61afc361886f0bfe10cc43a884b0822130c262805f081d10462b5856f0ae2342429a8aae881315bc2b885d90bae383ca328e2882f719cc34e82e505de38641248e0a82ef390471284b502fe1cec2b587490ada38ec36986c502ee34b206fc17f0e7615ac3a480df1c761b4c36284ad1dfa05de69985351579037e06f8e350a1a02640f281d30ada05dc6b980ed082105de04c81e503a615b42b884251c5235cc07684be81bf0f9c03f83e30ade15b49ec8e172832124410785a501de00849f08d731c5200c4228805b0f062074a6b40c3813207942b581d30ada15c420480c32cf2037c0bb817b0982109407684531f0e368c22880e3144e28ac2988a2888a71024250845289831cec3a48fc328a5114e20480df0a1a05dc7d6817bacf21cec3a486d302f615ac25685751a6505ee2b68fb9094233820bbc4090186037cb3c817702f510460718a0c82f702640bf86c51f7212847bc41778d7a59e40bf856b0ade14240a384250ada15c43638f211e361284286845119f9037e0bf817701be1b1c3628f1d028e3e8a0bbc73b0e923f0c36940dfacf23e74250809903ca15ac0e985711a6603b4310407180b601c2061c40902fe1d0c39d866f2cf23f4c1ef85b9007a030c06f8f9d093e19c41fb880f01c221bc1048e732cd21c647d9870312ed03862b785710bb2175c75594651f05037e01e817f0b720f7cb3c856f0ae2038406f84b50dda20643cd86291f0e5194abc8eae81c300f424f962727160fda06fd6791b45030e204866f1fa605fcb3c858d01863e7403f85ff0c06368cb3c80e3096a037c01e85b907ee20643d080e110224d1c6b18561014605dca0b8d7b0d7e1b0c02b93e481bf16e402a80de81871654204866f1fa600f40bf85b9093e0fdc407883f270236740618489001a57a206fc0df1af5038601e817b01c2028a061c03d0b72127c1fb880f26b215bc2b880c329ae3e0ca3295791d55030e6b0849f0ac2030c2b58cd48187193428786e5007a16e424f83f7102a224440c87a1101e20fc9ac85950a661a6435f86c310ea1ffc06184530aee130420840c3818651c22bbc577039110462ca858d082151c601e853508d2028a9c0c595081219bc7e9849f007a05fc2dc83f7101e20fc2868489001a3eb42dc83f710321e6c363814700ea36127e9c17f1eca3f4c36381471e2d3f9e2b785710bb2175c7eecea528ca3d7a7e9d6791ed612842868fad8e761d247e18efc8cdf10240bf873b0e921b4c3378f651ede1b142568efd0a1a59e47b54efd8ada34b2337c7490e761b4c204817f0b7200f425a83f7101e4d6433786c51dfa36a402c80e31af53bf60bf8f891f464d3c6d4466f807a16e425a83f710224d1c77e866e9f1315bc2b88eb328ca3e2277ec03d0b7215ac2b6858f096a0fdc6968d33102a14ccb494ce18a1a34b2337c03d0b721d0c39d856b0ada12d41fb8815112233846968d330a6614d434c8d39157a19bc33986710e3a0e9475c8efc99c312d42dc856f0ada0fb49ec80ff092e19bc2d4859d0d321a7437f870329ee3eb41778ce11e193eb62dc8e9119c359ec2f64409881200c46d74409acf23ef4338817f0b6e3e9c03f8ce11f5a5aa47b984a50ade15b42b88cd119a6330c1fb8481086610244074ce1acf23ef40bf874d0e7615bc2b68fe10cda19946748ce108f6335a7e1c1470da93eb610496691d093b862b785710bb2175c75a94651f1910269ae83e308761dfc437805308123b827c9c56b0ada14e429f8ce69ef314340f2856b03a615b42b88cfd1a5211a40768a349e5300ec98f4f078b7600ec1114ee18ba24f847c64eb981fa0b6a73ac5c71ce9391e03085dd081d36d6338968b270134ae024946d1fa533162b7856d0922506401085a527c1309e41590028f6b21243da417f82fe3ca47bc85bf0c3a1d3439d856f0ada19b47ee8d2b1fce33147e183ed27b259e42488f071c8e03bc1788c26998b33142408db502fe3ca47bc85bf1dc23eb42fd83e30ade15c401b88ad101e4d7421d84511f26519475c820b00b21dfa7f3cfdd02fe3ca47bc85bf1dc23eb42b58571001610d467f8d0108da22fc6da4fdd82fe3ca47bc85bf1dc23eb42fd8cc50976391cb3c8fc308f636d401b88ad101e20649ae879b087a002c03a4f2982fe18747ee8f291fa71d0c39d856b0ada15542ab81a90e353ca63a6817f0c3a1cec3368f291f8633147e9847b03ca15ac0e985711fce33fc698846b01da28da7f3c74d02fe187439d866d1e523f0c6628fd308f607940e98fe708ce11a40768a389fcf07940e985711a0211b40768a269fa73ca47e1817f0c3a3b847d6873b0e9215b42b88d2b0952126c7238fd3028e1b54a2984251f2611446634d2b8ae215b467e856b1a521d3439d866d1a553f767948fc302fe18747708fad0e861cec2b68fdd0e32128428687031a5d3ca62b6856f092250646ffc59d2bd922ae2cc95d682ff05fc6ff8fe70ade15b47948fc307da4f64b3c849128323c1c723801901de19bc2ce82f111563f7425c935b1ef23d4e2e18c2691570bc42b5856d2a6e22ac2aa85571ef21bfc0ba85c30d3e51c440d4f2982fe)) (q (ReplayFast.packedGroup 6 0x5a5424f87ff0b6a00f44068811268e1b147064827acf216544bb86710b6a00f44068813274e5a7c76a827127111ffeb3c969f0ffe25dc33888271da925deb3c86711ed51ffeb3c85b52d3e1ffc43acecd1fce3dac10682710bfa0f949de47ffad3e209c76c87ff028e1b1c7614827807a16d4009c80d0bfa09c403e803d00251ffe2da96791daa0f7c2b5856d094a501c40a88910d321bfc3828559034e3b1a24fd69502fe16d4b4f87ff104e3b6c76683df2cf23b5424f9407102a224433887030d31209eb4a817f2cf217f410685b5104e0f7c43a8ee11f7a129433893fb280d209e2fe8271041a16d47b58fe7104e3dca3ffd69502fe16d4b4f96790ffe3b347b58fe71ee6083413885fd104f0f943818671104d1ffeb4f89770d8e1ffa4bbc5fd04e200f4241c5b5101a120c409487587be12d445e93a9280d1ffe1248ec288a7002472580a71d2215b42b8844502f7166ca7b40a7801205fc0bd80a708a5143e2b785710bb2175c2874453ad3e114c01d8dbb0ffe570479c484b80b21f22241d3a72711029e004817b0906029a30fcd4d0a6a354a241c17f0bfa5a7c22985bb271200ec2dd884a814f00240bd969f0076114c772817f09065a6c76d80a70b761d3439d866d0cca187c2c5884b911e1f1cb14461f8ad615b429d85411a91029e01d85bb0ada15c40534483807616ec2b6857102ea029e98f87c50f821e7c9d380a700f611342fc938889030ad412382a088a709dc1348ee482f7599c00440c384e60bf4783405f88a2391a009c56b0ada1202004c0c302f6114c4258013090617ec004817f0b6a59e43a6873b00be1bfc317888d0f3e187c33680e310e9017e02f80c302f6114c009884b02fe16d4004848300fe15ac2b6855902ea029c3d0888f2c69120e004884b090639ca489c5b52741120e0bf80e10b6a3ce43df93472741004e0098d9d00be030c0bd8453109617ec03f848300263644004817f0b6a15ac2b6880d0903206440987a1274e029c31781752d31004e061817b08a6120c004884b2cf205fc4bb83e300fe17ec5068f6b02fe3f9c2da873b0ade1d242b6867104923c5c36a86c716a22d54489848104861eec00980591d4928360bf845300be030c0bd884b0bf601fc00485b50ad615b4456934910321bfc3d080a702ea15624bbc5b51eca22b440c879b048658b475548758b6a15ac2b78d9d1b4601fc2fd86652c6a2214446935d0f3e400c21e861f08d234c423d8d40801300c46ce803b006200f442580991af23644017817f0e9a079439d856b03a61d242b885cd0492100c3368d8501da00246cb84251b521b643658a2e9097212c0188dba909736ec7d9817f0ffe01fc1f181e10e9221d43f4884b1d22012c12482431e5a0cac75f820b27361dfc18380ef1e1a58c416c484b8b764c7c3e28799109521d63c9884b80ea1ffe2b7857100b60164287cf9928ca3afa229c17b00be030c0bf873b0e92143c2298f5904e63a441248f2d0daa0bcc3638bca88a759e47e484530132079439d856b0ade074c3a481a70ffe120c748884b028e1b4c7ec8dbb01da126cac147ff9f9219c40bf8f7f0b6e1ffc74882691dca203425288151122212c1e9964307521bfc1ab869f05de3c32425cf2d02fe1cec3a486d50d8e0bdc5e547ff82fe16dc7bf880d04863afc6dd86e580b257a2337cabd013a28ea287c17b013205fc3a681e50e7615ac0e985710cca19b46658cef08d203b45104483809a120a229c031007635e4229802f0907173499c417b8186017cb54817b08a659a42b5856d2ce6143c24196791cf205fc2db8e61101a20542528671112219bc34e83950d3119be36286c71cfe19360a38e5a8c0717642f8448384e6143c0bf85b7101a2054448817f0906180c0d387172c85180e40893470ade15c430195a11e6e519474f85d9282d180e36281471e8d120e0bf85b72cf2180c7a084831e21180e2b5856d2ce5143eb54856b0ada143c73382732ce63cca287c2190a1d114e01e80311b2105ee061817b02fe59a4b54967908a517fe3638f208aef183c131450facd2399a0bdd679007605fc2dd8bef007605fc2dd820902f65aa47b28f6b1fce3bcc1f1807f01ee19dc1778f070f7a1f9c3bf886f059a17e4303834b1d9a22ec75280591b21130e2ec85d7097f393ca328e6c82f75a3cb54817f02f659a4229c56b0ae2399c73c8e730b7200f4252807f07ee2ce45a388190f4211a4052417bad5205fc2dd803b263e1f0c44887c5102e5a3c39d874902f61b544068452890719c417b8f6088a716ec2b7856d1ed63c5c33882f70d8e50bc34e417b8b7600ec98f87c5102e1e64123880d1b2258b4752417783e61d9c1e8938728c5030e71780c308a235cc04c81e503a615c407180ed142d030e717805f02fe07840e98e29018605dc712817b1c96172422984250299114e2b78571082357cc20e417b8ae215bca328e0f1ae601640188cc51c6a082c03f83e3081216d42fd817b10f24e820bdc77f090621ba061ce2903a6076c04c969b018606aa0bbc17f1ae600f42dc85710ade38a4a328e0f01bf0164afc40c38ae215bca328e0f041601fc1f1817f0812331471a96631c9616d42fd867129e1017e04c817f0ade074c0ed85710186390471781ad0b6e037c712803d096a0fdc40c879b02ee017c71494651c1e58b46b9405f9c82) (q (ReplayFast.packedGroup 6 0x1042c480530bae17641fb88190f8e3aa411082450985356e2b785711abe51946ad4e9b8bae17643ea8f8900a638ee0a384089c530fe426147d589ca1f52709c04d2c31383e79b94651d3d38364098defa74e189a6cbcd970a1d372e0d285569b2f59e42044d8b9dee519474c450f8ade15c475794651f0d014e2ec85d70b2235f4029968f0b1217443638deb00120fe469784c3006a08846c587c50f86143c3cc88912a6e365c6e58fe7094a3e1a6f5c10d2879372e2c4858f1da5014ea1e81e10e920ca42ec85d70b1217440868a2b098635f401a82210f7a1f149a987991b2e3aa46e5856b0ae201d403c805301ba09041538a109b9717642eb85d1021a28ac2618d7d006a365c75480091a5e163403a800b00a60904141828f1da2095c135850f2a6e10a26cbd3e100a601d26bec56f0ae2365ca328d7c9b17162411087bf268e38323eac5d70bb21cec3a486d32b563e223ddc40901fa002469782f70b22164c1238ea88b2715bc2b894650bd63a7a2c8c56f0ae23c6ca328e9a81c315b4ae7840901c201842c8860f011209841528d8a8b2305fc1fc859102fe0fe42c945918b6e15bc2b894651cda3e0c77b8ed11b2e08241f186730c0e16422c9c5b71c9e3aac74c8e9504120f8c33986071afa16463dd87c72bf90386030840907f200240bf856d0ba2164c2c885d90bae130c69795cf01c21f547548e9927c2014c00f8d7d006a57f43de87c50f3201cc06e8d8b1d2a020c3bf80f72cf23aba6c5c0450e86076c307826326de068c1b547d582fe15bc2b894651ac6175c77b82ef0ada573c070858f0b1a1d0c0ed836f1da2020c6c58f37069a099c12c87d526a61ef44354d8b83464cea697c56f0ae259b2030c00902fe15bc2b88d2f0bb2175cb36817f1a5e17642eb85d100c2102407e8d8b0bd616ec3a181db06da555418b8ea91d2a3a7c9f0826705fa014c6be821d0f2b00d43ca4d8b82fe17642eb85d10b76183c6c580891d52098c9f0835700a63a7c6be82fd006a5622697c2471a5d362e18b8c230b52218a697c061081200240bf873b0e92051c3698d2f1b96183cab980890506098c1ab8deb1b1600d402c8075046637063f487929b1736a46e08d8a9b970cfc07e874303b655542f5836c9a5f16ec6e58df51ada1b146974deb9d3e3acc6e0c2fd2b553616021961080c310241fc800902fe371c26180610c1e55cc14188631c9e130c2db81471cfe35e4362879180b217cc9aa8232898715bc2b884c280c315b4ae78e731ca6181c10685b72d1e39e433883e501fa1eec3c885eb01fa1d0c0ed836d2aaa0b6c18283170b4a393c11a805300c24f847364d7b811209826b1c60f10c535860d196429a5f00d402c942296831e6c4124abd806a0164ac44aaf885214222ffd66b1bc1165e2e49376881300246e085971c9605fc1fc8e0b081254dc71244098bfe15b4ae78e2f07c616ec104840900862034407881910de1f1c2fc86071c260224131822105de0bf455e8e168b2f00246e0856d0ae22d041fc8e0b041205fc2dd80091b8234bc20485ff07c6165c9d38871268e19942f68627155e1c0c7128d2b1c8135662b6857101161132697c5fb0bfa38bcb4f8e1299c315b42b893cc96834f347174abd86ae387a1fcc24907f12abe2cb87b9274e205c313868d07e117fe2b7856d0ce219cc71a96751c2d0fe60bf8a2b07f217fc39d87490daa3864363856b0ada3a5c55781a90aad2abe72587430e76387c38d870519f128ae2ff83f9111b0694b4d43f98bfe00246e0824902fe078439d87491baa090c1958dcb0daa0fe43638de52cf237bc025888d18220c1c6e980fd02462f2c0d382f31bb52236252849b1bc237d42e68827884a100a1fcc4071baa05fc1218dcb0bb2082c4138e050b6a59e46f783e50d8e59f41fc85f32d2a21e46f585fb10dd209eb3596a91bc11ffe10685b52be917fe3a1873b0ffe1c6441387ff001217fc124888d1bf21c0c702488d83c21d24121832b0e76074ca7b859d1456012c4464a2b87ba28aa1fcce051bc235b46f285b507f128ae55787030e0e38145158f58955f37e47f087051e9a28ae0d183b28bff209c3ff800902fe1cec3a482490daa17fc79286c704863c940f0874906563ad460d83071e0228a607e94c529ed17fe3a4804b049207842ff94f70b6616742e68243065622346f08dcb1ada283602c88bdabd222b2446c74303b6068c1d983b1055a530c9b7802510eb0b641b745ff8e761d2412486d502fe15ac43a9679111a22f42ff8d550a6234e24bbc46914a522f60bf86c7094234e2446cf111e4222342868f1c911b3cb40bf874d0e765a7c761866d04de19945b04875849215b46a796790bfe128469748279c821ffc72587030e861cec38c817f0e92209c43a85310492386436a86c71a7121d6124817f0e761d242b68e190daa1b1c6a74827849205fc39d856b0e92386436a86c71aa9187e30f8acc8fff0024b348e971b81127e15880b488a70ac431c40138b7212d41f88815102222449a3936c80130024b338012814f11a45a04013801205fc22980a7093e5a7c70985b52d2a389401e8012893f029c004969f1c26114c72088bd111a1e7c4538d72814f114c0538009093e05fcb4f8e530bfa09c42da9389111a1e7c4538d78893f05fc22985b500125a7cb4a9679104e21d40bf800908a6) (ReplayFast.packedGroup 6 0x14940b594269c2338448994e299c5244a2a27c0870b42167c056944eaac3153429554f1a8ca10a2a63c7f1062953161c98a8e80df561c037537780b64ddcb0b54b1806a5782a40c38926f151d60b88169092904ee09d832a97df010c5f745dd8bba5972a38c2ef22714f8608293e0a7333704af847d780764e64b0241898ce61f5a0c3c187036e0622a29c1590f6704443d94bd5860212ec1fa49df97aa277c2348beaa3a30bc488f5129a2520bc48e8543b99ae188c66d542f8c46317aa11c623192950660b8836ea80f4f4c03c53fb8bb257c49aad3550be13196632846918f512661e684990d9931be63793791a614fb603484d308414f861ac82daa7b31e4c03953bd9d32463257bc0152b992bc65788af706622c529d1c2f123554e860438191016d4e2640287f12a154e1e019902295e30ccc19b8af0a70306a405a5379a8c64e1c4185377a83e01ca9b8cae5169a1a3c5a5536d846e3c6a59ec46916794d26a63836aa677205c76c429d853a1982985c089016545760d28e3ca0072cdc57d8379160d3f9e34b869316c53f7608082d89fa70db44b8816d016d3f0e0fb81aa9f7354fc4064fb38b82572a721c6771c853eb62b39560905b00ec4164f8d85fe4e8a054c03101513e1e2da93889cd300fcaed42f585ea39a22edc0670bb53e0e178930a9ef312c41f943f58b8e0fd2516c53514593dce01d96288b2300fc2c846db87821b6a7b0c2092cb53d7e01e83f69eb316d4b124f478b7e4dc279bc3bd2bbd3ade1378eb69def171c77b425784e2095a752c1371d493cce01a8f389e3704bcb304e5980863962783c1eb29613bf61ef94068ddb0f7c37648978412225a418c767106128ae0868a2a984b15b46124ef780862032772c217042a3b861d583b302ca0dba76cc5b911593b560249492904f12a4413425780fa17f412b4ed38a2a112a768c04b1d9b069c0914ec781f2048a75fc54f2a753ace0b385289d5f07540e681ac9d57177c20f4ea980ca079a752c23d06553a7e0fb80cb03cd3a6625a84bb23453a562ec82329c530bbc180915c9c230bbc18091629c1f53f416d4deb8ae2033c0f34db584260fa42f393a49b1721744214d7d8ac6159c6a14d5f970a02f45254d5b8c3202542a8844a9ab3195c2d84d2f8b0a072c0e7852b1a5b1d049b04d038126147422543f580860fd2680c08904c5331639c87410e3132fe3b486d2947307e41ee4a2d82b607b40c2497f9bfe1242458c5cd2875209e01f83011b69004e36382f70025208e33982ca8fab0c041788e568f7732fc65d411b807e046a35fcdeb0011164617a82208a1f1d7c9f644c39a0234c42348a3889830d5c044828f04b912fe1ab83b08867208c3e242e3806618a208ac66d01c611443328a2c81c3038417081150b72357c02785b326b5045608a8ea901c2090c1704115998a143c07082e107f212a4662850f07d20b8c07082e107f2130c6be80331ab615ac2b7856107ca10cc35e86c50d7e3e2428484251abe0454376443387d20b8c2b8856f28ca1cec3a4843306921b52243c5cd009e209a219c0530be615c4681856d1a5a25fc6be805310f22204437881708661bb475596951abd0b862b78571097d0386458840901c259e428740e1916200246978d7d006a16ec104805307ca19c40708ea905c221bc3de82212bfa0bf43dd848685c317e46ac82e11f05038633883e51162130420480091a5e16ec1048d7d00a615bc2b6857128ca362cae78eab01c221bc2fc86071d2a022413185910f8a205c37696a91abd16466be80350b760884afe82fd090e0d5c3ea40e1801234bc6be80350b761ef411082f701c216426c5c67107ca22c40048d2f0b7608240298ebf1c1e21bc43c8d8a9c1f17e42fd8d591d55362e2dd805327423afa6afc56f0ae23f72260c0091a5e1024b3c850f0ae215bc2609465094212947c68d2b1ebd130620496790a1e3aa424d84a51f123a9421284c0916335f401a8d5f116212a428748b1898615bc2b683ed27b21244a0c8487003200842d282ef1c2212ec9f083051ebe3aa4a44824128da34bc141828f1f3222c47684d5f89860c046af44c381e603c4261850f0d02121a6afcd7d006a4de23eac56f0ae2383a3dac5bb05ea574c0068e688b2757dc11044c38ade15b407780f3092e143a171c56f0ada19c4339850f27b2121a170c60710c63b42122c03f2cdd01563f3820f10de0b342fc965e80a717642eb8d7d00a6175c2ec8055090e0bc42e885d90bae091475493e100420154243805300120fe42048d2f09860b9c2c942458bb2175c02a848705c21644029824505de130a170c05305c20b8c714405580aa13940f081d302a2014c3da83010492130a3dac3f9098617642eb805305fa1eea02ac5d70bb23e246af8e3b0bae17647c487d51fce00dc0298d5b0baa16242c7856109760bc41fb880f103220fc3d5879b090e5a3c28780f300a9121e2b785711b1504564078819107e1eac3cd8055890e122408a815b00f201d40f4805700aa1ed42634d5f8bae17646af47d58bae17643ea8d5f8b22014c17b82f91c511f5671d85d11d36014c2eb85d906023a6426140538bae17642e887d51f12357c7f38e9b1d52091c0294e9b8ade15c4212841a9d3309147544d5f9d3612ec74d85d70bb216242b785711abe5194a3a8e992d1e52042874d5f9d36))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c9c882a0adcf019420e55b5867e4cb2aa3c1ef079d52ce400833f2a8d30be6288373185d193e2b483bd0c9e56d41465333825e052a5cec1ef2966039a57ed333173a2b941b98afc973b0e1c1ba8b9ca6672c2c9998ba6acdb169cb364b27adce2b7c582838b164d5b9eb738ba1071e2efab73c387072a314231bc5990c6d55d613791f08ff301341ff43558c1618e20ddc80510021fc43fb96e7062506de1ba824f0eca192c0db828b03760704aba41b78fc21f7c3fc880106aa06dca50575d8402141408ec7730c61045e08e8005022d5d6e10480592bb3576410d572b8a7e14c456148278b8a209a7c6c5bd1f19176e08085da853b184c14e56c98b8e5caaa98c75f2a6159863ae96c8aac31bbcab04f79806e3de2ae9c0350fa53dce2e08f72ab331dccb3046b98dde574a09dc6b90275559e1d29566913f16f444f51bd81e65662656d1bd195a32ec2738caeaeb35ab4a88575784ee46e2baac75f0af15c0e8509702995b46f42768caca37b328c65384eb193d432e865827704e246f2865d0cb04d642a2ba8cb291662119c59950a1a1425d42ba9ca57160d5c6690e97192235428613c826f04ea4282ba8d741214e09ac864574184ee5d02ba7c6652e095d362338962a88f511c563574ba3e243e4134926098d731b4545853518d53ac62e38eb0a1fb12a487e5749a13e09b48d4573f894a12ec89654bfa97e5cfaba3d7472e8551a68948f03004a509ca34429d8bc20a72928c5fb0bfa4942ba3d1b904e24292ba2c5bb00b601baba1d1e721da09a492a574184e209e48dd571bae825c6aa5fd4bf238609c4857574184e209dc80d573fa4de44541349216adef5bdc64855ef810657ba8ccc4b3095a126c8cc573d84e6099c85b573ba1ea47b4134925c9fdf099c7f75739a8d23c0ab9bc26d20355cd62e48d58ae67483c2549130ae632d245a3846716715cbe66b8cd508ce330ab96d33528ad58368b484a522dd5356079960c9ceb39d4a6a8ef6ae5716fc2dc921cae5316ec2e085c725e55c9e25d84a9254941a6834900d094a4042834c4bb095241a2b92c6730d3d31862338c60ae474e2c21d5721a3ea12a4893571f994a325c2338ca2995b13a46565511aa221422b8ec657271e5b2ab8dcfef04d63faab8cc26924e959667ff965920595c5e02c806ea97f09aca5f406f806a01ba05cc45501715c5699a8150a80f22b401b94068d03099c96c41098d020422b89c03f20195c462e08220ae1f21e47ac570da06a09ac80f4a7d94fa2a14582838118395c2e27e93b6ae1314d46694a7d94fa0e341bb8af894fb296c1ba8a7cae0f052c0a781310a115c1687c827723e15c0e87d926304d247cab80c381183d5bfe0818490adfb006c01380b6989b4664252918a988f312c6238c4cadf7171cb4156f98b761f5a1e8c76507a1304e3518c1297df171c5f756f788ce321ab7ac6a506215bce10982110495311e2338c46ade31ec40c056ef8eca199ab76c5d929e91f5e13487d6add707340ee80ecadd307540ee809726695b9e0df8352adcb28141cb89d2adc74eac61b437f86fa0dfc54956e18a9e52b2a98c7612a615b7ead38e2897f32ec41998bf8adbb0db475c56db8a7e5202a3fc74f0e9a5b0ca3f8240aa9313f4aa441098212125250ac9d50d1e2852b6cc46d18b55b5e347869314792656b6b838b07222652b6bc9a907122782b6ac1cb0b095b4e0fd8630893307ac24c49e78d46279a24cc38909315b4620b806caa631d5463f52918a8254c28d1d1a324320bb49484bb997722eec2878a6ead9f177c21156cda26a0bc48ed56cb819e117ab64c75f0ec231eab63c2ef22c912663b08498ad8b032c03656c380ce5a72b60c3971909106e2ef841aad7b1664b5e47f39e6e1fca93bd16705e249da541c37307120e2c5414bfd866e2ff2b5fc0fd261d5af62cd866098271a9460956bb8b7e22fab5cc38907162b3ab4ec74f0e821d3439c969cad6f184422456b5810e02140f356b3809202bab58c015002e036ab57c10506b20b52b56c065083d5aae3098260ad4f10a421784fd08455a9604881e6ad3b50cc120536589d604a49b25699831602dab4bc015003e02dab45c54d2b1d4d9629a815b26c95a16309825eacfb188c5e6567b808e4dbab39c38927e959b6011841ea73b04bc19f939cacd753942ab55d78a7a575aa40c3372901598e2d285a90cc1295e52b8a5506ee2b6a52bc38906e6295ab30c5012a79597e3048638acbb084c10b8326acb7184c6bd4d598c1218ea014c65b1ab1007600e8029016d29661cb8a58963f2c7c59284e9163958d611c806cac630d2439c87470a0e1b62586c4eb1619136e1f683e909b558a610b83ed0d0216c248bc915122e16c2b13c193016d589617891d4ac3308a4a855611802a0902afcc167092957de06d81e6abeb07b44cb55f38a7a2cdaaf4c08d04c15786a13852c995333046548693177d577e67c86931799576e34b8bcaaa6354c4ac955d787164de2ae9c551295957361ab825eab431594ad04b7996fa11a45bc55cb89ea161aae0c129098922e638b88b8ab0f1ce43a39586ab430eecb4249b988da26e219ec33d0da926e623389b89c23568470855a780b6569c5a0cb4100e55686178830123b156263ac853d0af1561e28086d2865b0754196558380e61e0e3c68782a92b0e04a4a51298a56) (ReplayFast.packedGroup 6 0x15942b385630a8e3df42428f6d0d8a12b4277884f106e2172410d6431e2912162ce8f710a8e3df42b485650ace158c4108f690ce212842428841108620d442ec85d1e8920862ce8f710a8e3df47158820886710cc20548218ad215942b18f2309963d742058821103e217c41b8f458a8a11bc37f8f949e6b3c8c64484f519a938ae2ce8f710b3615a42b285630972388ca1b959b1eba102c40f8837105611c47158f63294a5ecc21c8ddf010634047654e2b81ba38ac6ef8f1f81c6363a715c08b008a02ca6c5c08b0165151e2b485630cca362c2378f69106620e49ac885f08165eec7ae84b9095a388cacd8f6c802716ccbc28e2b0026151c0208f1f096a5f4c1f8880f1e3220fcbde4f1f8b3a16cc7ef8e3f108a5f4c41988351f9a4d64408840b07e23e2c252959b1f75151e00985b32896151c4068f19901e20449ac8835081621147ef8fc71f2e12d47eb84cb1e4521162b485632f61151e2b3856309621b14be683f68027172c2d98547101e4d6420580128a8f3bdc1f884b51d05004e2e585650ac621147358f8b1dee12d400988151e32217c2a285470dfe1c1c0ba96431e6921162d997d30b963c7cbc38f45108a010ca2597ab1bd92116bc688451ced5eae2b2856300863bdcbd5944b102a03747dd885f096a5f22bc3c5650ac639f47e68df31dee5eac25a881501ba217cbe44f4588f216ccbe985cb0b3a15a42b19787099622b440c88110f8e20d423880dd1e8a58fca134f459b8a5f1c79fc3012ba53c8e2b38cd09e3f16ccbe985cb0ad2158c01e944b101a206440a88110f8e217c41a847101c63c8cbc385650ac639dc7dd80c3096a004c2a285471e7e5efc78f4f238aca158c73e8fcd018612d400985450a8e3d1479197bf8dfe05d4b2157878996159c66884b51b5938aebc2859d0b6615a42b197871c5600f4be9944b101a203c408935926ba20d420597b308de1994beb85cb1cee39ac73897bf1cf95f5e7e38f971f623f5cbdfc5150996123a715c5b31c561294422d7bd108a20541f84e2baf0a5e1cbeb859d0b3616cc2b485651c56172c73b95c31ce25f4c73e97bf1cd6102c40f93591056203c21c800310195efe2b3959b0996382425d8cd09c575e14bc397d70a5e16cc2b485670ac65efc20597d31c5612ec9c18811106a11bc3328fc71fae3e5c2658cd0afa7159c2b184b10d8a0fc4be6c84d09dd38ae2ce85b30ad2158c71583f1102220d4be657bf8b3616cc2b485650ac6207c9ac88371056203c237880d0cca000c21c97be9c5716742b485631c565f3623786651f8e39247eb959b1f2d38ae2ce859b0b6615a42b28833106a4d744088ed9101a000c21c97cd1c565f4c7cd959b1f015f4e2cd97d2afaf16742d985690ac637142e58e030cca11bc419883526b22044205938307e212c4be8c4a52f8d5e1ebc282190b9e5f44bc342b385660ecabe9d5c31b415e1ebd5978701ba198c31e87172faa02d4be957d58aca158c2a894af19cd5f4e6ec82fd1d615f462d98043101a5eacbc3881901c6198c3e380c31b133624be7c7170c795ece2b485652f655f3671695c31c655f2e0d294c2af8f37b46df8de32b3637ca08bc4bb0602045abc2c5b30aca158c6d997c71fb612d44569785102a0374071885f1bfa5f262a3817501695f1e2d9803728963f042ce97c5286e391425d97c2af8b15a42b285630a2a3eac456880f10224d7441a97b5087211c42378fe500fe03743318dfd016a154431e57c38ad215942b38563194233f468f8d292f83104c27a84269c5712c425a8fcd1f6e38ac7d057bb8aca158cbdd544b894a0fdca2597bcaf7f3f7c7018fb12b863f1abdec5650ace19c424257858ad2158c238978507e1167e3388d5d0b42167c2b285670916121407780f30936388c7b68045034a00b4058812d028a37aa6c5c5650ace19c425097bd1b161212bdec5650ac61c0c2508544af771c0c2a257b9856202cabdbc01726b55ed62b485650bf610da205c5690ace102abd9c07f08715ec6332846eaf5f32446438c8f0eee4f12bd6c1a329255eae2b485632f550576022815caf573bdcbc28470af0f15a42b1978682bb0694a494081a6a6020412c815d0efd5ea636585f6af4f008411e82d4887b17ec21e57a5806201ca9f8c65527e255babd1c46d08d62f4abd0ca07191e11a4643579fad0a3b8c9b0579d87861abc3a94dbd812a36f2bcac06b2f295e6e1008580af331ab436a57978036009c0595317a62e0902bc9d79306020bbc8ad50dba1620bbc86d57958bce107aaaec35f2ab95e4e89382f1239d5e46a7e82d6995332a4aed8bb70d1e329aaedc68d2bb55e3e33e86790ea547d625091f4af1b12d4bc5c4a5241d5e2666d8bc30d1e3362bc3cef708de5e1641b8812830b07a41cc809d03095e0e378836eaf034e3c37c861906d951ee063947aaeff12b42598186aefb1ebc40183c88d571aac35485b0aef7183c680546b8ee251ac35486d4a5674acc25292a6aef30d0ca5c53b188264ec4bbbc1dd08c55dd627a9773882610b2bb8c2b52ebf036432f975eaedf110c232576d882656128e8d1d1236d3f0e0fb8fc30feb1c5c0d64079835a0264089407786621fd2000c079000201dabb5c5e30ea530be64d8c2eaed350140d657678b92100abb2c5cd08055d8e090811f078a03440f3816329795d8610982a0aebf)) (q (ReplayFast.packedGroup 6 0x182c304860d190e323423096e1282102a62b2863b0c7e52bc646968b282100766ae8f7d0b6e004c2b08e651b1e00d40548f332ba657f49ea82fd06023bc478a8f311c46085c07e801d1bbe09a476593c306ae19a43358e0e803b01140d193a1003a4dccab580b48153399401a85670f7a4d642058f5d01523db40e18f690996322a0e1c7c50f321ef441f85650ace19c4b2240a98f8a214c27840a38bf65ed49a086268027004c2e6859b0b66158c05480a30a9219940e1889710a21e1c738938f2b8639dc43f8e5f0e0a2adc0d2854f0aa238242548d34956f225c76a8e7090ff06a476a47878b661734051854910a2199444b887f2ba657f43c38301156e3b540d281a91c392ade77c8f3b1c5a06a4b5f487f8a92199444b80a3009216cc2b485630f7a1f143df935910764d1c20584770bee03743628d8b1f0221fc7d048518cca225c42880490ad2158c7418fa501162adc3e2883b279211da55bd5d30f0e0c047a58e3f03463b52443c6650ad2158c237883d106a20ec3e388871102574c2fb85f10d1e163431348978ad2158cbda846f106a20a2428c6650ad2158c381872788de20d441d888711024e5a0e1c0130b9202a442888970d8a13940518549013215a40e18727165a1ddc9ee958d0cda15fcb6987470e82195429793810da61c6c68e8ab718ce1c1470d4b2d802602a442888970d8a13942e485631afa34645968cba9afb15a42b385631a1235f46ecc6551ba31dc43364b2d802602a442884e5165934663b88cb98d5a1b4a596c5690ac610b42098cc8912f02a436284e50026152433280a30b3215a42b38563112e32e46a097731a25225e02494d9085a225cac39599023a1dcc0e781fb0da602c457b86ad01163a8244bc5690ace3464bba8d4690a3028c428854890ff10941ff485190a22186205885da6b25c3a428cda71b2a1094a6c4841907622042fb45498b9a172474780a30b3a16cc4208fd70a9236e442882452ba6392417e81a31ead21463de935929b2102c2128f9690831b14278885510a21f1c43f82451c9236e401a95fd27aa17cc7858f2b0bb2308c18b8ebc8a9353642e685c91d1e210428e44f18d8a159c2b184f08a3b159c2128db91f2e00d4ad340a38b9215243328e030b9a3a3c01d851d02ea028c6dc485b8f8a1e6400040a381c615a42b18471107a1e6c3d097a50016028a2a4c51d0b9217342d985690ac6216c237883310764d64440840b0a923e5c2128fd70d8a17da2a4c5690ac611bc4199359081620e442f885102ea21742a4889690bb159c2b1885d087a2184735485d9b8a217417e83011bb2069c6df485b8b92216a2a4c5650ac610f42a48df6912f15942b18e8f1d06152638185488a3b17242e685690ac61474747866508de20cc41c935910a2102c735885b0b9a159c2b18861884a39f436284f090b715a42b197ae8a3b17242ce85b30a3a380c332885b0032013423f8dbf1ad637b418094272ba61ef43df9359268e102c2fb8de30d8a132c6f9485b9c06199442d83ff10bb35ac01a97110f7a1efc9ac9347081617dc6f186c5084a37ca42dc3011b7e0bbc09180fd1ba1216607180008a3b17242d9843d0ad2158c28e87c5107611c43c2c0e31b7114762d9843d0b92147418082ef1c92167c78545ed88ae5ab228ec03b0fa510f62b485630cca09dc237883d106a20ec3e3888711024ed4315858b0b1a1a3c2f640a9802610f46fe85b30b92173474480a91fca14749da8f6105de3914782859f809a4cf228ec5690ac61f1441d851d08e102a67f2827702ea167c7ed87850f8a1e7c0548db28f0b00ec7b087851c8a069c7a8459f82ea00ec13b85690aca158c3818e6f0a923eac43087a10f8e56943c28edf1ea24e441d28b368a3b038c6d9443d802601242e48fe50aca158c28e817510b63f6c381859f0a9201ec04588591f564d7421e485b8aca158c0d497d51ea21c14676854f19e5167e2b485650ac61c0c2a4885b106a4f24238451d802601242e48fe50ad215942b180b700f6022c7d585fb087e20a441a8485908211c2159c71703524e04159863c80271214009859b0b66167c2e58e650a3a3cc417e88971bbe217441097d504ce02d476580dd10c6363cb8b8ea2912f147479885cb1cca3ddc2b4856301861f1441d8f1f08e121762e58e651eee166c2d9882104ce18f476586632ae6218c1418ea327f6363a410c5690ace158c5968b1916625f04594451d8b9639942d985690ace1c5c28e88211bbe4e045968b19165254e431e48218e2e15a42b188210f8a20ec427482180761c5c44b88208a3b1c5c2e58e650ad2158c42e8f630c7a198c2378833107e14746ef82691d9618b415393f08a3b166c04595cf2b8614749ca485d8e2e166c2b4856510ba5ecc21b84391bbe181c03d8ecb04c24e04155863c90bb1c5c2b48563105220d4427cf9508dd208671193d5034e20822cfc485002615a42b18f7d109e167c419846f0cca3dda2cfc59b26ba20fcbda8f630116570c9ca844b0a3b3da428e859e909f004c6ef80131efa158c2b4884f08e220cc9ae97b51ec620f43d0883f090a166c2b285670b9e363c45380311d9602547698f690ce25ef424584a9002203bc71180a51da209e4798484f80263c7a242c013090a3dda421c1751083037405a4485802612122a3c0452f5912167b8859d0ad2) (q (ReplayFast.packedGroup 6 0x2c62b485650161122e2a696d52ac1121637986f70b61102e32a93608153102c27c80a9003a158c7ed84851eee12d466a4485815200747ed80130ac633549ad84b9009a3912205c5670ac6337c2b38503193e140c054801d0026102a23ac40b19f51036067846288173f6c25a84b91eee100472240a9803a004c23a80a90a2a3f0423b8f910ad2159c2148db30816016cbde95e5081911de2128db31eee3f0401b85c3289502a623a80a90aca159c2b185031a7511d605485650ace32ac28a80a900260ff400e85671f823ddc2528c9e887f15942b38caa815302a42b2856309f210f627e8cb2880b328465b868d196902a627c801d080a145405484338ac63352202c013003a14542028f770817522c7e084a91c89101620284fd0ac6328a202c01d002613d41fe8f768187333c3468ccc8163343c3468d10815312947e040a38aca158c673401d8816028c0618405003a02c42b285670866377c21e8f63108a20cc41f80a91ed219c4bde848b095203bc6e48e228153132c054443d8cca225a219c40b003a02c433285690ac610cc7b197b5105220d478f84748867102c00e80b10cca15a42b1846f107a20ec3d088811b1e229c7658619012a244c2ec93c71d45102e0618405002610941fe40a38866028c0618405084a00742db8013080636b4027840a8147030c2028425003a19942db80130ad2158c051888708de20e442f97bb0972100c026804f1c11028e0618405084a004c05184b9080601346b840a38b6e007433287030146004cbdd885f1116162c4588d9b1aee519c13b8d6a886700740588f71003a1c0c33285b70ad2158c39340c3803a02c42db801308663d7406188b1087a39aa219c8610039030ea4593111162030a202c01d0cca16dc2b48563080a1b14420846e8817221c74144059b4e00740588f6d0cca16dc0098887112e39f47d0804f080902c633285b7108a225cbe98833106a4d64408840b115a366c6d383f1094a22b46ca8da107e212d445684cb1b5a02a62b285670a2a337200ec01d01525aa405841bd8c16183429240b1803a02a40588433087e52d43968565037a159c2b1847719be334466e93dd08e2315c2a7854d154a33941c894e688ef15a42b28563082633246618cc708e21534667868d199a1dcc65c44719c7e12cc7e6443f8ad2159c2b194b5087233546689775198510e625684b91c7110ce0588013085a0ff2058c01308c24d6c45894b52a6e5aa40178425018610fc25c80b0818736fc6b58de31b8a10cc79f40b1a96a109445885690ac602c46bb8e6b01c6102c2388837103d02c6b54801326b600bca5a8425087e15a42b183010186102c0588f3f01c61f1441d8470818715a42b18825103e1f1c41b80c32ba611bc21c8dac887f159c6b88e2701c6569a21cc6631b1102c61fe84251b2902a600e80130ace158ca458e4901523f5c36284b309de21543e3935b116200bc7408e8e815322c41fe93111d1e14743c28e02803b16dc2b28567003a02a4058803d2fa610e4a25880d1fae3ec47e3880f087e4d647ef840b0a2a3e5c2658cdc8163007405485b70162512c01b8db88163380c6b385b70ac25f4c7eb843f1fbe118425d8e49008a06940a2813f1b725ad405880dd280d11862b18f34887f16dc29784b52fa63c641f84439807a5ecc9c5880c838719a43a940a9802615a42b38563104202a40e1847108de0374331863b1ab217e42d4860d087e02d421c809d28222a84a9a8aa4887f15942b194af0d72339a21cc5b72fa615a42b28de9086e20a49ae881d101e102c9c197d107e1070e2db97d30ad21594419883526b24d74408840b101a22b49c183f1005e000c01e84a50872070c31d8d9b1ad60fae04597b8838716a43068f9b1f023e84acd8e2c815316dcbe980130ad215942b1863f0c7a17e42d4860d0cc611bc419883526b24d74408840b086e4e0c1f88f811f4238b4252959b1f3500767be801d0152377c00983eb106620e49ac935d10be102c7ae83e9087e39946c780e3042235742b0856710425ecc7b1860d0c7618fc2308f3104da3b2c6de862d03864fc41558a1a88c31bfc2b285632cd21c5c7118f710972151221fc3eb10664d642058f5d07d220e442f883d0f8e357400985650ac2158c41080c304d23cc476582150c1e4f0cad9964b0cd219ac37f870d1ee21d4c2f185450b621284bc78f6887d73c7c2b4856308e102a66ae80130ac202a4230863b0c7e1dac21f84770caa0ac4bcb848507d6573c612978f296e10a2242c6b90d62117223bc5690aca158c9ca86b91a1910fe33185690ac602d406e8477106620f49ae87c7055655cc765843f1ec6524c02380451b1e399479f8e22887f15a42b280830c0e10fa230c5690aca158c2fc860d0c1e3d8c7658083087e20a440e883508163d7424286b10d721182358c5690aca159c2b18d3b08263432230c5690ac6213a054c0130ad215942b380a90bf2168c30586090c1a183c7b18ecb010610fc414881d106a102c7ae846103f652bcb70863d2f86572cb248d3f0d1a34f2230c5690ac602d4b4b80dd08c211dc211866309ea152631e84f18eda54f2054c5690aca159c31d863f0eee52bc05a953d2b1e13d42a68d072b9e1954230401d9efa00740548e971bbd070e31d863f0caa1dac37787530d624052054c0130ac6323c2b485650152) (ReplayFast.packedGroup 6 0xb72423c0f9024604fca42435986b20b72422c5c52c9921060e881df029920f63ad815b0a76386a41cc37729460564abb47298e520d4a41bc75f26c920ce3ea8e0a9053097404696a4859319cc1a682c8904b145c24745458b821512410d7272c192076bc495db2bbd1fae2dd821c8f9b183422547a58b56168431f4789a16a099c86a470184f2429226fc4df166e0de457d44df871e0dd461c44db89b6137c0f380ff2ad5028601d82231d5a02822a2c03b04ee15121cdc2152ec10b1ea8681aa857f140c0a742bba19649948fe8269220508d61cf80a107361c040f793e4807300e473182bb046a1e24b05803b057e38843d28eef06020b1a3d2c2bd07860bb43d287cd15b10afe01c8e630f1200ecb05823505760af410583c10786555477787a50f9a23fc56c82bf1eea363402c8f3d27351f3610582c3057208ac47d95d88f4b0f0c1e28ad105722b4a3c4c2bb00720f041df8ddd168a044c74e8eef1d920d347268f2e846b00e43c4823502250b1e1e183c12b6e3d9c1f280391cc60af45a2803b2c1603ccbad8d8c857700e415d81130f12388473183c106022b6a15dc2c70072398c15e820b07820f0c1e2823515aa240c11587a52c1600ecaaa8adb1dde0aec3bf87bd1f8a4c7a3d2c3c1046a00e47318ddd168a3bbc3d08f2f05ce2b6a3d0c3c1077e393211ac3c1077e08d43c48f2f1c9a3772163c3c107862bbc3c48b45058e3bba3c4c0391cc6026413b961d1d263dea163c3c3078200e473182ef171508d601c8e6304ea099c7bd8e931d9100e615e80391dde09247ba8d8d1e26176402c8307046a1f343f582c70f1219cc164478984923c4c01c82e51ddd0b1e15e8f750bb200e477782491e260c1c6c68059046a1f343f582c705ca208a163c2bd1eea00e477782491e260afc16386c70b6e0b2a3c3c2e902fa29aa01cc03904923c4a01cc2bd07820f0cadb8b452c5e3d9cb058e2107ca03cc254803905f2363410580590f491e162e095fb1ee51e065798b07066a2cd22f9caa319b6150466a42cb8bb20c1c2f988790fd21f9c11a800d0595001e0038e850e5b28ac124943c8e4f013cbb2458188da11ac66440078b02001c2b585712ea116062c0866302fe001c02985f111061f1c7998dae8b0316ec0bf456781c61f5a02ad5431159001e0038edb04d6099c1348fe11e9a37e402a830105de39043c08f008ac75c8c77b40559db615b4ae78fa70c0e0f8c2b385c5041236bc01a872c800f5a7c7d380070b0201546fc827700fe3f843078301007e158c2b385c5041257acb4f8fa707c61f9c3bf872711763ad402c8dae8e4f0d2c1ab82cd1e0101562c083010ac6001cb4f8fa707c6159c2e280890f0a3c043c3872700a91e1e180803f0b8a57aa3c2c089060200fcb4f8fa707c6159c2e2820906ae098c2fc872d8e4e21bcaf5472780a605fa2c0c0071c8200246fc8569811201140d180b6800f17143a181db1e9a09cc17e82751bf23f8404495730c1e424413182831d6a0dacb478fbd02fe014c2b480611e4a1b1c00394f48ad30bf42b385c50ac600fc254822102361f0c1cc87888ac703cc07885628acf19cc33885639e025a3c7de44ef897612948af44e183f6161a246c857108d11c60f693de82df13f4a04416b82de05aa21cc131086707d40a6420384061602213c45d08ee4d821f6d591007e2d921a3c54d29b9030e0b886fb06d502a61a380a383fe0f7200ed35b084d004e0548433087a004c2b48cc30866004c3b687730ad2030a009c0a908e2004c39c87372761004e00980a3003a02a42388739191210e422e841307fa0fb2238c4330ace11c4246877319c51236054843d086511c621980a30152004c2b4856708e23c8c346848d0afe18c42a681cf1a1610e49b0448d9e461a3421985670eda339221cc43909c111c635e8433014602a42b387390afe153427744338152007423883ed086511c6054848d0e4e11c42b38563085a104c6904471802602a400e872c88734d6c026843908e214543c284b309523eda3c2ce39093638ca246c5690ac6004c00e80a9091a33fc396cfd10966522c722416b82d600b2270c4e1096212b424d8f710a2a3da2270cf6d094a12d47db85151f991236054842f0e4d0fb61f68fd0891707540ee8d2d0a5911de0eb84570a5910161008586823b538c1e640b1aa2a0f32051c5650ace028c20280b1023a548c69f411d8146159c2b280b1080a52443b98d3d0d1a347a058c0a90146101408e841308ee5d7405844778152028c3b6843c823b080408e86310e6e1ce43b684e12eee02c221fc4150cb6118a202c5650152028c21e8773080910f61008630880b1db420240b18ad215940588cfc87db12c47bb40a98aca159c2b1843f015210f469d40a981520074245872d07da11dc22e845f0e8211860eb852c87db122c054846108ba122c1f6843f0026158c3c2848d12da00a2230c72d08c200742128f771b66170c25a97c51fb51e162b3856319bd1cb621f87278ac6323a379c73f0e6a1b52358c45d08be1d04aa24545ab924ed228ec171299d122e2b48563087e159c68484fd193110febae8503087d11d63b6848a887f13e42b38475087e153464f85450d1a14722a2c567195d14762b38cb089df338c672868d19a111d627c85650ace32ac05484752a9a34ba23ac4f9003a004c2b4856708e9)))) (q (q (ReplayFast.packedGroup 6 0xbbc8a34d0f87423282685c2ef2495341e1c58337106133f61e9970299cb1cd416c833b1471060e1c2818290d712c443542c986920b2266ec5c71ebd32de04e8e1a996b076c3a94cb184ee47b2657c27721cd32ae3578326994305941b34c9f806a1704b0146e58dca3b6264cc1a3015d322e252879e98731434adf4c258daa2e9639f871a838f0e0c0e34b9f874e02a25b6c1f9074e50a25b2cff51fde3faa23ed1d705ca478a093c12708fa131259ed301094a4baa391c72325ba497c13591ee8e472cf4391921a967b099c13a9272965b195422e4afb81b24d12579c2a704c12bbe17e91d495ab19f42474ad389f63462568d4d90ff206b255bd1a505e24a4a552c1f512e92a862a18aa89507461418091f294f70bf417f82eb224129ae3a9851f073929a6388870b0ea526fe386863688e314fc238495786f2564a495c6090c161d4a481d6b52bed23fe89782ef22c123ee4df8b3d16b1054eb9496c902a5227e3df858d2c01225e3639306911754cc25984b122f1221e3b793e290d7126c9524861895a462a42bc4bb0962468242ac61706d5214e01e880c908b51e434f4827a2660ba48ec4823819e032422447fd807a1f9e2dc85d91f71127624e91bc8f3f171c6c247878caa5b3a37cc3ff08fe0ff2302c46717490b2e33982e5059518060ff933287eb1be41b743eb8bb2586a1dac5e7048e48c4120439f812a1864130439daf1e12521bfc83f09110d3628a849486170bbc17e830122b10b26283814e850b128c2624265840204bc19f815084ab1abcbbc423586ee528a054c775015108c6b71923082330974069979e81eb099407a8fd51cf604647a182311be23a7476b826b0b8209541e083bf07520eac0d186ff1c6e00fca53931e846303d47ea82651cf60a1401d827704623b5c03e95c504ca39ec07a8f731fa908c607a8fd504ca39ec13b803b0b82095414281191e860f041e283bf1dc63e7c1d5807f0dfe541207ac0f5007208d41188ae11d263b5c07a803904d254dc6f842c58c1a0fac31d428582323d0c1e083bf1f7d09561e083c50bfa17ec76b8ee31f3d08c61e083c310a905e6ad78a8306fe29ea08cc1791c6e0f041e183c505fe099473d803f0b8a0a1411087bd0f861f1c44881191faa1c147c68b9f12562e545b68fb52b723bfc0788673069a08c208cc1791c6e0bfc142811904a90a161b880f500721d1439e871b0b924c443a283710e7a1c6c37f82651cf605e471b82ff01ea00e41e081d103b237c40d5817d14d6209c7da95b91dfe56ec1a68ed684cb03d4458803884ab05e471b8371078207440ec83bf2b6237c20bcc0f5007205e411ac8b11cf508c65348ed682f30f041e195551dfe0b9c1b880f500721d1439e96a91faa1c6c382827515d9046607a9537007103d607a8e3702f2026408c8fd507de07440ec82351e8606ac118817d1dfe56e491d82ff14e508c608c8fd502f2026407a82351e863a4c76b834d046108d61e081d103b20efc1d487f5075508c607a8e3702f202641e081d103b23d0c0d5878681eb04647ea966901e905e608c8fd501ea3a5c6f840f59cf608c477f80430b8e04647ea8d65057a0ed4177867304ca208c7a18273108a1ef43e193530fce22443fe82350dfe1a6c1628673069a0b24a098255059a0e7c1ce830906161804302828501ea05e44ab423584e608c477f82ef07ea04647ea8235058b3a4c76b42358b8e010c42287c5102e0b147e587c30ffa1e7c3de87e726a609cc1188eff0ce60bbc6b282bd076a01f41a682c928260954a0182cd06120c2c3008605050a3e7c07a823510a6545a411c2311dfe0bbc02185c702323f541e083bf1d263b5c13482230f8a205c1628fcb0e2e208c25d8faf1c6d208e08c8fd504623bfc1778e931dae09a41fa42c5896a3d7a132ce7b04623bfc17780430b8e04647ea8df104ca3d0c1628fcb0f5212d4a89426582323f541e295731dae08c477f867305de010c2e3826710d60d343de87c31c864d4c4488fb528063e7c30695cf2b86214c7ad8fca846356e47da83ef168a0f041e183c52aaa0b5c16a8e370b52009413295bd1dad08be0ef81d10492054208cc3c1078a046425284bb096a3ed471b8fcb2b7203fc77f822f046239ec4118ed71dc63a747cf85451be1208e1188e7b0086046425d8e37096a3f2c2528fb501fe56e477f822f0ce616fc1ef82bd041617f4135822310ae1ef2118c119094a3ed425d8e3701fe12d47e582311b9237c2118c119097638dc25a8fcb094a3ed407f8ed11e861c14adc8eff0b7e09e41188f9f1df63b5c6cf933f1d6d08c608c84bb1c6e12d47e584a51f6a03fc7688f4304f21874adc8eff045e19cc1ef85fb113d08be17782eb10c239ea08cc5bf07be0f041e183c5045e3b5c7718f9f0bf63a746f8803d1dfa01fc40788190f56221c71b811905e20bfc77f8f4305ae16a4ae641198bf60af41188eff2b7204647da42318fce082c33980f110de1dfc1188822910f0af4105962f1dfe19cc42b487f8b521252430ced11e8508be1178eff0ce616fc43083f7006e3692430c5fd0b7e0f7c15e820b101e215e43785d91f9d08be2fe85bf07de0f7c15e820b2c5e56e45a28e371f6a00f403e8efd01e619c4407877f26a621bc117825690ab0c041778e372aaa3bfa429c4a5096a3ed428a8fca90a315bca80484fa9fa) (q (ReplayFast.packedGroup 6 0xd1c4a04339873602f41de821704261e3c0e488010fc6551c1e487250ec20cbc1458cab122a251a07bc39b01ba03da196c0dd042e0854040945512720e6c013801b015e2414161c24f0659030648380c10736093c11ac217042a0204a2a893c818b085c10a808128aa388a060c0c501820ab415788c9121e11b448840c58182243c06280c1042e0854040945507360ce415889051186238c4888df71072192c16182348673085c10a808128aa0e6c48288e3119237dc0ac80bd2ada527c4004185873603de14182b4818b030410b82150102515448040c1842e08540409455073616bc0158211040e084c19c88c512860d4c49c8df7030a55b491092492376037440087df29f624fc15889450c960a2c06280c1127640dc01a80730f264d643bf8e4701ee496492d8413284d0d4e10b82150102515415688cf08da0abc4a2433986a61c2419c42c390021b9c37187df0516031406082c28e135bf4229c21507020ac410885a10b5618ecb8143538672085c10a808128aa23c4711821507360ac447982132442192c46082ad11d640dcab681b700b2200437386e305861f7c060828a8587085410891bb042e49241099221040e498481b85d90b7600d43dc88710f161f2c161955e8673009c00d80af030a23b4196c217042a0e0492490c9013a234419c88cd0572232a0c2c01b004e02bc10b8215010251546fb90c911da027446a415592a22344234894c8103055449e88f701020e6c10a824f030a0854108808121425e5c04088730c460c26158896e830b1e94931415591ee21cc0408217042208546c78367065a05940c281551266239c0f5853b107a5d04a55415586a6085c10a83690e6a0d9c0b28d8f10e60554297948d11de15041844155842e08541b3816508a602641a9818510e61d6c0aa83690dba363c47b8e1b0e120ac44c147098eb6539c38481f3116a23c4405975d07960cd447a445388a60d4e040818510e61d6c10b821506ce072c1b487350dba05946c788f70422009c00d80af06a64284401889d0e1214bc2c2891b11df23bc29988f092371c246c483098a7626020c2c217042a0d9c0aa8165065a363c47b8873010238ac1cd83bd004e084c00d894f125e23ac2b2853b123623440578d8d013a061485d830921b1246e2298217042a0d9c0b296fc88a723dc04082110b4216ac10a84532e0523de43980811c56085c10a838f0732246c65088ea90e702047158217042a25544398375071a252465088f690e702041cd82170422085449488731292093c92482ef237521ceb79832f1c5625541cd8217042a0d9c0b288f703d60f244008d8f130a1594196893706d21b7449888e1077a0d244c887610d4a21cc32582b1131d24c61cd80811c5608544aa893112920dd412782112376085c92482ef125124c6715895503de0e6c05e80dd01020ef410b80270426085400d8d8f06ce0cb40b2898502aa24dc05788f70aca0e3404e90bb21b20c1c1848c3b079124b64968e39128d231e15c8930861b20043ef8809077a02f40f78675061a07221a9c75b2a8e3c1c463408191f238ac48289191bf20d4c4718e2d1e0e20043fb88090f6207ac47c80811202363c48693f512110d4e71589191bf224143ad8e3f1202390419783cb10021fdc47c80818dc2230c040833f11f902061cd82170422081c1098215057249248e6922725120d4c821825104563ccc01a80810f79390671688f89c7f085c10a8ca09bf3241410b82151bf20e441b3816511c538e610b8213068232aa415c82b2bdd37e66fc89049c6f00f4ad2432d842e084c10a836906ce1cfc1964e33a44246b413592389c570ab4493c345055e38cc71589269c670d14716c21704224c6a715d3f3119611b44924915849e245219cc21704260ce419383250e6e07341ee48e991d202744674e2783fe50a2711ce231c4e24041c988e89c4f0dec1be88e29c4723e448e838111c9388610b821328a1387610882131bc5382627695889c07590c6fed78307512266b7788992d0137e61bc8900930737e4479898f107a260a6fcc7651bf223dc4c2815b1c3537e631188e3107a24326fbcdf711c60ddc4804df786ea0e3447443d183de0f4248dc90512aa0e0c49c439b92360a9446a891b07360a9c4b7439b92360e6c289c46b12cd0e6e06c865f0735123624685129be70ac431d4df184d240da6f6c0830c0e158a6f4d1ef05de4a1a6f1c3490495377e26884208e53085c108915705de448a189c7290625363e0b88d8e8cb319641504ddd87ce07f409094bd2ad602ac0764dc59986119c66b48af849e192c45786669b7f0f9ca5480ad2a1936e632f96b69b67132ca4c4daf86d60d9c687c6171af533960b28d0f06da19fc6724dad8b1a38326d3c3a5035d36965ee846d13b5368623689b69b3712c424d92e49b2b07b40f581e913fd363e10b82150df60dba6c6c1eb03d223426c4c5410e11361629685270dde157a6bed4a9035535de8f092bd04d6494a6b8d70d20b50fa635383e89ad71dc436a4d67ae3659626b2c7410e3935763ba8771056934fe3d681808f6f1d642bc4185817a1edc0c24d3d874228e24adc1ff0ede0e8c1ee43e787ce256a69dc0e32d1134be3b685849a5b1cfc38e495792ae4ffca314d1f80b6560a3c1c78300e93466b9e974887d311ecae043e787ce0fa42144d11a23e) (ReplayFast.packedGroup 6 0x488485d82692359070e33581c28acb5b3418096c689df427418090b486a311a42358d3084a306749b7422d8b8e010c2528844840f05c437d94e506d60e7c0da851c830b14bca6e415585161caca70401b9246006c0aa8779040d055600d82af003605549e288d5030a1e9430e94af129625b404083a5073602f41b8956d1002200c3ef87f70fb6241c49e824f04fa0a2c39582ef06a1081e39a876b0c010616040801b055e0ecc1d485ab004e05546c78215042e5e0c0eb865509dd031685282ef21ad006e040818507b20f4c00d8d3d074e159410b8211018a233439482f10602472a062c5a10b5618e42b286910b5e0e6c10b8211040e084c3c588fd1202230c48c82b904a21a2434a91cb21ae4894940822d29be3dca00dc08107a616bc2b28211004e006c05787e10746031448088e910ee42923f0c08107620d2c2d085ab0c72009c00d80af0aca237c3c5c8770f150316348839b042e084412788fd057203148e587318602455a186c731061916be182856511920e6c14180810b5e085c2d085ab0426169c10a82b51c720f4c48b8691064e0c94127873f03aa0dbc4964565919216bc10b85a10b56084c2d38215065e1f841828cab064e0c944c6873f03aa0dbc49689172f2e15923f0c8c911ba38741cd85af042e08442d085ab0b4e085449a89170572093c17b91b68acb159404083710736093c46b93ef0c3a1f8417b937e91bb237446fc39b01020a0c15a8901074624bc48c48dd865e23241cd828301020ad41ec88dd1a7a38744a348dd8b42009c2d5801b015e18ec46bc2170422085417b82e52146233e8db827123b52326464832f2de51e563ca8f32919b0204013801b1931232634989090736020414182b507a61a4412783d90422168401385ab00361a3c43b88c9015e42943c588e9074618e2464c0811a7a0e9c4a448778d22020410b8027003609a4177830121ae32643944691842e084410a924705de46e22b2c08106e20e6c1de82170426085446e864b11da387446f875d0d22235c2b288e1119a0c9c19286a10e7e07541b788cf0dd2057c464887729c1238634888d711ba387446f875d0736192c040837105061a94ad088cf056a0e8c34788e08d23387446f88ed0736085c1088213042a363c4679451119a0ccc15c9247244a472c348824f10964102476c08107360a0c289c3d3056913be225936082ab2354277851311da24c41578154926354a44ac48ed92fa258c4a984692a4a2622277c51312de13bc1e388d512621ddca5787a52a361802277c92311aa009c00d80af11da0f1c04083a91b1e13ba498c96708d225b2277c5af042e00ac10885a1003603149ad84952f2625a448384ef0222027417790828a27144c46a492f8d2e2422494c2af076501e60ec81d100f1249e438814c923f01a4754491d82e21becab8849306d5246e47781ac922b1cd4a8d491182ca369a487c1f5287e06aa486c05b27d1242e17891cc920b035c01648f9815602b443848f78116012405985c90c1a37ca47ad5ff081d1226079848891e71bbc38d48f1810e5a62118c2312f2a04ea2fbc7470e721b522fac11f1bb916262fb85890be917760198074891b177cbb54485a6be17721f4c48d07d10f9e1f3848482d70f9c0b542c787ce0b1a09ac3e7026923be1f3950c91d70f9ca3546ab87ce1aaa473c3e72ec5238e1f394d091a30f9cb8a48cb87ce5cb2463c3e72dd100a61f38028918b0f9cab548c187ce52f245ac3e726cd22761f3941491130f9c9d2487387ce4cda438c3e7266900b61f3802c8b630f9c2d84313900a20043f887f7062520f610b821104260c049d14839842e08441099471223920961ef8853007a523a1d6d37507591fee4ae974d12c11f2e1358277216d1ee684f827123511e3e911826921891e2e10882152e8d1c960ec8cb48e131d6c4ab435383da0d4a373c4ad1b350ed603583b48dc716ec9ea467581aa58d2300cee50101164633e882484cb140c1324359820a0d6224cc33b0c01114e2dd859081a30f9c141839b01a10d4e3ac9290868f5c742064339866e1262196c3bb1f590c1e2f0947e8587035cb68423583d659ca07bc5af0056509c91d895e8183531c40240818102030415888d481030e6c11a8907049e085404080dd2f2e432407190368183241c0408215073608d412782112376085c9248213244203dc06080dd0b4216ac31d92630b8240dc02c88c700dd03de19f8e208103085c10a808128aa241c07b8375127903de4a582ad01ee0b0c1ba837311f10b0e49380f7120a0dec48f40f7842e08540409455124e03dc49c40c181820204abe818481ef24741c389008183030447640c58056006c09140c18182235448380812dfa031410b821528aa08442d085ab08a624e46fb8df32e0503161e382ad0182085c10a808128aa0e6c013801b1192233c05782c281830304a848217042a0204a2a893d01ee0d1c19680c501820d4c0ad8565073607a405e8217042a0204a2a83bd0dc61e3c0e4833910021f8c3fd88fd2a8e0f244448725060e19d2371c2170426049437188fd064a0cbc1e488090f622424b3988f88dc704a44858587840213e42c3435381ba009c00d80af0dc50d1e19680dd0182009c00d80af01021db41a986e3068e2432371c1e9073602f41088215013a4284ab4435381021db410b821528aa))) (q (ReplayFast.packedGroup 6 0x94e3a483e500c215bc2b8864d1cda0b8470584a901e605fc6bc85b70d2a00cc129880f0dda399c1fcce9b084a1664208425384161dfc03d805304161fa4437877f1d2a1a7c12982831d2255bc729406180c201dc00381e103a623340a642e9806a526c9e982e883b709dc5f7406180c2076a174c0352c59076e0ed8eed05d239841808e1f01fa01dc00380091b92376a030c3f90ce20ba415c81db05fa0bfc72b84791cce170c252817f0bfe1b146bc80611ef23a4440a87052d2511e617e82ff00ee001c69580091b8d0fe617483f91cf20bf47a043f988f259e43a442e984920ae646182e91e220bf417f82b885d3230c2b6856f03b63ba4b3a8f210ce20f942b8817f00a616dc23f84a705d2396c1fc8227095237542e68ec3041a1d0c79696651e3a22c43038f1710de203c7af47439186014c2b6856f03b63ba4b3a8f210ce20f943ff82710bfa22147c345cd86ae4ce41d5801705460972174c4a7118615b403b80070ad60ba2253c8c303b63ba403b8007094e396c1808e19001203f46e48dd4894f230c2b6856f03b63ba4b3a8f21094e3c5c2528077000e1c5c796847f02fe014c33883e5044e375477e880f0ffe3b0c1ab9339002e0064b2a44a7918611fc25383011162396a253d48b1c3111fe461856d0ade076c77496751e4201dc00384a70e2e173472d85cf060211fc70c86a781fa3b322e6c077000e1c5c79686ff0b3605fc2b6856f2cea3c841fc85cd1e2e16dc029867107ca15ac2b68571088a3c742fd9383101e204c43793a712ca25ac2338626894f230c2b6856f03b63ba4b3a8f2100ee001c35383f90b9617347968f170e8605d40d484a71ba91d0e2b68077000e15ac2ad46a7918601dc003856b0ada396c174c3012ce238620edc1db05d20b9c10742b987f2396a107c077000e15ac2b683f9081200246e58dc683b70bc446a8409118628ac3c58009056e083c15c8077000e01140d3874303b60f4c1d4836f0cef022405b420f80ee001c0bf8a2b0b6e014cb3c820f1cf20f9433b85ff0d8a126c35386ff0e2e1a64748889b0d3e21ba2ffc8c30bfd235670f8077000e15ac2b680091b96376a461c8c305f20fe2461c077000e15ac2b688c305ee0bccb508e60919b069cb4d48c385ee0be4705484585e23b3a419c26b1b3d1a9e20480090d4d1e9607180548e9315b42b787a52cea211471a46e98b8a0bbcb9246a79ac2371a326c6710ce6193473c469f8bf617f4739969f1ca5165617e8275043a1f0c3e08891274e1a7c2ca93e68c9b5a3c72b46499352268429989a286a30d4467f460195722aec236899e8ac32f745e7846913b511ee0048dd4876f13ac69c42b985de374a155c53d0a622d5a0ddca350a7a291a0dccccf08d22892070c6a706620ae40dd83cc80ef03842b58bc700ee14bc3a1873b0e3219220afc2af075501de324856b01c201dc0af83b7065e15ac3a483371ad633c20afc56b01c215b467387430e7614bc38e815f06e215bc66f85610e920aac0e281b90252300c23d83a7074a316461983c90dd252ca23dc56b01c215bc66f82ab0252300c3a1873b0a5e1c7403b86350c6625b40f08749055e0a9c19f8f1b1d4a08fc1d48329263a16c2155c56b01c215b467387430e7614bc38e82ab02bf056c0af8aa9074a30ca155c0e10ad61d0c39d852f0e3a0dc403b847b18b20aac0f782b1143d17fe73f864d1c1511ee1d38600876f0abc62c42ab876e15ac2b88cc90ac20f244048f3703922df405f82ab143d038603b86630a5e15b43008877118605fc466805311aa11ec2dd85f111021e6440b8ef71b2200d4314807500b2038223dc52f0c02235c2ff8e97106611ea46bc52f2d4523563a1873b2cce1c62419d6792d1e20ca2ffc1d303b606b42ff810d001123363a6873b0cda074c0ed95372d5206b2464c2b12f41230e5e2853117851e2e1778e5a80ef01dc324c56b0ada06de43b88d519cd01de30088c30f1615c403b81b70a6237120dbc56d036e334a23dc56d1cf2399c7458e72836f15b42b88531119233a203bc56b19de31643b2856b166215c466486490ada339c2b78cdf0e9259e466a8bc708f60e1c7a083a518661ba403b81b718064db45be48c38ad6230c2b68ce7119a2356679853719a9233629787430e760e9c38e48c38ada15c44618467198e14c466148c38ada33a42988cd690ef235429e853119d91f863ea8cf319ce14ec55447d590ee2ab42998aa68f1714bc0ed81d30f1606b4300478b8a5e1d0c39d878b0e321e2c3ea8e4b0ad615b4a0592c30fc2188c676853119b51f563c5852f0ad61f54b4796a311864b0c46b8bc6918715ac2b6852f0f165a8ca0588cd1185235e1788f0c919b15b429e88cc91ab336c466c53319a523262338cc6918715c42338cce90ef14d42a08cec8fc32cbc2998b368fab1e2c2b687d50fc23f2429787430e761c6438184b919b51f562b68571279a15ac7ce84a32e5d1e2e2b68571279a15bc74b878b0f4a59d4a9b87d5108a1f841808e72908b0c0473c47e18a1a128c66947d58ada38bc71a8e8b1c491e963ea8e0b05de385a3c5c56b0ae21de65e38bc908ce2f02300c56d0c021cae395853f2e111cae553853115451ca62d4859d0c751a5602c805b01c11a4600a963a8d1319c43398f6b2d1e3bca300c56b155215ac7c98cd48b5f1534a4645ab9a32) (q (ReplayFast.packedGroup 6 0x25664ac86c70d924b5a4b3c1f50355258eb6288ee92c318fc37585b090fb37bc43e495f8d561b524aec13f028a074a4acd2a10d8a4a72165c6c70b6e0b2a4abc64d0bde18fa269c42909a610ba4aac0891b5e09724a9c087015d254628386d6929f1b1c87c494d84520af41fc83210c9a16c24a5c0872c4d25266c28556928f08a415e81d310e612224a2c7690e35250e0eb81cf035d248e4a189231509250e1c7838d153d064e0cf819303a5135626a85e50646250628386ba927f102443d8554927b24f41c7838d157d24f66398399151524de0448937298524ee9e98000927336945ef4937811208b40cb806705c124d625d83010f3d24ce0fa934c92630c048b3492f8bae247a414cf790d8a20a4408492d90e217fa495c0490165248e1cc8c50923f16e47dc49198b7254fc429491780b21764b10490ba1e61144878490989ee02ca475c1e70481194e3b886f10c6a1aac0f0865311d5241e47781d2920703f4016490181d603a40e948fd86662fd2476c9b3135e0cd44e042458b8a0912474d5c91ee5239e01d822091c3183cae648df84ee17ec3c248dda3260c0490248d787f20b6246acbe717ca119c5e8484f909e2354883826924d523561358277219914862908724919b09d4461c273222922d62ba8f48914305b4016488d860223fa427d0ab240609c48df4847a38a42c4138921a908b2ef45da8467177520fe0b4802c90534d1c2c444d989b254b240dc0930895204e46280ec8f87073ca694465878604bc0e9446183ee0dda185c30b12164492220c4410dee118423247a981a20a823d2c28f073d1e2e033806303a51dfe0eb93cb2656195c2314753806e1e92320c5b70c811d362e194828e9312ec40d93f907e51d0e23c873b8316074a396c2ef1dd51b6e62684a1096a461a36cc6f107461c7235fc09103a50cf6357833c8d5b07e40b283a103551a7e58c942319211a6e1a4814e888f112422386150a511a5635684fb0db108762e0821c800f001c48f448d800e12320e1c00703851a2600397908ca3001c481464d800e24aa314c00714d50e76003839c8bff001c55245ef800e29a22e6c007108d163600385ee8b03001c41444db800e136a2b8c007109d15be00396fe8adb001c707456b800e239a27bc0072d69129e003978e8913001c98b447f800e5e7223cc0071d8d10ee0038e9e8813001c36d43f9800e53f21bbc00712e90b8600388b48207001c0814235800e53fa116c00726d1082e003865083cf001ca1941e5800e4dca07cc00701f10786003875283a7001c0f340b183d60ddc058945c82ff07ac1c4977d046904562a99440814b001c48f841e81431dcc27b8cb880ef163421d4061999a288c2348cf080a705f413980a08013017c2288c27103d001e03080071b2211e4004400780c2014c1978077000e34ac35f8d6c80c3014c1978077000e15ac2b685550aae0184b43943c80c3029403080090f3e15b42b58077000e155437f806f097601843d487c50f32171c01a8abd0c52365a052c56d0ad601dc00385550dfe014c004803500c21a242e282210f86224434d86c702fd01be338822c8013014c19781e103a6052c396810d00120b846e340538e5a1d340f2873b03a615c4052806f00a635e46e3820b1cce0fe4b4a817f001239b4739810d094e3a44076811484171cb402980a5081205fc0a38e0b07de082a029c0611d62014a208c0e3117d014e05284091c7601bc052810d08fe129c03080531bc238141fc817f1bca574ca798f5880a701840298f7f07f205fc2088f9880a701849da87bf268e05fc029891288ff01bc0308d6d08fe04342448d912d2a367425385451b75129e03b95a3000d122623f806f1ada018425d8e5519b911fe0528409028e35ca170c077111a001a105c0611cce16e4a6a8e792d1e0ae472b406f99c201dc0038d2b0e5a01840378f651d6239ca037c077000e34ac0bf80530e5a01bc6bc8e67006e082c2dc880d101e20449ac87e926ba4d1c7c7872d1af2014ca6b95ef05c2394caf8808912260a0cab78e9080df018475885bb00a601842b585711b2201bcae987bf268e16042f8406f8e5a01846c88e670d2a01ba105c5b90d2a22fa052c077000e07940e9820b08fe3dbc0528d2b01d902966d4872d1cfe00d4030856d0ae212246fa80e3094e3e8cb4f9667088e52fc7ec807b014a3ab49da44a781c601842b88a1708a21714b8b8f88891311fc7b780771a56001a23fc72d1cfe11e60308eb0841f1efc9a396168417083c0f081d3029a1cb46bc85c500c259e46d18671093611e434e88a10f8e082c3968d7900c201dc0038d2b2d5235b49da8dba84171cb46bc8d910086082a23cd6791b46126c23c420f841e01845e5847900c215ac2b7847b89da13a45f1447980c215ac2b7843597ba13ac5ec420f8d7a01840f081d302fe014c21a9497041d10d601a94f4881307840e98409021a052a208c0e32e8910263968e5b1c3210442048f16882301dc0038d2b08f51026b3c8f2100c2322a15cc5c31089094e6bd859b044d013e027946c841701849e88d9080c30ae412482b900c2051c2048d791c161d24254864d04a60ae41238e4f0822082c019805b01e60f942b685710f264d6441f877f1c8e122403d8435088e39ca208c2530812382c1718d7884a7094c204c30108110fe62b7857107f1) (ReplayFast.packedGroup 6 0x15ae0fa856a9b4b59f45704a5794fe295a52ccda514b128d62598a348e9301043a448338b8220ca41ec67f1d051d563ae87548caf07b49d644418cae1102167c133059d1b663b786d88b5f1db42d74839907a20e233ac12d0ce9395633f8e5499cb14542cd844b004a167424a41e78452079a02ac03700a932de1d08ce4906f0e3465b43bb877620da3c2c2770f093a7e0fa97689d3727dc5fa8c5886a72f345cd8bc706a629c274accd5198611a450c48619d2a12cc4304e95a5d612e48c44e9185fa0bac8eb4e8faa621d646424e89865259744394bfd810223044b34a91ad822a42296d42d0a59238eb2e88e292db25b41988bfc9d0b33c45e3833718b132f608281d2918b13ac66a4875810223120b6c02502da21d208ec38b0eb60472479c8f30aad2f665ec8cbc987730eca2d86da955b15cc556439d94de2e841c88bbe8207040c1ce4aad8be614f429f8aac9b532c14592833715bd2d3e3b58229057a084c6d4485190a2078252ccb4f14b22c5a1c2c38506a53a0e1ad82d69d0302ac056802c96a3059c5a84461876611841d54e7f8a2e155273ecb1d164213b45924d8d8de2369a5aac6ef03c12d460ec872502ca36325a7c38b071229925a5c76107952d0e5a18b4b16b613a45a74b4b96aa139c5a84b4396962d0c5a34e7b8092252a6fecdfd076539e62cc935a9cef052c47c96ea9ce755c42498d8e83cf0af40f34b5589da2d0e2758b4294c72c545318b4b02fe2d52738c191120139be2468cec9cdb10b4034814c9cd757cc5954b538a6e2d4a733c5b7122d05ae0b585269ccb42c413691c49cc709cc13390d09cc34a748f0827321cd397e0ea809710e529de6d28a6d071e29da722ce931c8936fe0408dbf035d396e1c08a6c94ff0dd41c68a7e9caf124c91d46b58d6a257272ac363020a0b72729d0df23ba09a49264e4f8c6a18cc335895e9c9b0db40b488d706d1392e92f90f704d247ba724d73b1c92433c13390ae9c9309b413991c29c8b39746eb82691d89193e0128f02818f031c3274e43a9523382720c2d91dc135cea5493bb27b635ca673d537022514e63958ce719aa14e45544e3f88521234b534e3ba7e255bc00f84228d6b23c4a5445e98d6a17a271cc09711de05b41d74e358782074a6fccdf904ea38d2715c5b51c5538d66fc826b24c138be3b5866d1c5b1d0438d4e2b8bb2367a6f9cdf320593896022847899571cf43a7866c85c301a41708cab084501a60348131084537766ee91b49c4717649aa939a9bcb37941358275244138862dd89169be737cc81f4e1fa49a477413592a28f1f1e3c8da4e198e6e593a70bc5a30845383e02187e69c1709ac13b90d2991b31145d98a95191205fc6464df78b7637da702ce05203609bc8104e0584d609d481b4df9aaea471a6fbc03526ed1e26b81878904da09cc8e4483f8b02024441f48cda15e233487a4df5a18e09bc86f4df384ce419a340c68124dd37be180914c80bf181c02f4de5a35209bc8d6405f81061144b0a805e9bc3495413392a29bbb488c13392389bb7185c12f4825813620926ead2ad21c209c49274dd3978e05dc5d14dcb8c2e0782461d2d91186485a6e3cff3203e09dc82d4dc584e643b26e0c27504ee437a6ddd0b304e2471a15cd2cb230a0ae49454daf9b5e09e413692549b5f4a8c138924c995f005c2244c5fae86317c138975698bf429413590c698534af465791e0983f04c435d4179985205e226fc4df183e0e0c62f4c29871a0e641c08c289b5308fc6d14da78ed61c6a6d2c38707260e545494da38c6618d44448ccc98571c34305863e96e732345b98c8f188a55ec6154d9fac3e00026cec04d2ecd366e1ab82d70b523402561c4bb1ea51d7e04882628d9b1d7436647558ebe1d546a948f1808a23c230fc61f0a8214cc56146f58dea0dba4bec97d0b01365e35586d29b2351bc36a86af048104d6055813486bf185c1af4d8f8df650626c6c64d0df9362618c82d89af3064427b8651002a02ca6b9c007084535b6aea923129310d7e1af825e9ac3129ca134d318292051c0d64bd997b22eea695c25d04be005c2cd933889b3136422b81d29a331b1c889433d8eea0cf267fc4570ca133b6003842099d3009406d4ce183ee06b266ec1e709112a9e3878aa6999f18cc3b586350e1a33361cd81e099731cfc1ad8328996b472c1789122887313f421c4cab89fa053220ec007083932661ab923099175b7cb2b4c4d897612e48fc4c3b89761b6a613c60b0dea16c2428c8510d6a16c247ec8fd18f923fe4f4833513fd223647f888d2c4917a620c85e897eb11a46294bf19b8201d25f3c04726152f663478cba97a328f44ed868f147506ee0dd85310a6628f2169c2d306de1bec2474b5784c6267e2d1899e944f289c2338a36912f33ac44b4b2f894e2afe08194269577423c2529094954f1c540f04aa5a1ce1b148754a6b897212ec9544a69896a45ca51ac4bb09724baa35bd17309524ad21cdc6b70d6616c212dc28307360f1412d835d10e2074a515c16b0a5528962689464935f18540f049a190ae4bb24cfc5a90d75264635d81e0931f183c2d8498d8e2e0eca196c15b065926260f0836f07f21aea4c2d6d713b5260e1ae83a893030d74048857692fb0d740e949758e1a1c4c0f0496f8d9e1b440f0496d97e20ccc62744d980d213624b5c08d01b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc7418b308ffb419481887fd20b92cc620597a09247387c598952912460abc6d44923893e2cc4a9482b128220abc4914b319c3e0abc5ff8391966e29745988781160e15041c8813b168651125ffc2af093e0ac45ff94111247248c765c3b31ee929de7658a7697ff0abc24f8bff1c3255241d9855f0562198c7cf8aa9155a3dbc7a69063246a4b6c0718e2a9f3f157c7ba84df123a14e488b90c121fe1b947fd4bff9c3e0abc5ff4f6f84f24bc483f92430dca4c22554ca1f013a2aa25ffc2b11c3252e474d8061066a300c5ff846913c5387e7b7952b093e3dbc70f4aa1955a2a846794e1f8562198c7b08e1f1f3b2ab450f4f6f893e157ca948f6e9f37074c6b0808f088d353e29e85311a9d23f647e8bcb175a0cd45c94f9993ba27fc19b8a4a97232f2c5d3833517213e5e17c82e522b13e56046895c98ef010401b900a942b28545094c15982a0cc463b4f93800e074c046802c91fb23f41988337182d3e461cd94b89f1f2b8459a869316553e366448c930d262eca7c5c87128613e2629f817692db25b47c446bf811a1afa7c4cbcb171e0cd45d04f87ac724c3a10ec58b277e08727c0d5e912f93dfe09f84f729853df607e856c9ef7363c1cf851c9eef00646b04f75a1de42ec87c86e51fe93dc62688ec09edf0ac43318f61140d18a626686289edb008406d88889ed705e48014f699c321b527a4d4271041369e3798da68e0f1c1438392c09c8f030c2aa4df38cc63d2254fce051be529ae25d9096890b12147234995932a5b944cb439d953e0e72534ca6b14d245a26e5ce9d1b9634027b3c08f08953d969d4880c864b4d840ee83249cbf077472f4f619ec23d7c071904f0ffa40ba7b1c6330cd2097c71d85e308113d7e7f990e1006e3d7c85c4f61a0b2038c8754f5f8bb243ac48f90e09c3f4aa495f90571c3e48ba7aed38d1eb71bc41d44f57834e33127a9c2a7073d2ca65988b2908d226da7a8c2eb05fe455a26fc4df20053d3696f92cb20ce1b9491c4f4b9bc21f9a7a4d2a1209a4a5c9158e1f806e1f9a3c3c66d0852001c3c34dad901a36b448f4dc5806e010c80f426f9b8a09bc70f4f45a52e55e49154f43a84217c2435c86b25653d0618090089e7b129c247447ba66211ec51f84e914953cee17291ce9e6f0bdc172901c9e6b4b1c25292d49e6349e417791de9e5f0054210447b89da139c5214435979611ec21a4f2da54e2fbc8f04f2b8ff2053a0b9c02102e53c96551809d14313c8e0d280b49e43222416c4eff809a11e277eceff1df93c7e12d83a89e3b01344684f19a1b611f4685c2691a153c5e0d1808111f108b610a804501123a74438822c9e2b0f641af81e09e271da431b4435886a2f2a59fcb5b167e2702081c10303a53c4633285889e1757c499d87ce9c6338c4af84ef38cbe3bca340cf0b0d0209d4135925c9e173c2c90b4ef381b20a82760c1e1091a1aea0b9c01f02e61e2a6fac39b064d09be13782752371378601b8041201136be6d78df521d937166f091e68e031c047798dc523cd3706a178c5a961f0f641eb835f1d825a1458781e1064625f2380cef31b821c0259fc469167d3c3614996aa9e17470c13791ec8a7714ec5224f0785622752516c09d14593c1682b870320b53c06082836c9dff0bdc17991ec926324c48ee4efda3c20bf494e4ef991120b6a779d0df23ba09dc951402980521172628d6611aa12a7e54f8c51072e2a125dfcbbf19453446688830123a133ee2588860980f33ecaa88c06996309cc88d4c9bae0a4b7a31cc5a90c7130be647817718892a7e1c58389153d2efe0bb8c48919b326c6178bbe9187230c65888cc9de34b6433292d69ddf19b49e296b69ddb5cfcb904eeb8b76164e2ec85929a37126c259912c9a2f22741504c5393ee11ac6294b7996f2272a518cd1b146229342358d169463119c2368a309dcb3b948fc4ee9a41a12a48974cb184f232c23c4d0a10f113b96177928c9dbf42c42ba90ae9db71e1c3364b0b94b22e8c5388391179929ee17e82eb239d297e258849b25890c2e53d830a927b24f45a68b0b0722297a76bc2e723e13b4e32f96ce9da336f49b14ea38aee0a82584c469161106860ea8ea2832b06840ca81d29d9f06740c881d29aa70b6cb31856c9a3729446a984691a3532f60168889820232f22f4c5e9111130ee177927e8db730ec25c86da9d531d2c39e86d485e344ac17891d28a4326bc222434d9da616a41a641038a42040a71ac105020238d416b4e99935e112a677c7690da9332e9de8e991d512d563b78b54935f18444d7487f90fe1132510ca2119dd18565ee8177174d1646308861512dd042e2c8810a94434f0451084691995277e4ef97a313b2119c4ee4ecd979e2f742338bde9d9729641cc838d17613b2618095aa9d8f0f0c357864c9d8b2f244eb846d178d3b0e761839e999b0f0c66642dd86c2584c16e4ec3ab0a18b2677ca1f199211ac6774da18e7e1cd43694b339666368459846838e8e1d0434180289d7b5bdc6474eb7933e078254bca9715352ad666a8a1908da335a31cc59d0c71269655a89a508d22b1275ac02908c53ab63a084629d5312e49774c6788ce319a173cea905f60b9c8b14ea9a5120bb48c14b39968e26ec2348b389d4707340d5461f8ae6187a49bd5d1126d3a8601a95e280a70bec0294e83839e5032163c081058d) (ReplayFast.packedGroup 6 0x3f2644482d49f7f3efc17e82ff225d2266397889895232a445e54fc7a79e51941504c5398a6316a7e0d181060247ba32dc4150cb6117204bc163012d337e27684e919bd25c64b8966a9f7f45fc18091ec9f7b4d8422f865b084137ce6f98bbc9f773fac1808fe89f734d6c0f396109f6f20f4b578cdc9f6b117422f80632d392eae100850302990fa65cb8bab171a0fa45d44a45a33e12a498041bb837629127d8c5c50b8616dc8fd4103899e13340814faf920a118a7d6c30122f13eae1e082d49bd7178ca8749f993f2280220ecdeb08393e9e3b6948c87ab0f543be4fa585de41124fcc9f913fd3e8e16a867f06d93e8604680db80ca036a522ca45146d353e6a78d550a6e352a522ca4d0a6e29122f4c5e910a13e7e07194069eeb1b6c6444ce9a6f611e467481229b2f1dcc6cb4f6f91160c2c5db4f69806e01048004c278c1e08542f395d5184e3332462ccd9118a33427b2c1f51182249a7b1d49926fa57527b0c4cb28c924f649e8f6b167a1b6a7afc1d7039e06aa7aec08f1e053d3618c831b06c61c940e94a91ad722a427a4c6c523d927e6233846d13f1318e2358c628c3f11b430f475988aa10a23aac7550eb21d8c6ab4a1b94360782482c0d312093b2e03184629d5f4c646484e9188c6034c3e64d658e723592374ce590b8a088cacb86e88ae322242b84e35988a0e2454a4d2d8e6e34b24cec4671339387eb9c96648c9f123ca13864f2251146628c856e9bd3157c8c88de89be727542368bba9bd3051c4b34a1d827a074a1f9c3f30b8651da0cdc19b031e074a50dc1e70cc127b64f189ed143a0fa450d405380fa03740294da98d8a5bb26d3cabd228135368f482ef250534de33f897086c7074c1b18ef89a4f0b5c1854ad58dde2b522f4c7410bd1194e32984b523e92f6e07190a68dcf129ca1644ad895a1b9a329d78b23f114ce5f0853317b512b625684b50ca52fa6298853d17d12f165e28531178d2cf6a7281091a4d1b9e3738b3c9a4f0da41b3867d28e932162368d4c97ff059c2934bf998460b64095814c97cf2f9c0844bf38366506c75c4be7a9ca4eaa5dfce911bd12cdea72955885d70bac80e4b3185fe44ca577c2d72cc61a2255dc6c521652ace0da830a925324a41758aee92534a1417791ec903726944d1846b15651fd639f87470e9621423c3c60d10351b7671a82d88ca7128497143b79a4e0edc69a452b88da34da1a9c8c1286108d60cb890882bf3d9431540e18562006c070877102be08d431a863312bd057e11a86690ca6057c11a835304963a5cb34890e86a70384054877104aa14ac32986d7046a3aa4344861d0a0a1394125966909be3e5c1a94653878203843b882550562006c36e82350ca624a469e824b2cd2172ca18895f0de604ac2d4860f1c811c7ea2c919b094a463236ec3c101c20ac400d871f0dba194e31986528e3f03846d386dd81c21b5c28282550562092c15382070aaa1b740fa941b008e2f9c3798fd28dbb038436b80a90a0e0ac405a94110e3d14ae11a80e10ee20abc36e86d709ca13fc28385050496172c334852b03ea53dc0a58ebb02563abc6b0852f10422efa36ec9230469154e283842e892f069ca24423581c21dc47b440e181c22aec070881d046a07d4a1f84970fea243a24bc92301c308d440e80e10ed61b740d38cc50cd9038640e82350ed607d40a7943f0f863aec9a680e1035a154c3c3850881c308d4a18812b1d7607d4a1f87c3269a4ccc40e8b6d0562006c070824b008e089c438859d01161ae424b86dd03522cc236ece2f103903861588235286204ac75d81f5287e1f0c9a69333103a2db4125822717ce1674a838f49166e0dc40d4938d0dba31546188c0119a2336450c8bc303de1d840704b37846a20745b68afd1be52cc636d88f391e62e4419b833118212aeeb34824a950f2fe46424a7f9a661a3c69a49239d2e092a3fec7fd157523ce5c88bf3066631c23fec4bb21f90e4608f8121031e03444ae4235846a0abc29583910562006c3fe892311e5266e6228c93066e2eca479c235055e25b429547fd8c6a18cc7c8896c8e3f311458c8f75071a2a5211ac3910e3e18d411a8c2b0562006c3198f91055e1dac3348429085e13f41d4824b054e0f0420496691ec63b0433d943f2f0508d611a83910e3e18d4157876b0ffa092c1539669267219a40a7943f1d76005c00c84fd2ade3584a0e86db15f91ff6158801b07221c7c31a86331f220abc295849f2a5210bc27282b10cc61e047ba87fd11e62aa479280e30a7e266a11ac2b100360e4438f86350c663e44a9482af0a561dac24f852f0e2e1c2c12596690cd2053ca1f8ebb0852139427e8ec1046a23cc3c08a1f94fe5c0454348f38562198c3c08f750ffa2aa4071944513ed1c7e15783910e3e3d7447989239c3252e2479c42f09ca14bc38f837107221dac9e29529055e14ac15888fd288a3a6a38fc3910ed61c7ca9483910ed623ca295c49f0562198c49194112a5214aa491cf5f21d51f5602c85d91e8514ae24f82af085e139415886631ec227dc50f89b71336518450c4391855e248c335849f05620e44a9494dd2822157412585cb0c7e183c1d994e514fa3b2a1c8ce1f055e248c24f82b10496172c31f860b0c1e18341d98b3109ca53dca1f87c329de157c205839109be3dd42958e9b15521f54a224b318562)) (q (ReplayFast.packedGroup 6 0x36ea618c5c92785101e705971886ab101c1aa4b97a7320002110c5c5044105b6044816c80e3595c0388e2896ff1d1438d42dd83a6222416e4b099e4257a478043eda3e24a241f6918286ab597c31b83549567486c8d282ed2525279e35289e694f710d46e949f98d22067467f8ece93870a4412d48778bc6108a053cb5d014e270a344c5d10845193e05a819f121101e61a4842f0a0601e22c9c64f1c3d01e6217859300f2091cace8345022a0ad421487130e1a1c5c24684fd029205040a393cf03a6260477983510db61ca455f4593885e01e431b83450b260eac1d983c102ca0ad421484fd279e16322c9c07902290fc62dc83f0881329ec6a644079f0a1ca46ac86bb12e90d3e55986da862b27e4632846d18c501e621784fd067e0d24157842f0a060c5443b84290cd619a41248247065e2e04331834f080e1c3438b80790db5101e331830b1bd606d446b840922821c7cb1f86890bb21ff448c8038869f164c56a834f0e3a01e685a83c100f10d3e272852f1ba50c5619f8349062901e603c83a8862b0a9c21784e510ee0abc2818bc3065e10a4203834f18aa07bc335866902922e041248b0906e21c5c1e4880510921fc418a8deb11ae5abc204963f1a620ea218ace112f26595c01b80e30dda044c40c89750f361a8403a805900ae0c542638c0a961319ac334861d061637ac46b84092c7e2dfc50c8b7b165630c405e8f252ad129fe2348d04927f0eac69345939dda41a401a859290ef0d242178503161209247738fb1115610a421784e50cd619a41538247055e0cbc5c0833f09fa052435d8e3b127e2e5c4b58fab12d622ac77386bb0be629fc5a881af1bd221da5cbc177172e29fc7d5c6db036a123c1858de99ce60eaa5cbc1770c2a576c5f6493f89fa1394297893f07560b5c6f4830b2c7e509c5134b09885e140c217842909fa0abc1538c551dce22ac3358669049238ec5c0833f0d762c2449f8e73172d2c261d582d706162e8a2c9cfb10b250d3e1a789fa91af3eac46b4235816a011411a4447888e149a51bcadd02ee2ba24e9c9d302ee2772519c539133927965848b10869f28dc4f28a33069e4e12567c09d159d164e776871f0b2645027b8c60b1ee2193285ac4a71d81412617792789fa740a417790489f6b079c1204eb5884a117a750c1ef293a039a4b5cbc7178614f45e6429b853625aa498cfd305e624c2732ce4b13724c6c1e083f8990b023c75a4be9a30644948a5900b211a16ec2b34be58a6214f464244c389862fa45f6853717c9398e17f8eb926352e461e18b908b2b1c142ca4e4bab020bfa67dc4e519f538e657d8fb485bb024416e42d389260b4a6dfc5c51d41368e06b952696ab0e84a7c47558ae61d52443c3bf16a9184e1d18886853f184c14f4903842e240a4c7c215131d0c26184801a9313007c71c42e185c2107a296c3c113110f9e1f3852c91eb0f8447a4b918ed6368a4c8c1f71b7d251e1098946929b085c4a64743808a1d0a2cac5bd0b2913663a584d8912f0cbc44b42d3820e0b4a1aac63906aa1df44c846458c8a191c4374a279b4e2e42299c2f7252d130e2998bdc86a3130c1a88a269677575421649b985fe308c98d4417882e3eba4d2c541168d23ee47d89b9137a11ac59d499d9cc63994725481b934a206c23689a5133a206a84cd099095244321a8c46d06a142aeb9b9020a143253c86f509791de06c2847c23b0541418e5768a550a822ba2822c2471de60ad281fcf0d03c13c0616c8f0105ad405657589ad08da2ba2801d00307260e24588500394c20e1c5464b13a98a2c4a7f7c0fd184634dc16a4fd9943e5d4a72fce5f06513b4636392c89cb73b447794bdfadb227da2f7c7110e163dc42f74115822a548c31e488bad522e0208acec50c7a0454140c3451c4d045608a82812d522e0408a4281acd21ca498d8a73184504565ef814f04922f7c0a7834510824c54a0281151f0a1ca431e861d1cb60a042e4863b1d8a1db45d58c1f0c990a06140923b111606d4a15872c9cb72f7c98a87290c7a0c2c0828fd12785369e7768da720d12f7e5ef85031d892f7e281872917be0d1419f8149056a09241e2830b144203647904bdf8a060bfc3e185cb0c7635643068fd8972f123c36d410585b20b5c082941c94e7092c52bc23705691cb652b8b971cb62b72140c0b514e62b944ed8bdf174e3c940f48765071a0a043cf90ee87230274570429f853e57a214cc29905690456394863d07223a5c7f780451b164c2c35c9507022a54dcabe872d1d893f6e5e28bc28e5b3ae402280b3010a065c0d280991fb62efc09e8aff0e861cb416f4fef872258fc74b87290c7a04547518ec497232e4430a4fe1867e4cca751c30b05fe0cfc16c43919fc2047c09081f50e5218f400d957d056a03447f2956707224cbc6b281b10ad6058c11c8ea287233f841e296a9072210ba7f2ceb9184604bc2ff4fe19ebe06842ff896702c615dc0fa863d022a55f4af382b51de62882731ce631c953f7e36386409fb707d400d931b05fe3ae407e8c23024205942328905144124c617b91ee85ff0bfc17b82f305f2449217fc93105fa0bfc89147f58e6e1fd260ac4e718293f669b08a20826f08f409b82c29faf07c4afa4fd58d8e47c27e9d325253d3f462e4842e9f9f09041254f979f2e49da7e6c04b08f13f2e21495d50495) (q (ReplayFast.packedGroup 6 0xea40b88bb886ab0c2c4224231a9b201c6038822b8a0614147c6407180e25baca2b81fd01da033406593db045657a42d1859b0fb2522cb53422b904a07f407680cb019201c4b75945727b652a427282ad2cd2092c115850709fa53c402689031bfa1eec98d872d0fe60d545e5422b80e207f4b75945701da032c412966904960ab406693bb29520ac411886f31b2208ac3b494350c720eccb6e4231855a20940fe80ed019a032c03896eb28ae4f6ca5482b10a1259a412597950fa22b6c1908c3704622cf41d984038e26100a3e8cdfd0fa1209603884e50fb213f40fe80ed01960324b75945727b652a41568825116253dc2cc96a6904b092ca78804d120637f43dd878926361fce3968ae515d22954a2f8adc8fb307f441347d1a63621123ddcdfd06cd1a862e593c28c0b155c39045ef827e085407c895d11421602165d031209a0b2c821452384f24082277c229057a4ccca1f8488880708a415e864d080512f62e5863a88cf148c22544038e261c344ba829714350eee09d82550a110eb6999943f0dba37f21aace530d8e5d2a19cd141104241a438f8001065b1e6c4418fde84573644789848882b72c2c5749063288a2b72082c09106c2594c77c40718282051c0fe833f068a0d2412482a5048e03b4a5493bb00e204145d584f902b657a414f85810b46166c2d48617040e1aec1b5848f03c20b642bd80190fa23dd20adc15b0af602040fe80ed019603249ed93bb29520ac4196861d296a014401680ef04562bbc103941d0ab908ae7d88367061605fc6a68b99174229bc5de8921171e2d9c2d5824f0fb208ac4129256865b07f49ed93bb29520ac43c4817f15de5074654417f86162b7a0adcfa7195104160fe80ed01964f6c0ad81052bd2168cb538826820b07f407680cb028e056c9ed93bb065e0ac40bf832d061606d41d681050b4a19ecb539758865b14bc2728845146e13f421496a70f125b3c2d285ef0c6d05fe0a3815b03fa4f6c1588355036a2cdc36d8a332e61056e0fe80ed019202ec9ed93bb295205040a3832f09ca0ac419c852f02fe55bcaf485810b3616a430b820706d60adc16c8019080613f41968bcb11aa056c0bb8a6d17520eec5c6432d865a1a8425e900307260e1c5448467162512f6541974f152d0cb6b98832d09de05dc1c98a8a82ff051c0bf83ad283a04146ff82d4875b1df42ac820715dd0ce60fe80ed277652a40a083392bd216042cd85a90c2e4d249ad433983fa03b405d93db277652a41588339065e12f43be8aef29de54741d644bd966e0adc272941d0e420b5400c976709fa12f43028a631d99181657f87f30c0912f64ce87ba867307f49ed814706710eb63c4975086ab07f49ed8339856205fe185877880e3051c0a08345065e0ecc0388fa717561534646407180e20d141d483b30de207f407680cb27b64eec1a4817f0a5e1c5471f82b1097905fe038834507520ecc37881fd01da0324152814704920d2419f832f09ca03740bf8357298214e47348dd282ff0dc40fe80ed01764f6ca54832f09ca37f415b81b5075a14e441384fd02fd01c61a283a9076607f407693db277652a41528349067e0ac419c80710b9252d427e835494c72354298815a8fe71fcc531853f0a62119c5584a638d26511a3f9d72b14c51816635832d0ece0f2c40287f10c0a119c60346059a465544607417f856213bc0bf88d51566056c9bc860482b72f8c5e98b9314ea2dac5d69551025207ac0ad87f295672ebca228bea82ff0ac454b869302fe4de4633417f9a962b1c0bf8c7c952f298c9bc8bf7190231d463c83bb151d298e5628c7b02fe3522277cc6f065a4de4630432d98da2ae46948d21181a07ac19644e38fea138a19cc6f10282051c1588fa7175613e42bd83fd0b32166cb5e95e90a5901c61a482a5277607f49ed8345076652a4076814704924c3419f80710e2a0ce42ab80c9036a3614b5b882311ae166caf6407185620a940fe93db068a03b406494a9028e0924986833f01ba209cba88779084a01c40da968d075a359c203884f0a7216dc423937709de1994939407187520ecc3788dfd00e238a470894c10f3614e44418f5915651eeeb988a370d431a4c53144bd89ca2a5c62387bb108a52043498ca286730ecc27282b101ba37f4af4829f0b4616a455386a10d7612f427e84d1152e311c3dd884519160ce241fc141107e1632734cfb11a152b664448ad888c306a476784610e7a1d1438c4e3b96e62c62715c5c30b6e16f49794e0b85d640826f4cf4520990bae17e82ea9b77507c0004d4d94fa50ac1ce4a85870e0e4c5424d318cca38aa693c3a907820a9437b8f211bfa35ec2d18489049505b610880472672232c2ce816c9773342c5dc8bca9a175e4ca03965695b7308c2ce94f70ded2b66790966311ad209e1588ada85cf0b9c4138ed68d3f1a7c56c46e985de1ba2682c25d04be007c70b4cff8046108220dd49905423bcc20d42b98d3e0ae220ed4a92776107256dd3db1d792b668f992cb20ce0ba491c43adaae20eb237bc5a51f9d13be134826b09dd14962db85bd24390fb6ab8939104c61bdc29243cda1b6342c423431386161cb45758ad914aa2b6c56e83ed0eba05640f583cd1e9220241898e692de11e3654f80010f1a1efc67f8df925bd33feae98f4898cb3e8c5fc4c6384f242ca203d719080e) (ReplayFast.packedGroup 6 0x1e242cc80ff014a137458f8d4d075902c611881fd00e203b4a54939d054a0ce4b75836506ce52ec086824927b60d14015832f1a9a0ac40588549108a0d5420484b12e3d02c63c483ad15be2c7452d8b23160a2be42048765095602c2118c071068a0ecc27887d9005701c4216842f065e07f49ce8345069222c40158099009254dc0748479054a562c0a682e1024a04ac16a95a907520ac406e830b04622f2c3c6831308ce0eb2170c049068a01c49ce81fd029a52eca02812d054a0b843dd85ad17f1119e2748ae6875b24a47788aea86ab39241aa4365abd221542c0435592521fca1a7d2150cca485a015c07103fa03b4a5d842f009a048c01580c90196240ca5496eb054a4f6c4588345085a0ac4b54948b0b32166c6b995e909b637f43c487370c625d4219dc48d08410ce6a5d8bf901fa16a4af48c6485731c541ea40938126119c392416d9c6a2eca098d5db1fce2bb207cc5190a7e14f4532407180e203a407c8e9d0d6a04c20b4c5b50cca21f47ac413180e203e40448f0d067210340b4813109fa13e4a2b8e9d01d207f415882a5067e09244be82dd06a905a6156816d00e203e40b481fd287e4ccc07482a9854a35ec4aa85a90db905b603880f9011208540b488cb008e07f40a5812d287e4ccc07481fd1a4d05a603880f901123c3474e80e90b1a05a40b6833b05520d3c4cf8d7a82db122c0fe807101d203e474e858d075a260c0a08339054a579c12482b906ca56a46bd8153003205c42d4816c891701c407c8e9d01d216340448f0d02d20eb419c8aae875b01c407c80e91d3a0ce40248365828208540fe82a52bce5b1441f433980e203e407481fd06710d3e0448f0d05520f6c687872486735a5c15282e19d3a02246bd952f0b460b820b4ce9d0d9e1b444b783651b9503e607c8e3d00e103e607c84f900e203a415682a502d20ae6a9b81fd1fc202641588e9702265a5cb1b87290c7a3e147d385af1f622634120816d9d4605b20b4c1fd1fc20ab407c85050a0613e403880e901ba05a4a1f8ebb29b20ae412182270b3a0eb436e8abf1a9a0ce44b68de8857307f40a5812d287e3f8415282ad01d2349c37b896d0dba09bc0bf416983fa3f8415680f90a0613e403880e901320ac40a08249048e53640a98113120205a40b685af02e20ecc5858fc9057105b60fe80dd0ade2f0c8348eed2e2e45020b4c0710282092404c80f90a0603740fe80e909f20ab47f0824729b2044c4809697054a0ac473496af0dba3f242d285a929ca10849c796cb15b215ec3b6834f16161a7a07cc16900e23a5c07c416982d201c407c953701d207f41258229057a05b4712854282db05a41258229057a0a9403880e902da13fc35a81fd26661f420b6c07101d205a41258229057a07f435a970682d301c407c95370132051c08981411202139419f83450692091c0b484fd02d908c6585830b046105b6a9b8fb101d2122c0fe82b102da03a40fe82b1061654dc04c81130e522afc6d38bc2891754dc04c811303fa03744c683a92d5e05c47d8856f0db614e451391a31dca3f4c49d86ec82d30d1419f807101f2051c07484e502d220940fe82b1061605b639486dc82d30d241a2833f00e203e4a9b8099028e044c0a0890109ca03741b883a92d5e05c47d88bb881f30ab403880f902d205b427e85071c7a011c10880e903fa0374465808b048622c40a5812d1d7650fc99982270b321674b538abf075a1b7419c848b0f7623cc57e85390aae4a7a07cc07102da05a42878605085203a40fe8543008a04fc27b80f90496084c035802c8c0b0f141e18fca8a8707f499982a51f9514665ae854314c1143e038816901d20a941258229057a1ad402481fd1cf213ba118d4550e5905a61238249068a0cfc0b4814702da13f4283807101d2026427281fd0462044c0a9858d0a1e14bc3028519144d181604c811303fa0c2c7e48e5512e1143e06e8721127a143c0ad8a9f1c660004b8b879b224a47a440c8c4d0e99143e1858fc1166e14e2118c24902d2051c0b6807101d20ac411894892c6e3a8c3bc4169828e07f47f0816887774864135927082d30f4c0a3816d09fa141c03880e909ca07f406e8249048e0ea41e0858d2d5e05c42b781690a7208c40a98d0b144d08c676a8eb482d307f41e983a9078205b427e807101d216340b8856f2d5e05a41238249028e08c40a982b101ba342c6d38ecc846305040fe84f706e2051c283809909ca0ac406e8425009239ecb62802d0a7208c47089657156e34c441c423197962354492850f11c905b611883bb00e203a40fe816d078618120b6c07101d20ab4152816d09fe13940fe8827008e089c3798ea90b3616744a28b0908f22c2c7cb8824904f0a9403880e903fa092c11482bd0fa204fc3a147d1849652640fe82b102965b0c2068ebc82db07f41d983a90ed20f04378816d0c0b04bc3a18fe082db0f040fe86050496011c23c816c8c0b23ac66e937b287d0eee156823100e203a40fe9707008a181412183bb08f24cf40ec873d0e8a37f438d8b0b12da3c3a302c23103fa5c1c03880e9049608a415e86b484630d2403881410492051c04c8231022624041a2833f01d213940fe87d1104a0c2c44482d502e21814654482594de2b7c5d08bbb28c22eda3e8c071028209240a38099022624040a98345067e139406e83712d5e)))) (q (q (ReplayFast.packedGroup 6 0x25f2472c2ef20812356768929691972aec857457b87f215ea457c8af04ee09d485d48afa47209cc86248a1807609a4b02489385de36a2411c60d104521f633291e4842f085c77d8095197912fe25f82fe8d830bfc5e543838026188c3ae864b07061b8443e86c1115d071e3258623038d21f63ae959511261b1c333431b8e6e0c6c46b4875a932561421d48719d22599242dcf7726b52156305896090831014656483f876a5262229c85b08a520f617c8ac2907300ac413c2b507a6092a411c5c90c75204e07196fa8fe705143f9420f8b76083c79947fb8d5e33ba3f9c02b1efd1f660d187d1805602d2208c05908211eee02c8bf12be11e36070874d80560ad207fc0310b6a038c07f44618492118203ac5d900b201d4a0f89128e870924121872d916203820afc5bf02bd1c967a88f968e371c840cd932916fd1bde3b5866c8ddb07d42b746e988ba4d8421294ba8dab1cdc5d2431385fa0c4a267c059099d1b3e58e869316491ad600d8019004258fc48d469f87fa0ffc2cc8f2e8c630ad430bc2950495084610882b50486345a302c0cd03a517fea818e368beb0dd45cc45ef8076571c79445eb973e0ad22efd1ad05de489a2d7d0e905ee42c22d6d4270959169e0b88d8f0bb6074a2bdcf4d0db915260da95712ab1150e94c929b253e3a2c94b452d849a08a4143451984c237f2287c2d505ae0094b2944f9aaba40fa12cc5fd04b11376843909d04d6420a26dc14f04023c72267c0352c0d098e10a887104c5122e090811f042a00b44778f9488cf04fc090811f03ea0854131801f011a15ac2f7426384c6098406885fe88c3090c070443babaa3b2c120441d9922281c2358c8688132c8c4da840188da2c821f0cca5192e11ac50543c3896a1ba21ddcb65215609cc6f843ada4723c2c96543658c2e09821aad32f283616021a9c2ef24510ce68468301214d0c663478d3286273eb48f442e198920e3454c420383ee35f20fec41f09ea108a05cc5df0171042e1dd930881ff199448b40f7834216040d0837681db0c6408281d2819f3324a7d8b7c8197032c0678e17104503362678abe81930f8468f407189ae178c33c86ba8057033401580c901da01c43a2873d023e372438e874b01ee1b5440e40f78e8a1cf438e8349103903b603880cd0056068c9dd40cd805601c40ec80ed12ce02640ef874507821d3c39e83c3077e0ac4a2b8841019a092408994d9084a5224a48840d0e3624fc3bc40ed819201c40ef81e3077e00ac23080cd81323a5c67340c9a77601c2058c18d143902b647e88f3086a13b460a407180e200ac0fe80c9015a02c4090811f02160332058c02b2862053c05885a727d902b60648071005607f40568121023e04f407f80cda7b659b440940ad81da07f4038802b019a02b406480ab05c205047f080e9049217fc7e4830b176503b60fe80710056033405680c90156080c17040cd819201c401581fd27b603b4b758e4301965ab47af94bb083a3aac2f184ff154e32a2064c02b03fa032405680cd01ee047c08540f7ade602c2066c02b019202ac05680cd023e3c5c47885eb028e10ec0408f64819b01c4064802b29b202ac05681fd019a249cac580f68407050473840cd828200ac06480ad03fa033404089012bce258a066c0c91ce200aa064c02b03fa03b4b7580c901960334b798352819b00ac0fe80ed019252a40658bfd27b601c415880cd028e17d40d382030ff5033601581fd01da0324a5480cb17fa0f4c03883490056390c01581fd01da0324a5480cb17fa033418983a519510c4e1d594af0aa238ea170c9272b16169c67f42b9aace391a154c59909dd08c639c8e2c80e300ac0fe80710a0e1a6c090811f021600ac283869b023e04840fe8e1d102505861ab8fc882173c5c07fc7430bd621d2038c02b03fa01c4b7980b10242047c2fa8813025a23c421d40b1805607f473b407183fa0d1419f82a5048e0924038813d170202c4015811f024207f440985a1291501c601581fd00e202b405580ff26b6168447c892712021094b62944e81ff01c4074802b087207f4158842f0a0605042c68e710bfe064c0b081671f92264424882c306161b6c7664071805610e40fe82b101da5baca548ce11ebe52ec5d582b901fe109401581fd01da3d7ca548ce127b60ac40858aef06ae0e940388554821707f407680c9005652a467093db0216559c2aa86fb00e2098414f8eb6821700ac0fe80ed1ebe52a498696eb27b60ac406e858107563f0cba887791ace101c42785b726ee19942b240ff805607f40768f5f019652a467096eb27b610e4b5380511c7e169c409883d021501c637d80c90056363c249909310465adc2d1852c805700ac0f181fd01da01c471e8840816303a43a140a597de3e92015c02b00e207f40a896eb1d0638940a7402b80560294a6c80b1014a01c49ce802b03fa08c4a5d9405055203fa118c0a503fa03a471240ff868a01c49ce81fd029a50140958c65049235347b740b1814a00aca6c80a506920d14038939d005602c44c180ff027a240207fcd9b0112085403883b309e207f4ac58927195a011c446882481630d14058930f01fa03ec6fe40b180e20d141d983a903fa562ca0297831cae3222052c349068a01c49ce802b03fa0ac49ed82a501da5baca548249297608c419c8365016201346ce84010246) (q (ReplayFast.packedGroup 6 0x18bc02a80530072077c1e0874f03a21d2c1e2962f1aea36041ef8db7131a0ec4ad68d7f034e1bfc13483c31b550f7e02a862f1aea044c0ed8038822718bc02a81130da635a216fc02b2b3d09b62dc954080ab18bc15e8fc500aa2d1416f81130da6373c1778abc80ab00ac01c805300aa09b415e8229078a209a136c2bd006e198c3f3405595660af2029c3df0c3a18bc74980530072015416f81130da6375c6e682fd04ce39d202ac039057a204c13680e300aa3a1a029c3df1d2636c431780391dea361c6ba8d7f04ce3ce43e2881700a61b4c4298d6880a718bc6ba8d8707be3a4c6bf8db11f8a00e40898d6f00a60af42ec959d0cc62462136c099156209b21efc3df0c5f118438343df87be18bc04c86fb15623a3237dc27904ee3972317c2df02261b4c6eb82751c010f7e15e862f0bb200e41ef86fb168a0b7c08980431e721b4c3de87c11bae373c70093a70e0a19cc7a387ff1bcd1bee01c803d0c5e1bec7468f390f8a205c429c5b910a51bee01c83c1078a1bec2fc85fd04be076c72846fb807200f4241862f80720f041df8f4f1fc61bec2df8ab91d0e010c13a931f0f824e9c31786ff09bd2ae601c82bd08c236c4ace805901ba5aea559c8131d0d2ac610c82731c8a3d52557cef7101a16e48f24aa18d8e4d0a4a5c0590bba1b14a0f8640912312ec2e18e148d3b16a4225458f8e0633da1fbc3f710224d1c40a88910d3a163ca0b493d897224f2327c94b1202193a54cd08d230616b489e48f588a217ec47a4a9784ea44ca07bcf5f01ed2a2eb4281f68a473fac291902c90e702ac0c58873120129d60158bcb2eba37ca03bc05b00ed29be3628cf4869b33949ad801700320d32536d75105622ca2224c08f120a1122532c7a5080d067e0cf80cd032523ae0159380893b1f1401f830109391fce0eb88ea8e8b1b4c3f94417806e58b211ac6d30469008e011841686c71d141b1422d805608b2531c36529810c6e3a3831a94c3034cbb7429b80c60a6a52dc02b26151cee3079472832f011405781970da61cea52ac1f300563f5a4c4c017131128ce2da8dac944f597472f46298c52358210ac2151f251cbe1e08e4c83ef0efc78a413583ee04d2186c72f0619105e00a841686c719fc1b14a1d86922542422cbbb176a21142348f0684c31afc1304a1b810207d484b4a0b86921b5a09cc04d027111162258c85088926ee84c84a1097242524d2c4a12021267eb9984a1097244b24c8d51f049526363078e931f0122e645c93f292e300ac08a426d8f12391416f826d1ca1071e3ab81c692c742cc8e3826d2e952586304866081f3297407c89a51699246e0fa891a92ab1724610494d8cca327a2f9caa10be525163bb8eda927f4f7415a435186a228c429e8537037634342358d48927b12cc52240558b72015249dc63d0e5258fc9fe80b480ef01fc01880e300ee4f6245fc3eb283e58b202ac8bf00160152492d503275d2336024930a916b16ec332936b0f0909669a982588f430a0c06e882681bf00d42dd80de8f1b00ac03c443b83ce10ea2d6c0e31ccd103e0718df687630ea41d883bf12e904ee918894d027501de9ae935900b6114403b840e8837526477996e70835150e93a8267243914ee2a0853a864f519419344678ee236421fac3f5256a129495443f5896a128495241a584920694b3d94f70b36065c04486d3008a119c22041a58da6069409f8234834b092402280b301161b4c11a81dd2c7e3e1c0d281a3032e53dc2ce88b10dae56d49db8abf07ea16b45ff8543055e4fcc55a454395fa23cc2a14741834a1c82369c6d30e0f00acace46d38da60af41148cab2a6e0382369c2b12b3e0ac43a2873d0e963c8c0a386d30f421c74a9b80f503a21cf42c282b107820efc03c88cd116a2f6237dcfa91fc51bd6383929f0e064a8a155c2ab16a62d7236ecbcb172a0cd45d845918782072c0eb81651f99145611f8f9089b350144b3429986920a62084d43702121bd214cc2990dad1106015801b11a10fd60b28fef06cd0a66282802b0a0e006c14c811f02ca0f044ae8121120a5e8214cc4ff0a0a141c0b283c103ea00ac492851505320fd4ab385550df614747bd84431b7256144b784d91ad63aba1fac02b124a0fd4ac28d5d0a0a0a640fa892507ea16442aa802b0a0e13fc28a851d088205941e087410dba0d0c99947418056006c2ce83f912be11642c646dd8782141414c81f5124a0fd42c885550df600ac28384ff0a2a147436e8fdd08b225bca18459182ca0e942a8950703565e0414f43f5853213fc282850702ca0f040fa83f50aaa1da43788e6e87eb249427f816503ea0f042838ced0b4a526412a802b0a0a145437d84770db90a6601581f50a0e141427f89250a2a05941e081ad035e2b4435a957107420e941fa8299293233b412a960e853300ac0fa84ff0a0e561414c938f0b461644308933310ea1e3214cc6911f7a1174596829887eb55c449d83f51b7a0a7a1facee107ea1d049c7845c927755c41e0949919da396c2cc85a31156089c6bd8ee1122a209a28ac1650782124cab385150d6a1244a1386fb1b1e52b42d28ced1d85145624983c11cfe155428a836f26c60a7c67680070b4657a47de429f88ba0a7c22f4927851e092a492c5050056141cbd0492184961c9c07048f9a5d212a48c748f1805626ea475c1d503b2) (ReplayFast.packedGroup 6 0x6c573829902ca2d54a0d81ad023e0484a458109118e16740e98905079a051c29bca6d18be101c3638060879b047c08e855514da52fcada8e4118461cfca049313086a0f34298853719e52b9e08e855503ea00ac00d8ae7035a06c408f81210756231c0e9890500560abc5104ae7823a155445881f515ce522c0c6859d0f122fcc1558bbf15c12b9e0eb8ad9023a15544588e9f08721bb475a84a3894629b256cc11d0aaa22c40fa817500561fe41ff83fd0df252d456886b5002e16cc2cd859d02ca1254225875f133e26ec25182ab0bde4bea49fd5850569224e2288ad88dbf0d143a641a180561a4208ec22b2f360474090811f0342066c068802b15d654a449f41a1823a2bac2b281a1034e5e6a2b2c8b1085d068608e813d27e62bac36b812f03ba0484a9494af00560ad40d0935b0b3a3f944dc89271796328426f8958834310bc575416181a20ad208ec11d15d605841e982be82c3542408ec43d15d610bc57595290056053ca5d873909022eac08e88cd0341047657595290056053ca5d873909020cbc124824704ca0d2421c82b5295e18f40fa83ab02c2096c01780491d3e14bc2a78ae71b7a4d8408e8f8f0aca2f244eb846b1781159644684b30aca224c68d411d97863e3c50c8cd319b63154a1d81ef0dbe047227ccb5709f12bbe2d4889c95db0d247c64aeba95e5d746544ae7acee52ec2b74ae58a0a101256ec1f5276d2b6e10c827a95b3535c02d8b40958722bc84f46218c4234ca4f2c9e51365227600d82b5113a120255fc29705692af63908f5b0e3124f68cc893c9577333446b4a4589ba09c413b911e912709dc842909b11264222398ccb505de1cc232ec65d211d269683a89a52025128e4cf89bb04d209dc251493d927a2914250919690e7574c01a8f088947455493984a324d9002600488728c9f0024327419f8012067a0f2c00903c9216e004885a8d7f002435f4ab9801235e2376c0090dd92ace0048b0e8b4f00242d344f9801213e21aac00906a903de00480f6956300247db433b80120cea076c00901d915ee004857a8917002424540b1801202c2082c00902092a9e0048efe82c300240b040cd8012033254cc0091f9927e60048fc893ef00244fc49af80123dc24c6c00921690b7600482dc92fb002466741038012040a373c0090dcd066e004819a92eb00246744571801215c2314c0090c5117a600485e892df00247be495d80123cf24abc0091f35064e004819292130024484421580120852499c0091d81241e0048d609203002477c4173801205ca464c0091d3122260048888832b00240ca4135801204d245ac0091aa522860048ece90a300244d74521801214823ffc00912e91fee00488508f3b00244be4797801238fa3c5c0091ce11d3e0048aa68e9700244ae473d80123372383c00912dd1bee00489328da700243c546af8012255a328c0091201001e0048006891b002424641c38012070a326c0090ca118be004864c8b9b00242e6458d801216322c0c0090b0115be004856e8adb00242b644f7801213da253c009094d1226004848888f3002423c43f980120fe2105c0090415078600481e083a700240e9460585225ac22ffc78911f50f7e0048b2e878b002430243c38012354c0128f6c86870d24677433d802e4d4212ac33d0152095219ec3430ff60cf41e0c3b305320eaa1dfc1cf2bcd0ec60158a5684ab1abc12a8343005635ac52b42df91923af20f5c1e903d60b1e01589f6857b00240fa8906853f07d416341df80121cdc39f874706da3df206fd585073e0a7a03bd18303be449403b918501be42340f1c8b529e63dca06fc1e322fa037c8bc8261805608be0248d8a83c701dc8c2866503be402c89280df22f200ac2fd8c9f0f0a09ac84688cd2295077e06f88b122f1037e06f900a83a3199470741139d2e0bfa03bd00b00ee4234a9b917901bf460c0e880de80ef460c03b9125022645e40e8c2430dca44f2089c0771162449203bc21901322fa408985c903a245f403b917b27861cec01880990cc619ac334840b1532519414785e7048e076609d95d483a33d4c4114113843245e4409913d02263ac206fd12503a2037c89e41d1a016449477b88190f8e574c089c24705fd03d623595ee81bf037c805405f80565042029c00904c100e67928b2a8013014c00483ff0071014e029803900121d3c39e94b50cd9014e01c804927765672004c2df001254dc01c4009857a0f043a781d103b21d2c1df8009277603d40898e931b9a56743318dfb00be370c01a85bb0c06220c3e38f330fa6099c6eb83b10756014c38b962f0359017e089824900bd044e9dd959e81eb4eecace93bb2b3e017c00480e300620af402c80730f2e1e749dd959f0cc6092474980e300620af407a8e2111423b7207ac031057a16b4743405f8072077c0e896a9029500269dd959f007200246b493bb084a03d46d88e931afe5674331805f11061f1c089822f1ae9044e2dd82691e51017e15e86030b1216ec3658d750492360a004cd6907820f1402f8ee31d260af46c98d99001236da02fcd931afe078c3a78463057a017c6cc8db1022636dc13894da822700e42e497b71e0501562df82710bfe58f2029cdcf05de370a01cc3c3022618bc02a8053007235d46b783df03b636da1efc1df03a20f144c68d7f04d22f521e1c1130132))) (q (ReplayFast.packedGroup 6 0x25fcaea40dd841e37dc13580dd26164522182d12322d222a4758826b22920bfc099873084a319ac19d413386ae34040448d9b0b521d0416d93e112020064099865104a1031e10c81350b8a0bfc39884c101c6422c06391770cca1f248a483571b3656a4182828f1c4644ea063c0e32116031c4a69148818f038c84582b322e610c404186070a2245aca9b80c722d229a49b183f10ac6203c235935d1c1e20a461c913b22e23d848b74511a69e1144415881e818f181c04182b322e61714a9b916914d20fc42b18b7b101e2044235935d268e383c2f885892b7e17543618511018d130610c81350862171417f8731098245dc389844f26c623848a480830c0e159c2b1908b2a6e45a2260c03504320bfc398866503c61f24733908b2292130489d4713843204d401a889322d6171417f8731128e422c3eb914906ae15dc35a80250ada0b6c389866b0c71251e10c82ff0e62251c4a6c3572ef5251e10c82ff056645cc09a91492a6e45a453483f12df6203c89d935d2f2a519461c842f099645ba3e4c60704d625322f1c03d006e010c7f54135826a0bdc7a04135a03e0be480040cb8092022c03585e704263b54059813511de03ac06582a5128d002e07185c11e521f243e2800b26950c9e91884230bc60c9a4bfc78b02663a020aac159049e05524aac95514e21a4c5514967958646d413c91ac92ab2aac50e8a94918b231466f8ce309ce33c249fc47f0e0e3ed4125472d8e5a092a499cfff1fd609d47fa4649897644ba29dd1e1257a30a464f4535806a5c4a27bc1f52e0d0c8e324853b148e14d452642398646074a0cbc2390ad5018e09f814509ee006c3a2819700c62302033c06300cd222635a856d004a1d04444491b849a18741358846920737946ee40518e960142430c4d112651dfe12582a71f691d7e4ef8a2f066e0c523a0c29104b91cce015957e826b03a409a41b3aa6e5aa40d947158056288237dc40d127d1ad614996848027004caca41c98026072233cc0130e65098e0fa86bf04c5164e4818e88835b07d4a1f81ac891f1244b19848e892f125c36a451b82420af2233c12f0579112e0d18740888b478c177927c85af33ec4308a35096a467a0cac2b112aa01e430688ab1dce10a421780e100d619ac22584451a0606540e1851b292215520cac0e109a2289435d845705ae074c0ca857d0abd112e1538466888b0ac400d895500f210a4070806b055e0d644aa860d085e10a431f85cb11565a9c22b84450e964cac1d9444580a2246c1d9435985622554214807901c219a477382af0cd610bc05a95cf1e4e06740c8845703a6135443d83aa867719a431a82b1003618343ff86ab0e1a1fec4be8717055e0a9c1ac839f088a2634aea833b1b1e3acc1d4433b8c1a0ac42258017003e4d6c19d807901c111163ff87170c1a111433c8e1f08c6075c9ba8f66888b0ac400d860d0c6a1c3438b897d0ffe0d6415382af0ff611142c98a6108c6075c0e793750dce241c35a851886b31aac3fd83f91bd6124c1ac852908891bb601589bc8d0709c4945457baa6e1a0c2bd43418682235a341c2a70ee20ac412386911b2115ee2308de28adf15ec18544a380565f2a1fbc02b03490fa625386e7286e133428b81e086c7170c1fb43438562573c75f80b4863b00f49f542dd8e7e0d8c19442d786460c7407042c984be2a2c2c085a30b5204bc60f42ab99de18f20d5cda5179105fe1bb890080cf019c11e82dc80bb22c408e802b05560d0c02e87f907fa52d42cd859d02fe1c54bd093c51d5d05fe0fa8f5f035651f43af878903ea24040bf405d86860aac458811d0056017408f81212d52069c118801b0dee2884599890526c2356c3c4405d86860b2428384fd00ba243c19781f528fa139429788b1023a0d147f082d70616374a02ec4e5068614bc155811d03ea0dc41d383a51fc201741f483fba88a2f1a02ec69300b90b5e16a8dff05ad0f364bf848e85930aac1a188b1005610e4a02843312ce04bc09687170e1e1c541e6859d085a3b6c16489331da65b0c41343cd855650144b3834326b6005c1d281f5297610cc09789f90e2a1c3c38b83a7025a10e42b7814f0056006c2168edb091a39b434186e91ab62bbc2254343879a0aac458811d03ea0d0c3fc83ff07fa52d456880170b36167466281d702ca112c3af849526c2128a1a1c3cd055622c408e81f500560d0c02683fb035a06cc74f8439287e075c1d384e5084a1bb4197877f08be006c4d2899f13762884536826901c61dac23286330e1a26043348abb1a223f6c4e94465922a4e321a1c343079b07d4015811f0d690d0e155935b0b92512466286f706861c842ce8599116204740fa802b003612540b783cd084a3a7c0c68007084624140589361049636f402e8b33297e29943658c5e879b0474015801b1f5e2882155c11d021315540fa81092d5206b40d9943f02ca0f4c1d54109916207d408482ab023e0484a4585990b36098c0b1808d03ca1194125892709110aae0848dbd15b204742aa81f5005606b40d98e9f03ae1fcc75a82a71441042656c811d0aaa07d408482ab035a3a7c212877e8557042408e8555116207d4a4585990b3616747b3932b1fca1bec3a5846503a604f436b824b09120a8c1e682ab16861e0495c43cda97e299462f84350d96353c78c4109823a155445881f50056) (q (ReplayFast.packedGroup 6 0x3cb20fdc073245a087c12191e10b7601d42cb92a7006a358c92982131db2203c40c881126b24d743cd934711464abca4c9795089e57bc958860d08aa18fc3fa87fe80eb54dc217407383f601d495e8221045a01cca9b92a70fce3b64235880f0fd24d74af895ef050655cc929422d806e08b2039c05900e6088403a92bd0f36206476c822daa6e4a9a110d62b00b208b20fdc22904964ac402c821f03f60884116d0e70062038c039879b1032214c45892a68443011c16241fba562176495e891301fe2204873881704c23b6495340758bb2244c44088171db24a9c10f80750066522c03e41af91ca407a0d5c3f505ee194a0cfcc5f034609ba0bfc0431ed105a6020803f270d042e3b0875b1aad041e52284dd226a09a48aa40efa612486c88c907f081e4be2075c663261a213c6b3840700b6175c2db8f4281d33fec882911722324434884805b0bae16d4338845112ca23d205bc6d107a902ae08395f881070b5469b82d8801322c4004406d83c20d6c2b6400981d202aca6c804907e24c44a9b859b0b424e3c3e8806d034602dc0418009028e4c6a004c1a303163fbc0a381df0012018ca5c40838896140c04140b7a8e608b2041c4c303461c8c04182b1068e1de2041cec5165a29b2036c0ab2622166c9c794d901d21f4404189431d6a54dc39094390b42167402483f1016e03ac0d788ef00da218c07794d901d254dc04187210a022072075c72101d607ec98580ef89861c8c53640b7928650e418581f502fd020e3e880ab2622166c9c7859d0b6654dc07494d900920fc40c8819d086207741e28eb5021602dc041921b06024692041c16914b6020c0778b2a82d310c40ee819d133e0bdc35b81ab07a603bc536953b0b0a00ac39c848081df0c0415240b78322067421881dd078a05d49c780ef033e12840b481ab016e23720d5c1dd033a340412d8d7a82d3128425c919a816f17ec05b869702d1067e21881dd271e296c6698cc3033e143422880b725ed067e595819d033e0bc448087031222336a0cfc26b1bdd03be08d80ef2bba4654180920a8237128408d410ba622166c9c795371786267c4d2810b178a1284a57953b0356046e25c919c821700d402482210f7a1efc9ac934702362b841358a5b02163d64934411ba5fa4be49a7930881d302aca6c80e90a06155a079c56f05fd03a605593110b364e3ca9b83f1035203a42aa8e2f0462117438a40e9a9b21404a57881c816f41bc8ff92f50f92499a055c02b0156012405b81dd0c9d02de11780ab0fa252240cf854f2a6e536475a9093122a2882055d4d9016e01241f893112a6e16742d080ab045e1a44b1f86b102d652b4a13891509ea2882055c16701d203ac05583c51d663ab422340b780925bf405a80b72d2e3b5407480eb010e28ac0b5867d0789020e81491310066483c90c9207238a470490083e501e619c42eb8083041a2432077d213233a4c1483c87b506024adc08d80ef01e2362494744318f16067448443f1884a536421287f908620fc439386f9296a4444909919d260a41e479f87c50f322162218c42509961a7a1f6c09507da36f2210d219222e41f493885c10acd0fc6212872729b20ff41ff86f90ff24c342cc80150842132c1f890ad204a4844071866519220ac450343f187e210c40f18ff8886319940f190951e7e0c043df8eeb268e42f42c486c7048e43921f8d10f20ee09dc00540a19fa210b421784052e6a0fc49ee82b501425f3c2bf876d0c7902861f8882326c6006c08a87731b2e02846d0848d0c1e3f1a1f8c4f12a410c1631e871702290a968a8913104d6469207ac7cb0f1d032e2e082770bdd031e3f2867880fb031c845807d22d254dc03e80cb22d1031e804917501c601f48b480c722ee172407a9123049616ec1828df722d6159c1529149054e19a43358c2729d10c1633182a581ea448c2dd807d22d2031c8bb85c90ace4f0c8a440f580fa45a4063804f22ed031e07180310cca078c2da9123122e10c203ed00922ea16e403e80f52116038c06340f5a2ea16e41f89177201222b4407935d0fd201f42e58305008e11cc16280c7229203d48b640c784865a0c89d407d818e0a94182866307e245dc8ba912300fa422c2888ef7101e1fa4239914904ce459c28a8eb0818f0fc48bb8de1224601f418291752012422c2888ef72cfe45ac331880f0fd211cc8a4826722ce13040358eb12baa031c28ac93b0e61031e109807d211645d41f8917701d203ac156897f0752169cae780c68983448c77b880f0fd245d4804913b2df61e84af84473a01255cc6b182832be244ea03ec3f122ee40248ba807d10263ac48a4913b21220254063c0c722d90fc6182866522e90c161f8908b07de11cc182917488e70fc484584732292358c89d8f4b22e911ce1f8908b0982448c021851504d6099c8bb9167056645cc8ba8aaf102a2044758885f268e20d42c484b5018e1a3c8b68f272b9e113c28584731086152a28ac4c10a232fbc89144c1a01245d401b87e70863090c89d43f187e245d203ec07d0b8e09a43a943f1a01216e47cf4305a2ee0c148b4866504863d2c89d4305a2d2448c77b88190f8e0c12107c4fd12810376015801b0b32168c28a40cba2ee22c480491750cca448c0f1908b009203748b5824b2de601ac065916d0bf61f2464f914904ea4c2c493867722ce) (ReplayFast.packedGroup 6 0x19ac33482af054e0fcc4be8fb887e717942e48c2b2b664d6c00a824106423b821f4c31b02250f562e4948b07aa00ac2e487291862053c1a294bb11390f969e784c887ab18f401585c907aa0f9428083fc87cb172400d882307e21ca40148a2087ab17241fe802b0b9235641ea87ff02290f5641185c90056006c1f8872900520f547c288b10496007452b820e87ab00ac00d85c91f0a215441183f10e5200a46ac8c31068a227438381cf083a28841828d2e87370224b59437f9266148c13b827320cd009601280890f510d8e3788ccd0e5d0d6617c82f722690d1ea2886b31d710d0e1e794a118a10cee17290a2864f1cfc65c896f06510c56b58897485e3268442b84b3231d0b862f18e59204600c485442d78036393c2f542c5957a0eca160c46915c505563ef87f702a901d603a844485670acc2a388f7058219ac19d8359058a0b04335833b11560ac405a835905ae17b49f688a085af0b0415880b50cd60cecb1f834306b219a42bd95cf05660b5c0e1851f2a210b5e39f86291d650b0647b82c10852183431d82c11fa21ca431e85471e4e0acc22b84550ffe00ac05a819d122222841d384d52ee10b0647b854705660b04162c2d719110b0631e870d0e523e1479395cf05660b04162845905c207540e683c50a510b86793845911421f42162c6fb081a0e9c05a42c19e4e17b49f6845511421ffcb4b8dde84a3183431f82510c750ae620f84fb08450ab67578b2d2f410a9601b85bf1d4e1f3a098c13126e1099eba5896304ce09cc8694269a5ba4b6c8f792cd105a43da12dcec30f1108b64ac86d70d8108862af90f68427326c101c1e7196248720f3c27518c506f603b8a97234d05ce025814e827700ac20440818d8e0d8a00ec2ad054600742f08960803b0a8c1238243010200742e48fcb0405007600e82470405007615180812baa091c5b6876f02760e8c38b870d0ffe0f5c0f38fb5002a05cc109863b0e5206f435d84cd0039084e3ff870d0e2e1a5435494688277091c7134081848e1dbc11e823f0102084c2cd860b02761c74123823f047a108c10183d71fc2087eb54842884272584109870d1c4d084e109876f03c2333419085c9064e10a4101c8b91421077e445817d869232a2089c3d31dc1020638b808101ba01c408987171c4e00ac38893c30c760ad452b862f0cb251440eb81df0f85044e38b8e27005618d42e58a7280e319a45c8406f903623ec1c68314809f01bc36b8071009e00aca0880b5154a324a027c06f0dae013c38b897080e301bc36b8073009e1c5c0388115085e54dcb54820280e352bc56e8cac80df14bc272806f295e2db4617802b009e1c5c283811480df1c5c03787d121d601c4b5488b107e23fcc85282ff10e6438a038c06f0fa243ac2db8071009e1c5c37f90e10226439433884a50056045435e85010d320fcc2ab889b000a142c1bf41138fa201bc8708071009e1c5c388897121be17dcbcc83e9092601f486b872500822242038c06f009e01c4050c02b1d5d01c638b93f30fa205b486f406f809e1c5c388806f2f3201c4388806f2f3200aca57804f0e2e0454757406f809e01bc05094af0056141c75740a180de00ac283941080df013c38b806f00e300ac08a941080df1c5c4b8822c809f013c0378b6d295e18cc31a871701021c2c0e187f5073619a472787110a5e399453d406f80de087c31986350e2e020438581c30fea0e6c727871100e20282061c8610851028633480c300e6028421a87431cc9030e33482b101865aa49bd9491027e05142ab84290f2e11dc2138d0303a5030e03e895502fa4a6c254803880e3087c31986350e2e020438581c30fea0e6c3348e4f0e2201c442d842880df0ac438b870b00de02d486f821f0c6618d404081c30fea393c388852f009e429417e8e27292229ea037c0c309ca18cc31a871701021c2c0e187f50cd21c4429786ff295e2db42a8895d0226437c872804f214a0bf4037861500ba4382027c04f08c1044e31986350e2e020438581c30fea1c44334855112ba2db4a5784e5056214bc0048f230226208430a40c3843e18cc31a871701021c2c0e187f5073619a472782b10e2201cc05080c316da1544216895d1bd60ae41108f23022610d2110c07321be439424d8afc8187087c05086330c6a1c5c040870b03861fd41cd8e4f056202d486f8aa5085a155c6f58e2701862a0210fc6330c6a1c5c040870b03861fd4727821f108201ca10fc6330c6a1c5c040870b03861fd43348e4f05621c44a5a821f045a02d4a088220845b52bc2844221a1be438487284a50a1252bc9f982e11639087e253895d058211d428441fb94aa36545464075865e0bdc23e4073a0aa4aec03a92bd0cca07ec039922d048647840f190e7043e4ac42fd87c9193e494c13a8089051e4a7412e8357107e4abc42e934e843f1e941308d771e5907ee03a92bd00e648b40fd92b1085e098412190e703c647820fdc075257a17ec0158073245a10bc332824323c214ec3e480492616494a03ac073245a01d487380e303f610b410f92532df2090c8f0421f8bce087c4c7860f00d60a3c45d95d5263a0c9c9f8863a83f701d487380e3006201cc916824323c216ec0fd92530f4a249c01592b1136a224c73092af11c235b20fdc56721cd01d6039922d0486358c8f0925300ea165c0fd929d04ce))))) (q (q (q (ReplayFast.packedGroup 6 0xc620c5c11d00560efc0c5819fabb6276c51d833713f5062e27281f12bb61c14381857910da202caa3816198e21a3c5d3410980e223ccaed80dd8dba2a1c19883371835025e032807103ea092c04b80ad0e86047c090802b056a22c40688421085607543a5406580e207d40328097ae1632a2032c06501ba025c09f8073023a231206ec065015a01c4090824b13221d0c06e813f0ac9037608f8121023a07d40158151058605842e6819b0dea28c2032c0ad021204fc0c580dd012e0b0ca2894b908461acc0328fe4812f047c090802b003601ac04b94648317042409f818b032e57520c5c11d005602b40848425027e0b0c070875e821301c409081f50056006cada88d111e6062c08488b10495042608e94652baa4d8c04584430211062e21780ad823a142465695b50159025e482851a80e300ac00d8097025e062c11e80710a35062e0908991092e52e2038c02b0036047c090890501a2025c06e829b056a541c3b58071023e125ca64856d1eae08c204bc11f024207d40158097031604fc0cf824b13221d0c223419f823a142409f81972baa067c0eb818f031a34b420e9510833f575409f81f50056006c3a586d3091223042cc85a30b4a023c27186b9286d062e04b811d03ea4edc65680ad92da01ca04bc43109ca159421884e5023a07d4b8580ad0496111427281f52e1604740158b43056a249c0cf8e8303ea0484220818b084e025a218c1f5023a00ac218813f0892092c0318197056a575422a8635291610a222ac2b50ed60ffc9e2858108a2069c23244518f1229b20cbc02b0036065a224c431027e07d408f812100561d0c1218991088f0ad406885cd0e3510c62b2824b088a01cc2188780888b0a9c59d443183ea0544741812100560ad449384310346062c34044318056006ca5f88c7084f208c21742c3823e0484015801b120a0b0c15e44218056006c33a856a883b07d4015801b0242058c4688167031a047c08e849109fe132c156887f08c63594654418b8056062c0d1874b0dae0452209cceb112e01ca207c39f22150efe3b38e8e87130e241c38a5c83cf079cb8240638056018a0a5c1dd077d04b6096814a881b16dc5504409851e2aca202c2f31ea1024e4288092804b005c01243ff874a3632085c76502150236046874087fb010c29a410583961fca066c1d70209008e0ee80cc8043008401140dd867e03721fcc19113ed0fce02c879487d3067455c4027804e26221efc3711a990f562d489ae879b0bdc8244391806e057a081c10307bd0e362588a6a8163050c058410583960412066c1cd01990da63358669094e12541b4890680db235c190806c86eb0b9417c912086d3145c26681c286c721f48f3433b99fa317a184c3d3018b031417b833a85530e444eb4269897212840c081bf098903be017807881d70e3404e827e80bb22c4158805d001208bc154836301d310b4156405d80ba0d8c154836880bb0aa4153836305620d04017805d039607540eb943f27ae522c2cd80530a6d01760178375122a1cb427e82a9054e0d8c3318309056203a40fa805d266603ac3b5873c80bb0134a45874b023e166c2ce89050892578402e8e9481d707d439684fd0f8650c40d684ef27ae04ac2aa85990b4616949ad8caf2bc103a61ba84fd05520abc1b1802f01d23b0c07780eb0be6157c73984df075e09a2075cec30ed64f14777808f0e9603ac53640ef85520d8c3318341005e155c29c846501de1084098891b109e5c6c423840f21a103a61ba872d09fa139415482af054e0d8c158802f165a0f346c289490a7225545368e9b1d2a03a4a308aa8879b245470c8493079a5324a66876b1c5e082c7da801f0a310dd61b1842d1e550aa6153872d2a5208043fc82a907f90da615887f92f421f0c9eb436387e20ac41b4814f06c61fe21b4c3f108090d8e1b182a71162092c21695d5005e38640a795b50b3e53221b1c3411d5e28842168413118a0d04ab280731d8a0ccc19b836324f62f7c742436393c6300c2368c0484830a8c120434192a21b5c1a080090e4e1fe498683f107fa0ffc2d980190de617dc27286bd191e32245d982ff026a0dc41b1847f11ae3844a128e2886c71da43ba8c95290e31121a0c5050dad00be01783d50cd6172433183090682393c31f8ec70c164d6c45880150efd0d0601783d5296a2b4c124857b07d20ac4331866b0cd21724b54935b261a005c00c8907054e091c1a0956f0616275c5708bc30776099c2d580e31dd60dd2017c3e907aa52d41b4881d054e17249ad80172ade4c44b54824704920cbc1578663061219ac33486330bd20d8c01786eb07f21c74185852f2a5229ea1b1c30906c50dd684184a9215900be01780191f1e0b6c1dd82670b560c2c7758ba317360dd42d690a686d322c41ea82a7055e0fa4158866b0cd2172430e96a926b64c4417f8015002e275c5708ba316d22f0cab7824b017a0eec0f780e32ad22e6c59e89bb0d5e1cfc7da832106d10fa61ea81f383e61724ad9866306120fcc61581c326b622c400c83e9049507ce1ea82af0cc60c24a5a83f30b9230ac0e182510cd619a431987170ff61aacb54935b2622005400c890703e61234374842283e722c4125832f2c8e0dc41588b2d085a13947c7850300c23a6c74a8761079626ec02e8809155214e443481f30af10fce2e48c2b0386) (ReplayFast.packedGroup 6 0x67e644819b19aa065c66b802b1d2a19541578c5516560e1cab688090f62255450c8a2d19a625a43b582a70dee1bbc01780ef0e8618d43198ccd1f95066e0cb8cd72a5232220cbc02b1912198c55a975d19b21af4a48876d103902b6056842c831f03bc55a8dd91d290636031843883170d6c1d54183823a02d20bdc309264505ce031944282d7056423840298b3616a4306802882cf018c219416394be3cd20b0c25d193257520a8c1732a3d04f607e8063024504c69dc8182824b2d240928b592eba2d7c098868d16c104c60928b590eda52445914125805615cc599412187460a0208fc2a912a9044e1eb82b482131cc417b837481d310147cb40dda8762caa059c22b27b902c601580b2815b0024214409780c606b2047c02b1d35020e2db87d480f3047462c4071a59248cc1f9905c80cb0bdc06282e5119d018e08f8121023a00ac031832f0692051c19f813d068a0194038852f1b92066c06880970106023ca36966900f23ec417080ad0776099c12382b50b56198c3ea40ad9cfa24a451b4097823e0484031813d00e2066c06881f50d7e0d9404b408f80c60d1408f8121027a01c40cd80d100560ad400d89051b92019408e8915012e02ac536407180ca018c09e834903ea00ac11a941b264e06c40b18071032e0a9c056808f103902b62bb863d1aca0a82038c1f500ca00ac031813d046a06c40b38163264e506c1a281470692047405681b30f9a01e40388b73026101c608e8733081601c2056c06503ea00ac031813d046a0d541a48f8f015709243c4409780ca018c09e833f028e047c09081f504c616042d4816517f20daa047c72100cb04740318147068a069c015801b023e04840588905031a07d40328071027a0854068833f2d524d6c2ce8bf9011e0ad448a8ee0811f11943994071885e0b7a032c063034e047c09080b101a201c40ef8065011e00ac00d8905068a0cfc36f839f122a390408985a90a921132038c02b0036018c0588065023e048448280d1034e1ccc7ae846480cb018c0a3811d005603a2031c0650546025c03181f500e256d412580672baa1664709407180ca025c031957d00e256d412595d5085632a204bc06300ca55f403888b1085e32a2031c0652afa01c40988065027e07d404b83dd015a018c1258a292642160401581a5024226446d780ab05e60b94924868321b102ae0158065055e04747624063812e02b403281f507ba1cdc09f957d00e20abc08e802b00c6575412180dd184626e49908581202a1e2431b8115091202aca8840dd812e019412180ad00c604fcabe82af023a07d401585a50b5218e424480530f12063c0849014815b07d403283dd0e6e55f4157811f02420474015801b29723a94a6480630486122c2338cb7120a3ae431c85fe812f04fc03283a1012e02b4060c347065502b604b802b0036047c09081f50b9a2414032813f074216040c681a3034e55f4157811d0da62304047824307b222d4513955b13be0d4403a409780ca0e84015801b023e04840fa85cd120a04fc0c681a72afa01c4157811d14225c2c04b94f70b32166c2ce96bd284e1aec1ec81e10dfa255c2934097824207d42e68065074206340d3957d0056006c12583d909121b4c183873d11821b9c9fb808f02d501c603282af023e048408e81f50056006c0548a0b0a0e17344828a1080cb019404b802b00ca02b4038829904aa0eac7258743056902b667782d7092d025e505811f024204fc28384ff032e108420d824b02f6098a038c06500e2141c35e8a75012e019403884ff0a0e0a6408f8121023a00ac00d87710ada50d405685990b46257a056c8451ba221d44c8409780ca01c428386bd023a29d432a884480e3282c0324067a8021222032c071012e0304056806500ce03740dc81252bb62e9a092c4e5023a04944b58176824b047c090802b00360cd40928905033e576c2348bce824b04fc2728121023a07d4015801b0e960af41bb8167047a2e2c261870881bb019c08e8071015a04fc2728097023e0484015801b17da2ec4198890503760af411e80dc80cf01c40328067024a1a4c63941258056047403880ad09ca019403382c3066e06ec3498a7f1309019e3478065815a1394038811d179601946538c4f197633041c5948680cb019410f8066821304840fa931b1436506cbd34067815a019c08f8121023a07d4015801b0b9a24140304067812e090c5e58065015a04fc210809700c601c498d80670f1204c2033c1f500ce122a056c06503ea4edc21680ac8183025c114811d03ea00ac084818b02c256d40a893b700e6049421a847b2bb60edc0f883191a4a31a46058d070d4a030218cc4eb18e20c6460843b798da303469081ef06334e2445b4161831605840dcd5db023a0c645ee416189ca062c08495db02c21c143819378831701c40c581b918e61a4c5d841b9831601c408e81b917da0b0e3498d348373062c038811d03ea06e427284ed276e0eda0dcc071021206ec01581b8837701940398071023e048408e802b003624143a5816727ae06ec2958bd0837705dc5f281ba831701c467c4109812e01c408f8121023a00ac00d8109047a119c482818b058610741988693077d10765f68c7f066e35521dfc9771a390cc65eb846913c10b0e5f08d39066e31ca0c5c109265a01c408e818b0586576c5ee42c3abb6)) (q (ReplayFast.packedGroup 6 0xe94390427384ea09cc88143b7a0b60ed63329058875f134443b436f8b6a00c445f43698cca1f9a198d0f503c64b6216ec99908da2a72116d1ef23da03fc8f484ab007103fe198822d001616d416e91ed20422f6c33280ff23ba36ecbd440ff801608b4853902101fe0da2116c22d06dd0e76015956486df0b748f691ef036201dc2578038845b457400582dd23da408403b822d12960da612391ac85bb0b7400490a6866300bc8f942dd87e200bc04c902117b6002c8f5803123e616d4b1141e7805626a2006d4a514c6376caa7400b80164b7c01792c9001a085495091f1034b0bdc758400b834a4194006802b001601240f3930b1bf1079e0d2906500160124015930b001a47c42e09065006a4c7c3e093a70f8a1e643de800b034a49849ae906504c24b44af793b308d60002005c00d23e243e40f3800a834b00340d24041801a00a496f8041034b0b74964404180524b7c83282a7008217ec2fe92d1073e4982020c02b00524b7c00691f10cc6327c6fc88cd04250036458824320ca4b24015804121f206940064041a46e170c208400d80ee170c8328041254220f400688bc808309249c188190f8e170c020966f23e10b768f88bef05ba3ac208ac029042a00ac6968cef02290c9e8f892df0b8243e419392610ace4192193d2df21f247c41098327246e170483280e310950c9e8f892df0b8243e401d8f73042657243d292d082e700ac0b942dd83ce06c48f882d3860201da164c0290ded0a961988bec847f2cfc59c868d014d08d68ec90dd04ee4a520f0c1e104bd086e0ff82c883e70d5c9cf83571111078610583ae83bb00a448a41d980524f1416f417180524f1205ac01b145652b457b4093854a57c202fc0290c7900de0158a06805300a4049802f085100a601b82df012619a42318029042a3a0a01bc66b087a00a610a8029055e1ddc04982b129ba0474bae805f016a00dc596866903b21534773839d02e20ebc1da90df129e32720ecc0290eee537408e855d0e16085402786330c6a0ac400d975d055e19a4666896c806f00dc0ec9664806f00a43bb94dd01263b0c158811d016a00bc02f82af0cc615341ce83b3006e43c20b8c777294a05c443d851d0afa13341e283690e760b4a01bd4e514fa43e47fa90ef006e24ba0ecc0930caa21c459640298052024c16f865508c6077410a821e80530ac400d809305be00a40ec863f0b96139410a80b528220abc2af85f30b5e20920ecc09305be195415882ad10e208543b5872d01265614158801b0052195431a86ef199a10ea0e1c5a5047e308a0cfc11d00c613da0a5c8a904361fac01d910081270edc0a5821503e6024c455842501c2065603596a68297024c0f982152f2a052a0c5c4fd28c9056e1fa8038812707cc10a809302970384243824a8127090c0f9815b293213441db8215054e19ac15781d903864fc4aea85c91ad6062c04985e727da0ac417f8bcb02960b740fa80b51616047c85040938bce4fb432a844f05620c9c11a809300c62c2ca0890a721de43cc6f690c88127179ca4c84d10caa17b4049874a82b719ac10a81f3084a038415783b709ca0ac4153824327e2065405a9529076617cc2af899d1262056a0cac215032a102c0ee821e832b19541db8ee7033e1cfc5a8821503e635ac21280e10486065422b81e10e960bfa0f0c60b0e7e090c15783b7042a2f2c0f084df10f64e3c0cb41e1842a0efa0cfc21503e6109407082a72baa19549f88243055e0edc773897303c224fc190836f032a067c98d84df17960efe46a8eb1077d0dbe20581d706de3b8473184df17960efc7708bcb1d6223521dfcfd523b90ede0f9821507e20efc32a80e1169e0eda1dfc1f307e2085407081f30c6a28946da81c283e707cc1ddc02f085d07ce0f98215124107ce15381f32f2a3d8c41f93f117cd07ce0f983bf0e4e0a9c0f982150776092a1dfc2a703e6085407083bba9320eec7b141f383e610ba1ddc4d7042a5e5432a87ff055e2b741d9418baf2a195415782a703c2062c41f43b7854e57520ecc5e7042a19a433582a703b10ed67b583af12150dd61da9464803b0ad400e882686d708540a7436796de51ec6044365842a092a1adc2152d5204221aac4b109e50d461a48340839305640e443479a363ba215ec2bd0c9247da19ac495127903d63c780f50f710cae27a894486330224184c02b29850b562c8836a8333018c3a2408d87a603f4b4683570332023407682d485e7013435342d7809a04f2161c02b0a250af625884b3224d0aa638086cb0425001600287d2853f186432c40f181e21e0a14cd0011fd2403c2a2901684db018c6fe42678d0256a44614263a04609d4836416982d2449a02dc05b0f0508f601d88e8832722840c9872084574efc111412da6f604b2110c06309b1087e0319430842b00bc3c68aec83bf0c0477541bba35e409c2d692148373018c14f413980c604e20d9c6c50c8106c60318e3c835b1764136419fa9ca1e1c1b3419b9fb21bc4585419780c6243a0c7c769184903be4cf8277137500e65e1802b1912065c66b819b1d2a195401c818f01de1bdc40e40398072066c66a819719ae0abc62a8b2b070e55b440287f1191201740fa80630aa61cb4b858fe10452334460088f32a1500e6595819719ae00ac0cd82af18aa0e1c66a80b50072067c55683b30441) (q (ReplayFast.packedGroup 6 0xac7d043c380560f0a27bc01b1f150fa601583e889e700ac3184211805608421f0c02b07c1136e00d84da89e300ac82243f980560fe2271c02b1d291376015856089b300ac4f344d780563e7226ac01b1be913460158b32853700ac14d44cd80562f7a265c02b18a513160158ec4898700ac4f644c18056265225cc02b11d912be015940e894f00ac5bc406180560182252c02b1e4912860158600893f00ac40d43e780360f9a24dc02b1271125e015967a892b00ac49b44918056254a246c02b1b29122e015864c891300acb1f448780565dc2240c02b2dad11fe0158d5e815f00ac057447d8056271223dc02b11b511de01588d888eb00ac4f0447380562772016c01b005911c601589ac88cf00ac4d9446580562702231c02b13e1118601589f288b300ac4d84457805627d222ac01b0b61114e01589cc889b00ac4c94449805626aa223c02b13a1111601589ca888700ac4e344418056292a21ec02b136910e601589c8886b00ac5074433805628fa218c02b1485109e0158a3c884b00ac4f74421805611ea20fc02b148110760158a48883700ac50044198056285a1f5c02b14450f1e01589d8877300ac4f443918056273a1b9c02b14a50cc60158996863b00ac4d342cb8056268a15ac02b149d0ac601589ea855300ac528428d805627f2143c02b13fd09be0158a0284bf00ac4db425b80562932116c02b1409006e015801a845709ac115883283fb5194bca841903f907261dc81c8843b038c22941d9845a002c02090f6835b012c09e41a58c4607420c2c1a52042092400581850359074602a8c90835b06948108243059506160d29021030a012c0d6800b0cca547c83341ad834a40840c2800b048640c42ec81ad20ba24641fb8ff4835b0b5c0c2c00b035a419c0e8905d18ee06948108369030907460d288b1204106b6017905d18ee002c0e8802f20ba069481081ad0309074600582150d8e41320d2c25b1fea00ec10e81a5005e08641bf81d120ce002c2dd81d92b920a9c1cf905e84b708740d2802b11990746015800b043a069401790670cca086409288cd06fd069682e81d1034a419a0e8d05d0086002c0e893eb206220643e382470dc6413210ec00b043240dc10e905d008606948338a9f0cca17f40af41a5842a0694826421d843a00bc833421d801640dc2fe86650432381410e8fb2845f010c241404183c6010210ec30105de01dc16b9042808300bc2dd906701c652c4017906701c600ec04c821900821094967889304b64b4a020c099043200bc10e879b11061e4c3f487890056419c071842d066208bc12582a9124e010415a927b2ba908be04c82190076091c457822f2be20a0c36f421d805e216483341d98b763ccc7948ff48083198c2c4804082db16d418e8811268e076c0b6904d20c240841f58185848640c20b6c5b51f3d0466177928081af127c06b81a9005238ba06bc02908c902ee176821c80ab1d0c00fc2a7003e015405d8371023a1074158841b078e266c08c880910d207643b58c8f192a035c0f78e091911035e37f8a148177106c6494055803e0ac420d841d078e266c1b883b30ed6076464489552822046440487b100aa04445d94055830a061a00fc41d078e00a400f8b2702da035c1ff83870be9007e00f841b083a0f1c4cd80290cc6002c02a80bb04de06c41238a9f00ee240c01987d501cf16ec073422f8052198c48b8e2101cf16d48f940bb8562106c20e83c71336046440187db10021f7c02a800b003e0264126839f1af617e413f827b0b6a039c4e494fb141208bc05d840a845f1074158841b078e266c08c88010fbe272440187db04f6275450988d30412002c13f85b50cc60a1c2ec860310f21a1c43740e7849a0ac420d841d078e266c08c88010fbe20243d1800b0132198c0f7822f017a039c2108286845f596c20d8b7516ce00a437b868f16ed04665a583c903de284a02ac00b003e026420d841d078e266c15889b5164a2b5c0f787610f4e02f44008ea10fbe0464125852d00a90466014800b0cc606c41238077006604648f980ff235a0da48f441198b763ccc1f987bf051a4d1c2e985f080ab00a4158866323ba4a8c92685fd0f920e4494c822f252d007e20d841d078e266c0148663003e1e2402a80d721be4774951924d0bfa1e1206bcadf078e00a4593811902d90156014801f0f122b7c20e83c701ae0154593811986e60ffc57c405581ae05d420e82b10052007c3c489b503de106c1e3899b164a1e9c40087df15ae02f4331800b00aa16ec2138f290f7e4d1c2f886030ba60a3202ac0290cc646ec8f980ff214e01548f440d78052007c3c4841d078e198c0b680d7237647cc07f85fd05c2057c8f440d7883a0f1c0b6800b0cc616ec2138f2900761efc08c934726d6107a00fc41d078e198c1cf801f02da002c06b825f0b76109c01d81191ee6227c20f4427801616ec33182471fea42ec210c0350fa9107e331878481af10741e3816d0836266c014866321be477495188df2531007e06b801e84bf002c33180ff048e0b848f487e723590466014800b0cc6091c83387d52471035e08e8165073e0b7c20580d701a62ff200fc02905620e7c35a825f04ba046433685a3003e107c3bb82ac883b0abc622441b8ee22b940ec440580523862106c209041a09f21fac7d900f90f1608e9642877f) (ReplayFast.packedGroup 6 0x13c82b803d209e00bc82d805d0e420ed42c7404f807a413c017905b009e002402e834100e641643328a6e809f013c01e904f009a05740cc813d035d06660ae901f1fe600ec01e904f005e371c82d85bd04460edc3e093a700ba0d0401c858b0d1a33d2027c07d009e00f4827802f20b60024475815d00e6061480f84b30b29013e7f9804f02bb00f4458904e809f01f401e904f005e416c80f81350a8a41441a69053095200e201ec03d20b60574027805e82bb057401e805f20b5057601e905b2a32006201ec03d07de0c540cc83f7203e08bc0c282750ea206641fb901f045e061413a83ef02b908be0cc83f71b8a18742b490351ae20c5a01ec24307de00f20ccc3ef007a090c03e861d209e407c0cc8dc704ea35c40c2803d051e56a41ab8e072081066603e901f17aa413a0aed04f0332057482b4199896e12ac03e819900e5057682c904f02ba01f473a82fb022206140d48a5c82bb128c0ae808924a208ba01ed02f20b2413c125803d07ee37841b4403da05e41647f9904f007a0da218bc5fd0906416218ad01f1fe6076c82742d18d8a3de44268354859f1a3c64a42c7aeba3e3214fc137053e548c622429f988a0a7ca948136853f04dc2b9829f00f2255214fcc45059e317414f8c57007213a402f8175026e0b1c2818b070fa2370404e9114853f0a7c62d8587026d0a7e09b8663053e132a167d75d026d0a7ebba8c44844b532c242950a826f316404ac2c717ea077c266402d826e197c06c823709924d8c21f8487053e0254167802d05a2089449342d188aa0b4426a41fb80c600940a7418f86622a34234846d1512077c547411b83f60aea077c0ef023646942549302823f0d2408f818e83fb0d4421741cf839e0c520c9c2ab032502ae10a80aa830713f40c1406b80d607f2182c2ab08950b6e15583be857300a41ff404f842a013a159c2ab074e1dbc9c942aba95e0062134d77f04d109b625f810882ab0e040aa41af9e6e06ba128c3e90fa1084603184f683f712ec08341ab89ba077c24d41518b4a3902076c0ed062e0a8208fd75d00310456031814e82072a6c04e8434816f123405b40c38ec21d9c6a840b794aa02dc0fd40678c3e0c8a028c75d0ccd00761dd8bb300a2030c10a801d00524c6c3a6824b02260f6410a8029280249ec39e89bf00cd030e1dd821500a2249c1518215003a030c98d810901ab500413640c38dae2f2ca00814f00c60f7c6fe8958803b0074028c21502a10076014801d00a20b6431c801906ca007402882d90b4a08543b688d704020a5c033405181fa0daa00ec2150052092c93d83b080330fac19a8507066a00bc02f83eb00a2045439f873700521ca410a801916da1d3406a84f3124e1324061401980520fac1828971066a00bc02f8051022a1ca400e85cb097a0944081874d0db2547c00a801905b6090c39b821508520f5419283ae82070a8c06ac0290d42172c39483350422035406c83af085100761f58029066a00bc02f8051022a1cfc39b8729042a092c155805f07d600a44b8874d023e040c0288115042a092c1b8801d0e7e1cdc262843b064205ea08fc215049600a41f5830512e20cd4017805f00a2045439f87370e520acc00e811f085210ec19081092b3606ac01c42b384961cfc39b82ab846e030a08ac029042a0aac3ff897080a30fac01497350e8e0854304805f0bee25c425e824b08061d6418285090db222ec1eb829702061ca419a84291f96116c4808329144e0754028410387d6017c3e881030c1a0acc9c785510229040e1f5802900be08543e88b6d0e9a0fb414a8d63066a00240d08f85015a4d8c15c810312e10fb610a892287d700a405043b9954a1b2468c439592aa2cd404e83ea866b00a41dd80a081c3108403940a9815211cc12d868f088102a605482af078102a6239825b072a0cd4220877104aa02a41dc82870eb60f2c40287f106925e641a884332c32038219ac4730d1e096a16ec0ff23d100361cf800c8597137c1d5807683df1b1c03e40838052198c6b38407010603d20efc0291bb205c43b5881c830707fc1a293b682d304741d9411786e6120423a40b783de0b2a05ac17f07fa05a2012c01f048e1f4410a81a9004a0efc1e98487295e1c52012c7d1023a009400f80b7003e0b0c1e987d10352067405a87148207228432e84d3084502d632f84f101b24d8c08183ec804b02d4217801f0586091c1e987d10352012428a8a5b004a13c439c85830e2902d600f81830141007e10a89150fa206a40ce94eb00c6007c004851504c20214205804904c202d4244931109c6167419a401f8fa206a433182470492018c0ba821502a6007c0ef817f0072203466588190fce1eac8a181172361077e25a8038803f09243e881a903be007c8fc41df8cc6091c3e881a900c60ff400f923d2316077c977401f81ae007c21780ad042a24543e881a9033a53ac15381b7295a05041fc401f8492007a015c02b05b90a9601582a4847f00ac11f401d8056007205ac02b0169029e01580a68a2b00ac49540db8056036a0c1c02b0305144e0158f98822700ac0894511805623fa156c02b05590c560158314873700ac1cd41fb805607ea037c02b00dd143601589e4823f00ac08f450b805619ba182c02b06090c8e01583228037006c496450980562afa280c02b0c4113fe015860489f7)))) (q (q (ReplayFast.packedGroup 6 0x2c541be83971606184c5b1403596c62b3c1b94029845a2c5c04e8a92803f0bac0c2401b842202ba008c2732151000e1578002800b0a6c36982391f69000e02a95290e860154002842f000600fc202801b031a05bc1d9801f07362c2c3a180110052198c07380ff006a01043ea90bb048e04e40a7401f8e8600fc02a801b031a0ecc3e881df0e8600a4228401b8e860154002842d085e000c0ef803f03ba1014008802928ca1cb478d801b003e010c0b3822100d204ac0a8404396160ecc07380ff0156010426790ba803f01540ef8005085a10bc3e8816700d21664988401b80aa077c002842d28ca10bc1538d0509f6007c1cd80890092006a00fc4051e3600143a18055085e00fc153801f0442081c3f08b0b0ab2076200fc74300aa077c1538005085a13ec3968349000600fc0088663020a0ecc0f28167261a01a42db85d11b3e1f5403080e3119642fc7649084800b015400f8429000a017201dc925114d007e002872d00aa077c0c5400580aa141c3a18003065e139402a81df007e0a9c00886632a5213f401d833f000a16dc15b801f047e0e1c0218831079203940544043900a20043f787df0086014c3ea8033006a0c0a029c8050fe2554418796f5062206fc5c1830d0861010e71183670d1e1404aeb8c1680771d0c02a81df007e077415395290a0e00ec0a381490282007c1858ee10f3a1afc02984ff01b6166c9ad842880771d0c02a952903be00fc01d83b32636007a01dc0630212007e15281ab0d1a2f2a002c1df011d000e001801f03be00fc0148005030a0dfc053850d071601fa002c0030076007c0ef803f00520eac1a58a6d011e359c1ab800500c6595a002c029054e077c5368d67073e06ac014817500860dc4008896b0b6e020c0028299034e40a2041c4b307f501fe57482c108e1010e80e904b208e032c7f840038006012452d801f03be00a40218a9f14d9010e0ee803f03be0a9c77083ab04a200942ed872c8077007c0ef803f03ba00a41538042800b00440148663000a00ec0f187d31dd61efc819934706ea585c83840058ce6001444185890c061b1c7f68247005d00163f687c7000a0b32021c7d114da359c1bf839f020a53343f0855b1ff641fc13b9028803f54a402a400787662c2c0c2400380aa54a402a81df005201fc00180070086020c3968a6d003e2a7a041c055085e077c05d4043805240b421481df054e004433184fb0112383c7589033048e53c424a816105fd001e014902d00aa10a40ef803f054e00443318bef1c1e359c1bf90332d220dd2001c07f00aa10a40ef80110cc6010c001800706d2247c80c85d10329001e2f1817302fd000e014815300aa077c01f82a70022198c80d85fd0106001c0c28e05014e1434315815f06f22214001825881070b846b38482800f0ecc21481910346067405a80070916247c26986888087004433180431d623bdc5198811268e1a3c788407f80aa10a401481df054e0044836902303c63fdc03f90391af6168c0d08a6d0846098c2698251030901fe1358a6c807f198c0e8876b02e200fc16496310592190c3b58171080a082c01482a70022198ca9484a7011e01843b0807f049a51ccb428af30572024405b82310b6e0dc40f983cf10021f7c14494fb051608a42ec80bd0e5a0f1c6cf81e52cad01fe06b801100521b1c3628c5f297e091c0a3930d010501ee2db8c5f1ace213c363942480230154008807b00fe06840ef802914da0cac056407f80fe10bc02a407f80f600443e881df00121384536407b82ba0044012800b0e8600a403d804914b637e42a1407b82ba0044012800b0e8600a403d92f304ea47ea03dc0110e8600a40a987d102ba018c01280b5054e06f4157807b126a487203dc00b0e86198c6fc8d7b0bf20a7c406838f1c19004602a801103be00fea948a6c8023057412480290332084c153807f21663ff401f801100f609741a58357046a36fc1778188807f0574124802900fe066415382af042600fc20280eb046a05747fe8247218601640ef81990c5a442c1f180cf216503aeae6820b2d21033e01a820901e2018c84d407f82ba09240cc824703be18b401f8175019e09dc1159209236601fc02c80e300625a22067c15d049200a412381df033218b401f8175243a4bfc9229081006a01fc02c8d3a807f05741248029054e077c33180cf04be03ac071908120561e1401f85fd20e618b481e40eb8052198c88d8ffd2166327c2fe85fb081e434a067c2af12aa07ac14f815d0492091c2028029054e01540ef832f080e084c101824d073e07841e488091002200c3d887df0fb6088c04e80eb1ffa442c86185fb00b208bca9480ce845f02742348a2d198e10dca52882f0a5e1e6c2ee8186845740ac13b8ffc84471114a7d8418833300a43a1840682bb01540ef872d00ba10bc05dc4fd29e1013e0928b1b08d610f201fc5c1047900f6180807c805f013c0cc803f02ba407c01e904f005e416c82c856903c63fca027c03d209e00bc027807d1e0a066401f815d203e00f4827802f20b6416433282230bf64144b2882612082371c05d422382ba407c01e904f005e416c82c86650b6a189c44787c7048900fe1118ff303320fd40ae901f007e043401e904f005e416c2e09035009e04d4782822a8447057480f803d209e00bc82d90350bfa416433287848333) (q (ReplayFast.packedGroup 6 0x1d7435e8c4b0796200c3ed827b033e040a00dc0a30d7a006c151899a80370a4414182a3003609242c681410292051c06681d505ce00140158009016a02240c280770f76489c17691ac81132a141bd838706ee3072015c11b000a0dfc98687bb115e259a00dc2a30506046c002824b005e075400d8197150a4a8c015819d0349006e0238089003500ae002800b2456437c015809d172d037e79883cd1e7503761e980268023046c139801104f247f2069c1710522260c2c640b982360b748778277259502c604386ac81470284bae8c928117046c002840700be03d2042c2f70231020603d87c313f101d677982de80cb019462f406d86b200f48f3405f82e20a0c2ec8790804f092c002c075033a017c1238075004e0a3c045817127e6028c41f8004804f091c1218075033a15cc040806d0f12359c0428171052a101c01380b1297e0b4426d82ba816301d428180b0810b02c403a8503010902c61638074814701d414781710ef608149f9835f020a099439e408b80ea0a3c04593f302e1022e03a819d06ae1024b484085a7ba01d2008c01121dd01d6042808b01460a3c12381712baa10241ab80750e8e532203ac0850116028c147817108120d5c1ba95d5048e48c40ea83a30742041412183710bce020403681f726c21acca39859b02f609b40d780e307ce135c03a40a3810a0064040806d03564d8c12195d5080e059412a80a281170064040808b051e05c40ff828f02e2020412180190426091c38083dd0eea028e3638188810b021406f81aa810b021400c80810117090c3c4408580da06ac1568afb1c72117c22e865b1b46091c08980d30e8e13bc214804d0b25001614780df06be04140b8811303220f6400281f680eb156c03a4081848e090c04081b104510206123824300da02040b88223040e08ec14787d1034606a4450807b0202037439a814f0012046c03d861b0b9e58a40514081848e06c43e18243048e06c403d83d707b2021c151808103a60c7c18385708103091c0d8943e80f704240ea406d8486091c036808b016201141148081041601ec0ea408180da022c05880450fa202140a7407b811602c4022848911d60094074406d8f4a046c0368165065e05c430b820b0446101c363807b0f12075403282f701fa308cb5780810cf602e4031874b07660e540ce874f1dbe23f205cc769078101b608d87a5080e01ec0b2832f0f120f641518d6703aa019407e806d038618440bf80b9089e213ca6b9357081902060b2832f0f120754036806480f7046c3d28407020e059417c832f261a020403d83f1029d05961238c5e823700640ce805e81034c343d28a650576046c04040e982120b642a4869c81bb075403681088167458c8ad91390dca401a042c009010a06a40d8808703aa008c08493ab01471b6c01c4023810e06c400481f9010a06a402393390b3a028c74b8b6d03aa0844059821f0116008c5ff86db036e037455b40a39fc25902042c1f903aa06c40438a390e6e1cd411480472672090c151859d01d2094c4808f01010a238a043c08707421f42043c345010e059469e873506da022405180470421028e04381651a7a1cd41b681730451021e1a2823f06120c6404380a2847f0d1411f8497008e1244051c0a306d908fe1a2822881471cd4051422985fe0752113cac908da01fa10bc65709ce00e20efc0170d7107260f481c883ab077cbae8bcb033a2f340e6c68d007105fe14b817e83731c6456a86da833b1db4bae94911f19064e034809d01ad00b638f866511f10086180918c802f0aac01683a70ede0acc36a82310a4223240108017011606e2016c0ed005a52bc0d540ed9ab60b6c9c8402d805a05c432f8229082a5db40f583e5022a03b404b85071bd61d3c0cb40ed82e23bcc12181eb295e018c0ce402d82e2197c010802d04c205c406c82ab0326173c0e68243008e065477982172acd00b60b880d90326073432f8261044e08fc21781d501da00b20eac1cd03aa03644fc858d124e541a11fc227060a52bc11f88eb0616077a11fc305295e0aac3908025033b04240ef406189c60674030423d8116006a0cec693033906960d28c9484730a0c0b8402b80562a6a027c4010879000e001804e80cf000c03340c38006030a016c003005900ae001802a81bb000c06e41138006044a11ac003058504960018124845f000c1a1410b8006042a037c00300dd08b600186de8457000c399422980061bea111c0030a1104ee001813a8443000c1e1420b80060ec2104c0031071081e00184f28407000c1f041f3800650ea0f5c00309e1078600184d08173000c05c40a1800602820efc00309890776001875483b3000c6e041bd800612820d5c0030e29067600187788333000c24f41958006121a0c8c0030539062e00192c28313000c1ce417f800619820b8c0030e9905be001877c82cf000c2314161800631020afc0031a2505760018d4082a3000c56241398006107a095c003083903c6001841a81d7000c54740e780063202072c00318f5036e0018b8681af000c15a40cf80060ac2065c003055102ee0018b70815f000c6a340ad8006299a055c00314f102a6001898a814f000c4c3409180063542041c003158101fe0018acc80d3000c565405d800630d202ac0031905014e0018c428087000c5c440418006355a01fc38914ba) (ReplayFast.packedGroup 6 0x15e08d824901dd014e029850703fe1dbc27e83451c4e01d427e805300ba141c1a2805700a2389c10d81ff00ee008c00284e51162016c09f8a9929ee03042cc859d041e00e4214845b110e1cac23684c280b7046c4588e2b03aa1264b20805a80af014c28381ff0ede13f4713805700eb01d424c808080eb07540118005067a04fc060955509f201e202bc1ff0046015c151807a80af015c24c9641023622c471581d50046016e3e8807500b50176029876f09fa008c08d805d03fe141c01c81d505020f4c151812d0442086c03c88b100f606e4387879680f7073c54c4079823601ec0d8806480bb0224028805300ee13942838281007207541b8853f022201e402e80db28a602ea03cc0d728a6059a02ec1ed013a02f40c387ad0f5e0554433975502c1014e03b802309ca141c0ee805d00f201fc065803900a602741c0816a80f301dc283805d00f211b41b98457084e0e040ac87b303a901e62b9802300f101762b9802309ca017404781bd08da1a3418e408f8c4611b41c284250d1a118202ec0390a7a023c02e868d01ad017632b88670f5e07b404e949500b9023e346806880f3089c0f340778a062874044807902b20e04151802303aa023c5c2847f00ee12bc6998155022234fa047c1d50d2600e203ccc33068a256c03c8cf28113008c4aa407d8c960ef43ab86e1018e554a03cc503039a2874678407783d2141c22040558492025c0118171001e287408e802302e2001402a8ef303550156124852f00ee0934031805480ef008c00b84e503b2062ca228371032d015600b80230a5e0154124821903ea065c03c933306e2042c13e87dd100e0f2caa3851108810156011824909ca065c1b894450129008e151802300aa046c03b878903f2018c07b407780aa008c124819680ab0e8402a80dd00af0a8c695405583aa0dc4011811b00aa0cec17c8063020d015608d88b11c5607541e9802302ea001402a81a700ae01d490f802f1baa01f4208874921ad01d608d82f905ca42248a3827122c9016e08d8005243e00bc5068dd480af01540d383a10932590202ac02307a6025a011c2a3004608b401340238492008a00bc22b001e005c9b1819d03550146002975e808f00e4023817109ca00140289461028e0754088807701a63bcc0474051808e05c400780550a0e014463e405582e2003c05b8055065e0a0c27283c9100a21243f880510a0e13f419f80911a86305c235822480ab141c22080518d260752023c0b7006a05c400784e50072015402d8051050e141c27e8765079e1104219880510121a8c42487b104d20a1c1e788090f62110470d818702ae043c0234051826e016c01a80b700aa00e40b8800f09ca11ac3b283cf100a202440188490f621f6c028850709fa345468486a300ae07040e28837050a060202bc6a312f225ec05b83cf10121ec4402884900ad016e01a80b700aa00e40b8800f09ca02a409580e5014e141c27e822f018602440ae88051012200c35188490f621f6c028815f017e015e5ce8269024e20dc0c381bf02ae043c02d84c680ab00e40b8800f09ca518429f80570a0e039c02a975480af1394a308763289a015643387db011e01460b880051de6093456d8926806b00e40b8800f12aa027428180b70a0e00d427e809f013613940288055008e518414f4055851a5184219405192aa026408d8249028e0754088810701a601da023c6a302560a1c23d8477294220144248127008e144c01740478f06032402b84c6806b13940c984af0a1600d42369461063900d6236826e80630a4402581451e3d00a601b8283023600140058185006a00c401487bb247100a60058037030a00d4014811f008e19940c940478d8e002a01ac2830236001487d90bb0b6a19949fd4029806e0a0c08d80051162001c1d98a77001600a487d90bb012643ba014c047076629dc005800711620754007828300a2188c0148337143a00d2028c11b000a0eb2023c3b314ee002c00381d5006e003c02a804701e2014404e80ea80a30a0c08d800500a1011e0058037001e0a0c0028337008d015602a8337143a0102028d0fb217618949fd40478b1221e43f495f1217628740c9403780a24d8c01b80470012003c2448a5b0342034432e96a680a30924023823c806f09241fb814e8037046c8b2912104ee4222007c2a3001e0a7c1c7801a801f0a7c007801b80ea3252007c08900360a0c08d8005001e00dc92080cd1c6241ea01bc00f0d8a028a007c08903a2028c35e899b006e0f4440187db041a201c44a82830236001402886470d0a1a2c06687bd0fd21914007823324890336051868b0d1e00dc0e886bd13360f4440187db011211ac00280cd049a3bcc64340cd84fe239c13e4089834a01d60ce80a08037028c35e899b09ca01d400d80891889006e0e8866500ea006c0ce8c9501461a34101408983a2028c16f819d034a32541c780cc80eb001477980890ae6028200dc00500ea0b7c77980d9003606541ae858c80eb001403a80a30d7a266c126801b124e0dc410c827d0fba201c5a58c44819b1d741e58805114a2264366408981461af4151899b0036022406681d501460b3c05186bd0546266c0e8875d06e2312c1e588010fee07541b880d3067e0e9407686b917f630b4aab8cb2811300141258371049a0224066c19d02d1022610c80a303a2))) (q (ReplayFast.packedGroup 6 0xc048a281b32341005689b914f07e60052012c2d7045100860ea801105ae00f200ad005093a40ea008c021050600540128247004e075410a8011036200b617e82d280230864008821306fe3c2c4574027805a06d400a802703aa012c17e8162804f00b40ea8025042a091c01082a3002a009caaa8c2300c616a433f956303ca0d8415082310ea22c2c038402d867e009600a8219049600140ea804b1dfa00942588750804f1d4402e4021845a0082008c0110171008600a817127e6086412580050041009617e853280430494019804e802b008407e80250636012c123802d184655540da85a506ae009c779813d002a011c0d384ad0071011e1e9804b03aa590c65f9409084610ac00786ce805b0cfc0124027846a0096025842f0042086412581c3009604f400a802524f60902012c04b0432092c0028025004e06d44b6886b1639009e10c820b0495009602586d6800707ac00140218042009c01283d3026607ac2178002804f053c012c021004a08641258005008e2c62010c027085e009c0338020804f009c1e9800f17de008601383d303aa00b410c80b50042091c02c817105061eea02cc301227d00b6180900c804f046c01680270432019c03080590ea204d417b806d000a09dc17490b880cf005c5f7402d804e00b415f8018805b053c10c824b016a009c0a98017263e1f1441d8039002e10a40f0857309ea01ac249844f005a11ba013c027007b0bdc01e405980c21e7a013c14f02363ac410c802702961f143cc8fb100ce41ac955918d05ea0b8c02c88b325c248fc6d992e680cf074433292ad231e440c10e906c80cb0bbc9454061871a076c178405d84320c4a029cd67297e101c362808a80871b1402f400185460002020c1cb03ae2a9ca024033800205c2009cb5b0d262d1a006c4670dda12e47c488f0800300041a2895b0456287414095250032086c0f081d500b60d140ff8017029e3a0c0d8955515320192000ca1d068a0004092801724f604540c19525001a05440348083008602aa006c3450002049400b814f0362004c0198041001a032a019c345024a005c0a7810d022a060c1cc85410066064c05781870f5e219c10b4033824a0d1400b814f036249ec0c180330272033c021c4eb00e60ccc0ea4013868a00040928017029e06c4a92812b0122003604e83b880030d14a92800d010e000402e80131592096c6aa8b5d0067027400b83b880270d1400981890c46005c00c841280272d6c0c183451686075402d8af5066601ba000d5250026000423695db11e100060c183450032001400b8623006611b4039924120f600041969306806711b4210400d80465494021800d002711b408b400d80465494021800d002611b422c4013801a0d1400c80170c4611b42098460801b0d1400c80230026005c31181c7049e0454297857500ce0034937401380a6060c7358b43002607c4019868d11e1004e3b1864b0f6e2194009846d09b21192029c34503fe04bc7f0927b043e0434272805314ba03e432b81ed0261010e021927b00a62d1c5ae868d16b5010e0c18345003201840218b01187a005c31184128087018403a804315ea305c609807c8087010c5ad868d168d010e00b824f00fa045402186a5158d01d603084410dda005c1c180e080c3096c6a28c19187e2d7405e81292aa6005c3f1811503922b22021d3ef2a9653b2011c02302e2549402180a28047008c0b8405d80c602c2011c05d00462e14021c1d50d262dea011c0430045017635e8a1d0145008e06d846d0045010e011805d00c211b4021406180c20752037c04b00e50186011806f04560182037c023068a389c4ad837116f6514c23680ba80470e4402e844716f60754276802308860cdc037844d02ee10e429881df08a501be27696da804711240ea812109da15cc00c847d06f6514c2268b6d074e008c124826680bb0174222406188da02b202ec1d508da1a3c06d405b809649ea001c00f0005015e2e2931e80ab141409d404b8096014616380a08097005c023c50303c1003e0078170806f05c4007813a806b0bf4598403396b607c42324031833a0f1200bc05302e2005c0238033035a012c0a2803500a200dc01885cd03ae37f2028c017006606b4023805306e2015450f4035802e00cc0d680470a06014c01a837100a201560cd82d480a305c4028806e806f09240b880370052437a019c05302e2005c02382490a0600dc27e81d51162015c02a8035007200cc3fe849300e901560ea8387031d00ce08d8005005e43ac85c80330b7a43b2023c053002e05c401b8054806705c4141805f0f7600cc0f740178a06141c02981710506046c002805b002e05bc023806303ea07541d584df0596002c1858a83030a00cc3dd88891bc9011e00b805302e2016c028850302f2011c0cc401780a605c402d80510a06005c0ea80570331016e002824b0a06141c02981710282052402d837701b2018202dc05303aa140c02b819903aa051c0b880051de60364069858d06c20c2a02bc393008d014e08d8053010e07fc02e805b00ae1e2438083db045a051c148829301e6075202bc05b0502016c02e8053010e01dc27e8023116215cc08d8aad0abe2474247815b028e015c0f984a52231016e02983a300b501d60ea832f000a042417c88b105ca02ca02ec053065e256c02dc5071039) (q (ReplayFast.packedGroup 5 0x477200bd0f5258e05b496c40158006002c16e91f302da429a009d0df00164a8c0b692968023012c2b2800d02e2092c0028237024a00440ea80130a0e2bc2009c003001a0d8a008c00d049600140b882370dae1e04493814f01aa0044022813c8023000c01791e523ce46e4852887d0b6a00ea006c345001a00dc0ce817c801b0044006811d002e0782008c00d0022018c12481d503ea07ec0098003057a00e2009c14d025e52245fc830a802310bc124800d00c604740c6824706a24c344628010801b0d140ea8015002e13942818507067e049452e801308da003200ac345002a06c42178015009a04f4124801b002a075400180ff02860d4400f8aa703ae50ac7ec401f800603fc2608a911196038c705401b802a006c16b842e803710bc00a804d0286048c23c80fb1c060a440b84015885e0054116401180060044857401580060924292869b262a091c0ea82830fa2005407f830b1f7e0e2401a8b0b036a00ac0ce86d5281200fc5868b10802b000c3e8930d05060ecc1d486ff0696006cb4680148037000ca028dfd036a0d1c01c40159c222234b2b87bb223a3e0c8d5401180060d3c0dd4009924e008a001c1d50012005400481d50022012c00e814f0362000a008c1d50096053c0d880108007000c10c80c5010a076c06f401580060bdc61d40118432000c1ad80c503c60212007c017001d0026123821503aa000c10c82fd00120f4c00f830b0bbe06c40bd801105fa000c13b80648023171426740098012012c008842f001d004600482470b8a075400180a517de133c1a9400983aa091c00880090b8a000c18082190362595c708888d05de1b1402f91388023075417e82150b8a091c00182190022012c193801f0bbe010c4944011848e00440b8804b009a000c0a1806307660ea44e180412f0500460ea800306020864b2b8e1105de44e400d83f28007000c10c81b1002208a41a280148023000c00a81b1002200241e9814e802b008400880030012012400a813d029d005619f8011000623ac018813303d606c400481b5127a138a001c0110432000c012800303aa004410a82d704320052001c003054608641eb83d90412016c55840038006008600882d7005a075200ac2fd0672002c0f18a828007008410a8011048e05c4001804d01fa0bcc04687a90e72018c16240038042091c0b8828300060cfc10c930d042a17140ea81b50066014c02b87bd26a60054180909b234e095c8a9401584324c3410a85c500a6015c3df93470f7a1fa49a9821503aa08641808027002a095cb048fba8007008419f8021006607ac00180170a0629b2001c021000600ce1ab850e804f) (ReplayFast.packedGroup 3 0x1440008003023a06741d9800f003a00340a7800704860012003c1d5000604740ce8a590766003c00e800d029e0054022802280070064006804b0472075401b8011280204540a78003048622c41fb8a1d000a1b5478d8a2928563f64009801b15e100161fb81d511622964003800b0026007c00b8021065a105a001c00d022a5004008823903aa092c0048005041607f4578800314b250747ec400f804a140c00781e0804b00940078027033a2c9464a868d1639009e007813a804b003c02a40239d06080423c4021a5960dbc877401fa47248cc0b690ba803700a401140038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37294 : (runProg 6 (evenMask 217) (s37294,get4 s37294 0) p37294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h58 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z6731 u68 68),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4856,Z7261,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2713 49),Z6094,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R (R Z6881 u68 68) u116 116),(R u1 Z211 1)⟩,⟨(R Z1102 u24 24),Z5136,Z7576,(R Z1102 u24 24)⟩,⟨Z2096,Z5750,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6218,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4266 u86 86),(R Z6998 u116 116),(R u65 Z446 65)⟩,⟨(R u58 Z1308 58),(R Z5359 u86 86),Z7833,(R u58 Z1308 58)⟩,⟨Z2285,(R Z5820 u106 106),Z2285,Z2285⟩,⟨(R u58 Z3190 58),Z6436,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z692,Z4694,Z7124,Z692⟩,⟨Z1508,(R Z5489 u106 106),Z1508,Z1508⟩,⟨(R Z2502 u104 104),(R Z5978 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3318,Z6571,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z6753 u68 68),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z4873 u38 38) u102 102),Z7296,(R Z888 u20 20)⟩,⟨Z1815,(R Z5656 u106 106),Z1815,Z1815⟩,⟨Z2766,Z6130,Z2766,Z2766⟩⟩,⟨⟨Z268,Z3849,Z6902,Z268⟩,⟨Z1181,(R (R Z5157 u38 38) u102 102),(R Z7640 u116 116),Z1181⟩,⟨(R u58 Z2142 58),(R (R Z5769 u36 36) u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3018,Z6254,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4381 u36 36) u90 90),Z7040,(R u76 Z496 76)⟩,⟨Z1382,(R (R Z5378 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2340,(R Z5839 u106 106),Z2340,Z2340⟩,⟨(R Z3228 u122 122),Z6472,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z713,Z4763,Z7165,Z713⟩,⟨Z1529,(R (R Z5532 u36 36) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2529 113),(R Z6007 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z6611,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R Z6806 u68 68),(R u1 Z44 1)⟩,⟨Z969,Z4891,Z7390,Z969⟩,⟨Z1911,Z5705,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z6156,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3903,Z6928,(R u15 Z314 15)⟩,⟨Z1242,Z5180,Z7683,Z1242⟩,⟨Z2204,(R Z5788 u36 36),Z2204,Z2204⟩,⟨Z3080,Z6298,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z601 76),Z4494,Z7062,(R u76 Z601 76)⟩,⟨(R u84 Z1429 84),(R Z5396 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2364,Z5857,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6512,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4797 u86 86),Z7194,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6032,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R Z6663 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R Z6834 u68 68),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R Z5084 u86 86),(R Z7441 u116 116),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5725 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6192,Z2855,Z2855⟩⟩,⟨⟨Z364,Z4046,Z6972,Z364⟩,⟨Z1290,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R Z7738 u116 116),Z1290⟩,⟨Z2240,(R (R Z5804 u38 38) u102 102),Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z6340 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4574 u36 36),Z7102,(R u79 Z645 79)⟩,⟨Z1490,(R Z5416 u86 86),Z1490,Z1490⟩,⟨Z2401,Z5922,Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z6538,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4825 u90 90),Z7233,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5571 u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6064,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z6696,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z6736 u68 68),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u36 36),(R Z7269 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z5631,Z1783,Z1783⟩,⟨(R u113 Z2727 113),Z6103,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z6888,(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),Z5140,(R Z7585 u116 116),(R Z1151 u24 24)⟩,⟨Z2108,(R (R (R (R Z5754 u36 36) u38 38) u102 102) u106 106),Z2108,Z2108⟩,⟨(R u58 Z2972 58),(R Z6223 u116 116),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4286 u86 86) u106 106),Z7012,(R u65 Z452 65)⟩,⟨Z1355,(R Z5365 u86 86),(R Z7849 u116 116),Z1355⟩,⟨(R Z2289 u106 106),Z5824,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3201,Z6442,Z3201,Z3201⟩⟩,⟨⟨Z697,Z4710,Z7132,Z697⟩,⟨Z1512,Z5507,Z1512,Z1512⟩,⟨(R u49 Z2509 49),(R Z5987 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6584,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z6760 u68 68),(R u65 Z30 65)⟩,⟨Z917,Z4878,Z7322,Z917⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5662,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2775,Z6136,Z2775,Z2775⟩⟩,⟨⟨(R Z273 u38 38),Z3864,Z6907,(R Z273 u38 38)⟩,⟨(R u88 Z1216 88),(R (R Z5161 u38 38) u102 102),Z7648,(R u88 Z1216 88)⟩,⟨(R u58 Z2146 58),(R (R Z5773 u36 36) u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u127 Z3045 127),Z6260,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4418 u90 90),Z7044,(R u15 Z531 15)⟩,⟨Z1390,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1390,Z1390⟩,⟨Z2344,(R Z5843 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z6484 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,Z4767,Z7173,Z717⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5536 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6012 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z6618 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z6814 u68 68),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4898,Z7412,(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1920 u102 102),(R (R Z5710 u36 36) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6163,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),Z6935,(R u79 Z328 79)⟩,⟨Z1257,Z5189,(R Z7694 u116 116),Z1257⟩,⟨Z2215,(R (R Z5792 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u58 Z3087 58),Z6310,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u76 Z610 76),Z4510,Z7070,(R u76 Z610 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5400 u86 86) u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2372 u38 38),Z5863,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3258 127),Z6518,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4803 u36 36),Z7200,(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),Z6038,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z6668,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z6842 u68 68),(R u65 Z129 65)⟩,⟨Z1082,(R Z5102 u90 90),Z7457,Z1082⟩,⟨(R u40 Z2039 40),(R Z5732 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2889 88),Z6198,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4142,Z6978,(R u88 Z382 88)⟩,⟨Z1294,(R (R Z5336 u86 86) u90 90),Z7757,Z1294⟩,⟨Z2245,(R (R Z5808 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u63 Z3140 63),Z6404,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4594 u38 38) u102 102) u106 106),Z7108,(R u79 Z656 79)⟩,⟨Z1495,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z6547,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4834,Z7238,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2645 u116 116),Z6071,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3557,(R Z6713 u68 68),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z6742 u68 68),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4865 u36 36),(R Z7280 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5636 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6110,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z6892,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),Z5146,(R Z7627 u116 116),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z5758 u36 36) u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z2980 58),Z6228,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨Z478,(R Z4302 u86 86),Z7025,Z478⟩,⟨Z1363,(R Z5369 u86 86),Z1363,Z1363⟩,⟨Z2303,Z5831,Z2303,Z2303⟩,⟨Z3217,Z6452,Z3217,Z3217⟩⟩,⟨⟨Z705,Z4730,Z7143,Z705⟩,⟨Z1516,(R (R Z5514 u90 90) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2516 49),(R Z5992 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3328,(R Z6591 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z6768 u68 68),(R u1 Z36 1)⟩,⟨Z937,Z4882,Z7341,Z937⟩,⟨Z1871,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1871,Z1871⟩,⟨(R Z2779 u38 38),Z6146,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,Z6913,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5167,Z7662,(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u58 Z2150 58),(R Z5778 u36 36),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u127 Z3056 127),Z6274,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4434 u38 38) u102 102),Z7049,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1395,Z1395⟩,⟨Z2349,(R Z5847 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z6495,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4787 u86 86),Z7184,Z721⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5541 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z6623,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3729,(R Z6821 u68 68),(R Z87 u68 68)⟩,⟨Z1038,Z4902,Z7426,Z1038⟩,⟨(R u40 Z1978 40),(R Z5716 u36 36),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2834 127),Z6174,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,Z6942,(R u79 Z340 79)⟩,⟨Z1274,(R (R Z5313 u86 86) u90 90),(R Z7709 u116 116),Z1274⟩,⟨Z2223,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2223,Z2223⟩,⟨Z3116,Z6316,Z3116,Z3116⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4538,Z7078,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1469,(R Z5406 u86 86),Z1469,Z1469⟩,⟨Z2384,Z5869,Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R Z6523 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4812,Z7218,(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),(R Z5561 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6051,Z2594,Z2594⟩,⟨Z3506,(R Z6679 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3767,(R Z6854 u68 68),(R (R Z163 u12 12) u36 36)⟩,⟨Z1086,(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z7483 u116 116),Z1086⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5736 u106 106),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6203,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4174,Z6983,(R u1 Z414 1)⟩,⟨(R u58 Z1298 58),(R Z5341 u86 86),Z7764,(R u58 Z1298 58)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5812 u38 38) u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3154 127),Z6411,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4614 u38 38) u102 102),Z7113,(R u79 Z660 79)⟩,⟨Z1500,Z5451,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6555,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4846,(R Z7245 u116 116),(R u15 Z767 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5598 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6082,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3575,(R Z6718 u68 68),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z6748 u68 68),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z7287 u116 116),Z864⟩,⟨Z1799,Z5649,Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z6124,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3832,Z6897,Z247⟩,⟨(R u88 Z1165 88),(R (R Z5150 u36 36) u106 106),Z7635,(R u88 Z1165 88)⟩,⟨Z2138,(R Z5764 u36 36),Z2138,Z2138⟩,⟨(R u58 Z2986 58),Z6244,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4310 u86 86),Z7032,(R Z483 u12 12)⟩,⟨Z1370,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1370,Z1370⟩,⟨Z2328,Z5835,Z2328,Z2328⟩,⟨(R Z3224 u122 122),Z6459,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z709,(R Z4758 u36 36),Z7159,Z709⟩,⟨Z1520,(R (R Z5522 u36 36) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2525 113),(R Z5998 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z6596,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R Z6783 u68 68),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4886 u106 106),Z7351,(R u84 Z949 84)⟩,⟨(R Z1893 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),Z6151,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3881,Z6920,(R (R Z299 u86 86) u102 102)⟩,⟨Z1236,(R Z5174 u106 106),Z7678,Z1236⟩,⟨(R u58 Z2155 58),(R Z5783 u36 36),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3063 127),(R Z6284 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4470,Z7055,(R u79 Z556 79)⟩,⟨(R u84 Z1425 84),(R (R Z5390 u86 86) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2355,(R Z5852 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z6502,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4791 u86 86),Z7190,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5546 u36 36) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6023 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,Z6656,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R (R Z6826 u68 68) u116 116),(R u1 Z91 1)⟩,⟨Z1048,(R Z5077 u86 86),Z7435,Z1048⟩,⟨Z2019,(R (R Z5721 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6186,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4033,Z6960,(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R (R Z5327 u86 86) u90 90),Z7725,(R Z1285 u90 90)⟩,⟨Z2235,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2235,Z2235⟩,⟨(R Z3122 u116 116),Z6332,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4554 u36 36) u38 38) u102 102),Z7096,(R u15 Z621 15)⟩,⟨Z1479,(R Z5412 u86 86),Z1479,Z1479⟩,⟨(R Z2397 u106 106),Z5882,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),Z6528,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4818 u90 90),(R Z7224 u116 116),(R u79 Z749 79)⟩,⟨(R u88 Z1647 88),(R (R Z5566 u90 90) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2598 49),Z6059,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,Z6684,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3793,(R Z6872 u68 68),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1096,Z5124,Z7568,Z1096⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6212,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4258 u86 86) u90 90),(R Z6989 u116 116),(R u65 Z434 65)⟩,⟨(R u58 Z1304 58),(R (R Z5353 u36 36) u86 86),Z7792,(R u58 Z1304 58)⟩,⟨(R u76 Z2275 76),(R (R Z5816 u38 38) u102 102),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),Z6419,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z685,Z4633,Z7118,Z685⟩,⟨Z1504,(R (R Z5473 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2477,(R Z5964 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3299 127),(R Z6560 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4851,Z7253,(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),Z5607,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z6088,Z2700,Z2700⟩,⟨Z3591,(R Z6725 u68 68),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z6732 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4857,Z7263,(R u79 Z793 79)⟩,⟨(R Z1762 u106 106),(R (R Z5621 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2717 49),Z6095,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,Z6884,(R u1 Z213 1)⟩,⟨Z1129,Z5137,Z7578,Z1129⟩,⟨Z2102,Z5751,Z2102,Z2102⟩,⟨(R Z2961 u122 122),Z6219,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4267 u86 86),Z6999,(R u65 Z447 65)⟩,⟨Z1309,(R Z5361 u86 86),Z7838,Z1309⟩,⟨(R u76 Z2286 76),(R Z5821 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u58 Z3194 58),(R Z6438 u116 116),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z694,Z4698,(R Z7125 u116 116),Z694⟩,⟨Z1509,Z5497,Z1509,Z1509⟩,⟨Z2503,(R Z5982 u68 68),Z2503,Z2503⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R Z6754 u68 68),(R u65 Z26 65)⟩,⟨Z889,(R (R Z4874 u38 38) u102 102),Z7305,Z889⟩,⟨Z1817,Z5658,Z1817,Z1817⟩,⟨Z2768,Z6131,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3854,Z6904,(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5158 u38 38) u102 102) u106 106),Z7641,(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2143,(R (R Z5770 u36 36) u106 106),Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z6255,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4386 u38 38) u90 90) u102 102),Z7041,(R (R Z510 u90 90) u106 106)⟩,⟨Z1387,(R (R Z5379 u36 36) u86 86),Z1387,Z1387⟩,⟨Z2341,(R Z5840 u106 106),Z2341,Z2341⟩,⟨(R Z3229 u122 122),Z6475,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z714,Z4764,(R Z7167 u116 116),Z714⟩,⟨Z1530,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2530 113),(R Z6008 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z6612,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R Z6807 u68 68),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4892,Z7393,(R u88 (R u84 Z997 84) 88)⟩,⟨Z1912,Z5706,Z1912,Z1912⟩,⟨Z2806,(R Z6158 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),(R Z3911 u86 86),(R Z6929 u116 116),(R u15 Z315 15)⟩,⟨Z1247,Z5184,(R Z7685 u116 116),Z1247⟩,⟨Z2210,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2210,Z2210⟩,⟨(R u58 Z3082 58),Z6304,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u76 Z603 76),Z4498,Z7064,(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),(R (R Z5397 u86 86) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,Z5858,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6514,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4798 u86 86),Z7197,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6034,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3493,(R Z6664 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z6835 u68 68),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R Z5086 u86 86),Z7442,(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z5728,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6194,Z2859,Z2859⟩⟩,⟨⟨(R u40 Z366 40),(R Z4126 u86 86),Z6973,(R u40 Z366 40)⟩,⟨Z1291,(R (R Z5332 u86 86) u90 90),Z7754,Z1291⟩,⟨Z2241,(R (R Z5805 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u63 Z3137 63),Z6342,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4578 u36 36),(R Z7104 u116 116),(R u79 Z646 79)⟩,⟨Z1492,(R Z5417 u86 86),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5930,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z6539,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4829 u38 38) u102 102),Z7234,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6067,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R Z6702 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z6737 u68 68),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4861 u36 36) u106 106),Z7270,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5632 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),Z6104,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3814,Z6889,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z5141 u106 106),Z7586,(R Z1153 u24 24)⟩,⟨Z2109,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2109,Z2109⟩,⟨(R u58 Z2976 58),(R Z6224 u116 116),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z455,(R Z4290 u86 86),(R Z7013 u116 116),Z455⟩,⟨Z1356,(R (R Z5366 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3211,Z6443,Z3211,Z3211⟩⟩,⟨⟨Z702,Z4711,Z7133,Z702⟩,⟨Z1513,(R Z5509 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2510 49),(R Z5988 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6587,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z6761 u68 68) u116 116),(R u65 Z31 65)⟩,⟨Z934,Z4879,Z7332,Z934⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z5663 u36 36) u38 38) u102 102),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2776 u38 38),Z6138,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3866,Z6908,Z275⟩,⟨(R u88 Z1218 88),(R (R Z5163 u38 38) u102 102),(R Z7649 u116 116),(R u88 Z1218 88)⟩,⟨Z2147,(R Z5774 u36 36),Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6264,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4419 u90 90),Z7045,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),Z1392,Z1392⟩,⟨Z2345,(R Z5844 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z6487,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4784 u86 86),Z7175,Z718⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5537 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z6014 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z6619 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R Z6816 u68 68),(R u65 Z69 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4899,Z7419,(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z1922 u102 102),(R Z5713 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6164,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3994 u90 90),Z6936,(R u79 Z331 79)⟩,⟨Z1259,Z5190,Z7695,Z1259⟩,⟨Z2217,(R (R Z5793 u38 38) u102 102),Z2217,Z2217⟩,⟨Z3091,Z6311,Z3091,Z3091⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4518 u38 38) u102 102),Z7071,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1447,(R (R Z5401 u86 86) u106 106),Z1447,Z1447⟩,⟨(R Z2373 u38 38),Z5864,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3259 127),Z6519,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4804 u38 38) u102 102),Z7215,(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2574 113),Z6040,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3500,Z6674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R Z6845 u68 68) u116 116),(R u65 Z130 65)⟩,⟨Z1083,(R Z5103 u90 90),Z7459,Z1083⟩,⟨(R u40 Z2040 40),(R Z5733 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2900 88),Z6199,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4146,(R Z6979 u116 116),(R u88 Z393 88)⟩,⟨(R u58 Z1295 58),(R (R Z5337 u86 86) u90 90),Z7759,(R u58 Z1295 58)⟩,⟨Z2248,(R (R Z5809 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u127 Z3151 127),Z6406,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4605 u38 38) u102 102),Z7109,(R u79 Z657 79)⟩,⟨Z1496,(R Z5427 u90 90),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5955 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),Z6548,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4835,Z7239,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5581 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6072,Z2652,Z2652⟩,⟨Z3559,(R Z6714 u68 68),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z6744 u68 68),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u36 36),Z7281,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,Z5639,Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6112,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,Z6893,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z5147,Z7628,(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5759 u36 36) u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z2981 58),Z6234,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4305 u86 86),(R Z7028 u116 116),(R Z480 u12 12)⟩,⟨Z1364,(R Z5370 u86 86),Z1364,Z1364⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨Z3218,Z6454,Z3218,Z3218⟩⟩,⟨⟨Z706,Z4753,Z7146,Z706⟩,⟨Z1517,(R Z5517 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2517 49),(R Z5994 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3351,(R Z6592 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z6777 u68 68),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4883 u106 106),Z7343,(R Z940 u20 20)⟩,⟨Z1885,(R (R Z5676 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2781,Z6147,Z2781,Z2781⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3875,(R Z6914 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),Z5168,Z7673,(R u88 Z1228 88)⟩,⟨(R u58 Z2152 58),(R Z5779 u36 36),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u127 Z3057 127),Z6276,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4450,(R Z7050 u116 116),(R u79 Z550 79)⟩,⟨Z1398,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1398,Z1398⟩,⟨Z2351,(R Z5848 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6496,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R Z4788 u86 86),(R Z7185 u116 116),Z722⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,(R (R Z6019 u68 68) u116 116),Z2541,Z2541⟩,⟨Z3458,Z6624,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3730,(R Z6823 u68 68),Z88⟩,⟨Z1039,Z4903,Z7429,Z1039⟩,⟨Z2003,(R (R Z5717 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u127 Z2837 127),Z6176,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4011 u36 36),(R Z6943 u116 116),(R u79 Z341 79)⟩,⟨Z1280,(R Z5314 u86 86),Z7710,Z1280⟩,⟨Z2224,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2224,Z2224⟩,⟨(R (R Z3118 u116 116) u122 122),Z6318,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4542,(R Z7079 u116 116),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1470,(R Z5408 u86 86),Z1470,Z1470⟩,⟨Z2390,Z5870,Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R Z6524 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4815 u90 90),Z7219,(R u79 Z746 79)⟩,⟨(R u88 Z1643 88),(R Z5562 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2595 49),Z6052,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R Z6680 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3769,(R (R Z6860 u68 68) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1093,(R (R Z5108 u90 90) u106 106),Z7484,Z1093⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5737 u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6204,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,Z6984,(R u1 Z415 1)⟩,⟨(R u58 Z1301 58),(R (R (R Z5343 u38 38) u86 86) u102 102),(R Z7766 u116 116),(R u58 Z1301 58)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5813 u38 38) u102 102),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3162 127),Z6412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R (R Z4615 u38 38) u102 102),Z7114,Z669⟩,⟨Z1501,(R (R (R Z5464 u36 36) u38 38) u102 102),Z1501,Z1501⟩,⟨Z2454,(R Z5960 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z6556,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4847,Z7246,(R u15 Z768 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5601 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6083,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3578,(R Z6719 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z6749 u68 68),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R (R Z4870 u38 38) u102 102),Z7288,(R Z885 u20 20)⟩,⟨Z1812,Z5652,Z1812,Z1812⟩,⟨Z2750,Z6126,Z2750,Z2750⟩⟩,⟨⟨Z255,Z3842,(R Z6898 u116 116),Z255⟩,⟨Z1167,(R Z5153 u36 36),Z7637,Z1167⟩,⟨(R u58 Z2139 58),(R Z5765 u36 36),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z2987 58),Z6248,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z484,(R (R Z4334 u38 38) u102 102),(R Z7034 u116 116),Z484⟩,⟨Z1371,(R (R Z5374 u36 36) u86 86),Z1371,Z1371⟩,⟨Z2329,Z5836,Z2329,Z2329⟩,⟨(R Z3225 u122 122),Z6460,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z710,(R (R Z4759 u38 38) u102 102),(R Z7160 u116 116),Z710⟩,⟨Z1521,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1521,Z1521⟩,⟨(R u113 Z2526 113),(R Z5999 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6607,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R Z6787 u68 68),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z4887 u106 106),Z7356,(R u84 Z950 84)⟩,⟨(R Z1894 u38 38),(R Z5688 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6152,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3882,Z6921,Z300⟩,⟨Z1238,(R Z5175 u106 106),(R Z7679 u116 116),Z1238⟩,⟨(R u58 Z2156 58),(R Z5784 u36 36),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3068,Z6286,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R Z4474 u36 36),Z7056,(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),(R Z5393 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2358,Z5853,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6503,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4792 u86 86) u106 106),Z7191,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u36 36) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6024 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z6659,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R Z6827 u68 68),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z5078 u36 36) u86 86),Z7438,Z1063⟩,⟨Z2022,(R (R Z5722 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6188,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z4035,Z6967,Z349⟩,⟨(R Z1286 u90 90),(R (R Z5328 u86 86) u90 90),(R Z7727 u116 116),(R Z1286 u90 90)⟩,⟨Z2236,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2236,Z2236⟩,⟨(R (R Z3123 u116 116) u122 122),Z6336,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4556 u36 36) u38 38) u102 102),Z7097,(R u15 Z622 15)⟩,⟨Z1480,(R Z5413 u86 86),Z1480,Z1480⟩,⟨(R Z2398 u102 102),Z5890,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3268 63),Z6534,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4819 u90 90) u106 106),Z7225,(R u79 Z750 79)⟩,⟨(R u88 Z1650 88),(R (R Z5567 u90 90) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2609 49),Z6060,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3528,(R Z6691 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3794,(R Z6876 u68 68),Z194⟩,⟨(R Z1097 u24 24),Z5127,Z7573,(R Z1097 u24 24)⟩,⟨Z2084,Z5747,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6214,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4259 u86 86) u90 90),Z6990,(R u65 Z437 65)⟩,⟨Z1305,(R (R (R Z5354 u38 38) u86 86) u102 102),Z7804,Z1305⟩,⟨Z2276,(R Z5817 u106 106),Z2276,Z2276⟩,⟨(R u127 Z3166 127),Z6426,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z686,Z4635,Z7119,Z686⟩,⟨Z1505,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1505,Z1505⟩,⟨Z2492,(R Z5966 u68 68),Z2492,Z2492⟩,⟨(R u127 Z3300 127),Z6562,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4852 u106 106),(R Z7254 u116 116),(R u79 Z788 79)⟩,⟨Z1754,(R Z5613 u36 36),Z1754,Z1754⟩,⟨(R u49 Z2706 49),(R Z6090 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z6727 u68 68),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z6733 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4858,Z7266,(R u79 Z794 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5622 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2718 49),Z6096,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z6885,(R u65 Z221 65)⟩,⟨Z1141,(R Z5138 u36 36),Z7583,Z1141⟩,⟨Z2104,Z5752,Z2104,Z2104⟩,⟨(R u58 Z2966 58),Z6220,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4270 u86 86),Z7005,(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5363 u36 36) u86 86),(R Z7840 u116 116),Z1341⟩,⟨(R u76 Z2287 76),(R Z5822 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u58 Z3195 58),(R Z6439 u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z695,Z4706,Z7126,Z695⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨(R Z2504 u104 104),(R Z5984 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,Z6578,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z6758 u68 68),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R (R Z4875 u38 38) u102 102),Z7320,(R u84 Z906 84)⟩,⟨Z1846,Z5659,Z1846,Z1846⟩,⟨Z2771,Z6132,Z2771,Z2771⟩⟩,⟨⟨(R Z270 u38 38),Z3860,Z6905,(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5159 u38 38) u102 102),Z7646,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u58 Z2144 58),(R (R Z5771 u36 36) u106 106),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u63 Z3025 63),Z6256,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4406 u90 90),Z7042,Z512⟩,⟨Z1388,(R (R Z5380 u36 36) u86 86),Z1388,Z1388⟩,⟨Z2342,(R Z5841 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z6480,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z4765,Z7168,Z715⟩,⟨Z1536,(R Z5534 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6010 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z6615,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z6808 u68 68),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z4894,(R Z7395 u116 116),(R u84 Z998 84)⟩,⟨(R Z1918 u102 102),(R (R (R Z5708 u36 36) u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6159 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3927,Z6930,(R u15 Z317 15)⟩,⟨Z1248,Z5187,Z7691,Z1248⟩,⟨Z2212,(R (R Z5790 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u58 Z3085 58),Z6306,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u76 Z604 76),Z4502,Z7066,(R u76 Z604 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5398 u86 86) u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2369 u38 38),Z5859,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3256 127),Z6515,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4801,Z7198,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6035,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3495,Z6666,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R (R Z6836 u68 68) u116 116),(R u65 Z127 65)⟩,⟨Z1075,(R Z5087 u86 86),Z7451,Z1075⟩,⟨Z2029,Z5729,Z2029,Z2029⟩,⟨(R u40 Z2871 40),Z6195,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4134 u90 90),Z6976,(R u40 Z371 40)⟩,⟨(R u58 Z1292 58),(R (R (R Z5333 u86 86) u90 90) u106 106),Z7755,(R u58 Z1292 58)⟩,⟨Z2242,(R (R Z5806 u38 38) u102 102),Z2242,Z2242⟩,⟨(R u63 Z3138 63),Z6344,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4589 u38 38) u102 102),Z7105,(R u79 Z647 79)⟩,⟨Z1493,(R Z5420 u90 90),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5935,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z6540,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4831 u106 106),(R Z7235 u116 116),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6068,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,(R Z6703 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z6738 u68 68),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4863 u36 36),Z7278,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5634 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z6106,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z6890,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z5144,Z7593,(R Z1154 u24 24)⟩,⟨Z2121,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2121,Z2121⟩,⟨(R u58 Z2977 58),Z6226,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z459,(R Z4294 u86 86),Z7023,Z459⟩,⟨Z1361,(R Z5367 u86 86),Z1361,Z1361⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨Z3212,Z6444,Z3212,Z3212⟩⟩,⟨⟨Z703,Z4722,(R Z7134 u116 116),Z703⟩,⟨Z1514,(R Z5510 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2514 49),(R Z5990 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6588,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R Z6762 u68 68),(R u65 Z34 65)⟩,⟨Z935,Z4880,Z7338,Z935⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5668 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2777 u38 38),Z6139,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z284,Z3868,Z6911,Z284⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5164 u38 38) u102 102),Z7650,(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u58 Z2148 58),(R Z5775 u36 36),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u127 Z3050 127),Z6270,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4422,Z7047,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1393,Z1393⟩,⟨Z2347,(R Z5845 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6488,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R (R Z4785 u86 86) u90 90),Z7177,Z719⟩,⟨(R Z1549 u90 90),(R Z5538 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6015 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z6620 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R Z6818 u68 68),(R u65 Z70 65)⟩,⟨Z1023,Z4900,Z7423,Z1023⟩,⟨Z1923,(R Z5714 u36 36),Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6170,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,Z6937,(R u79 Z334 79)⟩,⟨Z1260,Z5191,Z7701,Z1260⟩,⟨Z2218,(R (R Z5794 u38 38) u102 102),Z2218,Z2218⟩,⟨Z3096,Z6312,Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4522,Z7074,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1452,(R (R Z5402 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2377,Z5867,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z6520,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4808,Z7216,(R u79 Z743 79)⟩,⟨Z1629,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6042,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3503,Z6675,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,(R Z6846 u68 68),(R Z139 u68 68)⟩,⟨Z1084,(R Z5104 u90 90),Z7477,Z1084⟩,⟨(R u40 Z2050 40),(R Z5734 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6200,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4154 u38 38) u102 102),Z6980,(R (R Z401 u68 68) u104 104)⟩,⟨Z1296,(R (R Z5339 u86 86) u90 90),Z7761,Z1296⟩,⟨Z2254,(R (R Z5810 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u127 Z3152 127),Z6408,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4606 u38 38) u102 102),Z7110,(R u79 Z658 79)⟩,⟨Z1497,(R Z5430 u90 90),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z6551,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4840 u38 38) u102 102),Z7243,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5583 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6079,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3561,(R Z6715 u68 68),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R (R Z6745 u68 68) u116 116),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4867 u36 36),(R Z7284 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,Z5641,Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6118,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z6895,(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z7630 u116 116),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R (R Z5760 u36 36) u38 38) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z2983 58),Z6236,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4306 u86 86),Z7029,(R Z481 u12 12)⟩,⟨Z1366,(R Z5371 u86 86),Z1366,Z1366⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨Z3219,Z6455,Z3219,Z3219⟩⟩,⟨⟨Z707,(R Z4754 u90 90),Z7150,Z707⟩,⟨Z1518,(R Z5520 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2518 49),(R Z5995 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z6594,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z6781 u68 68),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4884 u106 106),Z7349,(R Z941 u20 20)⟩,⟨Z1886,(R (R Z5677 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2790,Z6148,Z2790,Z2790⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3879,Z6915,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5169,Z7674,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u58 Z2153 58),(R Z5781 u36 36),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u127 Z3061 127),Z6280,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4462,Z7051,(R u79 Z551 79)⟩,⟨Z1401,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1401,Z1401⟩,⟨Z2352,(R Z5849 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6499,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R (R Z4789 u36 36) u86 86),Z7186,Z723⟩,⟨Z1553,(R (R Z5543 u36 36) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z6654,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R Z6824 u68 68),(R u1 Z89 1)⟩,⟨Z1044,(R (R Z5074 u86 86) u90 90),Z7432,Z1044⟩,⟨Z2015,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6182,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4014 u38 38) u102 102),Z6944,(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5315 u86 86),Z7718,(R Z1282 u90 90)⟩,⟨Z2225,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2225,Z2225⟩,⟨(R (R Z3119 u116 116) u122 122),Z6328,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z618,Z4550,Z7080,Z618⟩,⟨Z1471,(R Z5410 u86 86),Z1471,Z1471⟩,⟨(R (R Z2395 u102 102) u106 106),Z5871,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z6526,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4816 u36 36) u90 90),Z7222,(R u79 Z747 79)⟩,⟨Z1645,(R Z5563 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2596 49),Z6056,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,Z6682,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3773,(R Z6870 u68 68),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1094,(R Z5111 u90 90),(R Z7486 u116 116),Z1094⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5740,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u49 Z2927 49),Z6210,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4182,Z6987,(R u1 Z423 1)⟩,⟨Z1302,(R Z5348 u86 86),Z7770,Z1302⟩,⟨Z2273,(R (R Z5814 u38 38) u102 102),Z2273,Z2273⟩,⟨(R u127 Z3163 127),Z6414,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R (R Z4616 u38 38) u102 102),(R Z7115 u116 116),Z671⟩,⟨Z1502,(R Z5471 u36 36),Z1502,Z1502⟩,⟨(R u40 Z2465 40),(R Z5962 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3297 127),(R Z6558 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4848,Z7251,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5604,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6084,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3579,(R Z6720 u68 68),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z6751 u68 68),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),(R (R Z4871 u38 38) u102 102),(R Z7290 u116 116),(R Z886 u20 20)⟩,⟨Z1813,(R Z5653 u36 36),Z1813,Z1813⟩,⟨Z2753,Z6127,Z2753,Z2753⟩⟩,⟨⟨Z261,Z3847,Z6899,Z261⟩,⟨Z1168,(R Z5154 u36 36),Z7638,Z1168⟩,⟨Z2140,(R Z5766 u36 36),Z2140,Z2140⟩,⟨(R u58 Z2989 58),Z6250,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4374 u90 90),Z7037,(R Z485 u12 12)⟩,⟨Z1377,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1377,Z1377⟩,⟨Z2330,Z5837,Z2330,Z2330⟩,⟨(R Z3226 u122 122),Z6464,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z711,Z4760,Z7161,Z711⟩,⟨Z1522,(R (R Z5525 u90 90) u106 106),Z1522,Z1522⟩,⟨(R u113 Z2527 113),(R Z6000 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z6608,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R (R Z6790 u68 68) u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z4888 u106 106),Z7358,(R u84 Z951 84)⟩,⟨(R Z1896 u38 38),Z5703,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6154,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z6926,(R u15 Z308 15)⟩,⟨Z1239,(R Z5176 u106 106),Z7680,Z1239⟩,⟨Z2189,(R Z5785 u36 36),Z2189,Z2189⟩,⟨Z3071,Z6287,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4478 u38 38) u102 102),Z7057,(R u76 Z594 76)⟩,⟨Z1427,(R Z5394 u86 86),Z1427,Z1427⟩,⟨Z2360,Z5855,Z2360,Z2360⟩,⟨(R u127 Z3252 127),Z6510,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4795 u86 86),Z7192,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5548 u36 36) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6030,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3488,Z6660,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3745,(R Z6829 u68 68),(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5079 u38 38) u86 86) u102 102),Z7439,(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z5723 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6190,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z4038,(R Z6968 u116 116),Z353⟩,⟨Z1287,(R (R Z5329 u86 86) u90 90),Z7728,Z1287⟩,⟨Z2237,(R (R Z5802 u38 38) u102 102),Z2237,Z2237⟩,⟨Z3124,(R Z6338 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4558 u36 36),Z7098,(R u15 Z630 15)⟩,⟨Z1481,(R Z5414 u86 86),Z1481,Z1481⟩,⟨(R (R Z2399 u102 102) u106 106),Z5915,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),Z6535,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4822 u90 90),Z7227,(R u79 Z751 79)⟩,⟨Z1655,(R (R Z5568 u90 90) u106 106),Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z6062,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z6692 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3795,(R (R Z6878 u68 68) u116 116),(R u1 Z200 1)⟩,⟨(R Z1098 u24 24),(R Z5128 u36 36),Z7574,(R Z1098 u24 24)⟩,⟨Z2087,Z5748,Z2087,Z2087⟩,⟨(R u113 Z2955 113),Z6215,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u86 86),Z6995,(R u65 Z440 65)⟩,⟨(R u58 Z1306 58),(R (R Z5356 u86 86) u106 106),Z7813,(R u58 Z1306 58)⟩,⟨(R u76 Z2277 76),(R Z5818 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3175,Z6428,Z3175,Z3175⟩⟩,⟨⟨Z688,Z4638,Z7120,Z688⟩,⟨Z1506,(R (R Z5477 u38 38) u102 102),Z1506,Z1506⟩,⟨Z2493,(R Z5968 u68 68),Z2493,Z2493⟩,⟨Z3316,Z6563,Z3316,Z3316⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4853,Z7255,(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5615 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),(R Z6091 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R (R Z6728 u68 68) u116 116),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z6735 u68 68),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z4859 u36 36) u38 38) u102 102),Z7268,Z811⟩,⟨Z1765,(R Z5625 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,Z6886,(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R (R Z5139 u38 38) u102 102),Z7584,(R Z1150 u24 24)⟩,⟨Z2107,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2107,Z2107⟩,⟨(R u58 Z2969 58),(R Z6222 u116 116),(R u58 Z2969 58),(R u58 Z2969 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7007,(R u65 Z450 65)⟩,⟨Z1343,(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z7846 u116 116),Z1343⟩,⟨(R u76 Z2288 76),Z5823,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u58 Z3196 58),(R Z6440 u116 116),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z696,Z4709,Z7131,Z696⟩,⟨Z1511,Z5506,Z1511,Z1511⟩,⟨(R Z2505 u104 104),(R Z5986 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3322,Z6580,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z6759 u68 68),(R u65 Z29 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4876 u106 106),Z7321,(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5661,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2774 u38 38),Z6135,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,Z6906,(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5160 u38 38) u102 102),Z7647,(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2145,(R (R Z5772 u36 36) u106 106),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6258,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4410 u90 90),Z7043,(R u15 Z525 15)⟩,⟨Z1389,(R (R Z5381 u36 36) u86 86),Z1389,Z1389⟩,⟨Z2343,(R Z5842 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z6482 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,Z4766,(R Z7170 u116 116),Z716⟩,⟨Z1542,(R (R Z5535 u90 90) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2533 113),(R Z6011 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z6616,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z6810 u68 68),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4897,Z7411,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1919 u102 102),(R Z5709 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6160 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,Z6934,(R u15 Z320 15)⟩,⟨Z1254,Z5188,Z7692,Z1254⟩,⟨Z2214,(R (R Z5791 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u58 Z3086 58),Z6308,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u76 Z607 76),Z4506,Z7069,(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),(R (R Z5399 u86 86) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2370 u38 38),Z5860,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3257 127),Z6516,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4802,(R Z7199 u116 116),(R u15 Z738 15)⟩,⟨Z1606,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6036,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z6667,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z6837 u68 68),(R u65 Z128 65)⟩,⟨Z1081,Z5099,Z7455,Z1081⟩,⟨(R u40 Z2038 40),Z5730,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2881 u24 24),Z6196,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z4138,Z6977,(R Z374 u24 24)⟩,⟨Z1293,(R (R Z5334 u86 86) u90 90),(R Z7756 u116 116),Z1293⟩,⟨Z2243,(R (R Z5807 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u63 Z3139 63),Z6402,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4590 u38 38) u102 102),Z7107,(R u79 Z648 79)⟩,⟨Z1494,(R (R Z5421 u36 36) u90 90),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5947,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z6546,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4832,Z7236,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6070,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z6704 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z6740 u68 68),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4864 u36 36),Z7279,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5635 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z6108,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,Z6891,(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),Z5145,Z7621,(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z5757 u36 36) u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z2978 58),Z6227,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z477,(R Z4298 u86 86),(R Z7024 u116 116),Z477⟩,⟨Z1362,(R Z5368 u86 86),Z1362,Z1362⟩,⟨Z2302,Z5830,Z2302,Z2302⟩,⟨Z3213,Z6450,Z3213,Z3213⟩⟩,⟨⟨Z704,Z4726,Z7135,Z704⟩,⟨Z1515,(R (R Z5511 u36 36) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2515 49),(R Z5991 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z6590 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z6767 u68 68),Z35⟩,⟨Z936,Z4881,Z7339,Z936⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5671 u36 36),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2778 u38 38),Z6140,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,Z6912,(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5166,Z7655,(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2149,(R Z5777 u36 36),Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6272,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4426,Z7048,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1394,Z1394⟩,⟨Z2348,(R Z5846 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z6494,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R Z4786 u86 86),Z7183,Z720⟩,⟨(R Z1550 u86 86),(R Z5539 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),(R Z6016 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z6622,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z6819 u68 68),(R u65 Z71 65)⟩,⟨Z1025,Z4901,Z7424,Z1025⟩,⟨Z1977,(R Z5715 u36 36),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6172,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,Z6941,(R u79 Z335 79)⟩,⟨Z1273,Z5192,Z7703,Z1273⟩,⟨Z2219,(R (R Z5795 u38 38) u102 102),Z2219,Z2219⟩,⟨Z3107,Z6314,Z3107,Z3107⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4534,Z7077,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1468,(R Z5404 u86 86),Z1468,Z1468⟩,⟨Z2378,Z5868,Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z6522 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4811,Z7217,(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R (R Z5559 u90 90) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6050,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3505,(R Z6678 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3765,(R Z6850 u68 68),(R (R Z162 u12 12) u20 20)⟩,⟨Z1085,(R (R Z5105 u36 36) u90 90),Z7481,Z1085⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5735 u106 106),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2912,Z6202,Z2912,Z2912⟩⟩,⟨⟨Z406,Z4170,Z6982,Z406⟩,⟨(R u58 Z1297 58),(R Z5340 u86 86),(R Z7763 u116 116),(R u58 Z1297 58)⟩,⟨(R Z2263 u36 36),(R (R Z5811 u38 38) u102 102),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3153 127),Z6410,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4610 u38 38) u102 102),Z7112,(R u79 Z659 79)⟩,⟨Z1499,Z5442,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z6552,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4842 u106 106),Z7244,(R u15 Z766 15)⟩,⟨Z1712,(R (R Z5589 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z6080,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3566,(R Z6716 u68 68),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z6746 u68 68),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4868 u38 38) u102 102),Z7285,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,Z5648,Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6120,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3830,Z6896,Z244⟩,⟨(R u88 Z1162 88),(R Z5149 u36 36),Z7633,(R u88 Z1162 88)⟩,⟨Z2135,(R (R Z5761 u36 36) u106 106),Z2135,Z2135⟩,⟨(R u58 Z2984 58),Z6242,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4308 u86 86),(R Z7031 u116 116),(R Z482 u12 12)⟩,⟨Z1369,(R Z5372 u86 86),Z1369,Z1369⟩,⟨Z2327,Z5834,Z2327,Z2327⟩,⟨Z3223,Z6456,Z3223,Z3223⟩⟩,⟨⟨Z708,Z4757,Z7158,Z708⟩,⟨Z1519,(R Z5521 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2524 49),(R Z5996 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z6595,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z6782 u68 68),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4885 u106 106),(R Z7350 u116 116),(R u84 Z948 84)⟩,⟨(R Z1892 u38 38),(R (R Z5678 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2800 u102 102),Z6150,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3880,Z6917,(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,Z5170,Z7676,Z1235⟩,⟨Z2154,(R Z5782 u36 36),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z6282 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4466,Z7053,(R u79 Z555 79)⟩,⟨Z1407,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1407,Z1407⟩,⟨Z2354,(R Z5851 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z6500,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4790 u38 38) u86 86) u102 102),Z7189,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6022 u68 68),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3462,Z6655,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z6825 u68 68),(R u1 Z90 1)⟩,⟨Z1046,(R Z5076 u86 86),Z7434,Z1046⟩,⟨Z2016,(R (R Z5719 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6184,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,Z6959,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z5317 u36 36) u86 86),(R Z7724 u116 116),(R Z1283 u90 90)⟩,⟨Z2229,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2229,Z2229⟩,⟨(R (R Z3121 u116 116) u122 122),Z6330,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4553 u36 36) u38 38) u102 102),Z7095,(R u15 Z620 15)⟩,⟨Z1478,(R Z5411 u86 86),Z1478,Z1478⟩,⟨(R (R Z2396 u102 102) u106 106),Z5872,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z6527,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4817 u38 38) u90 90) u102 102),Z7223,(R u79 Z748 79)⟩,⟨(R u88 Z1646 88),(R Z5565 u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2597 49),Z6058,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z6683,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3774,(R (R Z6871 u68 68) u116 116),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1095,(R Z5114 u90 90),Z7567,Z1095⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5741,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u49 Z2932 49),Z6211,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,Z6988,(R u1 Z426 1)⟩,⟨(R u58 Z1303 58),(R Z5350 u86 86),(R Z7784 u116 116),(R u58 Z1303 58)⟩,⟨Z2274,(R (R Z5815 u38 38) u102 102),Z2274,Z2274⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,(R (R Z4617 u38 38) u102 102),Z7116,Z680⟩,⟨Z1503,(R Z5472 u36 36),Z1503,Z1503⟩,⟨(R u40 Z2469 40),(R Z5963 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3298 127),(R Z6559 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4850 u38 38) u102 102),Z7252,(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),Z5605,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6087,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3589,(R Z6721 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z6752 u68 68),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R (R Z4872 u38 38) u102 102),Z7295,(R Z887 u20 20)⟩,⟨Z1814,(R (R Z5654 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2757,Z6128,Z2757,Z2757⟩⟩,⟨⟨Z264,Z3848,Z6901,Z264⟩,⟨Z1171,(R Z5156 u36 36),Z7639,Z1171⟩,⟨Z2141,(R (R Z5768 u36 36) u106 106),Z2141,Z2141⟩,⟨(R u58 Z2990 58),Z6252,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4378 u90 90),Z7038,(R u76 Z486 76)⟩,⟨Z1381,(R (R Z5376 u36 36) u86 86),Z1381,Z1381⟩,⟨Z2338,(R Z5838 u106 106),Z2338,Z2338⟩,⟨Z3227,Z6471,Z3227,Z3227⟩⟩,⟨⟨Z712,(R Z4761 u106 106),Z7163,Z712⟩,⟨Z1525,(R Z5531 u90 90),Z1525,Z1525⟩,⟨(R u113 Z2528 113),(R Z6006 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6610,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z6791 u68 68),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),Z4890,(R Z7359 u116 116),(R u84 Z952 84)⟩,⟨Z1897,Z5704,Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6155,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,Z6927,(R u15 Z309 15)⟩,⟨Z1241,(R Z5177 u106 106),(R Z7682 u116 116),Z1241⟩,⟨Z2191,(R Z5786 u36 36),Z2191,Z2191⟩,⟨(R u58 Z3073 58),Z6288,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u76 Z595 76),Z4482,Z7058,(R u76 Z595 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5395 u86 86),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2361,Z5856,Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z6511,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u86 86),Z7193,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5550 u36 36) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6031,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z6662 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R Z6831 u68 68),(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R (R Z5081 u86 86) u106 106),Z7440,(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5724 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6191,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z4042,Z6971,Z354⟩,⟨Z1289,(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z7730 u116 116),Z1289⟩,⟨Z2238,(R (R Z5803 u38 38) u102 102),Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z6339 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4562 u36 36) u106 106),Z7101,(R u15 Z634 15)⟩,⟨Z1482,(R Z5415 u86 86),Z1482,Z1482⟩,⟨(R (R Z2400 u102 102) u106 106),Z5918,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6536,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4823 u90 90),Z7228,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5569 u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z6695,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3797,(R Z6879 u68 68),(R u1 Z201 1)⟩,⟨(R Z1100 u24 24),(R (R Z5129 u38 38) u102 102),(R Z7575 u116 116),(R Z1100 u24 24)⟩,⟨Z2090,Z5749,Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z6216,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4263 u86 86),Z6997,(R u65 Z441 65)⟩,⟨(R u58 Z1307 58),(R Z5358 u86 86),(R Z7815 u116 116),(R u58 Z1307 58)⟩,⟨(R u76 Z2278 76),(R Z5819 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3177,Z6430,Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4665 u106 106),Z7123,Z689⟩,⟨Z1507,(R (R Z5479 u38 38) u102 102),Z1507,Z1507⟩,⟨(R Z2501 u104 104),(R Z5970 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3317,Z6564,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4855,Z7259,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5617 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2712 49),(R Z6092 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3613,(R Z6729 u68 68),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37294 ok37294)
