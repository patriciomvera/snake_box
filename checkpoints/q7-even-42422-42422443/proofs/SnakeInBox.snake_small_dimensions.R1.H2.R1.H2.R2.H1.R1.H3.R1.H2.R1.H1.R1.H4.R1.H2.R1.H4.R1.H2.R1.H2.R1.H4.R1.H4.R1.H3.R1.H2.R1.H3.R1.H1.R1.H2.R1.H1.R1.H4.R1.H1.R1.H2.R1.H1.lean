import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 801722102901522452) (lf 57349)) (node (lf 221199) (lf 819734300642836496) (lf 120953259130968) (lf 221199)) (node (lf 15369609413) (lf 113263388508236) (lf 15369609413) (lf 15369609413)) (node (lf 1153045214564941984) (lf 1004400584578973734) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1188972292932182020) (lf 3211577) (lf 7305757421183091310630) (lf 1188972292932182020)) (node (lf 3825541129) (lf 8265105194513416765456) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140365) (lf 117659824472148) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 107758515519556) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3277149) (lf 97862441107506) (lf 18143082815497)) (node (lf 134702859460787) (lf 9150512887853136592924) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970752647314) (lf 9298086866831360507980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1098999263142862940) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 79170474893328) (lf 945859281747066940) (lf 10805747849)) (node (lf 138001260044443) (lf 1008918473160097832) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 9298276023513268551766) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389566557) (lf 6936723446222775697420) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1335431) (lf 3260685) (lf 7748479269057321205780) (lf 1335431)) (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 16107044948) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 1004403883382341674) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3227973) (lf 990883183661285414) (lf 11476770955)) (node (lf 1053937981793255562) (lf 864776894657396764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 9150512902146787754038) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1004418178912763974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3342691) (lf 7748515317645549535288) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 747672310303211528) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 11678277678) (lf 990899676335702084) (lf 10537361547)) (node (lf 139101174472891) (lf 1008923970718318632) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767885) (lf 1004413776705437704) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 8117396131735627300876) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 81369766690836) (lf 9463472261)) (node (lf 1843361) (lf 1135006071808557072) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 138555109113976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 1004411580500721714) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 3359055) (lf 8117396148228301717546) (lf 9887797112474035109892)) (node (lf 12953444497) (lf 123155772080156) (lf 12953444497) (lf 12953444497)) (node (lf 62128917192783) (lf 7896125303430559924288) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395719213236274) (lf 1004423676739420234) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190509587) (lf 3457393) (lf 990893079265935416) (lf 46731190509587)) (node (lf 66524279136297) (lf 16912449576) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 9150566958536455831630) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 7305757404690416893960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 16644595832) (lf 990900775847329862) (lf 51129237020685)) (node (lf 516151) (lf 12886376512) (lf 516151) (lf 516151)) (node (lf 139103053766861) (lf 1004411577950584844) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 882782499758440460) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 9002776811174164250662) (lf 9597689991)) (node (lf 10847144907794660253702) (lf 8855355968876922372112) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634004080183119200394) (lf 918839889180065856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 876619) (lf 1004423675531460664) (lf 876619) (lf 876619))) (node (node (lf 3154255887) (lf 3424597) (lf 990885382684606506) (lf 3154255887)) (node (lf 1378164162030886930) (lf 8264979100320919928860) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 63227623530515) (lf 1116998268757901376) (lf 63227623530515) (lf 63227623530515)) (node (lf 1675407239156768882) (lf 115455096979538) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5838659603) (lf 3219847) (lf 8117450201319434911804) (lf 5838659603)) (node (lf 1116998273120780468) (lf 1135007169977434152) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1549304248956297302) (lf 1135026961187029076) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 74773770731528) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 1008923977362178134) (lf 1098989367538286666) (lf 121506840682637)) (node (lf 17248559289) (lf 105565599039546) (lf 17248559289) (lf 17248559289)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 9003001976861882023948) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 7305739396888977145876) (lf 90119)) (node (lf 1319067) (lf 927820693310341136) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 123158993305676) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1004410480183771174) (lf 942183) (lf 942183))) (node (node (lf 9731907717) (lf 3522875) (lf 8117414160427787976742) (lf 9731907717)) (node (lf 10920940896786378440712) (lf 8265123208911926280208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167947789) (lf 138550545711188) (lf 5167947789) (lf 5167947789)) (node (lf 7584210991) (lf 107758515585092) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389073414974177288) (lf 3375457) (lf 945853784188928050) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 1008892084881096732) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610195) (lf 1080976068271833164) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302433935496) (lf 10469531676) (lf 990895278289256508) (lf 828750302433935496)) (node (lf 9224227824150619963546) (lf 113255335444520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 9150666047623862812768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 765688907835981836) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 9002857866071852417044) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 1622212) (lf 123159664394326) (lf 1622212) (lf 1622212)) (node (lf 1990819) (lf 1004411579963850794) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3162439) (lf 990883183661350950) (lf 11476885643)) (node (lf 61026049810471) (lf 1116978477548240924) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 8265123229802647207990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657969257) (lf 1004423676470984774) (lf 8657969257) (lf 8657969257))) (node (node (lf 5570453523) (lf 3260777) (lf 7453376419664914595896) (lf 5570453523)) (node (lf 135802102669479) (lf 1474600) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 981897974504915022) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393785) (lf 9002758780282980319240) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 12483584058) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 106115557138589) (lf 1080987063388209192) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555702301) (lf 74773166751752) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 7305757406889440149516) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 945837291514511380) (lf 13221601413)) (node (lf 1368227) (lf 9297996761853464100880) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 981880382318870574) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720617126) (lf 122607492726834) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093899) (lf 3178833) (lf 846770193803214890) (lf 112710479093899)) (node (lf 12886327440) (lf 783712102706954268) (lf 12886327440) (lf 12886327440)) (node (lf 53331750395921) (lf 9298077853035035983936) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843730) (lf 3424627) (lf 8117513249515194957880) (lf 1243039678521843730)) (node (lf 1405189058262908968) (lf 105565196386344) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 999917328870719638) (lf 9298167932724164952142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 846751502642413576) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 927853684363739212) (lf 1098987168514900038) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 14362771542) (lf 1564855) (lf 1564855)) (node (lf 123709890863261) (lf 122604942393356) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 8117477196528920117260) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9002812839971183280166) (lf 11208351879)) (node (lf 127005338427527) (lf 7896134284241535614992) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921925) (lf 981890283963367488) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 909830485197799484) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3178841) (lf 8117396152626348228658) (lf 9731956875)) (node (lf 133603213615283) (lf 8265006121918684200988) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020456222141603906) (lf 8855401031261475225664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 115455701016658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 3441021) (lf 7748524327043827548220) (lf 1237139)) (node (lf 32439015923739) (lf 1008908577555300392) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 1117024657037197396) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 6124985642184786214924) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 702640709391581200) (lf 1098993765584617552) (lf 121508719730837)) (node (lf 614467) (lf 123157785346106) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 81370236452884) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7231871355800711905300) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 828743701202665492) (lf 548883)) (node (lf 1826977) (lf 1116971880478474256) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 117661569302606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892581) (lf 1004418176765280294) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3375425) (lf 882796792335859750) (lf 1006739467)) (node (lf 1342130966160039946) (lf 9150593946049359642640) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 121509793849485) (lf 7084387493895012302902) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 107759119622212) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 3490145) (lf 846777890384609336) (lf 9731956877)) (node (lf 1098979476296319124) (lf 8043744272225569259548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995624981) (lf 8265105227498765598796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 630578721601978376) (lf 16712130803) (lf 16712130803))) (node (node (lf 101165808402568) (lf 1008895937198424092) (lf 9003002003250161090620) (lf 101165808402568)) (node (lf 68723839311931) (lf 1135020364117164072) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817037) (lf 630578720997998600) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719037) (lf 9002812825677532119052) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 73733) (lf 3227925) (lf 8117450179329202356244) (lf 73733)) (node (lf 6509830161) (lf 864790094165835792) (lf 6509830161) (lf 6509830161)) (node (lf 1622152) (lf 131956025983066) (lf 1622152) (lf 1622152)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3293511) (lf 9003001991155533185062) (lf 1155085)) (node (lf 11745452175) (lf 100066027552796) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 8265006138411358617658) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 3195245) (lf 891813888269008952) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 13690830888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 1135020364117213262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926621122617) (lf 801715505831755784) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8043618171440365453450) (lf 1335380) (lf 107759119564868) (lf 8043618171440365453450)) (node (lf 864795044787683484) (lf 12081020974) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725718556701) (lf 122604674154504) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 846753701665669132) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 990873288056700948) (lf 1543577607)) (node (lf 2392104) (lf 8265006115321614434320) (lf 2392104) (lf 2392104)) (node (lf 120410282221707) (lf 864791196093382710) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098150) (lf 1004410481391730744) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 112710479093893) (lf 3293521) (lf 882798992432857130) (lf 112710479093893)) (node (lf 131954281660560) (lf 98966516170780) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396644407632502292496) (lf 8265069192104676802624) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846315699) (lf 14965997648) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3309941) (lf 101162049798200) (lf 10537312403)) (node (lf 136901614297269) (lf 117659824472104) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 981902372551442516) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284664) (lf 882780299124572168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 1135019264605519939) (lf 111056580640842) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 16644472952) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008927827197264028) (lf 1004423672578670604) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105473) (lf 990868890010124300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 7453313359374526644262) (lf 13356032135)) (node (lf 1035923583015338118) (lf 9298086833846011674640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 112162266316876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498567338) (lf 103360469073980) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222795) (lf 3293529) (lf 8117414167024857743410) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 7896125283639350624284) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438020456222074355730) (lf 9150593972437638709312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028021) (lf 120952655151192) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 3383707) (lf 7748542341442337062972) (lf 12282159251)) (node (lf 103916399648939) (lf 927847081589604392) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 8855419057754612645974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 7305577262904345001996) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 7084252365015470014480) (lf 120953259130960) (lf 8117414157133615939732)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 81370236518420) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018081) (lf 9002758786880050085908) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 7231970434992514236436) (lf 1204357)) (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 138552290541646) (lf 14430101703) (lf 14430101703)) (node (lf 1876131) (lf 91266445205542) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3522881) (lf 909818389563260966) (lf 5033287691)) (node (lf 129204361715851) (lf 10469310492) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713499443340) (lf 8265006136212335362102) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 909835982755938374) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3195235) (lf 9002857885863061717048) (lf 10805715085)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 8265123241897275113548) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 666607518621007880) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 105564055535656) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 1423205656064114716) (lf 131948912214056) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725718605909) (lf 1004396184519131144) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975676) (lf 7453313345080875483148) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630618117) (lf 3227927) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 12953329821) (lf 963869285968166928) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 136354475212896) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 1098971775352168490) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 7231952432688632627242) (lf 9887580933094851559428)) (node (lf 16040452239) (lf 113260167282716) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 8265105217603160948794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 1004418179181199434) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3342701) (lf 909828286778523704) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 14630469672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 9150548944137946316878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621024345) (lf 828737104132898824) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537051025421) (lf 15033720928) (lf 1098986069003403332) (lf 33537051025421)) (node (lf 1135011022429913244) (lf 131953073193006) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 105181121531399715726917660) (lf 1004393985764278284) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105567) (lf 7453367388276404027404) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 1098959680724336660) (lf 4764852231)) (node (lf 1368103) (lf 7600977371862391160848) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 963872586918969402) (lf 129206509461643) (lf 129206509461643)) (node (lf 1621361844068098088) (lf 122607895183416) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 918820095555379338) (lf 3227987) (lf 93464394596394) (lf 918820095555379338)) (node (lf 63225878437907) (lf 1135006072613863452) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033618231379) (lf 963875879145603136) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 6980100176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12147925125) (lf 3449251) (lf 1098979471933636664) (lf 12147925125)) (node (lf 12953526453) (lf 837769590141796392) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449987498068) (lf 1135024762163740756) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056315) (lf 990866690986868744) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 1080977171206242382) (lf 945866979402203210) (lf 88521223348365)) (node (lf 12953559225) (lf 117659958689846) (lf 12953559225) (lf 12953559225)) (node (lf 1135030266232406172) (lf 1099000914021089292) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067521) (lf 990868890010189836) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061023700435124228) (lf 3277107) (lf 8117396146029278461990) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 1080943082922999824) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140421) (lf 1135019268364009548) (lf 51132727140421) (lf 51132727140421)) (node (lf 200119438671978) (lf 1004411581708681284) (lf 200119438671978) (lf 200119438671978))) (node (node (lf 13892968591) (lf 3490139) (lf 9002902918560800620594) (lf 13892968591)) (node (lf 103916265447603) (lf 7896134290838605381660) (lf 103916265447603) (lf 103916265447603)) (node (lf 133605361344659) (lf 8043708269816829296716) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863540) (lf 134148203995224) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429905047) (lf 3539327) (lf 103359999246396) (lf 14429905047)) (node (lf 138001394393259) (lf 1135012667535654952) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 9150593984532266614870) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615733) (lf 666609716570521612) (lf 8389615733) (lf 8389615733))) (node (node (lf 270359) (lf 8855139796094808195088) (lf 115455700959314) (lf 270359)) (node (lf 11953868503918561476612) (lf 123158187999296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 106390194929471083827036192) (lf 81370840555540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 7231889370199221420052) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 9002812830075578630164) (lf 90117)) (node (lf 778267) (lf 837748699420753936) (lf 1098999263142838360) (lf 778267)) (node (lf 13758931077) (lf 13690896460) (lf 13758931077) (lf 13758931077)) (node (lf 1153045214564941984) (lf 1004403883113906214) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731907719) (lf 3277113) (lf 846767994779959334) (lf 9731907719)) (node (lf 7046897705) (lf 8855401004873196158992) (lf 7046897705) (lf 7046897705)) (node (lf 5436448781) (lf 119858847760468) (lf 5436448781) (lf 5436448781)) (node (lf 7584211051) (lf 122608700489796) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361882121) (lf 3293533) (lf 990889780731052082) (lf 44531361882121)) (node (lf 134702322573461) (lf 9298086840443081441308) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929206034056095482002) (lf 963882476215369804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 1099000919389798492) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416458901) (lf 1008895936393117712) (lf 8117513251714218213436) (lf 12416458901)) (node (lf 7010609527555859234970) (lf 1080976068271767592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 8855446081551400173658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566525) (lf 747674509326467084) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1204363) (lf 3293453) (lf 846758099712180244) (lf 1204363)) (node (lf 1826959) (lf 123154966773776) (lf 1826959) (lf 1826959)) (node (lf 15503777927) (lf 16643981396) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 1004406082405629994) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3260741) (lf 91266445082662) (lf 13624254603)) (node (lf 1053944578863022218) (lf 918820090991149084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 981884780365381686) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 108858027212870) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3178857) (lf 882806687940509752) (lf 3422724115)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 9298167931624653324364) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 747672310840082440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 1474723) (lf 107759119499332) (lf 12550643867)) (node (lf 103916399665309) (lf 1080981565829988392) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725987057749) (lf 74773166686216) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 828739304229896204) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 990873288056635412) (lf 10000343173)) (node (lf 12953329809) (lf 7084369458605781860368) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 864786791604420654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 97862910869554) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474236461060) (lf 3408207) (lf 828755796904312874) (lf 9887797112474236461060)) (node (lf 16174817455) (lf 131951865233436) (lf 16174817455) (lf 16174817455)) (node (lf 53331750412305) (lf 8043699256020504772672) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 111057654505546) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 3482023) (lf 101162049732664) (lf 46731190509573)) (node (lf 66524816023593) (lf 864786790262095912) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 9298140911126400680014) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 7453331357280361742344) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569877) (lf 16912769148) (lf 108858631127110) (lf 51131384569877)) (node (lf 516143) (lf 13691682892) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 1004413776973873164) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 891789697402585100) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 6789203551122010554406) (lf 10134560903)) (node (lf 10847144912192706764806) (lf 9150503874056812068880) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058123378647646346) (lf 927847088434823232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 876587) (lf 1098979471933562936) (lf 876587) (lf 876587))) (node (node (lf 5301739535) (lf 3359063) (lf 93465468403754) (lf 5301739535)) (node (lf 102816619602099) (lf 9150422815860589019164) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026216531) (lf 1135012667535818816) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675405039932162132) (lf 122609640079442) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 5838659591) (lf 3375485) (lf 882808888037507132) (lf 5838659591)) (node (lf 1531963) (lf 864793387331960872) (lf 1531963) (lf 1531963)) (node (lf 1549304248956297300) (lf 1080987063388209236) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16980599027) (lf 990866691792273416) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 1008926174237950042) (lf 115454627168336) (lf 121508719763613)) (node (lf 9445602264933595545760) (lf 112162668904506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 1098955282677825548) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 7453313349478921994260) (lf 155655)) (node (lf 1319063) (lf 79170474672144) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 131955086458956) (lf 47834057990151) (lf 47834057990151)) (node (lf 942187) (lf 1004411579695415334) (lf 942187) (lf 942187))) (node (node (lf 1122437) (lf 3244349) (lf 846767996390572070) (lf 1122437)) (node (lf 1400875) (lf 8855419019271705673744) (lf 1400875) (lf 1400875)) (node (lf 6241755149) (lf 1008923976355545174) (lf 6241755149) (lf 6241755149)) (node (lf 7449927727) (lf 122608700555332) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389081661512728588) (lf 3408225) (lf 990889780731117618) (lf 10035389081661512728588)) (node (lf 134702859460757) (lf 1080949679992766492) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369429) (lf 1117004865827668044) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896951) (lf 6124949611188743929864) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970997764232) (lf 927831143905607708) (lf 103361073053756) (lf 87970997764232)) (node (lf 9224227823600260169882) (lf 1008919572671741992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 9298240000213807661152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 765688909446594572) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3490065) (lf 882786896194338836) (lf 1089541)) (node (lf 4362346525) (lf 783705505637187600) (lf 4362346525) (lf 4362346525)) (node (lf 13289160840) (lf 131955757547606) (lf 13289160840) (lf 13289160840)) (node (lf 8929278100447367282850) (lf 909820589593149482) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3211591) (lf 91266445148198) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1134992876326158364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 9150593966940080570422) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161873) (lf 108858631249990) (lf 7584161873) (lf 7584161873))) (node (node (lf 10134659219) (lf 3309929) (lf 891813886658396216) (lf 10134659219)) (node (lf 100617327796375) (lf 12214255656) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1008919572671791182) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295513) (lf 6936741458422261956616) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627467) (lf 12886237248) (lf 945863680867319876) (lf 12550627467)) (node (lf 139101174472885) (lf 1117015860944044072) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725987057693) (lf 122604674023432) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 7453331359479384997900) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 8117513229723985657876) (lf 13221666949)) (node (lf 1400995) (lf 7527136352371890192400) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 1116988373153251374) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 1098983324385181746) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321394720901) (lf 3211601) (lf 846770195413827626) (lf 86321394720901)) (node (lf 16107700398) (lf 837768497206870044) (lf 16107700398) (lf 16107700398)) (node (lf 62127843418129) (lf 927847081992372288) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 115455096930384) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039678052057092) (lf 3178869) (lf 945857083797553208) (lf 1243039678052057092)) (node (lf 1405189058732695592) (lf 112162266251304) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1108007568553951382) (lf 9150666037728258162766) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 8117414143935113560072) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280076) (lf 1008918477656555596) (lf 9003002008747719229510) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 14631207002) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 1004418175020449804) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 909804097522712588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 127005875298439) (lf 8265069165716397735952) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436448843) (lf 1008911881727639616) (lf 5436448843) (lf 5436448843)) (node (lf 16846250187) (lf 103359462236220) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3211609) (lf 828760194950823986) (lf 9731956871)) (node (lf 102816619585683) (lf 9150449837458353291292) (lf 102816619585683) (lf 102816619585683)) (node (lf 102157552558725185994768402) (lf 8265123235300205346880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320629) (lf 122609640210514) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237127) (lf 3506557) (lf 891816086218522684) (lf 1237127)) (node (lf 67623924949035) (lf 1116994970222805032) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 1135039055815114836) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 85771570872336) (lf 120952453791824) (lf 121508719730829)) (node (lf 680003) (lf 131953878499386) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 122605479264276) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 747678907372978196) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178761) (lf 8117396136133673811988) (lf 9518817189505810874372)) (node (lf 1269911) (lf 1134986279256391696) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 123159127523406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925349) (lf 91265841168422) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3408193) (lf 882796793409601574) (lf 2885787659)) (node (lf 1342130966965346314) (lf 9298167898639304491024) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 122608700686404) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 3514795) (lf 846777890921480248) (lf 9731956873)) (node (lf 1098981675319574676) (lf 8265105201110486532124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135158341) (lf 8855401037858544992332) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 6789068426640514777096) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165808386184) (lf 1335336) (lf 1098981670956892220) (lf 101165808386184)) (node (lf 68723570860061) (lf 117653516222504) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 1004379691844468744) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 6936804511016068513804) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 882786897804951572) (lf 4630585349)) (node (lf 6510092321) (lf 918833289694380048) (lf 6510092321) (lf 6510092321)) (node (lf 1605768) (lf 136354072559706) (lf 1605768) (lf 1605768)) (node (lf 7449944167) (lf 122606955724842) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3342663) (lf 1098969576328986662) (lf 15944059559947)) (node (lf 16040452267) (lf 102265050841116) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 981886979388637242) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255348851) (lf 111057050402890) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 3244397) (lf 909828285167910968) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 13825065000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 8043744299713359953998) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 9002812823478508863496) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 688195) (lf 1098986069003272260) (lf 1286173)) (node (lf 1135012671898730676) (lf 11677630510) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 68725718491165) (lf 1098953083654496264) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 8117414146134136815628) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 81370840498196) (lf 2617319431)) (node (lf 19596115972) (lf 8855301925681393827856) (lf 19596115972) (lf 19596115972)) (node (lf 129206375243915) (lf 100067638411318) (lf 129206375243915) (lf 129206375243915)) (node (lf 13282196226605860044840) (lf 1004411580903374904) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 702640716170477700) (lf 3342673) (lf 9002893906963499352106) (lf 702640716170477700)) (node (lf 16107700368) (lf 963869286773473308) (lf 16107700368) (lf 16107700368)) (node (lf 12396716465226540220432) (lf 8855365002464456196160) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16309182643) (lf 120952655151184) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 3342709) (lf 1098979471933505592) (lf 12147925139)) (node (lf 12953526455) (lf 119858847760424) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 1008923970718318676) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437688) (lf 909801896888844296) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914386186381) (lf 981897979403911246) (lf 990902974870585418) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 16912908412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 76972794044428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 76972793921548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 828753596270444582) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 963849490866536464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755211) (lf 963882482523619404) (lf 6241755211) (lf 6241755211)) (node (lf 8389533803) (lf 103361073111100) (lf 8389533803) (lf 8389533803))) (node (node (lf 13892706443) (lf 3342681) (lf 882803388868755506) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 9298167925027583557696) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 122610311200856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 3408255) (lf 909830484728037436) (lf 14429642899)) (node (lf 103916399648923) (lf 105558753935400) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7453151215494289850380) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 7600761199080276983824) (lf 1098999263142838352) (lf 8117414157133615939724)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 106389051217826615441096736) (lf 122605479329812) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249018049) (lf 6567806583544469602324) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7305757411287486660628) (lf 1335429)) (node (lf 1237135) (lf 112159850332176) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 14362001492) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 122606687420454) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3547567) (lf 909818391173873702) (lf 5033517067)) (node (lf 129205167022219) (lf 98966515810332) (lf 129205167022219) (lf 129205167022219)) (node (lf 120960038027404) (lf 9298023804341949300790) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911055) (lf 1004413780866187334) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3228003) (lf 7305793459875714990136) (lf 10805715081)) (node (lf 65424767508531) (lf 8855419025868775440412) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672078421) (lf 8855419052257054507084) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 10939433000) (lf 909834883848290372) (lf 3959644179)) (node (lf 1423205656265465884) (lf 136347495596072) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 51133398294557) (lf 1004410478170505224) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 828739302619283468) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 172037) (lf 3375389) (lf 909808493958610964) (lf 172037)) (node (lf 15100813469) (lf 981883684477681680) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 138553498501216) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798631) (lf 1099000916034355242) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000833945388945089052676) (lf 3260747) (lf 7453313361573549899818) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 10469670940) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255332435) (lf 111057050468426) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3285391) (lf 9002920936257845018680) (lf 14161436819)) (node (lf 1515577) (lf 15033172008) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 8117396129536604045320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888187405) (lf 16107462768) (lf 909835981749305414) (lf 18143888187405)) (node (lf 1135012671898681500) (lf 136351119769646) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 123709890977997) (lf 882782499154460684) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 882782498147827724) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 6789167522324991524902) (lf 2617434119)) (node (lf 30239724216359) (lf 7896125277042280857616) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 1008908583192756282) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 3277139) (lf 990885382684540970) (lf 918820095354028164)) (node (lf 1378133375436873746) (lf 7084369465202851627036) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 63227757764691) (lf 981890277923520576) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 14966128720) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 810733704834072708) (lf 3473785) (lf 7453367414664683094076) (lf 810733704834072708)) (node (lf 136902151184565) (lf 864791188308672552) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549291054346977364) (lf 1008926169741606996) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8389615707) (lf 74773770665992) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 119857706909780) (lf 990902974870650954) (lf 103914654638229)) (node (lf 12953559201) (lf 123157516910646) (lf 12953559201) (lf 12953559201)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 76972793987084) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1188959098322862084) (lf 3309875) (lf 828753597881057318) (lf 1188959098322862084)) (node (lf 7046766631) (lf 1116971880478834704) (lf 7046766631) (lf 7046766631)) (node (lf 5436448837) (lf 113261777944654) (lf 5436448837) (lf 5436448837)) (node (lf 200118633316428) (lf 909834883244310596) (lf 200118633316428) (lf 200118633316428))) (node (node (lf 7600842263877932630150) (lf 3178845) (lf 909824986633027634) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 8043708243428550230044) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970954113218) (lf 8265069198701746569292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 134155384815704) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659209) (lf 10939924496) (lf 990895278289190972) (lf 10134659209)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 9298167937122211463254) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615677) (lf 666609717644263436) (lf 8389615677) (lf 8389615677))) (node (node (lf 270351) (lf 9297861653864642740240) (lf 1098993765584666706) (lf 270351)) (node (lf 1459208065340948484) (lf 131954281152576) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 141302345474209) (lf 122605479460884) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482761497348356702400) (lf 765693305882492948) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 6936804515414115024916) (lf 155653)) (node (lf 188431) (lf 864770297587630096) (lf 134148204068952) (lf 188431)) (node (lf 15369543813) (lf 117661435084876) (lf 15369543813) (lf 15369543813)) (node (lf 140752589668512) (lf 1004406082137194534) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 9731907719) (lf 3359035) (lf 7748479278952925855782) (lf 9731907719)) (node (lf 7046766601) (lf 9150548910053085855760) (lf 7046766601) (lf 7046766601)) (node (lf 6241755205) (lf 123157382692948) (lf 6241755205) (lf 6241755205)) (node (lf 7584211047) (lf 945863680263340100) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035172900632860393480) (lf 3342685) (lf 97863514849330) (lf 10035172900632860393480)) (node (lf 103916265447573) (lf 963856087936303132) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076883) (lf 981896874993287244) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147495) (lf 134148204068959) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 89620666974236) (lf 945859282820808764) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 1117004865827602472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 9150593986731289870426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389369917) (lf 747674509863337996) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1335435) (lf 3326221) (lf 8117414150532183326740) (lf 1335435)) (node (lf 8191210140627507527822) (lf 131951059927056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 16912449620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 882798991828877354) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3293509) (lf 1098969576328790054) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 85767544438812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806795) (lf 1135007169977679926) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211049) (lf 122608834773062) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570207763) (lf 3211625) (lf 882806689014251576) (lf 5570207763)) (node (lf 135802102669491) (lf 9298275991627431346204) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045637) (lf 9150666036628746534988) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 8117315064743311228936) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 1474627) (lf 1098986069003206724) (lf 14698127515)) (node (lf 139100906021045) (lf 1117010363385823272) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555767837) (lf 122604673957896) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 9002839847275296391180) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 81370840432660) (lf 13221568645)) (node (lf 15100813457) (lf 9150404794865009737744) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 927837186387722286) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1004418177570586674) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3457359) (lf 9002839863767970807850) (lf 86321394720907)) (node (lf 16174669969) (lf 136349911810076) (lf 16174669969) (lf 16174669969)) (node (lf 62127843434513) (lf 8265060184905422045248) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 122609103339594) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243008891726479364) (lf 3506545) (lf 1098979471933440056) (lf 1243008891726479364)) (node (lf 1405158271937331240) (lf 100067638165544) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 135804116164759) (lf 8855446074954330406990) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 846751502105542664) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569869) (lf 105565197197376) (lf 1098987168514834502) (lf 51131384569869)) (node (lf 1581247) (lf 13825900622) (lf 1581247) (lf 1581247)) (node (lf 139103053766813) (lf 76971183169548) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 891789699013197836) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 6936777503711955402790) (lf 11208302727)) (node (lf 100617059360903) (lf 9298077826646756917264) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 105565196550208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1099000916973879352) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239495) (lf 3408215) (lf 828760193340211250) (lf 3154239495)) (node (lf 100617462112403) (lf 7600923335263932383260) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 8043744292016778559552) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675407238955417684) (lf 990907373118521426) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 5838921751) (lf 3391869) (lf 9002893916859104002108) (lf 5838921751)) (node (lf 33539064487979) (lf 918836583665713192) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 1117015860944044116) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 9003001974662858768392) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 1008926176385433690) (lf 990907372917112912) (lf 103914386137229)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 6789149498030877360148) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 828743700665794580) (lf 155659)) (node (lf 1319055) (lf 1008885487810969616) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 136353133035596) (lf 56630687883271) (lf 56630687883271)) (node (lf 942147) (lf 1004413778718703654) (lf 942147) (lf 942147))) (node (node (lf 1187977) (lf 3277117) (lf 9002857875967457067046) (lf 1187977)) (node (lf 58827831894059) (lf 9298140877041540218896) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 1008926175378800730) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728584) (lf 3440993) (lf 1098976173398753330) (lf 10035389081661512728584)) (node (lf 846777897163571348) (lf 1116978477548601372) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995625029) (lf 1135019264605585484) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 6936606350433440595976) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808402580) (lf 89620667334684) (lf 1098981670956761148) (lf 101165808402580)) (node (lf 1548349) (lf 1080977167783411752) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 801717704855011340) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3522833) (lf 7748515297854340235284) (lf 872488965)) (node (lf 6509830173) (lf 819754097892048912) (lf 6509830173) (lf 6509830173)) (node (lf 13289160840) (lf 136353804124246) (lf 13289160840) (lf 13289160840)) (node (lf 16443547845) (lf 93464864358442) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3227975) (lf 1098969576328855590) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 95667980976156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 7600923351756606799930) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 122608834904134) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403094675) (lf 3342697) (lf 891813887195267128) (lf 10403094675)) (node (lf 135801968418983) (lf 12482723880) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 1080977167783460942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295481) (lf 765686708812726280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111115) (lf 13691543628) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 139101174472861) (lf 1135030259721961512) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556749) (lf 1004423672310235144) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 846753701128798220) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3195173) (lf 945837292588253204) (lf 1105927)) (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 1135002771931168814) (lf 113813212455051) (lf 113813212455051)) (node (lf 66527500754985) (lf 1099000916571226162) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 3244369) (lf 882798990822244394) (lf 112709673787525)) (node (lf 16107552912) (lf 864790094971142172) (lf 16107552912) (lf 16107552912)) (node (lf 62128917192721) (lf 7896134310629814681664) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 122609640030288) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 3195253) (lf 9002956965054864048184) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 113261777895464) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 9298239990318203011150) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477940) (lf 846751503716155400) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86322065875085) (lf 1080976071694614604) (lf 1098987168515031110) (lf 86322065875085)) (node (lf 1581121) (lf 15033860192) (lf 1581121) (lf 1581121)) (node (lf 139103053652125) (lf 76972190007308) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 945832893065330700) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 7231952430489609371686) (lf 11208417415)) (node (lf 819750800901554310) (lf 8855364976076177129488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1080969475765698624) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 103360469008444) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3227993) (lf 9002839868166017318962) (lf 11745239183)) (node (lf 133603213631667) (lf 7600977378459460927516) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 9298140903429819285568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576181) (lf 1098993765584724050) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1499287) (lf 3539325) (lf 891816087292264508) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 1135009369000722472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 1135043453861691476) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 6936642381429482881036) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 810733704497561616) (lf 6980042832) (lf 6936696433977169445004)) (node (lf 1614019) (lf 136351925076026) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 747678907909849108) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 828743702276407316) (lf 1106053)) (node (lf 1269903) (lf 12080775184) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 122606687289382) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3440961) (lf 9002893904764476096550) (lf 5033271307)) (node (lf 102816082649227) (lf 9150666003643397701648) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027460) (lf 7600923349557583544374) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 3539297) (lf 8117414170323392626744) (lf 88520417976457)) (node (lf 1098981675520925844) (lf 8855401011470265925660) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 9150548943038434689100) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 6936642379230459625480) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 548904) (lf 891820483728162884) (lf 1269787)) (node (lf 68723839311901) (lf 119852807913512) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555816989) (lf 1004384089891045384) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 7231952416195958210572) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 9002893894868871446548) (lf 1409392645)) (node (lf 1319069) (lf 927840488949137424) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1004423674591936554) (lf 7986815079) (lf 7986815079))) (node (node (lf 15944059559941) (lf 3162443) (lf 9002812842170206535722) (lf 15944059559941)) (node (lf 11745419407) (lf 105563585773596) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 1135009369000935482) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 122609103142986) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3260781) (lf 909828285704781880) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 688168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 8265105228598277226574) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 6936804508817045258248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 14362632278) (lf 990899677141106756) (lf 15944730714125)) (node (lf 9298023808194401697948) (lf 117659421818926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105181121531399715726983244) (lf 1099000913752653832) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105591) (lf 846753702739410956) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1098959680724205588) (lf 4764803079)) (node (lf 19596115972) (lf 9150449830861283524624) (lf 19596115972) (lf 19596115972)) (node (lf 129207314800843) (lf 963870387895713846) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551800360) (lf 101160438980664) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 7526974222789667537028) (lf 3162451) (lf 909820588586516522) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1008905283047260188) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771728) (lf 9150512907644345892928) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 122610311200848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 3252619) (lf 990893080071340088) (lf 10537312389)) (node (lf 136902151184567) (lf 123157382692904) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 1080981565829988436) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477880) (lf 945830694042075144) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506572230797) (lf 1008919577168183374) (lf 111057654382666) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 105565330604086) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9298167940976811278492) (lf 122604942589964) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067569) (lf 1098955282677628940) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3195187) (lf 7748461264554416341030) (lf 1122313)) (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 1008918478797406284) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533773) (lf 122608163815484) (lf 8389533773) (lf 8389533773))) (node (node (lf 11745222791) (lf 3359067) (lf 9002893911361545863218) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 9298077833243826683932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 927853679062138956) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461493) (lf 6980100184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 3441023) (lf 909830485801779260) (lf 12282159239)) (node (lf 138001394393267) (lf 963875879145439272) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 9298140915524447191126) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 666609716033650700) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 702640712344371216) (lf 134148204068944) (lf 8117414155484147122316)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 990873288258060308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 6789167512429386874900) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 7453331363877431509012) (lf 1138823)) (node (lf 1564823) (lf 113259361976336) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 14630469716) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 1098969576328912934) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3178821) (lf 945847186716491814) (lf 9597722763)) (node (lf 837765199679471754) (lf 819740897712603164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 9150503894947532996662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 108858027147334) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3260771) (lf 7453367412465659838520) (lf 720655664502898824)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 9298140910026889052236) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 123156241842216) (lf 945863679390908484) (lf 6107389979)) (node (lf 106115557187765) (lf 138546787287080) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605901) (lf 1004411577682149384) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 7748461250260765179916) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 909808495569223700) (lf 4630683653)) (node (lf 1319057) (lf 1008905282241953808) (lf 1319057) (lf 1319057)) (node (lf 58829174300683) (lf 136355548954736) (lf 58829174300683) (lf 58829174300683)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797105876965343236) (lf 3293515) (lf 828755795293700138) (lf 9887797105876965343236)) (node (lf 131403384971407) (lf 117658213859356) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 9298276008120105762874) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255332403) (lf 122609103208522) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 945857082321141816) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 16107044904) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215052822) (lf 8265123242996786741326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 828737105206640648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537319477269) (lf 16107044931) (lf 945864778902536262) (lf 33537319477269)) (node (lf 532543) (lf 12215287862) (lf 532543) (lf 532543)) (node (lf 139103322218715) (lf 1004410478438940684) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 882782498684698636) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 6936741474914936373286) (lf 4764917767)) (node (lf 56628540137479) (lf 8043699229632225706000) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478226456770) (lf 1080966177230815290) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909419) (lf 105015709204536) (lf 909419) (lf 909419))) (node (node (lf 918820095555379332) (lf 3293523) (lf 93465468338218) (lf 918820095555379332)) (node (lf 1378164162030911539) (lf 9150404801462079504412) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 47834460741651) (lf 1008911876090396736) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 134148203995216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 3539321) (lf 882808886426894396) (lf 1237015)) (node (lf 16711622837) (lf 918834384642424872) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987498068) (lf 1080983764853276756) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615675) (lf 1098953083654373384) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 123156241842260) (lf 111057654448202) (lf 121506840682645)) (node (lf 17248559293) (lf 131953610063926) (lf 17248559293) (lf 17248559293)) (node (lf 794719) (lf 1004396185324437524) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1098955282677694476) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 9002839861568947552294) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 1134986279256752144) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1008919578309034062) (lf 44535388872717) (lf 44535388872717)) (node (lf 200119438622796) (lf 1004413780731969604) (lf 200119438622796) (lf 200119438622796))) (node (node (lf 1187857) (lf 3195229) (lf 9002920932959310135346) (lf 1187857)) (node (lf 134702591025331) (lf 8265069172313467502620) (lf 134702591025331) (lf 134702591025331)) (node (lf 981902380672499858) (lf 8855365009061525962828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 120953259155548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416376981) (lf 98965710725136) (lf 103361072988220) (lf 12416376981)) (node (lf 138001260109995) (lf 112155823800360) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 9150666042126304673878) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067573) (lf 9002677717688710758412) (lf 8658067573) (lf 8658067573))) (node (node (lf 778273) (lf 9664004112) (lf 9003002015344788996178) (lf 778273)) (node (lf 1459212463387459588) (lf 136352327729216) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 140752589668572) (lf 1098959680724262932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 8117333085738890510356) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 7231952420594004721684) (lf 548869)) (node (lf 86441664369572614215221262) (lf 918813493921382416) (lf 1098999263142936668) (lf 86441664369572614215221262)) (node (lf 1026932878448541828) (lf 119860458373196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876647) (lf 882796792805621798) (lf 876647) (lf 876647))) (node (node (lf 1122439) (lf 3506491) (lf 846767995316830246) (lf 1122439)) (node (lf 57728185999369) (lf 9298122862643030704144) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 131953475846228) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1004418178778546244) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 3318163) (lf 1098976173398556722) (lf 82209907356971112272592904)) (node (lf 134702859493557) (lf 981870486714220572) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369477) (lf 1008918473160163404) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 134155384815720) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 10940022812) (lf 9002956967253887303740) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 1135019264605519912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 747674510937079820) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3375377) (lf 846758100785922068) (lf 1335443)) (node (lf 1318945) (lf 136349106503696) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 119861129461846) (lf 13356277897) (lf 13356277897)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3342661) (lf 945847188192903206) (lf 13624270987)) (node (lf 1433647) (lf 1008892084880736284) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 8043744286519220420662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 990900776048754758) (lf 7584211025) (lf 7584211025))) (node (node (lf 5570224147) (lf 3228009) (lf 9002893914660080746552) (lf 5570224147)) (node (lf 101717107859607) (lf 11677319208) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 963883575726997582) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393817) (lf 747672311913824264) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12550627475) (lf 12215148598) (lf 945863679793578052) (lf 12550627475)) (node (lf 139100906021021) (lf 1008926169741606952) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057741) (lf 1004418174752014344) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 7231970430594467725324) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 1098959680724140052) (lf 10000375941)) (node (lf 15101075617) (lf 7084387473004291375120) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 963865983540953134) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 3490127) (lf 7453331375972059414570) (lf 112709673787531)) (node (lf 16174817425) (lf 138548935098396) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192781) (lf 9150503900445091135552) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 3539313) (lf 945857082723811384) (lf 10182981046450943836164)) (node (lf 11511308769138242404392) (lf 102266661453864) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553951430) (lf 9150593980134220103758) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955257345633878072) (lf 7748479262460251439112) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127537679366701088780) (lf 138550545711171) (lf 990900775847395398) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 1474644) (lf 1564859) (lf 1564859)) (node (lf 139103322218701) (lf 76972189941772) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023647) (lf 909804095912099852) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 801731998506172454) (lf 13355786375)) (node (lf 127005875364007) (lf 927820693713305616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 963875885453852736) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 882808887433527356) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3424599) (lf 828760193877082162) (lf 5301985295)) (node (lf 133602945179827) (lf 864776895999770652) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026183699) (lf 8265105220901695832128) (lf 63228026183699) (lf 63228026183699)) (node (lf 1675407239156768852) (lf 1004423677276291154) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 891816085681651772) (lf 10256777044238822162438)) (node (lf 67624059232299) (lf 102260219002920) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 1135030259721961556) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1098953083654569992) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1080987066810892384) (lf 115455700910160) (lf 121506572181645)) (node (lf 581699) (lf 12482936890) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 1004413777510744084) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 6936723450620822208532) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548875) (lf 3326211) (lf 7748461254658811691028) (lf 548875)) (node (lf 1564833) (lf 1080943082922639376) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 13825114190) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1594336947366314050) (lf 122606687223846) (lf 1594336947366314050) (lf 1594336947366314050))) (node (node (lf 1138699) (lf 3350935) (lf 882796791798988838) (lf 1138699)) (node (lf 1342130966965370923) (lf 8855446040869469945872) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 112713566560397) (lf 1080987067951743072) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 1004423676336767044) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512712200) (lf 3473761) (lf 7231970454783723536440) (lf 10035389081661512712200)) (node (lf 1098981675520925874) (lf 1134992876326518812) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327672045651) (lf 8043744298613848326220) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 630578719991365640) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165137297544) (lf 981874339434151964) (lf 990895279094595644) (lf 101165137297544)) (node (lf 35738222026781) (lf 1117005965339246632) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 14966128703) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 801717706465624076) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 882786896731209748) (lf 1409359877)) (node (lf 4362346513) (lf 837768496401563664) (lf 4362346513) (lf 4362346513)) (node (lf 13289160840) (lf 123159932829786) (lf 13289160840) (lf 13289160840)) (node (lf 16376438980) (lf 122606955659306) (lf 16376438980) (lf 16376438980))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 990883184466690086) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 12080873500) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 864793388674187322) (lf 131405532684431) (lf 131405532684431)) (node (lf 17181843694) (lf 1098987168514957382) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013707411) (lf 3178861) (lf 8117459206319666413624) (lf 12013707411)) (node (lf 135801968418967) (lf 12885426216) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 1117005965339295822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926621122649) (lf 6936777487219280986120) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698373275) (lf 13825761358) (lf 990899676335767620) (lf 14698373275)) (node (lf 139100905971869) (lf 1135043453861691432) (lf 139100905971869) (lf 139100905971869)) (node (lf 51132995575837) (lf 74773770788872) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 7748479264659274694668) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 9002956945263654748180) (lf 1006706695)) (node (lf 19596115972) (lf 864770298930003984) (lf 19596115972) (lf 19596115972)) (node (lf 129207314784459) (lf 8265123225404600696878) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 882806688410271800) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479126669) (lf 3260753) (lf 8117450191423830261802) (lf 112710479126669)) (node (lf 131954281660560) (lf 918833290499686428) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716473473078771788) (lf 8043708263219759530048) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16846315731) (lf 6376063056) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843716) (lf 3277173) (lf 990893079266000952) (lf 1243039678521843716)) (node (lf 12416639157) (lf 12080283688) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 9298276019115222040654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 9002857859474782650376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186389) (lf 1080976068271767619) (lf 945866977925791818) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 16107602032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232520908) (lf 122604942458892) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445859000902036996286) (lf 76971720179724) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 7305739406784581795878) (lf 13355901063)) (node (lf 1035927981531652258) (lf 9150512881256066826256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167996997) (lf 1135012671294242880) (lf 5167996997) (lf 5167996997)) (node (lf 15772246187) (lf 122608163618876) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3277145) (lf 846774592386596914) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 918820091528314908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020455122562727954) (lf 8855446067257749012544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 1099000918718709842) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 3359103) (lf 909830484191166524) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 918839882200645672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 7231790286609372577804) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 134148203937872) (lf 8117288054694580748428)) (node (lf 1630403) (lf 138550948364346) (lf 1630403) (lf 1630403)) (node (lf 53332555800657) (lf 1004418175557320724) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018097) (lf 747678908983590932) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 9002839851673342902292) (lf 1138821)) (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 136353267253326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 1004423674323501094) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3506497) (lf 891803991053746214) (lf 2885804043)) (node (lf 129205167055019) (lf 9298239956233342550032) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 864791189650931766) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3162467) (lf 846777891995222072) (lf 9731940489)) (node (lf 1499191) (lf 9150548916650155622428) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9298122895628379537484) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 666607517010395144) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 102265520603176) (lf 909834882237677636) (lf 3959660571)) (node (lf 1423205656265465914) (lf 123151745450024) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 51133398294605) (lf 1004393985495842824) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975708) (lf 7305739392490930634764) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 106501) (lf 3326229) (lf 891794095449096212) (lf 106501)) (node (lf 10805813393) (lf 98965710864400) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 131956428636256) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274567) (lf 122606955855914) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3195211) (lf 6936804527508742930474) (lf 42333143965709)) (node (lf 16040452263) (lf 112160655638556) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 945866978798223434) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3309933) (lf 8117477220718175928376) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 14362001448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 8855401038958056620110) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 828737103596027912) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537051025429) (lf 14631067738) (lf 9003002007648207601732) (lf 33537051025429)) (node (lf 1135012671898730652) (lf 123156980039726) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105180088500219139439820828) (lf 1004384090159480844) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105583) (lf 9002857861673805905932) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 9003001981259928535060) (lf 2617368583)) (node (lf 2392068) (lf 9298023783451228373008) (lf 2392068) (lf 2392068)) (node (lf 120410416439435) (lf 864793395116638266) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361843598311464) (lf 101161445752888) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 918813498284261508) (lf 3195219) (lf 945849385739747370) (lf 918813498284261508)) (node (lf 63225878470707) (lf 1080962877085319196) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728595) (lf 9298086860234290741312) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6979977279) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 3424633) (lf 9003002001051137835064) (lf 12147990677)) (node (lf 16711622839) (lf 138550545711144) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1117010363385823316) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200461496) (lf 74772696924168) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121508719730843) (lf 1008919579315667022) (lf 1098989367538090058) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 12214501430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135028616763637916) (lf 1098955282677751820) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067553) (lf 945832894541742092) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541129293831) (lf 3227955) (lf 828753596807315494) (lf 22541129293831)) (node (lf 3825541159) (lf 1008885487811330064) (lf 3825541159) (lf 3825541159)) (node (lf 5167996941) (lf 1080976072835465292) (lf 5167996941) (lf 5167996941)) (node (lf 1639378441600843852) (lf 891820484734795844) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 13892706439) (lf 3391835) (lf 891810588123512882) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 927827290783072284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 7896134317226884448332) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 14966128728) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 3506559) (lf 945859281344397372) (lf 14429642887)) (node (lf 103916399583387) (lf 1008911876090232872) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 8855446079352376918102) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7748299120674179547148) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 8264843985735028801552) (lf 990907372917162066) (lf 8117414157133615890572)) (node (lf 1459212463857246274) (lf 117660629778496) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 106390194929471084095471648) (lf 1004423673115541524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 6936741465019331723284) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 846758099175309332) (lf 1204359)) (node (lf 1826967) (lf 9664364560) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 15033172052) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 1099000915765919782) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3195205) (lf 91265371340838) (lf 10403029131)) (node (lf 1053944579064422562) (lf 837755296490520604) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960037978252) (lf 7896134305132256542774) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040714415) (lf 122608834707526) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3309923) (lf 882806687403638840) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855446047466539712540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 8855446073854818779212) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 6936723444023752441864) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 136350381572136) (lf 107758045757508) (lf 10537361555)) (node (lf 106115557187741) (lf 981902372551442472) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718605853) (lf 909801897895477256) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204125884) (lf 828739303156154380) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 565253) (lf 3473693) (lf 9002920916466635718676) (lf 565253)) (node (lf 1581217) (lf 1080962876280012816) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385855918146) (lf 138554572243056) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 1004410480989077554) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474236461066) (lf 3342667) (lf 828755795830571050) (lf 9887797112474236461066)) (node (lf 8781505959233624260750) (lf 119857237147676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 7600977398250670227520) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3441009) (lf 101160975990840) (lf 1220629)) (node (lf 66524816023607) (lf 16643981352) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038389123694614) (lf 8855419053356566134862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950943288) (lf 7231970428395444469768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537050976269) (lf 16644333688) (lf 108857557385286) (lf 33537050976269)) (node (lf 516155) (lf 12483723322) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 891789698409218060) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 8117450174931155845132) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 765703201487142950) (lf 4765048839)) (node (lf 10847144912193109426215) (lf 8265060158517142978576) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8043708269824413548682) (lf 1135009372759359546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007723) (lf 122607895248952) (lf 1007723) (lf 1007723))) (node (node (lf 1171471) (lf 3342675) (lf 1098971775352045610) (lf 1171471)) (node (lf 1378164161762451474) (lf 837755298235498524) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 63228026200147) (lf 1080969471202066496) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936103172250681428) (lf 134155384815696) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3691175955) (lf 3187075) (lf 882808886963765308) (lf 3691175955)) (node (lf 16711688377) (lf 1008906378532012072) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486510676) (lf 1117012562409111636) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255332411) (lf 990866690986934280) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914654638221) (lf 1008923975214694486) (lf 990902975675990090) (lf 103914654638221)) (node (lf 12953526433) (lf 136351656640566) (lf 12953526433) (lf 12953526433)) (node (lf 778331) (lf 1004400583371014164) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 990868890815528972) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1188972292462395396) (lf 3522871) (lf 7231970444888118886438) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 8043744265628499492880) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787981) (lf 1080977172347093070) (lf 6241787981) (lf 6241787981)) (node (lf 200119438671948) (lf 107757508788287) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 44531361898509) (lf 3244381) (lf 945853783786258482) (lf 44531361898509)) (node (lf 103915996995733) (lf 8855364982673246896156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089988771729391762) (lf 9150512914241415659596) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 122610311299164) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416376969) (lf 927831143100301328) (lf 1098981670956695612) (lf 12416376969)) (node (lf 138001260109979) (lf 963882476215304232) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 9298239994716249522262) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067517) (lf 6789149493632830849036) (lf 8658067517) (lf 8658067517))) (node (node (lf 221207) (lf 98965710503952) (lf 1098993765584797778) (lf 221207)) (node (lf 11953868503918561476612) (lf 138551351017536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958095008) (lf 1099000914557960212) (lf 123709958095008) (lf 123709958095008)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p38135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200c46589250caa182431b8639225a41dc0388029023e4ba423f914f0ae6451c27785172022079c06d52e989a64b9e07e80d6a5c312841428253109a200c465913f09064b82972c467091a453c89f87810d56094c33f92e3a57a213a970c1030d56134a96cc28504a5491e4048f3901463e7c016808f050a094c4278807103e203489f48db8f02122c33e480d805a120c08180bc90134ac48a986190c2a2024011808f101a182430586b721ce4b6c8919247226a02b405190bf1f3e00dc12b884b0ffe215c42f829311b60d8c83b82f704f60c5c96c8262a48f20249589153101a1ad48a3860d0c16023c01186170c2a140489f856508d61aac22292470cf54b7e45086ab100e24cc33d52dd9152227296dc3f50c5f4ac4317480da56218bc40683e90cc2109c89f912d08d61aac31b867b25af183c95bc92f12be245a959c46b227d2036404913501463e7c406907711b64a8642f87ff10964b4a46dc809226a02b485f8663011e007430c861105220a9c138480d9012028c7cf8037015a42fc33192b10c5e18e413d825310961ffc48b860f07ce4b5a404d2b122a6186430b8613256e2034891804500524acc808803b259a4a8483b86392576212c42887ff1012245c4a792d5229e236c951c3e90cc2183a950d2b122a64adc30c8617101a448c0228029259a4acc808803b0c26184495092a304e242fc153866304ae212c42887ff1012217c4a7829125aa026c8a788dba26a123446d52cd8d6a1adc8a3813b21cd4a86959901100764ac48a9825510a220244a7884f100e24cc40691232542119c96a92cd229d4b563c085290dc94a86959901100764ac48a9825510961ffc48b88511012203489192a1217e198c96a913507d2183c31b92d6a5ab185c30988db91b6118a950d2b70c32184495052b3a56e186430b92b122a6203489180450052047c309812f21ce1adc959825110961ffc43982e106c64b5485f82a525b60abc83b52db8c264ac48a992b70c32185c4069123008a00a409790e7023e1adc959825110961ffc43982e106c64b5485f82a5054e215c31c826125b3017c96bc42722594b569589153256e186430b880d22460114014812f21ce1adc08f92b304a2212c3ff887305be0c5c0989147122e0fac30886630c1e18e41399076a5674adc30c86111cba397c13d907704e20ad495952d3806e095a966c48d227e44d4355928d8cc219ea406d2cd08ce4ac48a986170c264ad442587ff11aa203402080431f3e404423884870a5644d48a7928d08c5203695a8853101a229401f83e5256e4ac48a986190c2e00a496990110a560ff2969c853101a22941f292b122a604c48a3851307f94b46020811701ad4b3601f83e52562454c966804320224a5c452880d10a6095a966c03f256e4ac48a986190c2e00a496692cf914a203442992b4a59b0f9494b83ff2022144c0989146a597198c33d52c98f0619fa963c23503194ade032907704f64adc12852c581a607340ec8224a5870ddc11252c187f619f495fc8a1257b2554499411583be045406952bb84f6094a95bc06520ee09ec95b52b98f061b9295bc84d10062494033912d0c6e4a9432a52b1a56218b489192b5807e095a953d2a710bd4ace30c8617008600a40c0812aa5471864308827b25454ac6429880d114a18b4891803f07ca0fec957c47b227d236e46d85290a2e453c2b9914691b7236c4a7928d0dca1e048a752ad9012253c37252ab8e4205e419a52a9916a4a9e4af889ca54b1aac89f52a3a0ee4a861578270a53f0704060529d916a257c425529b8072094a94cc18102f6089294bc03d0a560ffa94ac6270c2a4a4e2498406a523145c092814ca51f1c840bc854aa51b15942b9914707d61ad409284eea5170534944c851106724ec4195287916a257c40e52858382122c06152838ece161a940c0a101a549fe2f28604800f11ac003527987e249e293ec18302fa089293dc66108e619f293cc66f015a118293bc771070949d63038654a4e7028415782a0825704b40958224a49b21cc4af894a8f3f1a7c25a44b98bd61a7c25c479d8f3a1ecc3cf5221849a0c0c9104007800e000c92652718d6e0b7a937c16d069e0622936c5eb096922c648388b0a4d70abc1665245a48a217a934c7b10d5a25bc4b8893ca4cf257c45a526587da101a454c7ff115149061f69240a4c7257c42f5261915622da92fc00324bb198c148525b82de089292cc80911b5495e003800124ab18dc20952538cae49464018924a49f195c30486de90f3202443c48ab900622aa926c6610885492e45c895511b1492622188bd10c9491e45a924592be24ba921c7d50d5921664b08858a48318b4203523f825e056a45ec80d117948f64af885690ef21dc91dc95510c548e6098815aa46f043c91ac90f2467250c414523182e605dc014522f82ea05c4014522d82d605a4014522b8ece06942c3522980e209ca913c5e7089212d21eac3bd07a91bfe17d812f05e51be637f86150df1489653d8a770aaa29ca911c4851eb1488609786c905e5487e11a816d032148760d081a508c5447623b84892239486e3dd87b903a207741125219841a08540f952178f761ecc0d18386a42b01a40368224a41701249055213808e056a908c5070a32412a907c3e50a420fe2906c031007600dc784520b891e101a904c23307a5) (ReplayFast.packedGroup 6 0x1b8c9e788a512a14f6615880a505414f5e9a38950a7ab0194038842ea7a701c43238424a7a303d40788028a79f0f941fe53cd87921c5c0b68334a79717743f285f494b3131c52c53c9a7621aba7f6cfed0a12148c28f902ca1230e3c9e34fed9fda145c289902e9fdb412429591a689ff0fcc27f4fe99fd242442958fec9fd3148c28f8fe8a78f16949cc53c582de4e829e1c197039107e63ee85e1277e136447a88f712e2259c48488e510d207e429d53c1845a24540e488439136210a9ccc23327314efe0ce876109b215ba9dec08d277708f40c453b98ed20e129dbc297070917e62ee85f8a76b155c2a98ba0a7673fb484381bf1f094ec6348868f0c554ebe1e4816d06614eb62ee87dd10d21cf49d5c90d12af25644ab53a98bba08b42d285f4a74f40d48d9850b23594e963da87bd0f2d4e8e1f2803d02964d0c1fe44ff8da613fa5f6cbed15894e862f4871d083e15329cfc5e924524e0c38e854ca73b37fc77785151d2d4e6e120818c89ff04ec27f53998bba1f942fa92e107a94e5e1f8866f0c552fb65fe838f17d94e5602392808c03179412087eb0c014a4e0249292870f0f1c1c353938412084c0c453918cc6024c30782911242219e4478866880f1234203538fa6fa4e3611a821303e14e2e0988500a7134dfc9c1538785ee00a414a81ab07114e163db879aa707019413953818bce17a427d537f8c8a19043e7537d846a0622619cc2d09b230ca9bcc3f3026213fa8c1d37923054dee3b48386a307460c2859188a6f3147428881c323014a963f492a4a6ef1fb41f1537587e613fa9b9c92b1033241c40c5371847a06429b7c16d066d4db61e2823f07560f8a9b5c0e105590e261e38388a6d30f1c3b48388a6cf068c0f953658cde02b415153638d3a1a6431553618a6a157a1fcc3e507f14d7e04982928c0b1fd43024fc99f924d7c2378fbea6bf11cc7e4cfc9090a3ee29aed26310394d6e3de87b30ea94d663ea8786a6af05bc2a55355878e1b14364838aa4930fa4332924926a10ffe01c83fea6a70824109818aa6a3026c14948a5920e22929a7c209042606429a6c1250076145c9a5c25726934a240a55347920e20d29a2c7950df14d0e4538837911e20da9a0c61b0c3a1dd2914c647245109a63e187bf04d20afa434c5570be912d62f280ef0969218e1e287f9048e0f8a42dc7f90c0520a63f6879a82bf133411887e10bba1a241e180e106c62424487897112862114434896f1052250499f82ad02160434356828b0c72014c049802d0cc60a4c4328863120e2554405891b10b6004c307826302be1c2c10387b1032a1d641c4533f8d120f0c07082aaa67b1f641e9533b8bba1f8426685f6a6730f9423d83faa66f00c412b533581262032999c7830cf94cc6331809325a60a44997d263109520be35b85230246052c16f8873105d4cb698087e70f9d4cae1f785eb0bd21092993c7f9264d4ca604d829090e7257c43953278bca091c3025325847a064e077811c831f063c1058192a64704ec281431f87820c7a990c03307f601ec98fc7ff113d4b361de92cca63b00cc1fd531b87de01ac07c842484e3092403882b704e14c661919228a62f467c24291eaa62b467c2448fcea627028c22f5311834a068422f4a59899a130452c530f91224c364b88868a617083c110811ca61317742fb81c7260f242c41ec96710794c1611f930382de064295bc709256d4c063b287630c55037633386a081b3036400b80dca5ff092413852fd81461182914c24924514bee97c92f3232d4be623784891f8d4bde100810a976b1d9c2e2879a944328841608bb4a5eb06642b852f388ee11bc7dd52f18d121ab2977c68904b60ab23cfc5eb01f21e7a976c0a308c54bae242848b1f754ba67e8848923414b962ee8233259a17dc970c8971223244c48852db87820cf4966c23307ad4ade1e0825b0d120ab41028320a56705b411f835303214ac63b0819d06d94a9634787cea547179c1e387730f9d491e369813b05e507de361862b0e261bea0fac1f5041207da4e8c60f256e19f2499c63d00be105245ac23d0239215e13c881584a6202603e8807909a1ffe4b088148c2f185c8a8462f808e07940ad461790123ce414280310c2e44d495891530cc2094c317884f2226201c3c18933256619f236cc7ff10ae0982317c8091e7218bc83b80530c720a1495887530062185c89a91530c321854129884b0ffe215c48b826325460c5c35b92cd21ce0bcc17b83a5167e1b645a0485f80aa01fa317c8091e720a14018862f04a6213c4038933103e212c3ff885f0c2e44d433092b122a622d485f809b05260d8c4e887770f021e0c8a79113248e3e7c23b80bd020644fa923c049092607ac2ec80dd076e09143fc927e93a319849528678916b202479c8285006218bc129884f100e24cc40f884b0ffe22d430b91350cc20fa495891530c32184c9398f9f012a11dc46d80c1088a19f48a78401139f06cc492c5650eee175a401c0fd05991d5e3b487ce8ea71d5c3da87528c2f491c4048f392562454c30b861310060f941f59123228e0a1497284630ae615ec8a7913f0f0211fc35589d1139e20463f487969007491c4048f392562454c30b861325b6448c14292e508c24b847cf804904a6215440888df227e1aac30b8613248e118425084630aca4ac48a98619109a)) (q (ReplayFast.packedGroup 6 0x2dc33d892f24c621cc424829105be1c34345891aa88b13349fe544382da0cd2a20c04701a950fe1ea94030215210e421896ca87b06742b8543b82a200a2a1cc20d0436062aa1bc06525fd4bde97b81caa86b1a5435754338fb20f52a18c7f5275950be0d28588a85b1a1c253542b8b9250a611d85fea84f085408e54258332167ca11c75b0ae15086284853ea83f11242c45325811a4c92a0ed2d328374b8c33e541988921e7aa0bc23b0b92180aa0ac449282706bc3b98588a8231064259540f883212dca06c7c50a99502e11594098fc60f52a03c6c30df55016046811ca80720ac44b53f38b964fcaa00c7e507a94ff63f293fd07a94ffe0c7816d06c14ff697085f6a7f748cc08653f98146036a9fbc1cb260e17da9fac2450c054fce11d8602a7e306643ad93ef89b215ba9f6c91112894fae34682ac905b043441686aca7d3496445153e38eb615ba9eec21b03214efe4a4890aa76f4cec91a810ca75b090493f53a7847649fa9cfc49f093211242e9538980c2018c11253879016211291bc4cd246e4cea9b7c207123d20b64168946a6d71a4c25b533d9276183a994c6930d5d4c8620c854ca63b038c08653098fae16ac2fa48899112245297ac13b0da60bd2979c015003e056a0afc3c702bd4bae1e593e2a5d309349c352c5808e4b12960c3e525814b9612493dc83f31c1c0fc52db8aae4eb295bc3c926dd4a961249388a50b08b4984527387ca4c8292ac341256d215e0188856a49309249cf520f9fda4e9a434c7dd10d1482601a928492f30ef49724977a5d64ba24bac5df277d25ce1e593b687ff12241ff43fd80660ff24b8c765254925be04d9248880f0fc4203496787864daa42dc5e510b525961de933c92c30f9498e495f8cca4ca24acc5df25e925561f39254929f00ec12b49438fca4b6a489c46b25e504560208114920f092c93943d7877a0f5a155c3c30555111e1f484468bef17742fb440f87ce103a20ac3e708290c861e08320855b0f0c156444387d2110a47cc3bd24110f4e1de83d287a30ef41e843cf877a0f3a1fdc3e507f5226e01e920e87ef0f941fb44ed87d613b2208c3e70821104e1f38412882f0f9c20b44e987d613a2278c3eb09e113ae1f584ea8adb177c2b645718bbe15c2253c5e3094d226644d88989113226c444487f913621fa438c89b10e120b644d882c840f244c103484192262102463c913118d223e48988f89057244c4154013911e004a42ac88f10a9209644788249037223c40d480b920e202a481c907120523c648388f091a3241c4684823920e208a46ec90711b925064a18940918b250c462486d928621b242ec94310b91b064ac86c091c3256447048e792b2239a4a4c96712c923de4b388f6923725c448d480f92e2203a47ac97111e9238e4b888e2918325c4460488592e2221249dc93b129d240649d890091df24ec477488d92762232441c93b110523fe4aa88fe919b255446648b992aa22e2445c9551115207e4aa881e91d7258447548cb92c2232a440c961110121264af88488ffb257c3fe48d592be23523d8c9790f6124864b987b0923f25dc3d8491d92ea1ec248dc96f0f611b064a486c08c1f247430749199236183a48bc9190c1d212648b860e908f24843074845923e183a103c849040d20e64238206901f211410341679072059a009c80f0025202e4058012900b201400948019002004a3fec7fd00254f9e24f8462a7b3012c932436d877e0db21b7c3bf06dd15be2ef856e8a73178429c453b8bc214ea29fc5e10a7d14f62f0853c8953178c254444187d21102222c3e9088910fe1f4843e89df0fac27745f58bba17d22f8c5dd0be117ce2ee85f2a423148490853cb84964f629dcc23327954e5e1e393b8a507179c94146058bca18129bbc3c526ed4e163df9384a70709249c1529387da4a4a9abc5e926ad4e2e1259396a6f70f1c9bd536d87e64e2a9a8c35926d94c663239318a67708c499d52cd8fca4b32134c66526a103d607a8268a6230fc4988531387e24c4a991c6d326454bb61f892eca52f0f9494b52b1877e4ac297ec3f125f924ce1f38932a52b012494a5277878e49da915c5c524550afe1e582be853b092c14e42a184960a8214fc24b053d482e1f8920a8b07179c2c1446587e2119222fc3f108bd11761f8845c8dff093437f44b38bd612ca258c5eb096112de2f584b686670f24199433787920cda19cc3c9067113ee1f984fa87170f1c1c54385878e0e121c1c3c7070509ce124827284df09241374275849209d2151c24b05450bbe12682ee85e70934179450387e6140a27ec3f309f909b6124826c8a9f17a42a7454d8bd215322a5c5e90a950cc61e48330866b0f2419a42f7849a0bda178c24d05e10bd612682f4854b092c152442587de1092230c3f108c1118e1f884628a030fcc28045478bd2151a2a4c5e90a910f8e1e283e2a44f1a4c913458b8bce162a2c3c5e70b0d16162f385848b13179c2c4521d87e248722ffc5e50bfd17f62f285fc8c07179430153d387de4f4a9e6c35727994e061f99380a6cb092c9b2528f8bd24a3a923c24d248d4aae1e492aaa7cb012c92042718c8e09c2856cfe91fe242b42909094a7c704c4095935726354f8601e93cea6874d0c9e753df824a4e8a41ac907106a052a9eec16f273e062a43ec95910f94f6e0c2843292a3) (q (ReplayFast.packedGroup 6 0xe545f755f990e60b7aafbc6130c461bda657c393195d57d64538837029557ce23380daabe3006401180d6abdf006401180d4abdb0fe495f867a90af014c42b55eb8a2e1ad495c407981fa01e2af4c7350dc5579e33188daabcb215412855e384a25786971867aaaa31f343dd9550abbf18dcaeec6ab0ca955c6060859f24f549861b29570800f128c003926124ad576e31b8654a8a718dc355865528a619eaaecd2610885575eab295d590ca574e4119566900f201caa155d18d8e4dd2ae7c781258156663c29598ab1f563c12a55cd80664f3c98f807cab9722c442255c9914e206c03f55c782521ff2ae2c57309f5570e39a8bd0ab83522412a55bf878e0f241e5826d003e0bdc30e826eab7b0bc4177861d2b77007c13a55b9812602f2adbd2510ca956d633780ad054956ce0188254ab6311ac33d55af8d7e546aad6d4bf0cad56aea338654ab53198c42455a78cca110aad2c01924c9568e92c88aea8d351a412a55a1900e01faacfc6b72b0556764058852ab37191c0388274ab33095c971927aab2f007406a5595808e079c9fc55939096214c427926710464af422180bd098a19eaac8c03f04ae563e42988a507f5523ea4781c8ab1b0254ac5c85310460302ac4c637081d561e2b992ecab0b026c3328444996b0e3c1ca8cb4ab071ccc29186e2ab0318b49494be187262f82aa8c3cb078a5542abfc85112761b82abec6c70ded55ee01d814aaaf304ec36982f6aaef01249325575a57a19e2ab9d563017955c60018005052621dc170556f8ae6175aab6c93d0d5955761e383cb2ab955ae19e8a98aad31b241784c5f871e317aab3c093018155961b2935f8cc64d7aab1c81f109d5586936842495b3079c9094acb959a2b2c1c88ad8aabf1ccc5e8555d81420a72944c03b02964a2412a555b8d7e04a4276555984ae1b8caabc93b10a15556060877703660ed2aa9c6b70dc5554635782caaa9f1b1c9b6554d87920f2caa5c06504d955261df875d123550fe117943ea8a300fc1fb945104a5551e27b854ea8db1b44a36554598c228c42648c6aaa8700ec12753f58fea4fd2aa0c7b50a9954fe1228604aa7b084c2c5546f81ce51baa9dc16f031554e6053809d0931537e11880e329be17e2a9bc0cf046e07caa9ac07f2a67201c12a5531835e1dcc2c354d58fae5352a97c0e901d600a2a96c1a1033e02240418028a93309043f59498aa57500c1eb5529832e549e3ae836c848f091c42d55258fae164c2fb55238b2210dc25d91d2aa43091493f548d8462130ca46551f8e1e0594190551d8b56072aa8dc855108d54662d58b9caa2f48bc01482e5066954562cf859b1acd544e0e181c51ef15446a878c350b2a2b1aa87c5930b562afaa86c2e52885542e3838740aa13067c0f651999f9211dc2449198aa0f04e409a8224aa0b19d46205503a88605b417f818caa03169c2d485a1161d53fe0d183a303d953f6a7e8a91097629baa7ec4c9097e351aa7dc3c703460892a50c0f70d265282a7cc1a3071153de69784c314f553d62618cd4a9630a8434b94b0a9e753cc6c48a950986352aa79d4f3099a13146a354f39522130453754f18d3e03e425b54d182ca5342a3ec3a728f950061199400a87b1d84a1e54558b825152a77c1a326f553b636486faa5ef08a4415884125ed53ae05b822909925174a74d23502155206a40810aa9cf010406954e1a9c206a417754e580a6098aa70d24729c20bc2a71c66d0545221e44381c8a9c31b442c353bf8b464efaa6fc4a7118b231448754dd86621c6c17a54db825e0bbaa6cc1790a994efe9ac93bf2675535e0b7854ca9ab17d49df878690ff21fc3d854d3834607c2a68c70f063d533e22881ad0b11532e22494caa6df0594387936ea99b05b40c480750219532e3d987b72993162410a926c910f210444354c7808e034aa62c16f2641530e0cc856ea98308542c454bfa4a2245a0cdc19b06d952f641288a6a433494444f408583ea48640f980850239516611d9458810b010c0429484a97703bc34994b9883212daa5bc043271200a2a5ac419096152ce8c690230a56457aa58c66f24d952be3fa85fca95b48a421854ab82da0632a54c7eb2759529e30986230df5529611a81f0a947239c48654a1883a12daa4fc7e90f3552767ad827b1e41526e2c68600a933171c301549791ee242aa4ac23b0b925162a49c61325d952461ea81cb291f210444b548d81c6042aa45c6a305a15226a2893cea7e71fac9f9548780ea10b21b7c19706dd52160cf81a100510dbe1c9836ea9071b1c9bc5481a46620e2a3fc8f7118551f60d19368a8f718b437d54798f6a1ef43cd5477818219f4a3ac825127151ce38c87cea8e310dca37c68d094d51b636687cea8d71a34155536784724d9aa34c65728cf49444265465a7ce1272a31c039018151863b88388a8bf212c12b5433872a50ca345c3930d1551762d5945b8fae17da978c90f128248cc484930d01c21a24978896704fe04321b7c75d06dd51663fa8602a4b717a492d54579292224aa1dc155287551563b3941f834a507a9fec23327f9514e9288930a8a32154453544fa46a17e2a26d30d104d15c63b084370ae1512e07384a8a8931dcc2c554478e1e059429e468b8eba065c1df85ab0fae08b42ee89091216221441e894906de0db40e481cb0f0e024c33186b70246) (ReplayFast.packedGroup 6 0x37ec52d8ec50bd2179c27e9381003e187430a932b1d5a1034b4389471e0e296c76287c10f7217acb108dd525263bfc3cb85290f0234c2206c5e70bd213f400f93810c3a4cac7568615003249944a38f072cf237ec1f693231c92048c35b8a5b1d8a19841f48569117622f445c893b108a4b542068eff0926375404a80351009251e4a38ef70ad217a42f585351d5a4f4c70d84271b625a8e02982792a6b00c4a9a5691a55a228ab40c4c11ab9575e00c84fca8ef4b3c1fc4c278bd2179c2f5845f08ba008c281c6230a05296e2f485e714b63bac2f58c2708ca008c27e4c2794b63bac311938094b715a42f385eb184e375498980a3091e119430d85e90bd63bdcb0b8a5aa58317942f38b0f1ac216546b352558bca179c2e94c27ad3a38dc04996811bf6198c3e085e50432179c01b925507125a8caeb8777184e1744233848d25823a4a613c777036617346139476abaf5a8c73a80370bca179c2e785d308ce06cc0ab81512bae5a44b4a8e48ad4739d405887c10f72084410c8eff0f3607cc3c281c5158d5a4673a87c10f723c1c3cc878317a54956b408dfb0bca179c92a846709163bfc0f485d0a4ab00dcb408dfb2d3a38dc04986630ad217a42f596910366055c0f480c11dfe2094411893910a619f446d82530eee3c1c37c96a3030a3bdc6d8853524a95a8e3dc87c70ea95a46b4e8e372d225a86411969f90a64b4ab4ec5e70bd65a6e056866f08c95a4601b95b92d223a4cb4d8db102063b6ab4dc5691dee14d42138eacad230fac2f285e72d36143428996911dfd5a6e1ff9699914e5a5e42a92d2ad2b1b2417a5693891a5a12b40d681006a049409f83eb0ad2087c1088ef7031614d42858ead028e20cc21388a307fe3a4ab40c5e50bce06cc0e081bf1dfe39d4b4096919e0e5a3e3ca85d2ad03070477f81b3027e15a410f82110a2e5a3c77b818b0a6a3ab42138edb1d2611ecb40568f8bca179cb46c7770ba55a2600e80d2ad0f128c76d4c278bca179c2e785d10f821ee46138e932d0a3b1423b8dd503d656043cc56858bce17ac22f845d002e184c9324c27984e11bc76256818bd2179c01e9297114e228c41b893b02961b9408f81250d62140c775546b8bd2179cb3853d786e20ec29dec48707f1343e9eb86e494ff1e6c183879694b714d47564a2181ce51aa2b4c7cb0f7217942f485e72d0215a477f8a5b1ade165c5108d1094b73bfc2f485e70bd616842c785a51a1e34cc5888a5b019e29fc2618eda94b717a477f858f0bce16945888211043207bcb3c8eeb0a0a3bda2b4c5690f961ee4510c6af1db617942f489452d0a30a24a2c5e90bd65a1cb448d37128a130c5414569ad0215a410f85e50bce173c2e88a211d263b6c52d93bd0f821ee40f493e50f31288651085e70bca17442f481e702ae37542448c72ad0317a42f28d530bd6349c6c796811aa95a2e116893d0bed2f665ec8a21944237ea5ecd67917b23bda9f6c55b11d6227a2b4cd8f0ad14956756827927a6386a6c7c7cb0f721aba613c5e70bd64c4c2448dd494b717942f485eb184e2a0452d84bb14d1309e2f485eb184e130c2648cf6984f17942f485eb1a6a12fc6884bd98a0e3baa510c52b0a2a3c1c4a3d6771dd525161118211280924fe3f084cd267624f69f686ac8ad30cec6c785e50bd2176c2f385eb185630a46138c110fc21a1c26086ad127e251449e894710fa2444463930d11324b345fb835306be2cdc5ec8c2d0e12495448d8a2101c64cec2b484a6ad13088c2f482110bd61304266940514d15a1e11185e50bd208442f58d351aee1314a028a80ad0b3b6c23385e90bd65a1477f849309223a4c762968909821334534808d2d0e10b2b44c5e90bd634dc26184a315063ab40469687a7a636c470d805324e55a16b4185e90b1e35542f485eb0982349ab41c5e50bd2179c2f58d6f1ae21304699568189823b6ab3fd4570f0d54cea998080acfb141cb3c8dcaacf704c428156798bd2179cb3956778d8e4e02b3ac1ed0ba159ce09884fcace30fcc9914db99b824f4c6dc566f811a0b4ab36cb0f2cd7164c58356698ee606bc1c455ed8cc257b2b33c5dd0b461b7443493ab0e8159961d2937aacc71fbc3aa47578fd21d5ab30d2190ca9597e39d827d0cad509e1049426acbb017c1305593812a1984ac9482190662082b2dc6230545237646e887aacb31fbc3a696578f8a1abab2ad2d72c71594e1ec83b2aca31ccc2ac564f8ece160ab26c1bf2516095ab25c5352c3e340ab24c6df2c8f19d432856458e661942b21c2af0542590630d92feac7f19bc231563dabbe58eea338252ac73120c355867aac6f0abc97f56358906040c0615633812a11dc05e563189063c5ab17c5cf034a1762b16c5cf0bb206942c5562b801601faad8c6610d5656c2b10c0950cc25882b14c63700aa104ab13c32304e558963b48798a9cb18e4a7256238c6e195ab10c47708854d269a492d2ac3f05bc2a4561d89120feab0dc7bd0f6a586637a8798ac2f109403384329117095c1cc888b109d585609482e12c1a095aa76c30329d9584e36396118ae64db2b07c7df07a625743a0560d90e6212ab05c3070df15826a19880f112152461159490ac0f00fc12b960582464d22b01c1290d7e13bab00c123028957fe00682e0abfb0e445e0495d91322572ac3c4912b0d57ee3ef83d697df)))) (q (q (ReplayFast.packedGroup 6 0x52f41fd40bb9bce02ec26f8de3007211c41fd889d24ce37ac251962094b70f6416944e78bca179c71b87950b9d137e1f4840d1c921f2c3dc85e90bce17ac6f5846d0946137c35786610d56588469f8d37116e499c45e840124a224bc4228d2d0ca219dc35884e30db61c943bb93810dee413a26fc5e50bd217ac67b8cfb1be6154467a40bb9bce10346f28a8b0176378c2f585e927a6376c2138d9500a609fc0168a5b1bde02541f48e490cc2137c49195dd1bd5137e3fe84e7109102ee6f38a8b07d21034724803908e20fec45286611cca21143bb86b1270237bc26f80ba9ccb228495e84710cc219dc3558dea8177102c6f3840d08e200e41fc889d24ce025422188a7104a0fd405887cb0f7217942f386af1bd6126435585d50176347a545cde51cca378c2138d95016210343e582230f7208442f38deb023a1abc08186ab1515399604a803908e20fec44e8e1ba4ce13963308444881702c41088219081613946fb81ef1c3539262f485eb0c7218dc6ed93d31bc9386e6ff840d0f7217943e38df30e9a1ccc28d8e651aca165458644e5881613947248e1b1db659e43dc87c70bce1d3475695cd0ace14146af55cd8bca3bbc28d8d650bde3b32783cda7084e3a82756c5e71df63b8c2878eac9db713942058e491c3659e42f285e90bce3b6c77d8eef0a0a3c1a76dc0b1081a1ccc771850f1db555c63998ebc9c3759e470d544f9b42109c74d54058bd217ac31c86371c1a4f4c74d44a7918e129a05dc1b3098602ea9dec4c301c608c4a27810ca74717a42f586390c6e4a4670493d31cf149ce204842c9c931394205840d0f721f1c3a68e491cfa3a5c74587330a3639942b38effacf23a1a732c5e71abd39263e3840b0f721d34272840d00723bfc9de889d1152399472487350e66397c93981851b5609fc02995cd02063b42939c40d1c2a3af40c28dab2c52128c7684e158bd217ac70a93d31d4939962068efb00723bfc9de8ec9114e206c3e387b90e9a392439d8e6524e63a4c30e9291030a36d4142885ea52317a42f596171d6149ce77d85e50bd2179c7778f078ace356c2aa8d509dff149428c8efa9dd717a42f58e1f27a63ac2724ce491d923bec28c96790bce3bbc756c5671abd3a4e2f485e72cf5392601c85e50bce14949de88a31276357c6b285930dcd346e09782f49a131e0436f44e59d823bacb3c8ee7081a1f2c3dc85e90bce11dc76a86af0d56346c68984d91a1111d62f485eb0c7218dc21cce1727a63aa2205c0b11d5a3bfc78384751d1e125c23880392cee3b9c04a83e90bd2179c2f58e491a06341467a83f909c6139421c889d0ffa2124026840b1d25392623896771dce17a42f38c0709b2301223acf0708ea49cc948803907f63924450529188ea59dc2f38e870ace301a939c0b1092d3c1eb3b8eb91d8239f42868487016212746014e499172207c7244effa7ca3bae058849a9db7159c11185e50422179c2f58d291ab63b6c2f784a309863a94b438a749db7179c2f48d51081a17ac76885351d3e4f4c2138e0f1b4a09fc5ca4e1b8162088c2f285e904223ae475e8ec11d6a14142f78d530a6a3a6c213811d1c363682762c2af04e93ab6b3b80b1042208646fb8de703de37bc2b385e50bce307455f85a5185d392695e8e489d2718c49958ea89ceb1b24097830305e9392604a8661088a0254ab844379152235427684eb0c1210dc2074e37ab02179410882190bce4f94b3a4e1b820629da6fdc05f0c7a104a687c6b51a1e4a426d8d3810c2a49925ecc78114f9296e2f485e709fa4e0400f861d2655201640289479172588221dc0590ff9103652d8ec50cc21034749846f08763bfc5ec8eeb0ace14346ea89471e0e1ad4277800d000a111495483f8928f2f64775843b1dfe296c7628567081a3a4c2868dd52c0639244a38dfb060636c26eac46f0cc2236492c88b91146111400183f89b63251c6fd840d1d2610ec77f8bd91dd6143452d8ec50ace11bc330803f07f22274450926711aa4af422296030136392471b86c9025e0bd41b88e750f0a19f24a3c40d1d2610ec77f8bd91dd6143452d8ec508de00f4092894697b310ec77f8a5b1d8a1034749846f0bd2179c1f993231c9259e46fd803d0a4e048c4a3d5f507f115a6033932a887716342068e930f961ee42f485e71db61abc4a39681087615a4775967909fa37ec08f93a28ad310347498a5b1d8a11bc2b484e509c62f646d88dd5113a0fda6eac40d1d26296c762846f0cc20fa4933844309463ab4033932b0c6221225ecc40d1d26296c762846f0cc20fa42f485eb0066258444e92670886128c75693d31c36014c3fe443b928e10347498a5b1d8a11bc2f285eb001210ec6958d2d0d4e24fc5339273011a36c24a3c40d17b23a4a206c9471baa103477bc7c10f7217942f384930b9e17440f58798881b1f2c3dc86af1db6103477585691dee136452d8ec50446179410885eb280a34ac6b184a3098a3ab4b438a76a80b1f2c3dc86af1db6103477585691dee136452d8ec504460844a0284a30982130c7568a792d0f109c08e5405844608442f58d2d099a50145334ef7881a3bac4a38f072d02142477b56818bd6179c69485e51ab61f2c3dc8edb0d5e5a026eac40d1dd6251c7838a5b1d8a1f043dc85e71dfe1e5c28785670f02358245dc66108e6159c21f440dacf2) (q (ReplayFast.packedGroup 6 0x14541ff53df807e15a42f385eb07f6119c98993deaa1f21ec6ce8e011c060a0c2b48e0b00ca09249d180bb1bba36e4021812f014200a41f68e79007e095442988a507f65a749efce9b08d23a7a9d1c87b1b3a51ac7088e011c0600ec141932b84aa214c9a38e151d430494285814a9ca7145c371487b8ad2382c032821f0f8e0b5443d833504e521ee2b48e0b270650dcae0803b054e382c7298db9055e38a404982571096498c43982910c1621ea729c03b062e179474f834f1c2a10a44178eeb2b023aa428e85ef190939060c28e029c0315a49ef4d9d8bd217ac70044758c6e18e423a8e1490f70c5c1918e4102460b7a23ac6370c7211d443d8eeb1ca636749d14e538c6e18e443d8eeb0e661f1c3dc874d08ea3a847298ddd030a2e6c1428d969ca718dc31c887b1dd6394c7508631027e087c108818b069e109c99553df9c160194b134d9d8e661824a87487b8c6e18e443d96771c2121ee9ef847510f618e431b8d970c6200c4142825510a620646ce843090f73a8431b86390c1218c42138e0b27060194b1383171c8204a416f887b268e55ecae0c1851bb94f7e9d1847527be3a82ad9c8a12b434af433b53dfa7be4f6c6ee44758c6e18e4ad08eeb2cee11d470885072745568631b86390a12148cad08e1088eb18dc31c96771c22142c28280bb08ea56046dc4ea18c6e18e470a8ea1017636e4ad98e112b821414283850908ea4e8cac08eeaab8318e431b8e030506385439d87c70f721d545cd55b39d425686b3c8ddcaa1f00fc4a84e019c824f4c7004ea1843e084409f818c9c2317a42f58e1127a63a82995d3831c153676995804d00fd365e2f485eb1b3a4f4c6cb4e538dae18dc31c87b90f8e1d34aaf8e149c0717a42f58e5327a6380aa5ec2852b6536e62f485eb1b71501601895a0a46f09ec1428d96a43300fcae04e4981420a826f9cd290b46350a6f3cec108d23b526efc32305e1377605d8db70bce17ac6ee8df31bfe377c6f3931325be119c2488de31bee00fcae74ddf9be6103405d8db71bd637747248dff1bbe0fa448c92bd122e494423586ab0ca219dc90c87811bc63bdc6fb4df39bba37ca710c5e70bd6028c2324ddd8cc2198c6f3969d1bb937ce71080bb1b6e10343e587b90bca179c91b8de32b0237dc96f8de70ace1abc6f586ab1b0617bc6f952df8bce17ac2479312a46f179c2f5803f246e379c98984671bd6495696f83faa46f00fc23783fb11424af4ad88deaa433246442292bd114a19dc36e83f69bbf17a42f386b50d6e37bcb388dde9d07248c3284e6f846248da72cc31904bd38c6179838a9c47130c60c4e21acee37ba6d0c59f0b56356a6cac6730ca124de90c865689c718e44e840bb9b2a103433189371c9202ec6f78deb081a1f2c3dc86af09c502ee49b80bb081a02c43e587b90422086461384671b4a378c2468deb1bee07bc35586af1b422b0a6d2c0372d320fea271c3eb0bd2179c35596551856138c61849379b2a02ec71185e70bd6117430d845f003a10343e587b90d5e24dc245848309123b54b498e82926f198c01b85e50bce3694429884f10464af4ab396390cfa06cc71087770baa24dc7374da58cc600dc12992d9050609ec71896391b4938c6049892f24c60a4415392ff1b2e06147014e239b2a198c01b840d08ce388c0d99567104a208c49c88532c72094c96c82831b4b36940c28e589c47119c6ca80371c465a84ab34e238176388c6ca49378cc6024c01b8ed524aa24bc49b893924c6208c42a82912b7238c412952558cc617942f3867d0b3e16ac2d88d5a9c630a9c07e82831cb20f641684e2388ce198c0498037081a388c24692550eee19f4732893704a64b64452828307f65012711c4670cc63664b1c867d1c463b52717d2bf07f5388e2f285e70b3e543c6174e218cc617942f381c51b3258e433e968d1da9365605d969d081a1f2c3e087b904323774ae6967b1b2a0e2471186af1c5e1aac5618beb072619fc6ccd2e325a53656b4e8037081a5734b3d8d951c6a59d43e587b90d5e38bc3558d990cfe24e442a94bc9b3317942f3859f0b56360a6cac40d2d3a59e46ca8e311c765a042468e270a26514414182851b323882b40c5e50bce1742b3dc5e50bce119c24585d11c6959d601b969d0bce17acb3d8853109e208c95e80c1011e119432d9674acf700dca5ec253050652f47105675ad3a59eaae6c0372d3a179c2f581b32cea07a4ae68e351c42122c141825310a6213c41192bd0182023c232865b2cf758e47175675836600dc0588211043207ccb4f969d10462294b3a8467091a0fec7135675ad3a179c2f5845f08ba023c30980c127b2122471355cd836600dcb4e85e70bd607a41828e35091652f4429884f10464af4060808f08ca196c30986230cfa236c3bb86fd1c7552f601b92d91b3306146cc54059b3606147284da18bca179c61b85951861102e2518dfa8177102c05d8da108ee198404a80371cca095a76dcedf1dd63ab6ad884a3125e499cb104e658bca179c429884f104639926d0c03725a61034b3c8eb901621f2c3dc8853114a3ab46d0961d1cfa109c74d8ebd0d5e3ad429a89449d5b21349289405050a577475a4e65a57a030433e8e3783665a326f2c73b29e5376e3cc81570ba536560f485e50bce5a3a67bc3d9060a0eea545c2330fca0f5c97093b889bf) (ReplayFast.packedGroup 6 0x161aae7c213041607baae6c66708c957060358224ab4b0f3c9878966aa1f08dc0758224a97f3cb49988f0ea8ef048c70742618c7209829efc2fb05f207c290ad37f242a09ca9d1d46d05e94e762f580ef044923fe47f88d89af317742f08d7895ab0e3c56a532b871e2b4a991c6970c55180e2dd84492996180c104820d0b124b663df926ca537038426694e9267525e63f28978a523038c262868709514a2e36486f69def02ac2bc84629dd700fca3b4edb81420a8a74dc7b70f7e1e5a749c7e70e9939f63b482e3074a0e1c10983309cf308e41f1493f8d0e24fa726c35d0319387e28585230a42387c74b4e3b833208b40e54e03922a22649664db188d6128c67e4d9d89fa1854ad24d0f8076343a69fcec92d3a38ea5c9c5e90bce575c6d8487987fa084410c8e031a7e21e46e780bb027e10f45c981ef01763bcc0e087cb0f7217942f58b0915ee3b4435784c116152e4e3e587b90bd65a4c75e86af1b3a3b4243ccd3f1c0659dc1fe87cb0f7217ac43c8b931b963b9c05d9693087a3ae43578ecd1b3b128c3558d2c97270ff469f8535172604fc05d8d8f128a37225c9c3fd10f214d43dc85e50bd21f1c2f58ddd087a349c6a98d8f1aaa1f842608b930c9e355c3aa833b12f233641ad8c8090f30ff469f88790a0a14d42c685e50bd2084410c8d9d160a07bc09f80bb1aa617bc6e44d9d8a0a14d42f285e91c9a16546a948798b1a34fcb3b85e5042208646e580bb038204fc21e81ef10f23b3269fce032cee34fc1fe958125be1f2c3dc85e90bd61abc6ce8ed51dce3b04732c6ab094614d469b4d9d8f961ee435785e50bd6399473c8eb91b3a3b3273cc5e90a6a14142b38d550d563ad2732ce4d0f961ee435785e50bce3b3435585ef1b0539362f485e70a6a14146a84d3f9c06560496f967707fa179c2f58ebd1de63b8c2b38d8f1da21aac2518d3e9c834c4c75e4e2985fa0bca713c353031938865c98555172d387eb3b8e869c1f00ec94582549c1b07949ca4b9997122e5c2608b989c1759b45844e099a5a358c2618a789c0b00049e74e0387fa10242144db9ab023bda6cec5ef0d56128c6a248798bde2c22307c94f0ad34cbc4af443d887a59dc2b485210a2a3b8a2b4c43d2cee15a4743850b1d1510f601d856907fa0f9c23a85e90bce17ac6ce8e091d2e145c74383f3264613f49c08e3f023e008c00f861d0d62188c2328e7d087a366c9c1831725fe0b7c43c860f055e19947134d9d8ad204fc1fe83e708ea17a42f385eb0a564e7470f83f3264613f49c08e4d023e008c00f861d0d62188c2328ec91b3a0b7c18b8272887b0f9c02a92d9109622a43fe8849087a58a26cec8790cc2183a2b4c3fd0ad218549c0862d1b3a3bdcb498db90a2e38122b4c3fd0ad24a4cb498e030a46142c6dc96771c0b3b2476d8dd89c073af46e78ead1da136e66e58eb91d5a3b326cecd9d1e06145c7734d9d8a52144477745698ad259dc6ce8f030a463bca6cec5290a3a3bea2b4c5691b2f14742888ee28ad33b9c2858ef289b71e642e943fd9b3a37741fe96791c210ff66ce80bb1b7215a46cb803108ea0fac1fe8eeb0d6a136c7058e031092212c96c4e038cb638847148e9a89b717a42f593d307fa3bac35a83eb1b3a02ec6dc847509b621244918e4089b7196c3308e211c190ff61f58d9d09b602ec6dc85e50bd2179c2f583fd1c0a18b496f92931b1e380c9e98e0d1c2e383c70a85670bde356a701c5691b2e00c414285e71c063a6c74f85670d5635721fecd9d09b615a46cb828508ea17a42f583fd113e494472093d32bba3a7a720c5691b2e0a1423a95dd1c1d38162f485eb2521136e6ee85e90bd659e47088e0527a6136c7208e7889b702ec6dc8ddd2cf238442f585e91c0a4f4c73283eb0ad2365c018828508ea0fd496f8e031d36363c2b38e9f0cc25a0caee84db297d3996775850f0a263aa477b8e789c0b3774b3c8e111c0a3bac2848e149c0b3774b3c8e11017636e47028e091c83141c70a4e058c5a4a4c70b85051c29380e73c8ea909ce5604b4984671b723a6c12980950cc239926cec569027e084410f818a8ad315a474f86ab0f961ee435785e50bd630dc60a84c3011a289230fc257028b214c9a381448ad3187cb3b808d1b3a377470881250bd617a49e984271c123854290803d279e383c45092bd114e21542b4861b1d2636e4b268e051c065a747204e038f96088c15f929b0506380c1ec82c89d273884720d5b11c1936762f585e927a6383c2138e091c2a15a430d813f2cf202ec7088db90a0e388401f847b0d5657b4706487b83ca531a30fc5690c3e1ee42f487c70bd63bac6ce887b27a6109c70a874d1c121ccc28f8e0f1c0317942f58d65011a53da6cec5e90bce1ad435b8e112646367243dce0b1dd615a430e861b08ea21ec70080bb1bba36e47498e211c223a6c1f588491c5319944838e289c033bac70a958312a62154700487b929621ecac18e1490f7248c23a8ddd10f6061470187350cad38064a7825110f737741418e408ad321ec6ce8e011c060a0ca358e1107d615a423a950f1c524f7c73c932b1b724b7c74d866527463774ae08eeb0d6a21244258250ab831ee43e3862d0eaa53b2995c87b1b3a3804701828328d6384405d803726554f7e43d8d9d1c02380c141946b1c220fac01f825510a622949ef8db90176))) (q (ReplayFast.packedGroup 6 0x9e485140dd89560372bdcd22d03212a3e4b08033151d5ede35a86e0af271b4cbc9408180620202bdac30d0f2a0c4253fc7bf0f6e29fabd9c19729215ec68b59179231659547d84be3871e2f8abd7d50709f95b5638396d4af4f5e9c56157ad8036009406d57ab8fc60f5abd4c2330fca17e49709400af4f0e3c5f55759a72e5d649bd57a58416086c08e4cbb8a3e486229cc7070a712b8665d8391072a2b8265dccbb071e2c8a65ec75b0332167c2b74889a8ba22241b74ae3997a0e441ca8ae2997b2c941c78cbc8d4318fc35057a393de295a9fbc213043602bc9164a478462291a8ccc6dd0aae168ca6a4fc99f92122c8cc4a47816e16a49fb49f180be098a4f7c9ef13e20e4c52353a1a74218aab7fc7df2dfd5e8602080d493df0e441ca89eeaf3f12fc6a2579d92ba542abcdd1430e664512bccd13f2f2f47bc39a91ecaf2b08cc2fc4107820e17dabc9c13b0a015e460ab937caedf0b8cbb78386918b1f5c462578f94820e544f64073883a01caacbc0152b2d5e36a3382509ef300dc7bc56ff8fa633ca1b9c7cd0f961f1419c822506e61f343e581332dfd0f4e3ef83d299632ba4658839319e55e2e37d8796af1318fc21257878d920bcabc2c0ef09655b563ef96d4902b00c440a578380da5dd262ed03b08de40aa62ac70718a92b5e56b838f18b95dd63e687bf0f961edcbba57818cce1182bbec09f013a0892b43d6872efa2822bbfc04901a54b0e3e687cb2ece51c4961577d8976281abbdc66905415de62d48b7caeef02a41125775a6fe09d2bb9c5a527715dc62aa970eaedf084c19a576d802a007406d576b8e6a480a2e5c5cb27e95da611896d0aecf19a414f57658f7e1edc3cc56bd87460ba4b5e5617ac2e10a2bb1c12f15b10b9e1a782e692cb08ac1ca896512ba5d12bb0c19507155d7e105854aaebb2f1425d8bc2aeb72abc1c78bbe82eb0cd4199817525fd5d660d582a0aea71efc3e282ed2ea60ce2babd70f1451210e2d88842aeab573424c575384260e2aba8c1a307460b8c1c3574f84920934199574da7561d0aba5c7bf0f6e0ebc3cc5749aa921d741c989630f0d24862f093f10eb623dc49053238d364c8aba3cac3072a30faba2c7d30dba1d02ba1c1af076d5d061828798ae7f09341f986d30c5527064df89c10c555cf60b6835726e10b9e17394428e8f1b1c37d47438e8e1e8c3a1573b860e4d12b9cc6dd0f0d5cde11689f0ae1b17042c4547f8a9a5c342a35471814a0a822b8c57128fe51c2b9ac75b0332210e3c3884303915cceaa4883aae631b745a7572f824a383ab96c39515815cae2e6879aae5306942e18588ae4f1714a1757258fba17e2b91c75d29a95c8617192aaae3f05e419c571d87565862b43c5ed09925a1ab8dc1650a755c663db87c50e994f069e085f6ae2f1334b8b435586aa1d3ab8bc4c114395c561ce82f706215c4e1d083ab05e921fe1e0870f10fe547ab88c7d70b4617d2b87c5ab072a4ee2b86c1730a015c2e17196649003084c19c47ff8ffe2002b84c5890b0606a49ba57079a96362425d8d24ae0b4db49ab57038fc217e2190c87d06415c0631b9468aa6700c4a9946a188321a82b7fc1370449447688e8f9508de3e62b7ec7850f06455ab7dc7791235202601894bd00aa2022b7cc179066d5bde01f82548db31b6442556f5874e1e6aac7c03f2b1d55d6aba884eade724bc49c926310aa497c1294107a46a041ab2ec63d2cb95bc609b8372addf08ac1ca8964addb3f6c24491b0add723dc44956e989822cea94ed29d088958663df87b72c313bae2958eeaadcf00041fd4c7f98fe28fc2618c8eadcb0dc41db56e3941e2824b70c4c114195b7e0368272adbb124c06d56cf813e5b3ab6dd2f506715b661cf94e6adaf17043cb531f835e0e2a677c07125fd2a3e98f8080864f01b41934a6d94da2a3c25d8a6099a7334c2618ceeadab0f4cb69c95d0e895b46384963486e70dcc17a5689802a5a22b67c1d301a55b3695f83f8864f0c9c13956cb813e074c06d56c986020cd2b63c8a908295b1609782f2ad87498c4af56c183d603629dcd3b925c223e2061c02301a502fe0618003017d5afe2618c14ad7b068c1c356bb89224bf2b5ccb2f16820e4459656b78142035ab5ac13305e55ace02080d6acc359841fd56b1801a0302b57cb4115320e5459756ad803a0a82b0ac6bf2c294d2601b9348ab2711acac9567b8e3259eaad2c22f2b49595601b963cac6b1f4cb2a55ed805a58d2aa6c46f2bd9537e26194deaa3b08b4a8e5503869e540a0fcc55503f14a96aa692a4ad57147c9e7529b84624a6a71dc5951c755aa608b94e6ad4f00dc1294757878e1d5aa8ac5952a2951c607394708ae306742b85445846251129f8c59b27e121a62ee8868a5df0f0c97754e584fe5392aa3c7192a8d54a61c99528a86708aca19545d845a5172b52c2412605507e2e1941e92e71dc44b943ff87ca0ffa42dc24310b523e63f288f8ad3f03bc9b553518fda4d42915c5e724555a6601f83faa12f18dc31c9096ad270ecc1dd81a307155a36024848f27f1343e28b8d0ead0f2dec2618b80a4bb024c92e56838a424f3ab40c57308c559ee3148627246200a4210854caceb04ac0ad4085846e0212b36c44d01e612caa6cc72129b1599e36482fd0df559562ab9666ac9b16fca2c48c58bee231425455d7834a) (q (ReplayFast.packedGroup 6 0x15420855c988d63b1c2418dd7014657240f3847f1e0157267318e95009657ca731c5e30bc2398c6d995c91d5e015420888a9113a11ec4b055c988f63be47318db32b92387403883ef0492178c2ef85dd2d32227444f926711aa232c26881031bae011cc2d8029011e028c2208ec6b0b7177c2f0811f02623bb428384ea9cc711ec2f085dd2d32228c47781851cc63be42b0873b1e0961662f185e1009a019c2088eaeb06b178c2ee9834b0af1afc278585583ce4fe2c29c6ab099d5726029827910ae03f40818dd72b92119c23c985301b1572601995c907f5614e0f38f00b0a31afc16f584f81064dc2c26c8552979612eb8194a30a7961263f085f6b08f1e0c33c48c781ce231a63ec4cd098a31f2b45c0fd0d465a2ac22c6e90dde4c8ac21c3c90e2e1f3ab1fc0ad2c7d610612085fea65f4cbc12b583f8e3a1532a71c37929c560f6a3682f0910f065c443836eb0771b745e858398d9e1b2c3e758378e321f3c367854eb06b5a6426788cd114160ce36286c30f9d5e7611787df2f3a0f5ac18c6b7025249c446e84eca7d71da41c54cb99af60e4465c4e5f81ce4faa72ece5f1cba0892c17c68d04b6259ac16c7130e2218aac15c7f306b66072c10c22f3041454e8a391530a26448ac14c357256d609e38a982588324c84c11c21b096d4a1eb1992872c416086a95810cb03f1064218581d875239e2a3fc7670ec61ef474986ef28fe107c98058178fc2605ac0dc7e70f2d606620c94f08e7b1f6c2669817121a243c4ab89410e7a1eb43565817846213342fc40bf8cfe51d405f5815804a118ac09c69330231fa4357580f8dd23a4ac06c7150a99602e1d194f8b0131fc42fe58078c861f3abc5c6130c465e2ac02d35303dd600e0aa815107964f4411281a128755e2e3b2978ab003092415f546f845e0f52463c68d28de231c15657ffaa56042a0c4c16d0311051601d814504a95ff636384faaff71b2417b55fd977e57f45e956d3ada60f5abfcc66b08b95fde1d483591cf15fd63df87b30d5d5b6e0bc94d9251e33bcb6d568b879a0b42463c8c710dd567643c840c917b09040a7c7f124fd05260a7800502912116ace824e89c30fac22188bf117a004c2708844a5f71f84b454a9f87222a7a656c3ef25f52b965728cad0726335a658caa116f20e4c5b14ae195c232c258dc5a50b1e2c6ab93c23d02ae54b40f65683805e5a0a0fcc58f03f15bfe3ee96fea8971a34a2556ab80665aaab7cc7f12a410b9e38d82e6ad7b1db4b5e55478ece5c9aa77c7212df133be3238cee998f05ccaa34c9d874e53ba41ac1251069324e34f869305952d765ae8c9d1926331a64ec33d06863272649c34119255fce01e954cafe3454413d9076afdf0a0c13b90aaa5f718fc315491392264beabf6d14304f641cabf5d7eb08f6120c7ca57eb9f36122488f57e98fba17d2bf3c1a52a6d5f9613b90a2afc709ec83e57e1a0f209ec8aa57df80824fe2beecbd704b62eca9fcc49127f15f6e26384bd13a95f666008c090982302a5f1cbf117c62adabebc27b1fa55f568af97cf2b1d5f4e84f827b23d95f460bf82248a8702342a1504fa41e3fb42908507209d5f3e8c5827b210d5f2ebe59082af9b0944aab86e6af9709ec8be57a780ca5f227dccfb91679408635a9020aedb464c13d908cae8341fc13d9162a12b46e413d90949957423c13d91a28a87150cbd293710a865e94655823d031532ae3df87b706125d0264ccc99067a0d0c6554f259e4a0a1413c90aeae97190413756e985c64e5ab6ecb2f167e0cfc5954b5d970a2dbc19f8b5c9e473d8413d8f229f735ba459949139226120c23d8fb8a6bb4cd49ae925c993333c41a08c98ab4f026cad354898a1614748fe504b8a46146c284904aa7eb5e9c5fd538797ea2aec1c78be69e4b3c9413d8f629e7b09e47c34f2780be4e1a785cf0b04f63c4253fcc21183e1304607499ba45a4eea4c2d2b5007e52222a1c5430f7e1edc0888119058e10cc1f6804913363c9c37a86f12b02266493293f50f3629fc06783a51e3a2612793c0490f9a1efc3e587b70f321e5c24996cb044a5d2c3db87bf0f2e124cbb6869302de5e24218499b80920fb434a87bf0f6e0924be4899b133200741d796dd0f2d2f561a1834117a9150e3df87b70866150c376c7992b021e6a2a1c43307da1edca908543074a0ebc1d58f270dda1bc418083072f9e3c744c297ca9e4f10cc2a187bf0f6e4a4c3cb4f1daf9a3c7414182771e4d3c7678e8f3caf9b0a04be657cf8f8a0924320936302ea09babe6c28504f241eabe5d36305955f2632092feaf8f190415b92fe9e3b09ec78e571d8c72586613d94688a871bd430987cd0f7e1f2c3db96192e3a5d2c3cb811102320b2c34f96bb2f8e1004024976d2d960894a9084310ba25e242a1858aaf8f1edc3df86f50f2e5c74165869f02320444b0c83a52e9610acbe397892a760c1498157c78f9a1f2c00e801f00de5db411285c103615f1635b86e4af671ad43725665acca3d3413d8f1eaccb09e4142908a933f06bcb32499d8612062a4ccc6f51331266e3df87b70f3258644ccc6ed2761265e1c797b2930b266c4ce899f0aae266c4ce8999130a42444cb57c386ba1d42bdfd7bd2f7d5f0659d9399165d5ef614097bcaf7f41cc13c8f36a93b12aca4e57bd84ee3c82bddc027049a4e5c0d844ab850a) (ReplayFast.packedGroup 6 0x3b944818e4f9d8e3c126a7c7331a5d2c066fa85231de124d628d85291be123ce46688ac888f178c2ef809b0cca111a433c5e30bbe17842ee8d6f083234f22dac5230076240c47488f311d622a442a894d2b12572412a959f1cee393c13d8eec89a3219c44d84d1126a2c0414294bd0d5635142da80490bc61774429884d11a2494426a865901fa1cccc298eba91a71aac2f185dd11a535162f185dd08d661542678d0f919622da580c6ab0bc6177423388d3899e6134469493589a2226c43386ab0b6a178c2ee8d0f126a119c249848f099e2324467926711de6154481851b1d7d24d6433889b09a2343c49a87330b6a02c42f182030f4a35143fa93272a7e1abc2fe93a70f8a1efc349858d2d821d343cc8d4f160233543c194909a8b226c43384d11a1e24d43998d450bc617842ee8d351af238ae3498e1b8fde1aba6a2c89b10ce134468789350e6616d430985e30bba35142138dbf1a8e1a4c9b586af043655026dfc7ef1b3f1c543a64d458bc61774218841925fa33ec2358d9e926b134444d873310ce1aac2da86110bc617842ee8401126a36fc6bb981f1a8936fe02484311b7e5c64b7c814f0fe2083411d874d01aa565c38a80a32ac136fe2f185e11a96607c6be493589a2226c39986ab0bc6178449a8d1319fa3494b8c9826926b226c43384d10b6a1ccc355847f08d6364475f81172d8239a43c192d1014238ac3318679126a24c449d92510dc218243284d9181464b42687c6130b6a1aac0248da9022e36446df847f08d63bc475d96c10146561c73880d51dc21e0c0d981e71a1e37c26dfc5e30bba133c4648427115256247514d918bc61774233848f099e3aec464926730a9347639985e10bba1582481c5e10bba59422dac5b50d5623f647e8d9100620a1412a884d24a219643998dcc91fb109c6df8dcd0b8b18dcac4873311523a0a2dac5e30bba1aac241986d099d1346433889b0b8a374c20084d11dfa120c3c085df0bba4b4c42989030b6a146c77a44d191fa4b4c01b84830bc617744258853109e564c45488d511a24af476184d1020636bc2f185df0bc2109c755840f0822181c304800b0cfa13c43bb956f1dd123f601b84830bc617840d992d31096214c4548823018257b40048daf0822109c75548fb90aa095a2e2c867113617142338493091e3bf4761878130aa499c497927a8b8b219c02486131136177c2ee8e6703663be42e28efd0f0223f42dc808f014623ec70d8ec28b8b177c2ee81eb0b8a39cc3c18d1d0b7e348a47ec5e30bbe17743c085b911fa232c97384d09df306cc23f846b1dfa3b0cac381e703d63ba46fc8e730f06343a733c8670092178c2ef85dd01b6023c0518ec30cc211ac22388b71196619c26848678c26226c904986510ce120c2358dbb1cf6561c7428ef911be235442a894b1e02253c6f0804727f1219ec3292091136178c2ee986b30de212c464892f09a2133c07e86a330e2124473d86612666399c0f59855117e219c4a78de1272a38949f4895eb0e303f4c37894b125e61c473d86612d824ccc733587181fa184cac38e851e020362c37c61324ce2354c2a8e7b2b0e3be4742586ba41261ac6dd586dad2e234ac35d20930ca226c9698e8930d617842ee885311e2156ac35c0370c2a148c2848de11d0a4db42b98e7b30d3564c969586781fa0362c32c89b24123a3423f85e10bba3a2428d8dfd11fa618e475855ab0bf06cc0a4585b8146011c06b58538146035ab1bd5f126e9110645688a911722274220800307f517162ef85dd0b8a4fcc68c4e638bc6177c73153e9854e0b326fec5df0bba37f2904c47b2b213c162ef85e10d6a13a2780c1e703d63784af58e669df31ad42ef85e109d2142474448ff8bbe178435a850f1df223fc2744ef98bbe17743c0850f0b693bb671e93191c0d3a5605180289c3b027c94c4dd78bbe178428986b51bae0fe26fec7810b69375e9f484e89137226c6eb847b1d29375e70e8dfd1bae3bb477c8e398bc21774285855b1c723b1e46a88e89baf226c7828613090611fc2358dd71e02561c7634f059136119c78295771bad3c16241889a9d5f23bc4574db3813a028c936489b91363a5470e8dfd0bc6177cc298db31e0a58dc46488d31152499c41295891d5e617c6eb810330b648247318ec6a41312349048f00b0bf562475798551d8e123cc2dc28530b3178c2f08b7b08322dfac2ac5e30bbe198421f58539e0a58dc46488a911363a54ac484271d5d56262f185e12b1158de78285dd0bc6614a44dce1d1bfa226c77c55c98506550a44dc5e10bba14849f6889a9cc702542204e398bbe178409284ea9c3b3c1470e8ec72b92178c2ef8661087e499c49795b09c3b57247318e950096178c2ee985f080e1844c2d8f05109a24c435584cf119222a470e98551bad3876b5394bd259609ec6d98e391c3a6164b1b585fab92398c74a804b07da177c780985f24ca185430c8f050d563be4c318d0526da141477658639e02178c2ee8ef93082341c67d8d1f0a0a528422b8eed30c304c4014585f9e02398c74a804b07da178c2f085dd30be11442278449308227546958d3524623be42828eed09e64e861f684012741617ec208f011cc63a542f185df0bc217746b78d3d1ab611340258ef90a0a3bb4098967b26d961763fa9328b0b757242f185dd1196133c3558f04abe7))))) (q (q (q (ReplayFast.packedGroup 6 0x1864932842889030f5c4ae873e87e30fc41f98cf51c2511e61f98ef108f212047448dcd0c5a482a476c5c511a6153c476857b8f7a1504627454f8442086c2ed87cf0832153c2bd84b09a3b171422494b499eb18b447f4c8d8c3218a437b4b01941a132c5d449358d8e4d5a469c5c52971233e1f886c70ae618ac2fe89ca916311ec3558e9091370fcc316876e8b8b1f14a6244b589e6152a1f9c3f3275a0fccc2085c507e612d43f587f50bc616ec44d8d311a5a19d467a489b8b8a0fcc2dd84b50fd61fd43f8889b0bc622c446786751831233e6a686dd1a951dbe235847b1cf512d625a84d18f6e1ed4c1244b587e617142f185e1096a13443f887f50fd634e46c08d7d0c06135633a8d1489a34eb41f944b587e61714268889b0bc617843b788cf0dba12d42fe927f0b7a083469d88d324d912d644d88cf0dba1dbc1f985c509a2178c2f087f50fd634ec3018d1709aa12d4469c9351d31233e2f185e11a4e17141f986030bc2340c9d687f50fd6355433a8d588edf1c941f985c5113617843db85fd2a4216ec2de876f11a61a4c68e84d58e4a1b7446784cb1afd116e1af82d087e7226c58083f309aa32321f9c45b0bc217746d783f308b617842ee8dec87e7116c2e284d10bc217741f98dd308b617842ee8dae9603116c2e284d10bc217745808d791b5e0fb42f085dd1ba7354c27989dd1c2535e622d84d51602226c6bc8dd29bdb23b46a94dd38bc217742188daf8832354a6bcc5e30bc2109ca788eab1dd23c1446b88ab081e24cc31894371c312c06580889b09a2171422d8daf09aa35e477a85231bf135e649a83ed0bc21774025813124ca35e46f08419083a277c014876b299d35e6098804b0bc217742e085c302b6374c6bd86dd1af20d743a94dd3883253143e284b09603226c26a8ea309aa3bd249ac44924ca012c49a8b010ae6374c29185171dc1374e6f885091bd936be22d85c509a2106c34d84b108922326464926488b7178c2ee84d109aa39c473b845b1a56226c77a8daf1d86146c77e92931ba6040c01692869d471424774445b8bc6177422d8d2a93af06a4014445b9cee39c42f185dd13ae27542f08d350b8a1354268889b1dea10c42848421083e3ba427a84f30ae618ac22d8029009624d45804e999d32147c28d85091d1a15cc7424e999d12144c2928ee10ae63bc2741c35d031d39de73884329ce71f9cbe14e719136134426a85c51ce2178c2ee8d2b191b323477a4e718bc617742f08d35084e011477a8d2b24ca146c77e85c11a9205bcc0686dd1a8d384e99184b1096e115410d983f0c55381e109821b25b2162a654d53d0a95313e10a84ad0b1517162f185df0bc2177462785c51ade34f443388ed8a92151c10d87c5096d17162ef85e10b8a23b42f085df295217146ba8e7111351716a548c4f113632a47038e1308321712709c14f0e2a5d7a654d4a9189e226c709854b0a8e082c0a784191951384e2f185df0f6a1f1493f820d1c2649b46944e13989e1ed493f820b0a920fbc2fe93a70e3a1c5438c94a909a2384c44d4e67b02a18aa709c5df1952175c4ed8e66989f177c2f08c4f1c2639cca548d749ce7313c2f085df1c26226c9d687f11ae639c636e8d509c27313c44d8e070832384c45e8ca89c2752a46274e078482053c93f87b50f6e1fac2a69823195136161ca80b7292132a62f185df0b8a34a2646c51f1d21313e2ee85df1ab617742ef85e31a7a219ca788c4f0bc235bca6c8ca909a2226c7388d19191a360c2658a892f0a03bc25b87c50cce15342319783002e49945d3825b1c26147c7034c8d90ce178c2ef85dd1a7a17846b7869326d612c4c13821b014e118c6c293210cd61b743da8d87191a4e943cc83af0ba139c62ee85df0bc634f443394f1189e17846b794d91952278c1f9966d1cd2086c9188177096e100cbba842b00862e9c12d8fe89cd360fc99087c50e3212c4733c44b0c55393e10d854e9bc312c425987bf298136a60d794489a8b0eac1f148d38bc617844694d1d94e6132c6aa476f9a2a345c36e8d028b8b178c2ef85c48ed71dac3b7862a92071a4c93648ff88fe11ec74648fd81de12da476c8bd1ae5234e6938d390dba34ea467ca870dba2a12458cd010dba33fa2e2cd410dba350a2dac2af19dd135644d8e690d5613442f185dd09aa35142e285b5119e18dcac488ad116224ac4668651099e1ccc2418da91d11233e73b8e99080e232602284308b8b1aac2f185dd08fe133c46488cf11522404ac48dfd0a363a8a2dacef10b8a3a9a26ac89b1cd21aac2f185e10bba16d447e84d511a611fc47f8ee10e66146c26788ed0ab123f62f085dd1d123a1439985091c9e156226ac5b50d56134444d85e30bba351447e8ee11d7612349ec8df10a2e3c1446b88d51196252c26784d52bd6120c07e8e711b9a07ac02480a301a923f63558d4509a2226c47e85230a1237b475b848d27b123f644d87330d56240c47788eb1252253432886090dc5234e7788ee50a12399a2dac89b0d56234c2f185dd0b6a133c46788ef1a3916d635588d31a8a226c734847f090623f473d8e8d1b7615ccac3862326da16d46f048fd89061aac44d88fd08ce1344abb48d39cd2134474488d308fe120c7788da9a5263732469ce691d12234c2138da89cd31aac23d98348883178c2ef844091db23344764e679de2) (q (ReplayFast.packedGroup 6 0x1ebc74788431d52109c6d694bd109e4af403e92df2b623b0244dc4c71825210e3d78e8f00fa3b5496f8ec10bd217ac2518c1100fa1ebc74792df1d823b5425185e50bd6304c3d78e8f00fa3b5496f8ec1094617ac7798551181d1ebe01f807d0bce17ac3d7825310a622941fd84672626379a1ffc4c5182501f66e880370f5e01f46d68dd107fe3a3c2138ea92d4e2134928840d2bbe3b5221cc4cd17150ffe6e8803704a6214c45283ff08723c0cb3b8ee70a0e3bca21cc52b0a26210c6fb407d9ba201f47608439006e094c42988232d3a38d499a8ed4887300dc3d7407d9ba217a42f5807d04f2385c9e98ea900ea374411185e50bd208442f5889b1daa047477984a314d629a42a88a6680fb10e401b825310a6206444d807c887317a42f5805300aa10e244dc1031da9210eb3c8ee68f5f1034141828504f639846d6959d1e061ebc421843d2ab21ccc7794843830a37da3d7c6b70d6a391ca358ee68f57131cc2447a5824a145c35a84ee8f47123c02480d48db31b6412947a1847618123b7c5ab045a5352361d81725c25eaa34ec59912e9176e2cd94c28b8f0e849bd457b8f461e8426c853b0ade0fce47b88e486b70d6c6a243d587961a743e7420386160c1c0c641fd82da5b220a7c3d507e6080c0a782210b7607f2110c5bd0c5a17fc2fe82090fe255f445841fd87aa053c4f285bd07e6080c316932704421eac2f181fd0f4a17842bd8ccd15f2277c47f457b87e6080c31683d5029e499400b822113ae49fc3d787b50f66188c36384611951053e1ea94a904060fcc31686c30bbe178c11083d50bc234cc0a79265008a4f9426a85d6829f171c120927f029e1ed449a86f684070f54993822107e61b5c3d585e30bbe080c0fe87a50bc2176c6998ccf0d8616343b78d430482053c6a08d290af6172457d839510860f4c09f833b02de4e6a2bdc2210bc6177c2bd476f87aa08842f185df0b8e15ee67c876f262615ea361d84107a9176e1ea824115060fcc36183d50b7a4c9c11086d70f56178c0fe87a50bfe053c2c685bb113632fc68085db19fd226e309822111365aec2bd4a8387aa27942de82210bc62c0c4eb85ff0c0a16ec57f867515d9275e12083d48d870f544f285bd264e08841f987ab0bc607f43d285e113ae1b0c66689df15f127962df942893bf34ec69386d70b620e5445e86f91a720b9c1e9833f193d1b0e1f986c31269275e1ea83f311ff09043d745bd8fd616f42fe48b18b0e1ecc2fe47afa4fe17fc0a7878f0ded189e0d689d68bf7010474a45c58e2a535a2bdc48308f636ea26ac16f090308d40c543d58442178c2ee8c1284430884268857b0902180c11087f90fd61fc41ea83f30dae1eac0fe87a50bc217ec26a85c51982345cc20858d0b7e1bdc578862d0bb70e541e98429068661622e2c5fb090208843fc87eb0fea1fc41ea83f30bc21bdc316889b11fe16fc2e288b11afd17161f988ff0ae61b5c3d5820303fa1e942f085c50cea11ec58a8ce91d0a3a241ca850b108517162f086751aa913562fd84810c0608843f587f50fe217846be84d51b01120611086270ff212042e283d50bbe17844ef833b0bb5189e11085df0bba178431344818442177c2f085dd0902189e2688d6e890317142f082210fea177c2fd8d710ff2120467245fb89a20882240c3f30dae1ebc0fe87a50d5612022edc7b502de0904b82818c8b8b088426885df0bc217746b787f11ae511e612285fe87ab088423c87f90fd61fc41ea83f30d921ed436b87ab0bbe07f43d285e1173e35d46728d73308216342e283d306760cfca218ca68b8b177c2f0838d072a0e445889217196d0f4e3c3945707a511e62ee83d50bbe08843da87b707e61b1c2f08d6f083227921eac3f30d8e08843db87b30f6a17842ee85fb08920f542c395d7042617142ed854b08f2354c58985af1dca142c2838df527ca3a322edc5c504421ecc3db83f30d8e17ec22483d50b0e085425b85e10bba106468845c584421ecc1f986c707aa161c10485fe87ab08841f9878f0f661edc36385fb08921eac0fe87a50bc217745cf83d50bb2176c6bd8d530c2a1edc36b87ef0fee1be467396bd197217122fdc4b1189e49b22edc5e10bba35dc6bd86751a210f565cf822107e61e3c2c687b704061e942f087f50ff2180c2df85db096e03bc2fd83d519d2344c58a8d8515050f561f986d70f5607f43d285e10cea2bc4660839507aa515c9ac45fb950e35fc2658d168bb7180c11083f30f1e1fd43f886f90bf616fc3fc8b9f0d8e18a4313861d0f761edc3d985db0bc2313c936857908ae0894173922d02b2022c0c783072dbe10cc5d186ab1a3a33d46ac4d1d87e61784355867519ea340a5d1cce9162a35fc5d183952cc933d636393e51bf23bd42858ee8973f08841f986c70f6a4d5a4f2ce4f096d2786aa1803b2c09277e6728343173d259619f896491a706bc6d484ff11a525b6932891291db06bc469c773070d233e1af823f07c517162e288c992da22641ea4221a75a08842bd45c593be27843c385ad1a221124a0f84b108361daa2bdc5e10bba30a21f8c7152641088611088d304360fcc2ef85dd07e227944f1841912ba39a42a7c8c908510fc6469820d24fd088646985c51a3a153c476857b096215cc22a871d0442176c1f998330bba0fc4467895d8c5a10a21f8c3f10036) (ReplayFast.packedGroup 6 0x5272acfc35f05a5564e3f7874c9c071f9470155058e1e5412440c881109955de3f987ef059d55961c694008a5b13642965563877a0664b0455618fae17d2aa0c39f1cf154f62d18a8a83ff14ec0ff93e28e831c2419f87409dfb1d741198efcaa3754141f9869c8fff1ffc03f550589b25c6a9c8c4bb2721380e7019794a9d31a2497d54d586865c3aa69c7f73039530e1d194d2a7870e4c9e154c18f660f8aa5cd71326ed40c690890310a1646a2816c505205945361ca8cf89cef39dc28f850722994aa635f92a8a6c308d40f68ec784260632276d3610a6a04a435f8ec709d952d63279268a9671f64c10549791225eaaa47d48f28dd4a6e05b929aa8e708ac0cc81c8a8af1d6c3ec8786a89b08643e7544b86160eeaa24c319197221d442c89f0a55304a41b282e110ee09a2737c4a31cc24aa4b10443b9cde605a04cc099087513c62f085df09e13ef6330951b04ad317e7de8c5ea8534c9c2e9415f82be1334978541f8062578412954038cc211bc33d53f984f242aa96ed2dd279d27c631e89f0a74f415428a91faa7371ef43cc53918b2215c29bdc0e1268708c40855335846253a42fb53218b5608b43eb855127e2525c2fa482d81c61314343864f10594c561948272a5cf0d644314f3d850a3cf2970c20907c54b6679287852cc94a8611c83ad26ed49ee23791d2a42f1a2ca2e4e6f921e48cca4644dd8ffa058426e853a87df02dc73743ed87da0fbc2144513a3ee46bc2899202a2e71a4c2584a21a91a513451044b981f212e28b2c23502ae07c257cc2e315f1449eb4a92f5026e4a0a367c6cf09f540a611c83a903e140061ab94aa9fd308d4a7d4fbd872a2b2a62fcc5f15953c0e2d88af29e030674a114efd87224662726c16f1c993be637987529deb0d4c9d74ef3a53207ba778d19f23de14ac8204eed845a16549e04ee981561192773c5a70b422e72772d70f13d1282626584bd14113b8636386fc9dab2d542ab8b4e8dab1ecc36a4ec38fce1d52760c5730ba53afe51296bf186d2e365c684c317513aee460944a9d6f36ec09d928e9d57148490c4ea982e637b2753c6c70a013a8e05280a70ce13a663e287b70ea911660798458991f1ba4377862a947f323c2648a3e9d2b213430395b69d2308d4c01818c9d1f52cc74790190a3e40a2747c5210a464592746c3cb01e202ac112482f905e44125d2c5570aa22e92744c7ed2c4939de8908509224d39ce81a851b206139c633683869cd307a40ad46438c861c542124e6188fa00e41fd4e4788f6391a727c4250c361192723c46b233538d681985232371237646e82e09c3312fc6684e17a5160c325c5c4bf171513de1f7841f02e613da709c73320f913de2a584f70c552806502833f140120d628588349bf30d94aff829288b311649364df78d265e226fac0ef120537c60b78ded8e2a152a6f3c5cd093d374e11897249ba305b4b6f48b18d6e22c26e6d343029136ee390971e926f24dc4b04daf8ae65e4a6d6d5d526bd23f620c88fc9b2b08fc0c44d858c72597a58acb1527a535fe13d965c922f1224241891721e535f6056866f054135eec1c8500922f35fc6bd848308ee122c2339103200243ec9ec93e50c2a441c882961121fe440436fc5350c6e0f9c39985090d6a35f40058415115e22a4455893b1246245c6ca86de9aff120c233848b08ee35ec8829103200243ec87b93d927ca109c30a91071e62440414287332d4e2144426893b24a2196433a924f0a12584487f4d7d8d6a18dc29a873309da235c46a9251129659226bdc48308ee122c2338d7b0032008c93286131afd35ee6be8d7a9b0318b437e4d7d9afa360424184770916142c6c291031aea43ea6c2c48321fd3606233848308ee122c311861524ca005c6bfcd7d1af6142c88190fb2d0243fa6bec483220135ee24191051af600d4a5e828510a654cc9a38819016e01fc00581469af7119c2418d7b1e62119c2418045084e441488090f7248218dc88392d30e662144426893b24a2591c3734d7b9e62011488092410a46441a6bcc6c71aeb15cc2804d738e2e60a26b8c5a512f13556a0181089a8b0e3ca054d43832e0e4c0e548cf8fe6233a6a0c7ed075a5caa69dc6130c461bf2404c285101134ce0f8958103d9347631c95ac9a2f57944a94d13a542559212ec8730d6e048c42487fd04ba49c2686c03d2be91c362f494728e1751b417b436f910a065c1b783932a925474385870d2721340615a92fe83f7010cc30410f855e59044834109821207ec0874cf98fb206642cf949099eb113cb844ce98b1a091a523c4c9148d339e308861d0df93396137826d0c365ab2667c29d014a5dda666c343259924f63f09817099a24f2660d73116ad31c6638983b18f10a263278288997304a4c284cb782525834c284ca9991a0c3a653c03704ae558c05c4c9fa246451c28a901099374c54241847b1f79313e01b98689823541461e4ba3a2d645e42519172973f092cc004b15a51e48a2588d4d919de53ba57cc71706692bbea4281ec95db081c44b891f15da326ca04867895db1f643e98346950f00d40df80c095075784b534a698c7219524efc0432cea074494c49d78de239ca47fc6630cf923965778d0d0b56341a458c639063209f432b8923247a21cc131800b05bd210ea3a95669043024c3fe47af9042052a03eced5081a))) (q (ReplayFast.packedGroup 6 0x4dd4915498f931e33e24acc959048635044d680cf12b2090c4008d411c5a26b26a0c243100235049f989b9098e12ec4dd9813135d35064ac8243100235040678e2d8b9a54dc04694269a8326b4126824b10024e5c4d4895901fa00941248d4106ca419c48b8f8d25a2215c7984d41935a1864125801b1a823e24244926521993506125824920be00949688f2d04f2264a654c46703ea07cc90e8fc927ca1e72077c0ef24d9276640087e904862ed44db4959905a256479e49d5a7e626e24e6c243292a26e24acc24310024fa43f497f7134521be400824d04964e5c4d447ab9cce244a121c8012952090a2fac14f1c59176e0a78e42851b500498782ac8487090c126824b10024e5c4d1978526a226aa121c9b9130e08b4126824b10024e5c4d489d5105a0094124828d13b241941b58959058e090c4dd8689139a42242ed886f055a037c2fa97bb136e55443148027049226c4280908509b2496c4da45f590021864124801b0b825eb44d692651f02122483f45db911e210448887e1045a09341258801272e26a40cb82490f5642240e485f5135a17044d889b70a16176a4acc987105a09244d59401112e2244447930d1cbe26bc0778cf91bea10d48418959136e489cbd689ad09063e024acc59512b127664168ca9049a09246dd89b51a82276467c4d41858e26ac4c9827704f635044df85552da90a36126824b10024e5c4d489d5105a0a349f5882d27f632a665489a6a7f720b415389d905914fae00d802501a625ec4c388010eee09247c080b728394fa69f4882ca65f0f3416549d5931e09341258801272e20b415389ab13260b24bc289d5011a3caa8b2c673109139b60a78e6c938335cc4e0505d905a3cf615382c8900320044c7882d054e26ac4e1899313520e441648249011a599277ac16d067138ee383891a9a8320b4124825b1ae6269a67cc82d054e0b2a400c9c3049a092c1c181a3130e263c40083951355279e35f92612c292006416880113ce32a612d899293cf0924126824b20ba0e0c0d195ed06c6263c4d589b7130e33e44eec037265e4d7a400c9a7049a0924125838507061ef440049db84160f8a4ecc24d04923bd24eac249049609e482e498f919e263c4d149cb847e4dda4e4d7ef2fe1268632786ac931f09341ac9351195125b61a7824d04924eba416c9931e7a26e44c7896d0492092c4d0882d0d2a0afc06f823113921f944e589790bee5ef4487807527f527362d289b093971a54c0889c30b4626c24e4c9a1105a0b0c4d549c5afae3e0a4c7c9a1131e20b24b6c9a1105a25b44c7c2c512f526362ab971093170ebc8b2496d93423cf4b92896d137125fe9f583b092db130c4d7482d905a25b479e89a12e4a25fc4e589c9098227324bfcf3d13425c944bf89d90976279a4bfcf3d13425c94bed496d93421894b928025105a118430c8249003625fca4e811712da26b24bfc97f13160924bf682492fc9262e12482832fd9260e071982092ff263c169482d931626344dd897f105a260c4c7c3591345260e314824d0c3218941248621119e4ebcbf689c10682269a416c98b137625fc4c683d9105925fe79e89a12e4a263c4bf8982931f3cf44d09725099a13144ea482d9e7a2684b9286290c32009431282490c42006cbdf807512f626bc4dc80e30fc208c4086882d104e48cc4e088c1121e50b499d84350b1a126c3a9935b01a635041d486fc931b262c169497f898225fa4c5c98b131e26ec4d082c1138a3cf4b92898d135e26ac4c389c3137213044e9c5ab27f926364d080ed173e1f2c1e5898c938b0e34bbb85c32fcd263606782370b8626324c7c98b0b8226840768b9f0a8657b43df87cb0f6e0b041e5879b0762033c11b898d834a3bcc08e498b93420b0479e82492a4202c408b80cf13163c944c689e313ba26424c6c9c5131e163c4c649c58b2a16944ed498b93425ddc0768b9f1e7a16342e98543138a26ec79e89a12e4a1f8cbca940127fa225c2608841131638ec4e9579593c65e544c85521934203b445a89a1058259ba4eec59b13b93cf64d095211e795e560cc9490aeef0e34bbb89ab2f0b261c1c789a8af0708bcbd54f3da75a26843fc8f3caeef09341258383070a08543df8b9e9e7b3cf4169575fa64e0b4ab98c5bb08c93cf6124824b0d2a0afc10686049e173cf4785572b872251baa90c0ed2a422e7ab93c675138554863db9520ae4b03e434f8b9e87e70fcc4ba551b8e1e546ab8fc89928655c3e2cf9456ae0b131c2d493fcad9309340ab83a90619423684682791e9d57b60d795ecad7f1a6415f56bd86be0d6437c56bb8fbe6082b56c3ed047a0554a1d952f018a0472970c7bd0f6a0e749708386acff0bac1c5565f87da045cb9356518d3e5e02b24c3ad10510b76131860905b9591e1c383830cda39229e4c3ed0fde4f22b20c1e72c4b028ca2053b58c0e56ca710d3b51c41583631c827b0cad4e9e64284cd146d483e26684c71435413e38986489fdb3fb4907904f274d58263ec967f07a1581606a9441008254eaaffc5ab12f13c9e1f3863d02523c9a8d4c51f0a1246a28d6c51b0a3214148d64d878b3616c42d28d8698df0e4c63755f5845a08ac1148a50abdb09341258773071557ae07c80ef059157961f6821b01e603dc0c881fb031957562689328991332241ca8ad0ab6f0d7c16555ad84e6) (q (ReplayFast.packedGroup 6 0x1e6a603c7070fb652d2532c5e51b7a301c60445679d7a159c7714a5d94ca164c52e4c078bce36f4601858f180d330e6618593199138fe35a86b71d0e51ac71f4dbd9b7a11fc2398eb49b7b179c2f593132d0a12142458dbca82f155c9d45405866e0ce41a782f4a7f7169c4bc53b98e1e5c6a970c3912771276e1a692e12ede0cd43d989daa7ef02a40c397d0a7d7130c2628d62a7d31bcc3758624a7a3077c940494ba9da35cc91046e58d6e1e0c33186e51296498c4398df8a783149424287812d220fe29dbc2f705e60c04b3453b185ee0bcc17c96689eff3dfc0b98548a7231244b605363835e1dccb3483871afa491c6d4534b8992169c9fe532d8ece5b5a991c7150ea14c3ea0294bca6031f8435652fd81c24172831c59f20c54a6e2d4929aa5ef009c4c947f98ff2505a974c6a103154b0e03795c0a56302dc97b5287835e1dcca9884ff070d48c64df81eea45f118c335879a96eb4e645ba522d81ee00a290ec34f295546a61189198a10b08d410981ed20cb031406586a0a0c706649f196eb2ddd41762668231276d3e0626296e09eff151ca6c871905e5345e1418d172bd13cf624792fd0c26482a0a5c0010016052a1c0d5cb082506c63b5838103613b663b387988e9f1f143db874e9d230544b564e43818e0472017c02f00fd323e31f980687e70fcca8243ed87da3a42577c3ed191d07ee1f681fa8bf70fb42fd476b87da1daa313c3ed0c4d270e1f68aee937f0fb4a4249bb87da51fa4dcc3ed305926de1f69802936b0fb4c2249b187da5ee24cdc3ed133526661f68998935f0fb49fb49ad87da4c8a042c3ed010926ae1f6952c93530fb4a9749a787da545a4d1c3ed287525ee1f6936292db0fb4a5b492187da4ec247ec3ed25d121b61f6932c83ef0fb40fb485b87da4c0241cc3ed245d1a861f6922c8c570fb4918402987da00a2312c3ed0c55134626893ac874b1e0433f435b80764d2a18ec6b72ab1009e013831d137d009e013897b1346067441682a705920ea44c382290756270c166896d068250c44dc96d113610c76013897b1346067441682a705920ea44c38229073a26a40cb80e107b60f641ee82cd12da269c1e183cf136a17840b2883910da259c3408e1a804f268c4b689a72aa2067441683c301fa0e944d4802706760d0419e89bf135608f4721835b07ba0b1c4e189bb0eba1a243ea831d079e26d42f0870f0f6221c472f89af0c4a1f1433a89ad089203ba312c19d0ea20c2c046818e879f1c54726830b0ea10c764e189bb0faa20b43448987054e18a431289b70eea0c744da85e90e2a171435087ce863b20b41e1870f124226c2013c9a713460674124802707560f641d482c71386261c79e831d136e167c83c96f90ba50c7601382c71e7a268c0ce83ab138626ec3ea896d134e03f41d289a90eba20b4344831d136a1c5412483d92e4e26b4125905b049a418c1b483a9130e0f741c6885b137216ac1e7896b26b21b5c3a8485b8b76216a1e7c841122209240ce838d28ba54742608c4f135e11248384027934e268c07e83a512da06741c6882d054e0b2c4d580271db2261c2a1822b079e2254448887d261a547c72f89b511fa26ba1d2c19d071a20b41d183a52bda0e744c389c3136e26ac11594330b3e45340cc889711222104447930d0392509472f8035250d25b64b689a29e7b26fc4d3882d054e067412489bb0596193c1ec907a9dbb3a6470d4ed9833a009c16383b6934f269c4d14ed384f640524d3c82d04b625b64b689a69d9f150cc08424384861262765c7152cc53ace7bf827b1f453a7610b944c9d031f64b954e67872a5c3a72bc51b2351317e1e68c5e8d8708cc3614e4386b25b2257cc1a72cfd0d461a88af89c5b1d9cb864d9586a636526f4c16b309d0d6e3f9835a8f47028c3d14dc78e22603a6ddc3a52dd11a5e05094e288b31a5c22c4da3829e37a26a0c14f1d0133e60a78da293b3053c76c49d5829e3b4a4e6c14f1cad27060a78dc6931f053c7594959829e3b2a43fc14f1db921be0a78e9c9003053c76747ab87da0a9c41693d08d1b08b49e041078462041a2e5c59f2e690c8633492c2863b178443f428d8a465222039c0f700e5090e24f85c308c9009e01383ed033a18a430c86250c42006c4dc949528b259344d681eb24ca1eaa013c19d071a009c146940104850a36416824d049236ec4d3825b11224c3472f94bb135d009e013819d071a20b44da89a704b60594387824328020cf41908894804f009c121c2c71355009e2f68027033a0e34a0088971222200411989c32e2226c2013c19d071a20b4314824d004e00943128249075a0c742e59813135626e44d7823328021f9434680e7112e0a34488825b134e36ec40093990bf2163425d82431359200612682491b7626d44dc86290c32189431085551381090e067824309350c760ce83ad20b9090e67c8464833b20044c798131002090c312819d004a1184aa3886f105a26b44d789b7272227520cec98f10de25641218801105a0f0c12682490b9a27644e694790bbe06746a0897b01c208c471680b11c8626bc34684c3291a5204413815d261a221419c896725620c744d34e43931e604c4004e2d9002090c4c787e9176a00943128e2d26521192716c8010486173424d4d419002263c3f48243176a173401286253026033c232849a99f3) (ReplayFast.packedGroup 6 0x22744548475081610f4251814b08251386009847b0855136e00996f710a6229401e933908573b44009898500260fd477f85072cee3b3205dd4fd19fe298c2618d20802713842b3807d0dbe124c246842b0026136c28486e3017602f43dc87c7081a1d343998e0089b7004c37184e10ace01f436f848d017a109c05d87cb0f7217a42f58eb11d9214d4251840d0d5e1aac69b40138dc613842b3807d0dbe123424980bd084e02ec4a28eb11bb23b2477783e709460254b3c962109b637fc72288bf006a1034009805f0879251637180bb017a1ee43e389452cf210346ee874d0e66148c70049458dc613842b3807d0dbe123424994848dc713842b3807d0dbe123405d8edf1d6a3b4433089450dc63b324a2c0bb09c23b7c05e84271d3e14d4284840d01763b7c3dc85e90f8e1ccc3a68d568dc702f42138e9f07ce59e4a358deb1b7a3b442068475267a560a36fc4e1017a109c05d87b90bd21f1c206874d0dc6251476f8e9f128e3b3439985350dbe34524a3c4e10f7202ec3e3874d081a1b8c4a28edf0e662f442b3807d0bca179cb3c8db90b9e17441d7944c928b103435586e309c202f43dc80bb0f8e1d343e586af081a109c2f285eb2e0e1ccc7588db11d924b7c61389450a6a3bba371c4e1017a103423a87cb0f721abc21380bb0bce17ac5c98efb1d4a3b8c76883e70d6a1aac6d88ebd2d3a4b7c22e8e331b9e196c37148b3837e329a270c4e11d1520ce0f596a88dc756a449796388b2b4b4c273c0372ae5138605d8eff1d2e38fc05e80750ace1ee42f285e90f8e17ac206874d0e661b8c6b28d2f129a023492892251b9a038c82e44db817a1ee42f285e90f8e17ac63d8d271a561554be18e00817702ec26d8e51081a567413e8e8b0f721f1c3aa8b9489b759dc05d8e87017a06147458de3024a387c01d957b1066214420692bb2b3902ee2b3807d2cee02f42f58427008a560431684e7080e119c206959d1b1e11d426d80bb006a22cc2ca8ea51d7a3b4402f86610d56025425184e11a5922ce05e80751e0e3ae476688798816128c4a388ac8b2b02f42b3807d2cee109cac080450c5a101c2068d8f09b601d42ca944f189e3a7a2cac0bd0ace01f4b3b84272b0201143168407081a363c26d80bb006a567468688b3106e3a8226dc5e90bd6373c6e18dc91b9639946e0442b9d7a373c6278ed0817b136c2158e8b1da236ac018856700fa179c2f5859510f2373c0818c4f1d7a123422f808f2d4202f243cc42b1d16159c6dc807c8b2b159c03e84831b72373a215ced11b560fd421584091c2a09e442b958f020616546e747c1909a4944aed45958bce17ac23384691c81136e2ca84db0f8236d44a88725081a567443c84752c1a51a4496803f10aa29946cd4951843e08444ce8c848f83087c108818b0dae59e46d386b50a121f04371895310aa2544532c56700fa36e49698d9292a3366c01f89508f83159c03e96791b4e142436b87c10f7217942f38ddb190121e62068a652b39136e2ca8879190a159c03e87c1043e1ee42f282110bce062c0ab83050612136a642cbd1190a3202645c1991dd932162f285e90aae154c6454c818bca17a464285551901376e1828dda9dff387c77f8e971bfe141cb3c8eee9dff387c28f85091dfe378aa42ceb9189e372a43cc7250f721f1c206874d08ea21e4532803128d151fe2aa8bd095c70d0c571544d842208640f6856700fa1f043dc85e50bce136aa1dc61d0df525466cd89511b694fae244958ea7ab141c90c52c18062014c13c807e9cd304bc734529780460a8a5cac5e50bd22e547108ba5974a2eaa91bc04302b5396e9ea82729c230c6465c4def8a6a3434ad1955a9bcb0eb41694dcd88ea59124f3c36513cd140e28184649b43186ca1b4d97807a3732686c5351265307668692968acf159c960959d04f610322cac21f042206422b3c567183a17942f3859497534fac6954b958bca17a47108b9a96372c2458285551619299612c92368b2b2a945cb85951729159e9608d97175214142888c1d2cee29942f285e7081a02ec6c78dcf091e3b442b386ab1636360a6cbcba90a1a14147454ba9a58259dc6d08d970f7237bc77187cb0bca1f1c2f58ecd175202340c2840d30221d546f28e5a97534b04b3b8ee31d9a17bc2f28da7287638446c7840d0d5609fc5d4543b881210c26cbd2c12cee365a960cda10b1a1f043dc87969b433074a1d8da1258150ee2f285e71b0e50ec2c78599164550ee2f385e51b0e2c742d18b189b4330742f285e71b4259ac5844da18bca179c6d04ad1990a320c2ca8ad0a84b130c665538180765862722c5e90bce047c09284fd1ddd37ce04380289b7b1ac435a86b727023912664c11d05a530766648c1d284a16646de858d0f821ee42f28c3b1be61e5cb3b8def0a3a3b8a664cdbd199204fc0f296791be602ec6e55425a84a36f660e8cc90bce163c5e583af186930762f38c1d1b7a309466483af178d36f62f28593183d33262f38cc91b7a30d4a16cc250b26307261ac5a30b1e30d26decdbd1be717942f485e7185230bc26c8c1e9b7b36f42c68211043207c4b3c8ecc9b7b33242c6821914ca54dc2f28dbd284a37cc60f54258bca179c6174df38bca166461d4dbd8bd636f42c785931a62130c53e4dbd8bce17ac6de84c31be536f653a85a3151933262c687c10f72)))) (q (q (ReplayFast.packedGroup 6 0x11942bc849e9a1f02ac313846491e756744d844d38946134c68795a6819b033406346658816128c47940c7818e1a8204dc665013557661dd83b705f21dca04dc09b09465764205566b8d4200a4095818cac9b19b4112531f878e0dec98f564797025ea45b74baf8ba23b642ec4b6196c22de419f8baeac8b05bc3914373aea60dcab1cc7e90f3158669c48334abdb4e24a2155e9843608340c655c186e20bc43118eda983b14ac60e45418a820892addc6710c4955661dd9559076d568e05482a289ef59ec27b8cc6ab3b011c0c747458fb61d124cdc0cd018e266aac5c9450df51dc61c5876d0ee1415e9d19056aa2b54546c38d5aab07028c33852dfa5be0edaab9cdb301b54b169628b92aae3447c39a91a4aab726e43a6555985f20e2a1bcc66d06f14c7e11181330dc51dce3b9931eaa6f0dd4436552f8fe6323aa96c95101b50de61bc829eaa430e2c1db551f889a49b27eecfdb0e6a3f721aac7f306a9547601180fa9c43251437d86110e45087e710821e9f93369c136445f88be3f22a35d5bb05e5259638489648f1b1e34a355517ae1213eaa87d38904490dd63de83750669541e03482728a870edc2a183b081970a9c41681d301964b0aa7dc7e710d953be1a79442a9ab136c13954b7865208927bfd2471efd1c36386871d0c4952d620f8648997f130c65f54ab846246a43d39634a9472bbc3a747718ee21892a46c23f0f9d52261e58c852635521653384c114ed51b62f59374a8d71e4c112544f9f3e1ccc7d1544d83d64a0227cc4f90ba53b062ec8ec10931501e291873524014fde6b28d6d0b562c32592cb250b462c829d3c52b0a5246ba9d1c5210a4614748db53898e3e1c6c3124377854e20b41e5829506ee1a84111537f8ed64cf63138588a62b296498a466b8cd6089298ac4c914d94bae9208752a5bf0a9c4168371052e4fa418852c78e921d2c1124ba5846a2e92962c37704454b0e1e586a11b794a6605280faa3274a6495d91930e6e462a95dc7350e764632952c23503d94a76ad08926a533446488b8733222522c639a88b0a4fb0284b23829ca42b027c069505d8c8a4c5276fcedf1f693fa63788fab8fce1e627d4c215041a07c2783c1e103aa088a77fc4f50ba53bee9d38c869de71a8caed48f391e6134a777c6a117293bb60c3817f12a13b8e0c3817f04453b867d58fa909463eb276fc7351f6d3b464a880d69d9b26fc1114869825e00a208cc1190222088a29cc55110d2528c29c4ec98c5a3b8275ec1a303dd3ae610a821b02793ad642d87969d631a849634eaf85d60a6c0144ea5977a2f0419f8bd09d3f0eecb7283109d2f189c2c34e8d8ed6160a6ffcdff2af10a9630d82a4849f562c1274e459c8a4d92745ceaf0ab13a1e3308a829ccb198494e4e5d8156029c3e54e51ab72208440e4e45aa625a6a720d04123c637ac7e746e38dc60bca71fc66b08c915fe2bf8e9c9c67478c88090d922f24aa48e84e1fa2821e148884e1d8ed6162270ac66107d21ad496b928c9c0302542ca4dffa82659c23d7c0350f5e58ca6f5c1252691378e5e98aaf17822f34a6a8b289bbb189c22880ae9bb71d5c1dd4dd98356069e0d380288e231d4438882f29b6b011c0bd818112a236d406a81cd0bcd373e4d4811c9b9b08dc0c5908503d65e926e5c3c902da088a6e4c3570e2e3b0a6e1d6692f2537060a981590f5536f611e80ed044536e61a7979093b70b8c1ce89da9b6f0a54b344db5a5ee254402389a301a926764ce81909b631eac15f4dab855e35f26d3c06d00d2088a6d2c055050e00ba6cfc4a3099d366ea7784fe913712f444d4d938f9e363e0e682229af71534c0694069a7f03e49b54d378152088a1aac71706a91dbe3ae83930edd333e11f87172a06233a653c23903460e7c0f6445f88c2117c3358586991f1c543aa47218e4205e4b6d8eb7005226a40d582228027004c9614c858026323a640c01327ed31ee009983c984f004c7464ba580263bca5cdc0131af52e560098fe887db004c1f64b938026333a385c0130e150f5600983d494cb004c70e49df8026277a4dbc0132f5d25c6009983692db004c9d14953802626da4a8c0132ef9251e0099838928b004cc19486d8026610a3e7c0132ce91f2e00992988f8f004c90a47b98026543a3abc0130ead1b8e009946c8dbf004ca7d45eb8026541a2f4c01312d9179e00993888bcb004c975456780264b12270c01312e1136e009937e88eb004c952442b802621b2206c01324f904ae009812a844b004c3e742238026089210fcba5173508663e99738842308d4ae7818c82970d0c2ab8a8a80fb1fc46cf4013802610ac03e80bd88fa369203ec14b002611d403e8db72cfa373a03ec14b0ace01f42f285e71bba079c2e8846702963774b3c8013081a0fd405e8223043e084410c81852b1e09ec141959d1cee397223ac985002500f601e852b279e229c1fec855129d052e26d840d04f6052c21a842b002600f420684e107f6228495e959d07fa34fc21ec6ab25950ff6206814b2d3a004c01e84e107f6228495e84db07fa193c39992cb1c650ff62158013007a103427083fb113e494423a86ab0ca1052e2158013007a103427083fb113e494423a814b0d5619441fe959d2ae23b221fec40d04f6136a0a5c40d09b6052c13d83fc829710ac009803d081a13841fd88a7106e) (q (ReplayFast.packedGroup 6 0x244404142ed810a01b41c68df5165103ae11e838d25ee0e541c88b2915322cb40ab83c70346421488b4085aa7e021206dc16d2cbe36e2042c085058a02340754085858e02145fc80db17fa155c5fa40db858e02145fc8bc106ba2fd42a88ecb17ed033e1719758810b033c04287cd00da0e3406d936317be2f32075c43119de1ee206dcecf0109033e3e6808501d608f497b82c7058a0234219843119de3c74767836102da062c025815b06e6007c17640858f9a01b416380db1b9a378c2a1885700da2ecc1a1823307ae2244986889712222a2c16382c51d22033ca5d834f010937363e68fcb1b9a4d8e1a18bd0a22f0464a7f4fcb80da0e346fad2f7222d036e3e6806d01d6378c06d8fca97672b141ca8c4081b701b41c692f7058e0b140468433086233bca4e8f1d0bde0d3c79296770092124cb4680db0bae37d40508bb32cd22fbe1c78bee81d74bdc036838d222e0b14046843101d633bc78e5117847a597c0ab908503151f363e692f72b9d3f2e5e98f23872a2aba748c2331e4537365e98bcd2a7a2f1a3e6c06d071a0b1404684312e7a33bc78e87b9293a0d740758de318be17bc9b18fcb1e4903ae046823d25ee37340be8e9102aa03ac3e68d930239422e3b49638a0d7380c61c4bdf97be2a2a7d3c6e90dde30a649086ae97bf16343f48fa697672ae425d8ab6819f01b416382c5019e52ec0429721185102165ef8bb301092f7e5dd8bdf04b65b927d3d7f50f353c8e3f292cd1516225c48880ce9bc75cb461d4ddb87222fa2614d38717da2ecea0b898d158d215e3ef87d918811ee6791828527f1033e2c6838d2a224a1c9c393a92e222b1a042cbb3181e5f7472f4083a82e2cd2036c7b90106215c59f811b058e2cbc3ef806d25ee54fc59d97c12802163444b8911166a505c2d08a991662033c04248579dba1ee6041833b058e2cbc6148b3f0f72224498680c7011a01b407e953f1676215c59f8c2d8aae2cd2614c35d01062ca2611c5511669215e7a48857210d306e7d6848922b92f565ea828305023d325ead117050a3cd24cdd06b050609dc84547b98fbe0f421b9c3730f7230e42a98c288f73306c2a88c2c86e7308c1b98c1e8e4305640a980288a87378c5e842ed87921c82135c47b09063e9a041c08d00da0b142188cef2cc901b603680831651046e11e953f1676155459b808d2605031e162811b164d01b604180c725ee0b1c162823d011a554478e826b00da266c0b687b930221f14be48bd52886369c2a182ed2de11ee61dd83b31d2203ac5ca426b9e3a554411e92f7058e0b14a5a96c902da0624308861b0c3a1a4438f826b1d2258646ed8d1a80db0b1c162826d2e9601b4c0883bb0766068c3dc497f92fe0eeaa90cf9f090644fa5eac23d019e07a40a895208e9f5f24357411b84b233bc72f969f1665044e5ea8bfd067a2f7a044d151050a3ce2041c74f2dd21d3c76792f7058e046c089808901055ba676782c72cae05b46dc96e0adcb2eec72f8c16ad97184493254b59e3a55441368fc9002a52d2b3ac9bf2ce91d3ea9f874f018e0b1c162808d086210246778f1d16762cbc59f8b2b28021c2444a88e7047a4c0c9b88b3702ba155429e56799f4a122c8ab530baaea095a3a7d2f7018e136e3f786af0d1e1a449f4874e8643554426d40c7a616031c97b82c72b9e59e41b083212d9551fe5e6947f1791306e2ab83738aaa306a190c16d25ee0b1c1d88769047a1fa416286af26520c8457c837303165b949099521823a548424f56e58b82484c0ad801700965d52b65c2c725ee031c98595cf2cf20d841d883c70fd20b1435793290d225b2a1b9c1132f4e0dcab65c16d047a0234219843103165b2cb64804b0e425e22b3ccecf018d573e6e396590dde4f22985d2f7011a37340f281cf1d2205f498587b89d271c5c7498dc70f161bbc49094fa986730cc61154b183a604626e6c23d0316373483295ce9f7b0fa47de42378d5e4ca4ae640c7adca08dc046823d25ee0b1ca5884032cf20eec67b834f0316031cb3b5679819e4c2c06794272f4a5bbaa58c23d25ee0b1c16287cd2fea10c4b6596e904365e94a589678955310c4037818a846f5b943f7808d0d5e595cbfa868f0fde0b1c1629593155218b437e86c907765a4c11b8e492f4a0c82b7cc599185d5bbe3dc96e8add7091408e506ba0d609ec88b5519883e10849bf53bbaa322a927e5d4310ba51dd66d988f286ff0dfc09b82f6835b06b40d5877488d311a47e5499b93365e949dd4f3b9e760a148aa56e9847a4dc40c58e9119ed5b960468432adc30eec1db96db85c653bab6bc5a50b462aaab6ad6d51546168455256d58b4a5de25b4cb7717562da455387df132d5b2e00a94b500255b2697f8015296a369ab56c9450ded52d6b65942692e325c4c1f86248e3b1c74a5a56a1a0da09ec892569d850609dc85956918d2a5e9a041c0831b955a161e3822295531d341838e988ddb1fa435787bf0dd92a765548a9d067e2a82a58c0a11c924b14a58861b00dd26ae0f289ab07751f363dd87cd0d5d2c762c78b1c80df01bc0b78424acaf1ed4b2b5677af4a0d8411e818b2cee0472b3fc3b707760b8c1c5567d88d63f2ab3dc03f0c7209ecb3044d388d6134ab3cc21320ca5562b3bc1532a43012c4d449ab85fe5482041c083135659d66ec83b6ace3184430e86f6ab3b) (ReplayFast.packedGroup 6 0x3b74169973d2959022678e9551269e022416286470861022678e96e305920abc16996e9243e02249a78c612cae5fd43f496e117aa0e249c3c11b17da155c9c356e9a95a3c729b1d36317815b8e044823f032205acaa896e30fe63a649ad8c771e395b9614c82beadc74c141b956df8d164afab20cc392c82289ab64d4f108715afe0f280d8ac731a7cb5f408981120a0cb1c56bf81f20afab4fc0a1057d5a1615f82c89c7f028c71f4ce5855e3392391c225190a1c8ab40c2c905a603b415f5677a9e20b32b2fc7c905ed32fe65f93d2ac83130c60b563b858633baa27d44f1f493cde8a182851e6d58e61408f60ac674a84169542581424fe6159977aa42325ec1665109839e369a588d28f2452151c2a486452dbd05de588826d19de09bc0bb983ea09b1fcc3f782d29cf31fdc73c50318f920bd2817c4cb098e28f21c2c9ad0961069e1c28387052a069a6c3ce1b05a52c766c385a3163932266448c64a05b048c0929108859753c416842c985960b226e6d21120621474816450da05e412428690509a9337347004cb58a22469a657d3650f3d2b7e65a8adf195e338a121c24327f11c368ba870d1f6925de4bb847b1a913efe265979e996b32d456f4e199c32132425d8a4c9c3338645284d4988fe120c7df4cdd8d5e4ca4bc04b6596ca47fc285905896cb1424291904c952f0e445b24a71949e509466e495b952e256c54984c51a91256e26084cd14e121768f8827b21410a26144864f10ba256c3a25063a0c62e9ab0cd0a504f647d2af2cbf512f2307aae6c61b27065afaaddcfeb04f64112954d1e521b6474c954910298f337dc3574c61859250d41694acf98c22b3c1ca8c78859701b416555b58f9223f2234c47d08d156766128bf5072a2aea9a5ca0b173a2dcc9a58b96aac71a7cbc4553fac7e1e7a9b7cc932f1137b60cc856c9b17106c22586249aeb130c5f94d4d84264dba0f1c1e303ae088a68fc6270b15074e0ef81d304452a5e54b8d8b098635325efc4bb18291f260998bde8e3b1c7442d47bb8f921eec3aa445d8cce11722bfd6810c4635d22a1c57f0a8533f6bc386c918ff04dc099968505e131f633384628cd70a0cac746678cce19aa52cca591a3d2e0e27a8dec96f71da437e4b019c7e57344364a61891a490252cca5914c2130c67e4a0f960213242638a0e940f2dec5c184c5140d28d663f8c7d146a130451e550fac765832238d1a308e24752a06c78b291d31de43694d498eb31dc51984cd18e925c6a0689709edf00fc7b743c98792543a4cfc2e3133d11c62388fd2aa7b3f640df9050aa0333bc21454bb96ca2dbc1c88b868e3f1c7ca1b40bf8f0a071405f54b5a362414c29592049edf00dc01d8f6e9a3f297c67d84c51a3d523e3de87b30e99483e605920f181146be8d795b4a82f58fc47695b4a80b41047e781bf22f14fe6760849ea35f23b4b4d4df59bea127a7c0c50d23f52d9e5b38b7307222e725c6d59122bd2b7e56f8b0f07222b9a53bca4f151629da57fd591235d27e657f89f909862c7a21cd6e3171a5b8c7c0843897ef1bdcabe8bf6a76f26b425b53a79706281c2668b80a747463481185292311303e60f8a1f0986303a9c0caaf17a60e4c5df536f841607b2757c24b1d5d4c260b69404879f0d741e75085841a579204cc3e701313f2e1158fca94cb027453249c3833a270a4a9c23512a52bd62d48af48197148c9d340c5818a032a3a0c7df0e81390e36493b6976f067484240e981d2390a3b6c76d176d4afe11693089c531b24714526f8fba505a8e3c03f279d4486248964086ff1b441bf51178ae6123430984630046185428050a98c8a089282bc5e126dd403e114948e9f97177cab148878726221a791c2353009269eba789a69db35d0cb3f4cbf8f3e33ba525ca4b197e3312767d68717013a4631c9380813743848e390a923d6026c8ed4e738b5a2c8a584c52d15ea2c225d9cbb317f939be6e883ed2dc138c695f92ca9b9b14646e64e019c024e8c7394e01a35e46cc294902e9b7336e4803850b224137d6b9884988f9b4bdc3e64c81814a32026f1c34f256d373628f90569b7b467c23f91ae9b73141c290900e9a0f567424c4cb1866a5d3c41c4c6fac3209241984c5b96964d8c63043d38fa60f4a5fbc7190a8d2f7e09b8222976f0ba41c24b6da24644b47cf913f1cde44d25b5d63328ea4a325b1d0430a5647ca575c5551a0d26a60ce89a88357008c0d58e3095b72bac1a08ada9543054c0c64a9f95422a7a5accb6316b20cfc5b54ad598d62b5462d4aa199620e541c78b6c953f2aac54f8aa095eb16bc2d98d6690d71e7476c85d090af31bc62b47e58c56152a3e6c9212b751c3623b8e008a5b17b4a80852c8a8717ac5cd452d91ca168c2d28af486a31c5476142ed8e1a0892163cbd31e462f02162cdd1047a369c6de92fe8237378c5fc40eb8d2a5d2a06dcda725fd033e3c18f5c818f5d745e6408584b62ef2041cbdb04b62eda036c2c5058e01b41c68085165e020c11e80eb02da2d043f480db15320e3c5968b290ed20b8cb8580cf06a20d3c9d781af0c362cfc08d9721018e50dc59c96390f362cdc435926f0dae1634470813f0a5a2cd206dc38d25ee036c5944083810a020ca9f8b3a8107021403682c7165e03ac5a08b2b071a0bb454c838f165a2ca43b48fe9167e0cfc3f292cd112e))) (q (ReplayFast.packedGroup 6 0x2d145a58b4716a22d4c2cb83f2970f251c9bc4aab850a3d12551caa30b6216bc5c34aa3955616b455145138a2646b47c085251b853e068d68f81236546de9dd8b969caf37c4947836096131ed4b3045138a26395c8db850723f91666591859916310dfeadf837e91cb2c24472567f972e380c5b956618f7a1f1417646ff8dfe0bcc0b4818a86ff09bc7e4837f064142068b6827b2101469e4fc89f7098a2bf263fcc7f05e540bea7892292c71370e28791a698eb370cabc4a3f98ea40bc51f564da45210a29b1d36316512f9660c8bf307222f92af0c1d91da138be717867a9693184430d861d1a3657b254dcb4715360e3c5a455b3839e4e4a94bc39d119d0df6336837d252e1c2aad0c661152155d63b5858a998333045e8555d8f560b228adc7f705912b6e23d846b22b52a7656d8a9c95bb16c45534adb95b60d0c19e8adca78f2dbc5c08b8715462df41ca93c6aa37288c05b8ac09e071cdc39d8fe29a4714b47818d22a18f198c33090c6a9a32fe461c833f17b51dce1db82ff0ee5531eb66867e95c72b8c5724d37814a34daa20d5a1109d030e00c80c2a76b2ca45e8834117794e2e06880c90d414dc64a894c692db04bc4b652138a4a1e04909534596562d045968b351672546c59b53258fde4c160368c609f4f1fbc97b8fa6a5f70c647c652e19676380c59752bb958227ac2618ab889b74bdc26d52a7a2ba11bc8b752258cc62a42909d5b307f1454e5068a0514264b845014e779cee2cea89dc1e728813b965028a0d1dca284a832d78f14613b3eaae964d1db536f623d8dbc952f2dbc5c394f9152d2b962618ae49cef130c5994e21820627f270cd2a71cc137a6a7c96692ff134e66048c010986286a664c3fb276a59824b8c9711d9d32b64a880d4991739dc8a94a91abc2095a542cbd10aa62d42540d225150a2a042a98a909497386452545d58ee617525c5c4c31716155c2a88d38950b155c2a88a84971753dc26185551a4d25c6b438b8b141923ceaba82529103563c88747eba2721ccc89d411382265b72302c30b26890d2e59e8b410cea2cc2107c34b11020952044c089041e280499394312dd60b4a2b3c32101b515162a2946c841f083c044932705920a9c416934f031e159c9d687b30fd626aa107c08904822804431820f199250c4044420f833a0224431934f041e0904500822302d65a942b3860511e522d60f380d88c0b090430293ad0f6e36cc45a493585921f1e3fa94348d1b05bc17689710f8a24d4656415d80961f3a044c0892cfe063a074c5a527f902260748e9901120574b9e90650d1a52b4b40468d81d2022474c8a0102ba0b245cf823d1bd105760c780e90ea64dc40b4823d1402233c185921302390226074935b1d321d4c832820f140202240c7813f269e0b4c166823f25664c1446787f30f8e520c1c68755128a0afc3898b3b167a2a644fe87e1099a322c59c858b271618b421940e982ba0e3483280890d1a0b4c164823d054e20b459d8b3d15322cbcb8280e9166137a62b3811c8ef70ddc1d8468d82ba0e348328089031e04fc11f930525ee2cec59f8b3d15322cdc3ee877b13fa03a459884c70b5219d43468b41032e0e8459640e9831e03a495d84328ef71554c0b890b107a1dec5a08c93a6a22ca23bdc22d0b564f0c596839d16511dd6710822482bb4194500815d0ef61dd41698c9326e25a040b69229096d1dd60ae934f047e0f8c3d983890f6e4ddc3bd819d20ca02240c7813f0eea4c944fe8b3b167a2a645a08b2d046213342d593c3260e51723bdc15d20ca1dec1698de926e205bc45ac43127a6221e9b796808ef74194044818f027e4d3c11f92b307c64ddc3e887b307122cec59f8b3d16662a645958b41165a1774343822d0e1216acb9993c282bb06748328a010ace22d411f819102ba4ddc98292b30ef606742b3828b20ca02240c7813f264a0b3459d8b3f167a2a645958b37168227f411884cd0e1215542d5888730962cb42048295085e4aee02589b08ef706742b3906514021dec45ac8b505a51dee14590650112063c09f934f047e4acc98283e326ee1f443d98b3b167e2cf45998fb915322cac59b8b410bba1a1c11683c10e1216ac443945d25f62cb44868909070e21f448d82d524421dec95d94d08acf28040c78567014208f44795065831e4194b3fc15701122ca2832d0651c5659fab87c7f726515c1e11f87f707c559feb8390650d262804044818f269e4dac99496572fea1fdc3f482c9057e48a4b3f944307122cfc73a8a9f23255c361d883bb052e2bbab83d06526521fdc3f79706a0cb3b74044818f20ca055c59452178c72014c36c5065a0ca0b2434a8a012e1a0afc044934f242e59fe03697f518c210c43f4967f2451485e0368b3b13fa2ccc54c84c300da27f44ca86a32fea31841c487e9165a485c5a0570da0ca5c1e0368c610fd20b241579657256e4bdc044818f086610c4b838b3b167e2cbc54c8b2b166e2d0419f9770ae0f012c9ab8421026200a40ad82952af20edc18796ef8c5a55f2951d2a30771419611f819102d64192b74c69300da36cca6356e382de5364c1f8272a0cb4c143fb8c790861308e0f2819d20c9087659d8c23166d083e107821d03214f763318a828acf092c02380a12aba1a842b3521f87ba0de41124a01841a4f72162ca0114210226b7180891e3a) (q (ReplayFast.packedGroup 6 0x39c6a388e7117253ceea0d96a68ef71d4c76186fc880b0a9c416836107620eec3bd940d1b8e1f9c20286ff12f63cec96382972ab51dee1dd877b1d3b371c37f4745a7561d12231c0ab08c63a72849c4ff06213fbe7f790a70a2a424a657ccaf205d43c6c1d8bd29ec73d8c2d285a3158d3926724927d0c4631fa844d71506292e665cc967e916344548789089232222c48c754e9a5ee189a2cbc597169d52de124807100513d8e61d85b115813cee4bf83828b033d8c79d44638b02118aa1dc61128751dc61808770a4ef1d9cb8444c189822f445578bcf17622f34594864f29d10dee15b94b6815302a41bd965b206113065e28bcd09822f3a555caab22f91db693b876cadd71214a2853af84ee424a8dac2a7105915f60e28aae8a07140c7e084851fbd140e2458489236904e609c80ab0afa140a6d0d155202a07047d14c6fa75e368463750afa15e5f82b72c73b2ed51dee164877b12fd5b761ec82c897bf5544a9649e78cc6279a3b6c76d0c4904768fa91e7269a4112076c11d01da0b22368c6d10dfd221e03684312452221a44dd7d911362f7c61b47c38f861e62857c277215d30bea888c2eabc31a94b7d4571968216ac59d40c7818e15c2abac2b106ed020e0418b3a8bf31f5c2fc552b96722cec2c98b40a7634c6c164534189123dea98ac4670bb1388e61d8e2314513dfea6c8f7e99a703640f08ed09987047c0a64a6d88320e12526ca4d19a6133453645919986169c2c850b1a5ee00a498a80d28dc742c43714571978a2f0c5d88bcb0ae22efa854c0d9008e57825aac92105992d364ff8b4d09862d525c8c4c317212c0e1ac82d293f72c0c59184c313f53bf60cf81f09aeb35d45fc4ed5942e288c50c8a291dfa289a6c6cb2f16562a645a08965167d33b604e80fa928f4ec42e74723928e1c8a675ced517a111c600a801f083911a623484708bab17541da4cc5a86e2d24aa54add9b1a2b745d64a93810e4ba21eacaef13720f5209ec13d04120632083c0e3020d1676675859d19891646661859119d92a36b38957d2ae90416117952b02092a260c1804702fa055c6564a5f84de5d2c9a090a894bb29745448a9314bd29765468a5c9527167454956d7a6562f42546c5a70b222a32a8acf15050a409a174c2e90bde5452b66d18d2302145c811534b841a086c6e0818c9c2f385c18a47f18fe21d52236cae1099227ba234c46908d93cde79b828105063d6a7b1c28105063d8a5b3cb7d16ce4d2a75cc2bf1d7236c2b52c1250a22383ab15c5570aa62c4aacbd5ab04a9523640c962aa90b5e3432b54079a5e29ec2628d68a6cf4bcca219774a62b26fc09e41b1849606c2987d3152f2d17eeacb85fa9bd349e46f4443d890610f2917c39f26cd3a263f88c8e970703c4b72466987423a220b9c17317050af633482bc90d30934434427f84fe4c3a1b7c7d706dd057e3f0815e88bf119c22f44f78c2a13da603c5e1180d0e061f38380a0af14a4a034d93808e364a705c0a3245d06c605481b0963b0f0482b4599878a5232174ce0b163a16620d3c2e9034d38263418685109130be61d8c2f0b3e2b025d4ce0917525212b43c69f234f294c20ec41d22113afe2d58c1e93f33afc1ffd71707fe288a057c213043602ba4f9c9f9234e13344f95681968a07140e18f6a93e727e44f991a6acc3294c2124ba9899a2ea2b1ccf0f2b7f0a147e9424f806e093aaded58f22b955fe4df81f2968b401488a81c11f250bbe09796c5168a0bba11dc23b138555c69a882d28d872ad45608ac30d8627aa50fc0b7143d54feaf880d928fa0bda9ddd53f2c71483e90793bb0992131c512551fa93a2ca29b4c2f305e204dc9b4551daeb62f0215ec2bd28e14fde15c82cea777288c2658c368e37346cb62816d172905d630e871b02e94e9e0458df2a6575e6498a979a87df16a41f753158e6e1cec8fa52b1930a443a916c2312e6d2a16ab891a28fd71fac89a4a49a2ae453c39991548b2f2a142cb4a4386860d0452149efaf4627bc524838f13f51a6e2628cfe8837106c34d84b0a3a7474ca4e8a9e9a23155c2a98d10a3a73d14b519082a30f4ac444b4d4ba2f245f4399917e952b47cc39991f081ef1e7c67780f694df26b493644bd897a132c25f8d4a897b2a5425e8a6e98d3142c291918698cf00ec01b8f748c1f474c86d860f2085316662c932b18cd0fce62b8c6918a20fcc63351fda0a2480c28b91f6a35b1c649ab519b827200a2884cb53096d42c61e382ee94a700a45a9951e949b29345294fbfaafe094262ac9df03d917ee97b95ef0bf529463848c54949b293452846d185de1b441c44d8dadae46da592c23913851c769fb8b250b4a16c46c642ed8e3a0bb27c0c26506c13d9e97987cf2a3a056a2a0c9470a81340e39986e095d7342c5758d0294d70c8cade40f7896612c407b97c894b3296498a8a6a9e53085410681ec9deb09b4aa8910925e533467b3827921652b2e142827b1e51293626084cd1499215e62f8857159529b62628cd094d73efc53584bd14d9370e7b282792161283e50793a696a703cc91647c98f921c2a4f9c4c113e52d4677a83608aeb07740e882228a834db42ba8541170d18ae5278a7d072a27d2057c0af0c552d1eabf825688db466c2368fc087cb0f941f5919c8db318e436c4b458da253e2367c7670d9d1c763df871c8b2f) (ReplayFast.packedGroup 6 0x287c60145978086063226ed7ef0c2d12e6bf08283215d12a60bd8952892f07d436880dc8837404482a90530ea6570a1e7d2472a6253821bad22927750db63f88ef91371052e0cc93ee81bb2aec06e8ac1029650c4561414b82961a8c12dc08d05a5052e55d80dd264e2b02085d80901df1e543a940dd811a27ac2f680dd01de133456140dd811a27ac11885ed01ba155c2a88ac5157a1c542e2816f07e2102455c80e302162b1c7b187d7118a17dc3d4868712162b0c4a48dbf2cc61b5c1af835d058e1e1a085c71513ae2aba06ec08d13d608c40a58ac301ba2b1c2fc8909261a042c1b6808d13d62ab45588a9904b660bc55c94a104da427a1b6c14b15860db41618ab486db042c558808d13d608c406e8ac70bf2245444c89431531042e04689eb0462037456385f9122a22642f6836d06ea2b1438b810b0b2d0dd61b68ab5011a27ac11880dd158e17e448a8899199a2a621b6c08d13d608c406e8ac70bf2243c919814b15860d4c6c640dd82962b0c3f480dd0d5d052e1b6814b158a02344f582312e06245444c8a99199a366c55a436d958e052c562808d13d62a64327873d0dba2aea0a5c08d13d608c4b8189151132243c919890911ea221435185ed02962ac41b68ab52ad61b0a1b6cd9b011a27ac11897031212221447a890f2466245444c814b156224344738ac706ea2acc3ae836c86eb4a5c557436d958e19d455b87f3119e08fc1e088f50fc2177455983b9079e2af43879447123610243448687155a2ae425c843508922afca888f0082971f8404689eb046203740b68357279a1c5c16a814b083608fc46787f3071a21b43ac837515660ee41b682ff0402533220dc08d13d62ad4085946e82974f3406e94fb0ed21d9c55d8ab3157e5e4c2c789751be22af2085cab5011a27ac56382c71d025b6c55940ef80da2b0406e89871846125c95d8ab7080603bca508a530186106a06ec7b70f8a261c04684a901ba2b0c347869128622b0495d810b158a598cac98abb06760d7c57784dd12f22ad2085c4a9011a0374561943125762b0455c810b13d503763db80dd275a2b0206ec6a301ba12a455c808d13d61314085c0e304622f840a5810a89bb16342fe8f6281bb2b0c56287bf0f6e1f144c3808d13d61d543a6833b06be0d7455a8abb117a2b0436184cd12f215442c6858f1ec62af43cd8abf1b8e1bbca6b93c5076225ec06e941289531a4c34f88031b59052e6dc823117c24c7407187dd0d02374ca6f8909118212a420480551ba624344738095005a1f144c494d7157a2aec383814b0182137440e414b8b4231ec55a814b153136e62ab8aba97c3038c34087c5104e48cc460890f0952374c204855529ae2af2077cac101de2f8424b8ac3099a36b604689ea97c3308c55b8449157e112c21a848d091e308c55d808d13d608c42668ac31c362b142ab97e91fb224245f088f5096e50f49e590e1006e36b25f0c4271ebe480408186ab17c103be56080ef0f3e12c44f58409046213345618419092e2af42138abb302215445639561121a239ca238ab125660b2224bcac100da4aec6118ab7092e5284349842908322a646dc8e1b158936e655e806d13d608c42aa97e9122a22646668ab50fee31e224bc69300da106c6d994e70865106e2c68693130e36e422484972992106c200876a9b732afc2c78aba98f7023411f89eb046236e456187f71b362b1c63d83e306760d4c55896d1157536e633a8ac71b374d445574d8d85862ab4070810d193f01d40444c7b955e27ac118838d073a2acc3ae91991575308e26384c917c32b0c03689ea810b2ec40428b28976f198c14944df8072137ca314b9f85925b749504b99a32e11cc8d04b03890a49ea56ecadd236d2a8691a8108952b1b74ba69710935308941928c7a910f4dd49bc813503191fee17f923e8edb366c63a4723811a2c0a38fc5cd03e90ca603080fa84df0ca413741c7845202dc0e346d58b9a1e72336c7b50da90a8633682a08da31b44a89953c8da3408c7d881c1231118fe54a91ea8b2f2b04bd48ab48afb2f345e08bc327f62f4a260d06b17f911e656185af1841108eba38bfa880b2f845ff423d8c72098a046d551011903164d1818c811b0234062418b9f020b22062c073047a1014039823d031e062c5db97a5018a5b72202c15702aa05442118c230809108e11e92f71b9d10166c9862f135101ceaa88072858305a45504073811a01ca0d8c2a7105a413c5c193e8822336e464f40ed86621c7ca2140cd86b20b22039c089067608f40368433086203b4024968d019a0d741a78359245204440be830902a60c1417d89512a5a06742498401005211e43ce80730026108421187fb05920b0415981b10e463a34202949d0f720ba47924405843e36345cc42c1833a1db48e98fb903270dcc3dc411188660124218823d2a76062ca1c935302d64dbc1648887173e028496140cd886603b4b468049086208f40c9835306be4c9c1609229080a067408887cf2a76062c9a98169019a392436892650706184430a8aa928da381c2cb947f0f7110161ec819381da064c0ce84332d1a0124218823d059204443cf87cf2a762aa49748cbf0c7e5a7a0c9c43301da012411e82c902221f3c0c5935302da1012076c23d00da03b40c9942706b20d4c1af82c107b23f24993951f1f723c2cb32857d0981)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x507c4fe846b0906132481f8f7d16761e843d148cba0b2102c1428f1a881f18dc45592511196103c3288555099d3cf614095349bf7023452d4d7f8d56120c25fd2751505102e8309035084e40e482a9047011a416420590170ea60a0c39d8ac3142235fc16494f1171e128c25f84c3207e2e145d5848d295d35fe82387f7264e2eac2619329171d102e8309035208e109c046906b1afe102c8548ff0881741a44968855124622a48309035084e40e4823905904f6102c6fd903f09423cf4b538f7c9aff41a4491923d20c240d4213903920b20b2415390b11afe3fc2858c08720c240d482a905d216141a682c9061206a109c82a9047011a41a4141827b202e3fc4032905d20d642c6ac990b0a0d70b3416994f120d542c6032842720ba535c857d43106e542a616183532a9541ae9938359146941a682c9061206a109c81c9047011a576c3518ac2a0c3564423d9046a0070104c294fef88ee4752784d6311e113ec631c959683df085410681ee9f033e6c0e0900c9ebf07d406e4f0184360cd4a834e5786ca4182724c6bf1c9137ce0f3879c9b0f51e49c2842a986b1ddc47f4ad982622b622d3c5a30b4e51423f1c2d305921a5415f475fadfa44643c09114872f30d4b7c8c3a85b31f543f1839683371d7c16c819a9a7308d40c6818f0c2e4d820f1c23525ee022c043817f03c648c2699c23525ee4a94a8493a726a528765d281aa8f7708d497b81f103ea4d4c04f819f008237ca3a5c8cf05a506ae04692f7046a06340c7808b0d4205bc3dd935b0ea63a64800816b05a60b343f98caf0eaa251423a87132c2e18b460d416b82d63a6470d81aa878f09dc1418fee835708d40d5900102d61d4c9ad818d04360f1c0c78617194e096a30bc08d25ee01049c596b6878f068cc058f0082d7068c0b5817f172a28741e3948f07160e1c15896dc878f28740d5816b02fe2e540d183c70e921d2c69992a50c2e0e2cbfa8ba48c2f029430b4d338e961d240b58a1d011a05fc5ca81a3078e0d7c04e8d330c2e0e2c3df8d869a67068c72b8382943b34cc0b5835f02fe2e54b6e82b91c3659ba25dcd391ebe288c25d8a1c9ebf12fc2648c129a6705ac0bf8b9506be34cca478e9da9f2395e15882c89a6708d40d581a302d60234800835d06be491c72b817f172a3a746998ce7276210a274ec1a3074e32746e381f103da0bcc62ac5cd2be105ae1ae8235035640040b58e9d193905ae0d5848102d205aca1c835f06ba08d480081a318aa38a47af838b0f7e339c13996849ebf2e9462a874b06be0b2415986ae98ab0d7c046965905a52e961af825a835705440aa81ab06be05f4aae8b94835705540a881a3078e08d404692f70bd2007404484a903561c5c4d8d5770ea906ae1e381a3046a05440aa85e91362055c3a9935b26aa06aa4d8c235078e068c0a881550bd2315405080a5174a02222f4d2f70bd226c262ac15702a2068c0f488cf1f023d7c1778f9103ce07a40aa815702a2068c1e3823525ee1eac14a8c5513613e4604682ce85df068c17783829f0305540a881a3078e08d404692f71ae6372c6d387ab16a64a649ad94f89ebf1fbc9ad83870e2348843884f3389620af42594f0199fa0e2a77cc2832d413bce109821725893ad61ec80889d1b189c2804e53806e56e2725c27b2ca9392633192d7259538de01b971c9c3301b459e4e0784e61874b2f4dcface20c3a6dfd61b2711306e312897b170509ae1358c1a9b7300240268291054e4bfa137c7bd0f6a0c841374dadae0e0b326cdcbc70dba2f4a6c6c6b51ca5274636d89d0999b1f7c1a196d290d71bc43f3886a98f74d6c74c8c7698df4b4c42988231096499c01b8661012a1114a0e80c10aca38da611c037103e213c12b4be1811a22d2584c7ef2869292e10d90a91da20104a1c45479612151a05dc0bb14960d0c4b84ac780160512562c023002e0a546d84ac385a60b3499396c88a5714ac9f04ac1837e037255fc51d0386052255cc34f27052026883910d101241a413d863915723ccc960881b125a577255ec14503665aa255ccab9221a441c01b8f910076400c01f90f5011a392c6da848f21fa001c21390f895732024834910d0c7209ec88386ab2b2d2026404910c930f386492e4809930e3ccc1428809055e42d415394bd1096498c3318291001254d24c3c809055e42d415a82a71c962ae455d89871f212aee03282490082045c0c2817f030e3bb4858919b04452ae640482af216a0ad41538e4b1572261c7c88abb061e0c4408b96cf0f952aee876828316512ae602093311f21261e92e9263125e261a3e0c2850f8252f255bc7c12a852ad61428ab180aa54d2404c2490592202479994372a96184430d83532bd920268868cef21f252f4404884d01fa2ac2559d6dd06212ac6928910d050a33bc87c8ef305992abea468852955b02340a880c2953305b46374a1f811a0b324f5c8231019275e2908d96931311ec7174987887a441a40fc0932476207c95e935f01820e4c47f49438f6a1fdc5a848c5a94e1bec0fb86c70fc923065a99410903b5e745d047c38f3a15d490d87c2900712c4936842728711fc63da939a8f2f1da4b7a47598c36184ca538eb48e1f25ec16746d1aa9e4db43b187968d8700dcac696a68c2f538c15e82248bfb559ca3a88fe81ff080407f81ca8bf33cbc3c18f328bef) (ReplayFast.packedGroup 6 0x31346b68d61098a14dca0583d715be322419f96db194914de69884d11ab21c1c0cc868901c208a444b8891111e081c986891b267e1d844b78ded173a14dc3278ccc824f08a40b393ad0f661ed43e888bd029e049c6ae8cdb1892357c262943301c21a2469488951122134443e930d1aa24cfc383828b2a92320c65996db19460cfc0b2831f101e0b54bb0412782ce06640938cdf229a50cc44b888f189e508a0b3c3bd0786310a093c4c50eb64eb43da87d1117a053c0938c4b188a310c2689433188e22443538e3a824f1d6c0cc822901c21a240938adf19120e54b6d8ccb192e134458e8cd8824f03840cc81271a5e3384268940b229a403c7e58d57112e02d40908163111e2014a1141278d1203843ad819904520904093883b11220724a19813f19963194268921d19b22c7464b41278d1203843ad930d11ea203c48d933f12ce508c2b787070e12569c02d81271172059a533d499011a299c53e860314ea1d6c85884d114e542c60468a7914561a241e1949914fa22f453d87d3285627d40a7870712362244993906ba866293a2fec0370bf941a62fb80dca0c31cd42054d8d90a224ec6c65059806209e4a87503da91629a2402c3e9012a20127efc48d08393f5e3318e2e82eb0924490869502ea03aa769ced31fc93f165a984b29f1f1b246c04147ad62051a7c5c2a726b93c6e2aa97e89e2311dc9464deb8c0e19426f4d7653021346e18b922898230d9413441ed847207b2146cf1b051a14a428891fa904b3eec0df915c819738040658d490a4e480a40dd3a30a4614748c8480d9dda4b4203dc103005a206c412807b001220325d7d63f11da4d924d0c08d250124ce93188730d6e37e2492d2450521245e1f386372b5123ee24694168703128c3308380878b5d9c1e248cb8fb62682173c61d05ce09ca42dc6372c4651a449180012d8d15fe42d879a8a87124cb6044ef81aa0db4241846709de4f94822848b23e247b492080191af2479c092850b269113be1b684830916035423391f509de411402591f127b2445c8f391ed0d6a1424969884b10a2235449d92b922fa07a43fd89172c062494be244ef890647b427785230906122c06a91f123ce15ccbc993490246245a277c5171bd50db606a84671fa611fc7ef836d1fae107688b9265002e00642bf436d86da3dec7f78fda86db3f6c20e8fc50096119c9f28fd308fe3f7c9ec80d5222e0db47c78fd70c223f8c28485431bde10c4c188f87062e4e0a20ecfd308fe3f7c23380d527ca3f8c02593d9222e3f5c1b6841d03d23e3c09486b5084e3c447ed80310a12232c27785650ba252a42eb48cb91f6237a20ecf8f1f6a1e0c4f38f8b282e49e4a7884271fb63c4441a9557266d0db623380d51fa611fc7ef86130c2a186420e82ff05f63f8c1b681570bb22ebc04687e9241d0db67d1836d28623f6ca548737182112ee44d806d09751076097923f1a3607a46f48b530839150e29985351fae4de430a93d881ab03542a1482f86025a5206ac0d508de20bc23591a2905f035423591ed01aa11ac465958123ea119c949861117c2411401d852312663d6c21896a3214601c45578f372b5a589c18b882e955f00ecaa18aaf251124ce06a846b1196119c94a8be1208a00ec9498611011a109c8e18fef23ce58dc29994d904ae212c45489332706428a7f7c629129d391e18b827491970354235847323e120d628497b281ab03548ea407382de254403940d588ce150c23f91df17c2035481e47a5811a036206ac54323ba023406a43fd8f4a0ff446f40d5807611ac723847f23be56048f0852301aa095c429934711e218a48ec929530be119caf785d926ea17b4299855a8c53214c01d883481ab02342358e4708fe477cac0846701aa5b04bb240d58092119cc0880d527e6232a06ac04908ce03546d994a914b1150e2a184832cf9150e7f78fd2842f085c2a14025804a18a227bc62309ed364eaa88d929837009460d4ef387d6571a581c2151de5052e2cd814a8e3711ec581441d82ae1c6a010c02108390df63d9837c8a8b082c2a240bf891602fa6dad5511b692996aa88a649a0301a46805055811a5ada5c1c6991705411e02380d31b1f0764aa88d8e9beb08cc046922c86df17741b742439bea090a1e5c3cb2b69057e118815e834f06740d347738ee60eea5c5c0fd17153776316958a878b0f1490f45438412150a314c01d1bb913de31484f680e701ccb02441d802a10725a4d55126e118863108b48a07f1214909437d8f7e0df22a2c21b0a8914366e6850ca07302344fe50358402291a80bc19d046a55fa7ffd373005d3fc602592389ec74c9c12d4b7596ea2e825a2d681168a3e840df90129d7f03747b18ebf18493df611a92309e7700c401d8f16805700ac069920c98f31fbc63c4d239a46239251cca39288e28b278dc28d23f920de01a83fb114e20dc26f800d028d279624789e529264992732ca5913ca4c4a3d0c6ab094611acad8840f1261102e3d0840b1e35388623b80952d4e399433084770d86167c79d47a18f42416435590469197035c6d98a588f4341643d0828516791e86823840b1e361e8481a80332672229c42a88cb04a51e86465840b1e3601b43d08f7d1c42411a3d0c06d0f423ffc02496b708ce232c247903f0cc2102c78d86a3283d1e8682388cb0cc6102c78d806d0d46)) (q (ReplayFast.packedGroup 6 0x50c4baf4cbda5ee05540bd8708818b08d497b821b00c203cc0624cb38f6a4eb263bcc771901165e0b782350e12165c98141fb988607ea656c02909ea3a5a4efc9df14cd3296a7b8d649947303caf24c979aea2862644d4d706e53216a0d82528c9351e4324857e8a1f143c146904b0815143e14691fd0816143c8244c8398fa5fb263dcc7b1d653206b508ef9275d31f613b8283214531ee13b82831f0d31de63b84891d6531de13b828309123e1a632cf6904f63dea039d55100e53136aa88ee298975544b2f4c49aaa2381a2f4d5510bd1078eaa881e2988f55446c34c45aaa23bb2621d5511cb92fbeaa88d36949755445254547aaa2151a5cdd55118f52aeeaa88aba935355444d44a89aaa22a225c9d5511ce11dd6aa8877481535544054415daaa205721bdd55106f52e1eaa88cd281b7554406d4a5faaa2297a58ed55119592c3eaa88b868a8355442a04575aaa215d2586d5511ecd1f26aa887c885db55441764b0baaa23c1a583d5511da10df6aa8837c8a8b55442a24b03aaa23772346d5510d192b9eaa8903095bf554463e4ac9aaa251b20e9d55103a5199eaa8866688bb554422e4a79aaa231da53ad5512d5929ceaa8966a94df5544a58478daaa21e32533d55129a928aeaa892c693eb55447e449dfaaa2369a08cd5510231004eaa880129387554464249b7aaa232024c0d551173525b6aa88b928e1755443854951aaa2277a4a2d551136d24aeaa8895091bb55444a248d1aaa24e723e7d5510f9d222eaa8925a8f9755443e545ebaaa217aa2f3d5510bcd1386aa884e088575544215440daaa21032095d55102550896aa8822484475544111487d856e5e9a420c303247d20de45e85d28a4f16ac116945d260e350a1bcc52706f12036046959f1d8520169b493968f7f3abca3047af808648fa2b3c567119e1eba2b3c8051ae620dc3f987bf10da0c842b382b7286e365497997c88f7f08fc3f9816d279a0d5c3df880d2001159eaa8823f0fe635cc1ab886d06420adca1b95b30acd20de38b883702d63724b704837900a37241d9480daaa254dc4b64805999e1eba133c26705911ebe38b83572cc6096a3b8d551046a25442b7440581ba2fbc20247679bc62d723b0d5511dda5e823abd5511a6e59aa384d551046a3b32382cbc7179a16942c780dd24562f2a353c79507751a7e53d8d69099a3592315cd8b14dd180e28f85210815166e35a95cb1a1915be11a89c2890f121c0e088368a7f223442882508a6f00ec445431f8ee20eda0e5d4f11afa3cca05ec0bd204d049e2479852817b407c0e58f15297a072ca8a80bd204a11fc355884f109a4af492892cb2bbe29a409340bd8396545480f80bd1eda0ba66bf94672d4d02f680f81cb2a2a1aac174831f203a02f480c808d0092614a18fc6ab0396545478a866108d6507a174c0bd2032119c2468493203a3a1c7b641cb817a406418f901f05d21234249901d1eda56c44979267084e072cb1042e985d2407c81280bd2032408c2f7842720361aac18f84672caa577c7b6892b091e23446cf901c85d3554480f9025017a406481185ef084e1aac022808d033a0a0c13d90051fce0194b7198410f7614dc205853f2d7a0ba43138ee3056a3404bd382d11c3659c229fd551270a604458f8d631aee166c2a98d831b121d9c96345378dae1e0428d879d1acd0c7e05e9019084e407c81186ab017a4064022901b0c6e0c7c328841d8e664904205431f8c6e0f9c35580bd2032248c49392bd063e3fdc965843d2b521e8423f8f6d203a4094ac0841d2042102a18fc0bd2032011418f827b1fce0abc292d6cb286d0c7e04696552d6e3db205ed01f063e02f47b6431fa04e407c355847b063e3c5429280652d32228495e92cb021e3fda292cfe7204e407c252c47b0d5659ea238d6292ad90c7e03a9515063d11363ab8ece86f31494205431fab1e11ec80f41cb8946406a093cfe7203616d47fb4121aaa2203207fd551055e0de416483db07ba2c0c2b340e7a8624c9c09080e7117a5264a1580ff161a2c2c5738b0f0fa613141178af73032180c5828b070e0e049c1eb83431549049e587875b15ce0ef40a788910d4e246a07fd499184a03fca198bf481ff048411480e725ee22f4120814f08ce225444b889111ce21f442081270396131425294f10c061e7c34f840919b6357c2269841303211c41de83950b1a354407f870719061c8490e8ca3067e059418f880f0a7e1afcb018129032e2372252c1671a51072e0b38d5c824f224c4a48897111e210444888bd011a053c0cc875b0b3e508c65e84350f3e501c3e9812719be34b41de8e67094a246c3828e14824f135c2cf8229098a332c9d6839528e61ed48a680ff006a04949ab8fcb100a058c6934121a93250ac04689f514fa059c53a9327149e18ac090808d14fa049c4fa41678b766102093c08d20d504862cf875b033208ac44b8841111e51cc0e594230ade04943d740e7a93250ac0468467024e27d453e8a79130228ac533868901ce4c9cc208a4f0c5616342dd943314ea225c4488fcb229a2104986947305560ab401a812100b63942093c8bd293250ac0a78467264e61049d6858d0b761f440b38127161a2c2c5738ac9161e2c1c262822f0d121d6c57b84d1160a1c1c552891b0686525a093c167275a1ed43e888bd029e08a40938ce31ad6) (q (ReplayFast.packedGroup 6 0x111e4348cb087f3055438443c596522f049b1833d0ace2ef20c4c18902da01045c3420b82da1c220a7c1e51be504d68a086ab22a9032e6a48e0101960de4828407d8b221672039c7b30fd25a4a035c08d144500d60be81831b25006e4008035003614841e2401b9a8200d400d80730bc21774ac0862d0092275428e855b11d24994905926708ce61544c740359b4601ac00d807d006a08240ec81350482350400d80a300e656049f289d510ce38b475f413580360834105808d208d00d6035807d00364bdc01a8135039a004c4d1413580d64bdc00d8047006a1a8403e81351a8201cc21389d5133a13c209ac01b00e656046a04035803601cc04e80a3013e372c4459221290604d4ac0814f1d0a00d471e41358bbe17842ee85850bfe35ba03ec07d10dd01ae09a8da300d60fe4220c18103060222035c01b25ee04c4023807d013a00a4035886e87f3006c04683f90426027c82343f980e61b1c4459378826b00fc09a8958878b17842ee93ed238d04d62f085dd0a0e156c47788a3279d01f603e83c50036350440083f9131e12444ea8519026901f603e83c51a820fe44c78d91003501f61e2807d00e63504400895919f20fe436385bf131e22a444e89612d0612146d1961113a91046018827904a50fe62f185e108de13ec220926708222274b7343c580360124039862d13b25624920920b115a119c1e2898e80fb200403e85050a16368c2ac83f909a101f603e8d41088e236445c8073003656044ea862d0bc613a22acc8d9117201f400d80730bc63504ac0862d13aa13a690588bb131d111e2f185df0bc213ac274800b0c12105c45788ef1ae501f62f185df0bc22004283807d09d60014223407d8bc6178446b9259115601f2268c01b00e6176c4ea83032ec5111e00592dd08210ff6a8d8c08806b492c1fc401b938235fc1fe89c11a82368c01a801b138227540e0844700e6178c2ef855909a2088457d44d1938227540e085e109a2122c5784559838217742458af2888f01cc31685e30bbe17842ee8403088e2bf44c88b1916261124a8c8de0888f2754039862d0bc61784c0494992afa25642888af709a22c1200dc01b08ce12344c78d691cc5006e039862d1b46490400c801b008a200471c89590d8e3f7c75395d1131e29b422385bd1d923a0cabe44478bc6177423b8cfa806b01cc6d18035088e490400c8045100238e44ac84d52ba1111e039862d0bc6177c2f085dd091a170c2e4840313c634f46b788671182331c5364035888e06cc4e08da3006a27540fa83a3091615644e0849b25a64d9442995d30be915662f185e10bba302460084d11809111e4008da3138201cc2ef85dd088e275471c89591fbe3b244c795470b9a4fcc23b8d18888f368c28e844719f227642f085dd0ab223a42ad455991525624213886e888f163403a8f2287fb270403983fd1a824f94213846719f22764400802d0ab227542bb84f10366111cc2689048aef0a1403985e10bba0c2412a89cd10a61cec478856089e317842ee8ff109e2256446b850530c5156603993e508ce012c3168407131e6154c2688be87fb21bc0398d4127ca119c4ec9589115e22b492c89011172398c4c7848d13aa0ff4736830b09e206cc223880089e3012c03985df0bc23fc4420815b12b2176c08f9856888f01cc2ef85dd0b6e16e428287771d9225621fec5df0bba07143c285b887f31afc09484f0878b22e4c2a424580c601846c7414f8146028422341358bc617842ee855b11d223bc454807d9146357a039c87f00fa01cc6a0851f100101ce43f8d611382156403e81351b46079c03941358a462002039cd61138201f42ac92930c320124249887f026a25647ef9295029e178c2ee8ad902624de404680731512230412087532656351a09ac509100101f643f83f91a8201f44ac8f0511ae22ac46f885513b256244378427297a33e203ec5591ac227041fc8d41092601242f185df0bc217747ef92650c3201f46958d5b1aa613d4460407d87f235042ac8d611382276443f85e30bc204d4693807d1a9e200209ad295092613446999375078a15dc09a824511a10fe62ac887f1ac227042ef803f07fa256447583f9113a499c27d898f09223412475c3fd12b211bc4c785732b0e188c9b6803d1b450ff601f85df1e0a375c6ea846707fa263caca8da28bf7045c2fd455990fe27546ba85591a8212146fe890111460fda2acc9d51aea21fc400878113b2358c4378559084e33e22acc7330bc21774142855911de23ac494894d249d35d643f851b1001358643f8d7513aa200428d8d612d2e24126bac87f1aea35046bfc4892b2135d66ba89591fbe263c2f18d6a9aeb20042848f0511ae23ac6b9c5e10bba156a682c5731a0935aeb108d69ad2e22fa6b1c5e10bba1ccc74595889ac3122c6fe44479c4a111c73d4d5f9c0a10426aec0392c3916fe2f185e12be513ee237985485bb0c6416e43c589f64dd42df95ee853f0a7c1e2896d0c36188c0b696449ab3022c04389a31d6135463c0851b2f8931a605e8c692d99206e40d80bc9a872964b6b4d3798921f8a699cd9d09f534b6982825a9a535fd44084ce383460e7c0f84cdfa776287a240d3ff09012a4e00a801d1525336e7b28ab52395187e01d861e99b308bcbff4cd3846a0234240808701162c1c2b74ccfa54a06846994ccd811a) (ReplayFast.packedGroup 6 0x5adc95e854320b6266c33198468a0341ec78e80452fe249040d683810ea6106e2418d0a87f3320c78e84270926123463d83ed070641ec8378ead20e10fb613b8283189e426a1c1c27b226221e489c4381851a3c74013851f0a3614242918753190212e47698045084e320c1c1907b229644c40988fdf0c7a017c06a8fc522720e0443c84a30db631ec2498cfe87073c7428f8c810a3612e46418045084e148c7698509004e1ccc13d907520de04c47ef90711f8a11ac2518cff1ad6124c63d428dafc64562144c043022e21ecb67809d0f9506b613d8e12825304a4032823f0b7e06349c181690c3a06b49a890892ce21fcc5cd41ad847e04a40c6821b0b7e4b949c1861d15921904322861104260b0c03a825918fe1dec15783730c2218743bd943b17a2106c5288383035a0a346298c87169e0d041444383a6ee0e0c9c09192835b0f743c692a30ba504a60328129035a177c15a8065025206b42ef818502ee17d20d6c065030a05ec04692f707da17fa094c065008606140bd823f25ee04a40ab83f907da35644df8cc5013a0e7c0f94129830a05ec0328569025203b4136412980ca010c0c2823f25ee04a415a8a728253010c011815b047e05ec0c285690c32080c03282e725ee03c43e586270a022c449a88c2f17de310c15382b707ba06b43de847514f20c5c1b9920323ee442c8ed90e10d6a04a416f887712bd06b60789443044a57340d64619a6a208fc46783e30f6a510c6e793828ad30194021818502f608fc04692f7025e21a43d787fb18862fbc495935105ce233c1f197070f6a1ecc99e8501185e152c1668373054e476c7ec90e10ad24b4a2fac065008606140468d01056a184430e864504da2a649bc8447188602742fa86130ff636b2309c157245e18822fac61d025e08fca5c808d25ee17d42ffc1e91b5917d62e987fb2982347a2efc04325ee16643e593510c4e50a22dfc23f02da389a2bfc285155d117e9f2804b0d92210418185cd1b01114e61b97a917f5112e5508dd2879f550c3c0944087934bdc5294379a01a3fbc89e437586f25baa19bd2cb0cfe434c3c090ce865f214430592ac865b489c2e943258ebe2f4a175c7811eb90b9638d8b98859f32dc12842998142539a133cc1b059107764d68328833f1b24180808d00c2067c3d7826703ba5c4c1ed81330319077604682d305920774180808d00c20ec417593d7033e1a54274832d011636c2133c1dd07b20c94164825b0d2a13a20cfc19f08650776180824d0f2a1e440ee8759033e1b24b78878b2d6a55a41d082e50d920c04ab483712de21b24179801f00460f3c92396b504ce1dd42a4841927ce117c24a8bc284cf023413397c70fc5077637783010d920934046832f2ad20e840ee86c906021e440cf808d065e0bccab4801f07421e541e7829909d210a43219329093e0dd4167432f8dde1e443c586c9049a21b47499210833f02340cf42e582320a6215cc6c906021bea0cfc29906021e54364824d0c5a0ae417a82f1224e006401186fb2482067c24d42b98c5a1b24180824d057224843168e1b0df50ae636483012de21e5415c813b2506007c011801907420dc4316878b049a0b9427486fb248207dc38a86710896393cb37843086433e048a042e58d920e84316824d0e1d0ae6364862d0f22093461486c9074218b4126870f0f2a1b2418082f30c5a1e443c5824d10da1d641e4429d88a6126a14cc29907421e4463042998d920c0403080c305e9074e19092fe833f1e443c5886d136a2c02030c6c900c20eb43c583af0f220e9c73a82f505e2008c00f8171033e074c13389a92bd1099e15c829927ed07c6158829c833f01841d38e750d920ebc3ca82f50032007c1268f7c80c31b2403086f504ce0bd40cf8e75046a4a9462a81f085331a4c07d4267834651f403086f50c2608d49e58dcb19f9018607a806129da3ca46a68b9501ea1b242ef87e900c2099c37d824d12421e24112966729da0b9419782f707924a8479482c9057e0a6419b8029010e022219bcd4d01165e42197c019003e15ba172c32d0c8a09cc00f870a84cf1e5c73a81f480c31b242ef87e900c21e5c133956905fa16fa133c0610bbe1fa43cb8e75271a1b2412694790afe17d407a86fb05fa099c19b40618d9209342ef89210fd203d43c481e12cce1bec11285ff065e0b94585892b0112018402080288bff173404480412d6e54fa2fac0f504721fb4b3383e28bbf03d4b3396328bbb0234ab840f58dd21bbc07a85dd0bbd178e97b89208bbf03d41d685df09d1178600986428bbf595c12d45dd973e176e153882d12f512a6159976681eb05ac07a41dd92f6248416740f58bb612a49b084a90bb6067437486ef0fce0774046815501ea1e24112897b16a903d611a92a1033a1f9c3cd8c47202e07cc3b295a301ea0b220eec5db033a1bbc3de87c5137251e40ee81d102a205542f48ea30b9215d2254c5db033a17740ec81cd254202242f384a9059117767d38a1c8bb71d247d3880c8b9305f40bd80888b7f055c11a83af28f24e347d494c3271e24ac6258041134e019419b45bd824a187a2dcc17d12a5006e00d95e08b6f006c934459d80362bb22c8c01b2e91161600d94808aef006c48e42078036081a2adc01b101d156600d87b089f7006c48f44f18036246a274c7910f160892268c0452481)))) (q (q (ReplayFast.packedGroup 6 0x21c213808d008a067443787970a4a21c42008877294e50ec37d81f727063744364833490ef464ca7996d690e349046a14525810e109c046804529e221c4292479793361e5c4389241141e5b5a438c19d2cda53c401486a105a2272c11f86f9031a464c403480190023a6470d886f919e59ba3cbc99b08721e5a400c045084e2004920862d010e02340ce886f10e24c9c9d694a92862090416887b71c2e0b049a58db102f61d5a438c7971336119c316819d000a10e4b3694f10e420b444e58e16800b266c316965729ae087c00297b10dda4a2a3cbc99b22fa45e43cb9097290921be0228427100218b4043887d05ce1bdc9a88867b02259ba421d17d05064442400c087011a06748c98753062a201c390818102f6055c621892b1f8a289c60b8b3f17463b844cd86a72dc60b9c606937506e6126c40085bb1865203e8c9875317a1001605f9179210e45ac8c590ef101e577cb1e83190c16248c00295f8900320047d7480fa2f245aca29918a900f054c5e84801a30a45a48bb8ead22e11ec66c695428f5321cc91e831904fa49c4005823c8f2f444439d917c8f1b0c04364819f0df91dd60468db48edb19f43afd2e304a10e961d287270e5e197c32e85b68eb31cd4b804585809e01442c2471ba3ce47b429a91c28e1f0cec044470b82da5ad2372c0870116376236dc3e105a51a9e05b80dc8ccb37d4afa8ae889a74eec157902e88fb0c445e841dda5ee25ec0ee40c5a20246fc8f19449213d02fe89f9151017e1b6c89140bf817e327c79c808d25ee03146ac94e6818b02fc23e8c9f1e724bdc8a8913f1f3e109c89696552fe221f4c08943109a635643538ebf229d02fe062847d017e454489f8c9f1e7250c433286910d2a50dc83b827b1ced1996332912d08fa50c4062808d227e134cc088c0f0dca44d42518c191826168c8a784930d4e3e7a372c451091a0e5c8a744d388fa50c489f84bb018b327c79c847d09a63e7c8a886930d46011405f92f70cca44b40e584b722120f9c31b90bf041a0314af490850582037491f9147016e39248734665993e109c79c44d388fa1a4c0468c9f1e7219dc6d98903018a539a23ec08d227e33344fc8c9f1e72107621394f1143d02fe05f808d227e327c79c846708d654848019134817f44fc8a886ab0dca448c64f8f39017e19dc89a841d00ca043c21390bf09a644b220ec6e5224602fc33b9135227e45443558c9f1e7241dc2138665225902fe04680bf2fe227f205fcf9f227e4544355808d14361b94891803716d644d4246914f017e444c51294af1446327c79c887d01fe1abcc0890bf0fee11f420e46e5a2a244fc36dcc9f1e720fd495786ab2d3212944509077257a019496590bf0b6a36ac0878b6c8d4f454489f848d1d5a44d233bc08d024d076e0e781db044519c601d8643900e01fa273c4e72d4d1906241836c8c7b160caeb87a28c430464af745ad9dce2eb42d68b9683bf29bc0ef8b068bff00ecacc447daeae28621cbc397285a307a162c2c5148611f22fac3970135049e02481268bdf1e048bd414790464d1c0e0848b028d165609283eb0cc6024c01b82572662507454885951096214c42780e10faa498c4108823103e4d7cab3875d038206ec0da878712d620ac10380510219177e18386a687830f041de83bf1921164e4fa81a514bd15661ca89d288fb284452a833d1489110e65e856e883b210c965440f90e2156213cd00d202a327c7898279200e109c804840f083a404424685f484f309e4355901484f3164c7fa847d1ed611ec01f84431e262624ac7865b04f2241c7f2444388fa3dac2c98ff5007e11ec050824b0082045ca738e2f0cb6110a2c9c03f099f11ec7eb447da02a0fd473088a1257a11f421e84cf1fea0194ad8900b015a590a23ecf13050a040c23e8a8e899f401c2528fe488874f2c7778eda881f17fc2218f130c323dac247840e8887404c355841d084e103c8089009091e17bc2218f6b10fa610410884cf1b3210f42ef44cfa02640145a28785163e604459144439ed6392c7f2440fa026119c8058495081e402421fc4270111103e3558661094610fc45689550012110c808840f116d10fe33088cd11724af4267843f0b2619da30cc28505d117fe044841da01a40540228427011a402480885ff1ed6120c20e45ffa00617d63d0900a883b404480a900d0d56302cb2b9663083a30322efc0ff1fe9166e11c8ce282e30dc476d80a12b82188c0f882f52de22b9c00c817102324f422b4c55715290cb619685d88a03040cb53881510a600244f544dd8f0647ca20dd1e323de145c82043f98f121e3c11242ab8f520aaa1f6c35f2a5d0e0e1048ec687032bac6888d150aa234820d6cf1d008a0fe492081ad051b5a7414641ad870206b464143819e3a01141fc92410ea615a463d926509ba320c1c0827705060fb42418fdf1a16142485343819e3a0fe4022926509ba49041c0841a835b3c7402283f92482109c1c185012fe209ec1c081ad2262023463d83e70c7a5adc2a190c31336198c37290eb0eda166c8a543838e6e5fba0d6cf1d008a0fe4920842724ca137439b8381035a1404898848307063f7cb25914a88371b5c3a98c8307f215a420d8c7a8ad31b5c78e81170a862f446da83148a033c7402292412fe20a34213907b20de06b431b86ab0a02194463d8927022e) (q (ReplayFast.packedGroup 6 0x4ada063c5c9046a05440aa80a904461eac01a8928815300d40aa823525ee073c4df80a90a4a0f8c3da80c704ca4ada063c01d02ae073c05488cf0df200d40e893b5064902a60d281cf03a2007401a8157199a57f41e283972229007601a85c902ae05440aa8ccd046a023497b92a105920b4c3d5895303e21fa41118575003a073c0d286d128f21d343f1806516521c142c0403581520d4c0c580350346171a01ac0a907b20f8411a818b176a0d4c1af81850b92055c66680c7081a00d42ba87c303424e1436894792f1650ec58193571952396ca3288ae818f02a40ab808d07b20f8411a818b176a0d7c0c2815102aa333497b82150f562d4c06381e7029e33b49c28013160610ba063cb530f5608540f9858d0b9a031a0c5c0a907c20d4c1af83d9030a17240ab815102aa04fc11a86f9031608543d589f5056e0bbc3918b290a0642345df80851cad0ade10a82bd0dc623a20c5c0a906be055c37c83e106a617240a88ccd046a103436f8575034a062c2c982b7072e1c8c4c09203162251fa0c5c40d034a17242ba815701520d7c37c8185199a0e5c3918dc3165102a60ab815102aa023497b82c905a61eac2dc840d0c26062c3f180a9129b250ca1a461385920234169904d2869036e0e781e503d2055c11a8ef50c26036a494c5250591248666d9206923f1a546d8491d847e246e4459616889b1fa422643d58fce0f5227cc0b109f111de23b86c287931a4c1e448d7899a4dea3b0c2831d551d1e08b876089ef1c4c3aa4463811a235a1d3c66708c5085e10a8216804b005c01243818e3213da0f8c3a70701029605281f08d9718b43a340a9842a02a2010c01f004115163658544920b106c720427f80a609fa480c47718dd23be3e2936691d701244f2407780ee2b1a474cb93044523966468a8c91bf4c7c3e448d9833a36fa46bc20d14951b6613d86d881db05b407640a9841202a2468d7252d0d1f7e5058b73172e2e243ef93bc8b07160c6174623849218743118272919b0a0cad595c88c47188c36495ec85cf1be417386f691930f647d048c1a5ee1b940459575071522fe3538a26916f1a9c50a45039012536c205436d86da140a3b2c6e5269d1d3615982a30eca08922a7c06d14222eac2618b8f2baa087a00dc6d70faa006c380874c870332740368061211503cea18854f01e610fc45b965729ae0e0445dd1ed050602fa2a7c54f01e622dc5c28b8116fa155c3578b810f6a1fdc3f48b6f2c8e2d2ca5d8e032db62d72060c3950181153e079843f116e153c316932b170a320cb488f3681e750c407948b9815a240a079c43f01e51d9e3b38c5a81e701b405dc431084e4bdc45b80bb170a283c5c089712baa4dac99494a116fe083410d80f30fee1fa42aa818d13464f1a05dc427116e22e4b2b94d7070222dc02284272cae4bdc05f89c910fa1abc3fb80bb16ba316ca869108917329642139676916f22dc02292ea916f1d4c9f2818e915f2cc46068c09180a15543dc48ad87b25762455c0a12efd17a608b80d8848b02fc2908278839b03247588235039a2ab42f441d980820a64706824503b1228e57a8e7311c908ae115822f13d90dee3c5879114ce0dec0e947278e4e16da43fc7e70f160f5637783d48b8f19a491085c690f310042144877807e00dc7dd487198861c82329c6110c3a1c4c3bd4221844221c221cc03b04f10886329803b04f200dc7b7920d00021c94046842725ee319c7b887531ef618dc31682830cae248c454841524ae14cc29a84a109463ddc7b986c72ffa3f7c11093c9087121c601d8f7890d30b1c1dd80048ca7194c5d2445b811a176c22d46539ede0d7497b88691c361a3c329971915de3b22437c62d0d92178a329d20d1ede109c1ab886927061a8c392803b006e3da46328f771ef63dc431c8653124622a46868f7890d34bdc308861d2791203e6de9316815754e40558222802b007400a8115022e5b3c2f348038aca5612400cbfb00da28623eccc0b00da286a3cbc7d91192515a391d0f1178d12de677974b096d14960468dac89f304fc2c681c11ebd0cd61918334870b023416682c907c24ca20ecc19d272a02840e681d910d200a493e82b10255069e2828dee819b0c544074005800a0334467825b119e4c92066cccd019905d62498b1c819b021c0668175008a0614189862d070a069c55c887d302259c20d3c359059206141898695302255f437b95f71d725fd40d389b705450e16391817483ef13146bb40cd82ea0d3c022819d05f60bf405e808703ee31a40669181024a4a2419a97ce819b05d4022834f010e07dc213961f033a087c19a97cb084e01140468175069e021c0fb961f043e067417e82fb18d22a0419a90812eda0334a788b8b194a354c3998535230903360668174866b021c0c3826d056a31343728c4883ef067463a813b136e00a20bacccd02ea18b4b33842702fe35ec3a3943b030a02f4a3f9181205a43bc01d82570b7a212c4298873268e32e4abd831723064e0cac097cf2f6105d60438185084e02340228bd102ea2f446a58de9147e28d477d84011036101cbb2880282eb05d4b2b94d728fe366c8c641759a96067451f8a351df61004b368c6910364a4c20380290ade13e41c24005999a2004213804503ee595cb3183350c5a490437d86f908ce1b24c08817500090cd68c98bd083ef) (ReplayFast.packedGroup 6 0x55661f81550b4630820aacc21187e05541fb80dd07e230f42ab83dc87e330fc0aa85ed02de02341f683f117f6108c4fc93fc87bb2f3c19d808d144a26f495f96df122a2fac44c972128662f745fd83ed07ba30f21fbc0dd187e30842178bfb07da30f42ab80bf06b22f3a0aac08d144a08c40aa833b07ee2fec1af8353187a2f74b688c2088c7168c2c78c3f28aa30c2217c5ab07ed10664de8bcf2dbe0e745f543f795160fdc615855118410fde54583f7187a155c61043f78bda1c5404694c513f225e21f1cbfb179e4fd421183e306764bdc3b243e3ae162f7419e8b3c831330fc2f685d92c5e062461e982b179d062600e823101fa08e45e7835907524a940c48bdd2da20f761a08b3c86fb1a9c6054337916e2f0a192c79f143d0bbe29688a31a450af64dc8754856f18dc466422395b64a9a10ec01d2949079610e81e50b5a02342c6945905a5087667485ac83cb119c0f28aa3154a16cc5ce41e583ca08742d7949b172d08760f2949b154d079623396d4835f163459d81e5035e087459885c120722d0459a8b3b043a2cc406e822d099a39dc59e844922e6106459b85512ac2245444c94332e1e2cba10ec4c9098e38644fe41af83ca037459d858d035e2cbc9fe8979071e0e34b5783c5165a17044cf886b022506be64981af165107c63eb903529d506be59a80dd16762d04a2e890b107a2424442890d11c2239c04689fd03ca08b44ca85d9047e087409f81af071a0e74596875d0d1654a48cc93bf05aa2cfc2918517279a393459593b9166d06be1ac823f1326233c2928b3f0dba155c3b78b2d13b606bcb348db716560ac44458223166e234c3509447091a07c210ec359047e08b44c9858d27862cb41ce89db035e4a5cb34852516562cfc6db82b10dba155c44582230a622cdc35083f5288e07c6045927283cb40e42e980dd167626542c681f1167a4cec48a8899043a0e340f28b2f2f0635141e28b2d0ed2057c7f48b2702265b6c171897311b109963cf8b32843b08b4a048c93165d07c659a85d31676264c2c681e5165e07c49fe93990aae573c2a741f1965e03741c6838f16522cb43b48fe9167e155c545833b02260b2473e82af1b75079664985d283a3595c9ab41cf809222ac90a838a835b02340c1817d1691062e04692f70d42021c194870882af0d3c4d34155803a08d40b7818c819733345fc40c9999a0d3c04680a503d6124c94a9581062657c4a9f894681530324052815101960ea405281510192032c0f583a3071a57a411a80db011a4bdc2cb8eb100ea163490e8ccd05920b4c153869502aa0afc056890302ae13fc1be87c92c5a1f443f780a882af57a404682d302a24bdc75882c90d2a08d406d80c9014a032c1d18155057e02b44818b8303d60e342cb8075137e4874666831102ae4bdcb3186f31371055eb38842512ba0b4c1648695054e16344728a750b9e1f44054c49902ae0b14a68818b13924e649de80a88317087c5c58c7c82af02fc0d6821e82ab57a490e82731892184432283112cc60b9a065c2350582063490e8ccd25ee353469c8315061a073472185ce819302940a88235243a02349a883af0b9a0b241698cd31a9a118cb5b86950fd205fca3e87c92f6902960aa808d25ee08d406d8151137e3df481494c3243a032436b81570192055404692f702a208d406d8f7d016226fc4c59029298606343848b0706ba032c24a842708ce333404680a505a65fd4b2b942f0a9a0dcc1cb9200814b08d40c687bb071a3334046818b05920b4c05282b52fea595ca17854d06e617d20c5c0df067601d40e7818b01f20e120c5cca52dfe062a0e7c0df05920ad463080f90fa2073c53d943f19c1073e39997d30fbd032e11a80db02a2023497b8f7d125600a408f818d160e119c38489bf27be032481494c3024e4d94065418b994a29c4399810517b229da065c6d70196333404682c905a603e4351818b039e0744607902a83a338c41fb41cf9fe63ff47fc86b7007e4f020c5c6a30dae06cc60e814910624af419b4157843605fc30b8d3706210326064808d25ee054411a87bb0406036c0aa8f7d0c2e086c18389bf131640a490e82d30fc6136cb3882728193055497b8151046a036c7be89bf131640a420580c90052047c0d9861e819308d4a61921d199a023449580c9013a3114051816f062237fc624850f051a2d9a0aac235243a52b404692f702a208d406d8f7d25d202844df943920521f8a0a8c08b031e08d41ac8017243a0544a7f94ad287202343f184a905464d94936861b1551054604580490865053e2aa950b27563c6a06dd2f71525031e55085f281532d0c6578b7081074cac59f40359d4a02fa00ec15102aa172401a801d172a1eac164839f0a4900760ab81510b9200d40638155046a02a411187ab003a0ecc06d814f29b607940f4896d25ee2d4c66681b30316020c3f981cf0f7a1f1438a85e1161e575c1cb88c9218244bc83c914921d2198c04980370d7e3c9a041c6f90e462f1c862907d22ae3e94b3c80830b4617f20e7c1510b9200d40aa82350152088c3d5808d1361062e0ab81510b9200d40638155046a02a411187ab003a0ecc06d814f011a0b349da966302a205542e482350152088c3d58157003a031c1d9803501b6053c9da83ed07ba07a466687bd0f8a2c3caeb8397097208749a2414fa9ba))) (q (ReplayFast.packedGroup 6 0x20fc986894109ee1ddc2aa867b08ce55bc48945558d1219d492195b90f52259a27bc25710a224ec98586e10e6a13da12ec663006e024c9988567054e15548ae894f109e4af4af391a11096499c058825d21e615be6d797930adb465c489880284bb253c42a8853109604fc36b82d504ba2acc4d2425d90e6048c93883170d6e202c423825d009a18c413a908e8acf4d348ce4555929e213c95e8851111a1e0c45981bf308e5a2c1cd454fa32a5c048d14163817e1d4c99591ed02c6427a229c3b508a5151e18a8311073a55e229ec1291b6114eea4184ff061d11267788449234a148c8154539a49a554c2fc86e6867b2514287421d8df6529c363854681af012406b420599420cf466a41ff83fe087410245318216287a0d0c1a1163511b62368be2846708bc1198a228a5b440486c91e313ce45e210eca7109860872102c205199513de34487db0d590dbe971825683330b4c077c35f03560374166836f184a22f40d988cf06be1fcc04481290332233c1af80ee833306649d287508333022437486ef09ee306c0cc436f917a159c467838d18420b34153852d06c614c460f819728ba149c4448909121626cc5eb867324ba221441e836f2476549c34282d7123114c66578ba88a5b0b34467835f047e2f9c085808926b60dc446045038b524cd2274c01d199d136e0468de489b30c1c27483b489933f6c7d88f84898f00742b744b79e8a420c8be803100a61b62254c18302b911e600e87fa834b154c0d24463803a3fc2229c857000911263018ef0835b00740d644439bb20e22217c6e51899109614291d488470e141644409999a31aa143d33b121e48cc1188409050e24fa20cc8bd17511026262931c87e3606416443e3803a3c8a175c0870116110a136c2eb1eb101a61368069096d0f569fc86ae870b0f5400e82c306b208fc046838500965c3c5864385870a10ca1eac38508620e143fb823f2e1e5fd44e18aa8870b0b0c1ec808d25ee06140bf808701160f543848771070a0ca21eec7231fc10f5604681b1215206141ec835906a60f54161943101ba2f1c0428bcd0aae4eca1eac35906be2f4215ec7f305790e0608b82988027004c2578424805f00bc2c2953286fb007491b42ab891e12c213ec01d2729084600e8210835700740d5421d9aca0d0c5cb420597120d0c69741ff94f6293c1a18a0a83f3007405241f79966535a0fac33f04bd07c617d80b483633114a7341a5811a2a045c581f71a690686b158b210aa22c5a0c4d5d12125042e044808b0112159c826808717364bdc9ad8e990ea623746d882bf004608549a595e91ab25b141c581a11a7606940c4810b033106969ad8089119e59bca8e9431293e266c0d741a187aa0ee44678b292a3a266a0c4c0870116159c765966305861a545cd87131c5610940c481a1041a060415f970d0de24b7a0d0c6a114e606341018215056248844bf419981164bdc350808705a608fc539820301f202cc1ff8c83165106260d88b83158a21fc1dc416b854e20b43ab82be82cf03b4aa5416384fa2cfa0b0c283167d055600e818102f6010c046892b01a5052e3a98b3e821b100c1c093a0816b04bc00e815a81670fc40598c21011a28940aa8c2b0bda08c42a8920f016a30fcb888909122a23d444c814b01ba05845f5869d1d0230c45fd85c3085e04320b0c14b01ba30840468a25046205546158551016a30fcb88890911ea243447380b30bda27e4907816b187a1c1c0b08c310b8650520a5cc21011a289411881551856154405a8c3f2e22245444c80b30bda27e490789bd029650cc6188bfb08921a2c5f5841911a502d604680b30bda27e49078155016a03740a58c310b821124a6592772c9e1b1c996414b9842169404680b30bda27e451284c3099205546158551046206640a58c3d0ace2f740b295050af6238c48493a8829706640aa8c2b09b216942a8926f0e0e07e429c890d12121024473930d11ea53c429d856d02962ee4102896f055502d604680b30bda27e49078155185630842a8823508c6515450f85cd186203e426c894523ed02ce04682d30166037405a83a9179d02d60aa8c2b184202cc06e8ccd186e15440468a25119e30f43838dd3121a242447388f5016a302c08685c3186205842e68c3e82c313642a885a303fd04364678c3d199a30dc00e8c2102aa30ac2cd821d17d606940fc8c30816b055461588cf187a1c1c0468a25199a30dc118801d1842119c1ee8c3f031258d49c6821d03ea0cec9be81a12d6502ce610808d144a055461581b30166302c1be8161186e02d40868c3f03124c840f8852718620e349438bea82c3023451280b3181606cc23c94a9264e30fc0d98bfb0846461ca1940b3816630fca4c810d98420f7405ac155185630dc2a881b317f6114c1f18d708167023451282291842055461589bd0b62059c61b855128ba243448788e712ae48cc2638c3d0e0e1b74ba284a925b608140b081632686043405a80b3050e1ffa263d45d122a2264a198bfb02aa30ac6108551011a289420c88ce895305546158c21186e4c8461887d70aa2023451287070dba14f429d876f0812135c5f595311b5212342248c15290e4ef20b3cc2102aa30ac9938bfb2866225c44793f102ce30c2217cbcf0752106406e43f78c564eda0aac15507e3333461b415582aa096c1eed351179d) (q (ReplayFast.packedGroup 6 0xa4c7dd808f017201b405940b9ad7e44ec8ae87852341007e81591a3003e3d4414294bd0022198c425926305260024338401fa056007c008803b04ae212c931935f1f76045c331828f054e213492891a301725404847960d14d2467c39286a305a24c9c1ac8cea81735404655405b93ba3eea00fd02b00760044331911f04ae212c931935f05263eec006808f23460a0c55e401186c6016c0088119223e007c05c919d2af204cc18b902b129e21444418227223d02e68d2934d2055007e00891a50232447c02d83630cc639fc097801f29b655e417b82ff07ca1ac48ae83670f0604cc1288fbf1096213c95e80b9308d04ce14191a2803f016c097801f1f76011c08c911f049a04cc14082771ea2423c0328181065624ac0144133862e00448d28119223e09444288883233e1cdc1a4411980b6007c7dd8119008e07c208cc011234a016c1b1902b129e04641a7919f25ea18a48ce4119aaf2159a008c05b003e3eec1b18e750d92468c815803b0022447c17e8ddf05ea0bc48478cab026604dc18b863904a60464425884d247a494412f82a706a640f2008c05b06c639d481591a30d92007c7dd95c9050621444278883257a053400881b307260e3c47f8467068a0c5c17b8133026e1882008c05b06c639d40da91a300b60d8c73a902b0cc600ec0dd930b0d4a1aa400f8fbb029a0d9cae488511106212c14186d705aa39fc8ce9579062e05141a480110e5a192c2bb86c12b5106ee00f8fbb00b605341b18e752056468cae4885111060a0c1c881b5233a55e418b8344836b16f4815414d86c639d481591a32b92214444182830d9245744178301033e0064099813b17a60ecc17883b914de077c8ce875d079a0c5c0d98a150ff25cbc1a391a91799016e00f8fbb06c643cc1b2915d00b640ac01d812304ae214c9a381b50dae468c0a6911f050658044f081b303760a0c12b884f257a2144441836906ca198c54888ff0faa1a942d89491047616420a6c03b04ae213c95e8853268e0f6418383b307621ddc9f98795036623fc5e691a10b4205320dad0f300b640ac01d8257109e4af4428893b003e3eec1b2915d06d60d8c3318e7f234a1adc96a91a103d606d488f83d9076e1ddc47f81bb88ce1e920dac33b06220ec40da83b880b7007c7dd836500b645720dac25710961ddc1d5930b168e269405cce090aa9016e1448432803f0d8c33180b1006e024c0e491a52346007c88f82832d4e212c4298851109e498c4118883257a0a4415380b900b60c2c73a90f3036a0f3412e87250c0a25dc61a86f8836b39d41858093006e02c414581b52aaa23fa0dac30b08ce25dc30281e90f2a22f42ea405b817207248d291a3003e447c14196a710a64d1c01b83632056016cb0090f306024bd48ce8ea1233d016e0eb80b90392469404991a3003e447c14196a710a6208c81584110f2a0e34331884b24c60a44153884f257a2144441881924ce21cc01b80b106c606cc0da81bb076a0c04879812306d60dec02d831905ae0cfc84786470a9d016e87982a72346447c14182cf05be467430686b10d723b04422804d00b60aa49558e892ce209d2154d7fd2b8a15b202dc0e521e6447c167919d0cc639fc84782a900b61674198854506650dee81590f3223e468c141825d0e4a59c41a282d7862e0c64847959b286e46546d28f5084bb468c14183470a9e0c5c18c959b211d075e1b181c9234a468c00f911f05065a9c4298823017240ac04984110f2a075c1e686631096498c14882a710a2220c1dc830121e6097418b831905ae423cacd89172329097688f91a305060d1211dc72d06360d1a0ebc3a9165102e604981c9234a468c00f911f05065a9c428888d01620d8c8ae8365184643cc73a902b104a22cc56080fd00c202e41e68e79073619d405940b9a2ba468c88f82832d71007e0e491a5012602c41b18e7f067602e48ae836521e60bf473a92f52d2a40ac8ce8019003e22cc560859504762c9407e806108ce15f205cd1a52346024c01b83d901720a9c92e886524c6208c42594bd04a63d44655818510fa019415a902b20ba313420881d709b102e68d28307012600dc331825d205602e45358cef21e6465409183e704ae212c93187fd009a36e41bd8ce681730c1c1ec91a3012600dc8478cab2d4e214c426882324a210443ca83b5036602e407e82cd0d4629a2208c037016246844bb929e84bb468c0c28f5104ba09fc847425da34633bc55a919483930d8c12e902b039243cc27b82fb29b60c5c191908f030a3d44208884b247a53948d144f7839243cc12e902b006e02c41b186631cfe447c12b93311096214442782a724ce24ec44192bd2bce468427b915d06ce1e0cc2386890aaa5edc2b7919c8aab1ca439887350b6d13de09782ff05ea536c30e86cd256e0c5c88f94371ea20a0488f86d7044f2a141a441c984ba40ac049803706c6198c689836b0d6e095c998915d1096213c42a82a710e64af4af391a1044e447c0e483e5233a211c7798e11197218c40268e47211d089e0f4825710a224ec73f830507b20ed48cf87771a064c2c37086890fb61c9a0e4cd1322ba0974815803704ae213c95e95e7234207a406e885310460da4058911f09ee072411382291ca6119c48985730bae17443c9927e89ef00dc12b884f257a214c411884b26621adc05886631076) (ReplayFast.packedGroup 6 0x2962848d5709da1c6c141912a80bf14ec231401f819e3d12007c00f000606ec052805f023a56ec42e803b04ae214c9a397d3084e0a9c00f8175029206cc0df89c509261d1a0dfc1b3266206fc00283d905f24f5c0da4175854e20b429196190c5a0bf436496671f1e176c82787490855007e01d825710a64d1cbe9801f024658041ad81b30a465864ac089c5037e00141ec85de823b109c0468045054e20b415782b500ca0cd462696e3030e05fc4df8627038604747fd933102ea3dd208ec045054e20b40328427056a313431396e3066a04741ad811f0246049427e90fe823b0114153882d00ca109c15a8c4d0c4e061cb718335055e25140eb841b023a14b20ebc5230a1647a486b958126623f320e1d1eb2086440c091835b0a1625148f2405f814a0114153882d00be56ec15782b500ca3fec62689bf26623dd40a3cc452d51017e05281c3007616342138045054e20b402f82b500ca0cd462696e3030e095c3138853067a4d1c01d957b028e047c0918f8d188a00a202fc1c3084e5864be985290f0200ec12b884b10a222a449d92d50dce182c30487030d661ccc397930b1dae470c85185b700be1a1c20941c380760294153882d03ae00140e181df05fa0cd4be987850a3a095c29b885306c64d1c661969483bf187c02282a7105a047c09181250f56007c87f8c4d00ca1b1c74641d7811a0c1c08e81d514b62c244a641d58c5a1e3208ec17f07b20114153882d10fa0ad40328c4d20ba1c2437284d8814b320c052806510fa0abc08e41c9a3e20a0c8a0411d87060234085811d30220b4c11f85bf13961fb43c589de823b18b417340a5990601943a9932b17a211f421396e3014a047409d8188823b0474482828306f102963a9932b17a20c54046887d055e0a9c2a181270c1e0294c20812910ce1c720ddc00f0006023479d949d055e04dc15381bb04ae52fc425812724c6257c7a941bb9e7652741578137054e095c998884b2c72498c093895f084903f678b82852089003e00780fd00b65b7464141b5a1ba09ec82f405b80b6552a0b3d0dd21be1ccc86c40fd81fa003a09bd0dd050a3cb207ed6dd031d003e00780fd011104ce7ad8f530c9a3ef208cd42505920a841f082248173198c05c411586460f7c1f0837e801f000c007807901fb108c50f407982ce320a007c0fd001e01e4be940fd801e03f4adb8e1b10de596207ec2c9084e4c9c1ac8f7f28fd003e641800f2e0e0b2204bc38708a501e6191954a80b716fc1644015802a0b2200fd10504f6419a00ac7f707a9003eaa5808d0b7e0b42001c003219a003c65585b50851003e00a8fbb10ee5a9c425926701fa003c00f8003219a4d941b890f3012e37ec88f400f802a3eecb5388531046212c91e801f0166468c00190cd22ba003c815882508ee465c6be8dab26ca0a9c847836304c214dc0048675150d003e00a8fbb2d4e212c933887700b6447c007807921e6025c07ed1970932244c3308e21012a11dc2228c85139e468204bc0151f765a9c425923d2346000c8668d7d1b560a9c84786391cb101e61818b28801f016c00a8fbb2d4e214449d8877150a1d4c007405ba2ba00547dd96a710a224ec8d18b2905f60c2487991a50f061adc681919e80af06b404440158866000c86680a10496045c02082992d6607640d9902b002a457402b849503aa07842f38029023e051202bc003219a12449b291a106c61e1429b40158006433408b81d920560a640d980a12d6601041258015022a513401491a1092a047c6be8e0f056214442f5919c803f016c8d180571ea20a143518003219a0b246be87f7003e5094357405ba346015c7a882850062000c86682a7055e485c8474057acae01b43518003219a015c9b2805b003e50940508ecf00825acc22687f7092a5ae4a26915c80b7468c00190cd050632ac88f82af286e26dc152405780ea01b400190cd0496016c1538b09055e0acc1588ac50586423c6558b3f00ae0104777829880af468c31c8fbb10ee5a9c59789fd0db2212c02b923d03ea5aea02dc6a3000643346be82c90fee1abca1296911956007e8cb86611f76244c541401184964f2c21782a2801f46948ae878317a22d1cbdb830f0c1646746429793122615cc4bb40038cc6004400f800f1ea201e48ae805b022e025c88f91a30506094429f884b24c60a4c1348003011e465c89091a10f0a32141cc846703665e8205cc6b724c224cca2f4097801e3d440c2801e80b7004402d4079801e3d4400f801100f23eec43b935f24c6212c12981850266447a03cc00f1ea20a2400f400f803e0044331803102323eec09b911f0502094c425885324c620641498009011e003c8ae807910f5003e0088031026e447c14082531096498c13491970172198c14786890526025c047800f001221444468873247a22a400f81191f76011c73f82d9036a43cc09780fd03761824131908f118e0ab4a5b930d08e246520ddd11f00620a04129884b247a011c42491a3047a18dc84794b7232903f618b922101f906d61498097001a00241478df905b60b7418d86bd029b103c15640fda23e00c41408253109e4af4428888d234a1e0c999839908ce06ccb1280fd102904de00f8119035a3eea08cc01126be498c42594bd234502e605c8285234502e6018801f0022198c12988f3283e212c233926326be))))) (q (q (q (ReplayFast.packedGroup 6 0xe540dc926712021394b1085ed264e4a4420488c3061223dc9f196152202439439d820e81833eb48b796a70d86198404a884b1506139c93387d50202172c27240518266052c00f8075086202e4558858d009600740608e6b1a963eb48bf802d2d4e54d4a9987790efa51a4429884d00a20404319863511e2494427885770cb2242447398490ac650842b040c18f063f5401896a72a6a5a8c429884d0012429441192510182202468985b521bd03063c1923f05f64cac8a28659041e19d406040b989262f8200fc14b0172007c0028427011a1e0c8e286370232124c6da41199faa00dc08c94688173052c3bb804b0c5a560422f840702ea069c1f38637037e02e48e78fc721f61afc969884b109a212492886732bb502e63bb81bb01723e320dfc62d29061714abe41bb8cc218dc1f381bb1f9a56bc12841bb8eee02e631b80370171069e9f28467009618b4203845f2b02459c8dd8fc321ee00dc3618901072616ecb0a954f237905d69f28467009618b4203845f2b02109c7a28f311e1e3d4c01b86c312020e4c2dd96152a9e3d520a5c14b22fa1e0c8fa414ba7ca119c025862d080e117cac0917d23aa3f4c88280370d8624041c985bb2c2a553c8f34133a2f21e0c8f741178cc6435205cd7011f7a1c9435886f68107045c0ec40138f0a1372000c0030002004c0c284310c8e0c1468083270171004e001805f0002004c8f6815d0106109c8df83e70c6e04cc316830b0f1a118c88091e30d7e0b3ca428251062e1c9442581a72b525dd415d90d8826704cc0a540838006017c0008013010618b4185878d2202004c23191e308623d5c0188255109621cc68d8cb88107017c041415d80ca01c4218401380261c940ae8175061651ec23191ac82eb4f14025801d02ea056c096932b1a0210320bac30526550576009815d060a0c2c995415d809600743fd80130e4a056c096815d27a605d40d3932b081a12b407b41a78df21e445814175a7a600749799563095e1034477415d80261c9409986053082087a099c4310233061499540138096004c08c830508c600740c1815b25e6057459f84310c8e3aa498d92fe8233004c59f804b0ea618b418593e508c610c41858249003a28046f8859927a60fdc6e3944a819f1dac74b401380ca06140098b3f0ea62e6c00e81810c5a1e343da815d0ca63c02009c1850616052a000c05f00060464000801321464294399814b0026428c00090a50e660c14231909d0a121ad40c28f21006206b47c196a710a20c7449d90671a1204cc85040138002004c18280828027004c067873320b2118c000814b035a06147878f55006e5a9c28486b5063a2144798893b026634247ac40cf802600040ba932b019d05d613f81851eb9033e0008013019e41647ae40cf8002004c1448e371fa9020e3a980828027000476b91f5019e441417f84630026479c0d685090d6a3f4cb538851109e24ec95e84ef026647c468483a511b504ce17f804b1cd1033e1288851127635448f880cf1fa604760468542819f0944428893b1aa247c476b80b1006e13bc08e91d5019e568208ecfdf091a479c2848c02819f094442586b707d219847de8e09190a18ec3be87790b6d004e3a996d680030c2c231862d12960474009870f084e033c39d8d85124648f40b1971d000200dc97d823c819f04cc8e140138616118c316804b011a007497b815b25e6008c09680cf030a060c20680130861033e21f91430616118c89e862d1296033c89586050a6a1c9442d411d823a41cc18584630c5a012c0468185003a060c97b843102b64bcc0ae8023025a004e009835f1be231e41694013ac1650ec37d88c50f22004c46e411d8c5a012c851830b08c60cec39d8bd126b622f400e92f702b64bcc096811d080e347cb47411da13a42842c3850515a10466001805f023204720b1caad0c5d04ce8f394492209047608e91ed213e02fc8f7862d0616118c4a591e322020c64a248cb9237e21d4213885929ca3d5a08cc119023b427c0c296a31ead046636b8162819f41cc05f913d228243940d3912a80bf000c0078027804e061402f4027a93a009c67784308173076c254402780be527415a802715560c1400e84a8804f017ca4e8027263210c2013c05f293a009c02580b906124f942318431162233bc13880710c8e4c6cb308183025502e603c80cf1e62046405c8f2c823301e479886b7071a007c7ad949d055e09bc0528f0f25a600dc4278b47257a04cc327941708ce19fa067c079071a52741428ed7220a00c499b87830d6e212c4278b4711524af40678137055e16d413791c3014a0154b1c8119283a4b24303865d0cbe198460391d5082e12848d7411988ce505c06a40cf8cc624ca052c0a1023101e68fa82851eb9017e013804b1e6e320c2138065011a060400e96e3014a001402f80cf0c5a4f94420862300f20ad41578a731886042c71986f729320dca067c065003a06040bd808d10fa096403a87532656201c884802917de305c06e8a2704524c74413930d1cbe2eec15a87cb0eca2fb4431853c814b3cdc641801d0302029410a8d01056a27d432280792a061eba052cf370096320c032801d0302109c01387cb0256189c91b8f3719060194b71818106160bfc3a9932b128a22ec0529145050647d2052c0cf0a1202946ab853521ed033e89e828323cd) (q (ReplayFast.packedGroup 6 0x1cec7e7402f82920034351802f00165bdc42692512bb63f0c42988191f5a0fd443b833b00ce3c3c03f80812d4602540278f830efe3364b1d8b2e80cf00340a486a300165bdc42692512bb63f0c0c2819d1f9d003600595bf1f9e3c3c7e982831f360614006402f805e3f540a481451e1e019c7e997f5138a0a0c43e8f9b14566044b0540679fa6002cb7b884d24a20514787802f1faa052435183f510ee576cb2b8fc300ce29a432c958f0caa02547c1872512ee18c43bb86f904e65cec0fe4145ab7e05147e7402f80160fd443b802f02d6229c42a963904a505ae0178f0f00165aac7e7402f82d63e6c0058185005d05ae7e7800b1fa60a0c65d4149943e052400583f5085105260a4808902923e6c7e7800b00ce3f4c14187610e763dd40218b3f011a3a648268b9b030205ec08582b102d505267e78149030a06767ba800b0a424864b0381b91f1905267e79639028b002c1fa92192b1e4f5428f852125f225dc7e68fd52c263dd2017c03d1ee900367ba85211309002e7e7800b1faa00343998fd2801b01347ba800b1faa017caa18853268e3f3c291957b02463e340a481b3001a214449d88f11096499c3148fcd1f761b9c3bb87811fa23f7c7e384ff2f2614cc2b2855d09ca17b498a400b9fa63eec31686d7009a3dd401d8fcf00be00bc3bb800b1f1a048c0df82550a161474425884d1f9a21cc928957d0e4a51a432c86090c6618d435482e10b22187a005c7771f7618b40268f750076017c364819d1f5a002c6c0928b05fa1c947cd820f072a05120cec1d51f7500be7e9802f1f7618b40268f7500763f3c02f878d1f1a048c0df82550a161474425884d1f9a3f4443992510d8e1e54abe86fd0e4a0c1c32b86591f361824354820f05c2265c0a2402f9f7601347ba803b1f9e017c6e28fad04a2002c429884f037e206495e850b0a3a3f347e88fdf1f8e198433e846709a23c3c0eb953300ee06f40db802e809b3f3c02f8fbb0002007c025819d037618b49f2846704a2213c95e867d11fe181c3308f891f8e101c0568fd3290a1c9439d8f9b0612013430088c528fd06ee7ea81bb1f363f3c39b801f00be3efc30494851fa506ee00f8fbb00be3f3c1288851127620d47e6846305f63e3435b8d031fa5002e01d805f0016048c0dd8f8d0386075e3218f0e8387017c7dd84271f9e3dfc7e18fd305fa5c0439d8f9a837f017c94441bb823e0494ae88fcc83733f4c4e2828326323e6a0cccdb32d650646af4859682b70224033864719de39bc9c1412b972e2e242618a0a81b72e445d6406f8882018a007ca9b146a003a031cba5011a4bdc03180db031e57a40228a730ea618b497b82d30fe60af41668b9b1705018e0ae808d25ee012c031875326b618b40448087084e07ec74b853125ee19bcb4d82bd0595018e0ad812b009606ac97b87531d324f943e791a70de20c2c467806300de1f2c0028765080901be0c8806f0861018e3a981ab0096056c3e7830b0dd61bc497b8e9902564f948d3935b00c60574c0493c529065c246178199087e10c20ccc04b011a4bdc0bd8087000a1d5c4fc92a882b7086c0d5808d16921d4c9f2815d0935018e031804b003a21043a98063025e0074025835d02b5018e0469001033218b4364806306ba38a467e95690dfe008c0ee8b7b1455018e0cc86c9200202340c6818f2bd2018c385804518960c0494b935b07960b420ccc753200205741ae92470a1e02340cc41a786be4c920aec1a71c360572034d4f100d105765d2815c834f1edc0ae808d06be31820aec7530c5a05740d38e991c36096a0d3c75325ee233c15e830b0f2a34ea0aec7530c5a4d6c74c8383031e109c02285c5080e386c0ae858b0d8e221c11f966e82bb3a643a98e1b035622f4046968f0e9504ce6be90dc80e705747f690ad10fa019482e84290c8e34040398133042e3132099c08d0db501ce3238d0115724c642da806520ba21f47f6963b189a085c3f4807302663a3a0bad4b50c0638d20aec25902ba425413d90330a4652d20aec60304f652d20a5c0032fd6563a099c2c7034657f2019c033279d04666ed8c3a8203147428d840a81832a9c8318b768173017c00080b91bd21e7404682d310c64a840d740b9811a37a416983591651025693a88f2809b0c2437c401f803e1ddc000805f0006014404a878523d602e437c83091c3e013439d91f08173007c001805f000202540288725009a0c24594404d9c3e1e14128884d24a201347ac842723e2588c8e0404d84a22144441885310321e140188f3d2d46217c1a4804d2142470418b864704e5025604a980922f60144316877701720c2423186fd0d8a0e5caeb8ebe817300140444095800a01443bb86f906120222028c0130bde45fa00fc00300be00040a58777009604fc00f80b900a21b5c31693e508be101c23380c1012a3f1c7c68031297a212c931887318223e240808fcd0d7e32e47de83170c6218e408c8f82812b04fc0a5801f0eee02e402886d7009618b420393e508ce030422f809521f65a9c689884b109a435443992510202473c1f586bf19720c5c09991650ca904ce3188639213204660ae8ec48203117c9f2862d2a9e520cabe85c311da0fb42024095803e04fc0a580b900a21b5c025862d080e4f9423380c108be2ac404a8661005a119c2c696a70d862a0c273884b0726) (ReplayFast.packedGroup 6 0x1b458487c7286a1f4403e808f004e00bc05e803b1e8a0014001803d050601e203ecc3917f22cec1a1828500f9023e9fe8077965e20045ff828500a30424118923528b500be00994350fa20034058869530221f1c58482c32fea01b4351838d005e000c01f803d050a0a0c03b939100fa01e4028885d03923d64a7880f926322aea03ecbf9144635541e84079890a1a8c03c8bfd10022ffca558bf480f301b435183bd11f25ea444b8891105638bc084865f0cba289c39584f080ef004c16187c70d2a60441c6806d2fea00340178003007a0a0c14294350fa202c4351879f00ee01442c68485092a2fc43ec8983180101de5fc8a231306304a028d3fd1002041c5f9403d965e2cec5a085a727f900be1c683f50092049c2a1805f00f22cbc59d952b27f9009e00986953022003416197f5004e000c01f801d008e01b4351939501b2034c90a8467014626ac1c48e2f080a431a013c3f5004e005600f8b4080271a8c00980f10006017c0a4801301e2017c017803d002a04cc78440158026002c01e848b0d4603c402f96a7109e4af4788884d24a2212c9318003006e00bc02888f3002a4d7c92e83bf0eba01dc7a98f591fbe3d541f581251042039453486550cb218cc31a87d3029901de01e801301e2017c0a24015802603c402f8015005e051479640518026002c078805f2d4e213492886a324e900f6009800b01e2017cb53884d24a21a8c25f40338dda5fd403686a300a24b2c3d1848f152e4322009c08f0026108c79b401380fa00f400186a32dee214c42788a5257a500c8e3852123a2004c01e80032dee214c452806d00fa023c351884f257a500c00a958f090a00fc23395f10066198c4798777109a494432c87252bee0364bfa80a308c23374c2e87f7000606ccb7b8853114a471c28a86f930163b5403b8f531eaa35e47ac407780ee54d2019c00321aa436c7968d790066145486b408f816201d401e808100061a8cb7b884d24a2576c03682c913fa2c9c3fb81092652209c75d8b3281030b243fb86af10fa0e14641407d80fa0b243fb86af010203f443e95ba810302040d68f36810301b404a407d807a000c03e958f000601b4233848505ca616c821407d807a000c35196f7109e4af4a01806d00fa119c45a816b207501f6ac7800280f34bdc99e942f2d11014694692cb21a900f61fa805f002618b4ac0806d024e02c4bfa82c9132a27f459387f7048e0384357932916761a042f18b3304624d0c35886c71442209c919863d0cc64c344878b3912ce5494a9184e28027005403686a3002600f409380510cc60fd402f82512bc62134233925102420202028c3f500be1a8c86f90d50cc20144002875f308d01461fa805f00da1a8c0008543026d00f6009800300a2000c036958f08ce11bc80180d905ca079c01e4051807e004c00a86a305921fdc357887d036a320c331812108ce38ba009c01502ae045c009800300a20a1403c80fd24463baa028c37516c64862009c1171e7634a4bfa806d0d460fd4024812700be04dc331825311e6212c426801300a209b493192512d9e507c53486550cb21624233863301ae023c31f94af1d6a4c3c148807d2b4a297209bcffb21be436c86a866108e60f3a08bc06d0d4604dc001805f003e049c0b38661022d059e3af8678826f1a8c01f8167050a04dc03c8f590cc640fa0b3c03f00da1a8c0b386632b1e23cc23396bf00a1059e86f90db090a1e046644157802a01b43518157116a119c24980032d32227c4509251257a4b2c09b81670cb1055e79d86a304ae214c42788a5257a055c00183fb2806119c01e816b8146456c66e403d8006317401e91d682af3cec12b884d24a201b435183f5024e124c02f80d701b2195404e81e10c62240c5544095803a2994a734015812a028400a40958d46002c01780f10006017cb53884f109a4af49288f11012a195400f86070cf635f481d81451ea5052e19d873b2cc62cfa0a4c01f012905160059535028a54ca099c00b0d465a9c42692510caa181c5418853103203c40018095003e00dc099953300fe051605b8076812b002cb53884d24a2213c95e8037012a13bc33f413380165a9c4269251005e00343518f17208a1f04534903719de3faa078c3f5086600be017800d0845019e330866302664752017c00b005e12240334081a6561962033c02f00be000c23396572cc62cfc268932a805f0034005802f2b221a8c02f8067150619846be91d480cf00dc129804f909e213495e92510caa181c33d402f8d46002c01b802f00be4f7486e82531d2a2a0a017c3fb11424af496590dd0cd642f2006cb090d2a0b0c036800b0f8e60440178075009e0cec006800300ce27f45978b41167652cc9fd95ff0122137a033c2c316121f1c027833b00160034001848905862c243e386953022013c19d800b005e0034001818518ce0fec44e926300ce56ecbe98521090e5792033c2c30116021c005817f054e4bdc15a82af2c9a1c241a783bb058e4974864404f8f8e2c2416186a30016013c01b800d0006052cbf58e2f1906198c15790bc809f00bc34a98112cae2c2416192f7078a044c043808b02da055cb6d80f10e125b842028005108609acade402f81120cec3e38b09058610cc006c3f500be2cfc59d8c2d25c1002e7e9802f1f3600340a486a300165bdc42692510cb2))) (q (ReplayFast.packedGroup 6 0x23fa06cc007050a00c2052c6ab227101b62418a90807f04c41be40079e8a00fc018800701ae3c32003cf45000e00fc06c9657011201b401886ab00925adca1288ab00a2049c13e84670926386c0d98f43017a3d2c33080e12cca0abc05240e1879e3d3c316957d2d4a3d1a036c06d01b300c47a280558d5602ca01fcf451e7e00fc01884a51e3e11ec3558054800f00c47a28f2b000e3cfc01f86ab099d001e79580311e8a1aac33180070cf60364497893924c621542188cef054e497c12b40d98062198c33d893124a259945348f1e800f3cac33180311e8a11fc241846b1e963c347a18fdf2b023d1c7a78f4907d61ad428487331a2e3cd400396651a3a3c7a003cf4f000e0c5c1918f2f0a7232e2003cf4500623cac33180d9000e3cfa06cc03f08f64952003cf4524523d046728f2b01b23c3401886ab016601b407586af0fea049c25884bb1e86119c003922481b333947958f4501b23d3206bc00505d21864b3280d70861036624186ab006e489206bccef0b6a0a9c79580930cc6249421e40a98506094a013c38513960b0c0138385033e02a40768385011102a6b2b83850fd2009c3c583ab0f2a4c9c02892f709c208943498691294600349da84bb093e1b2c9ab8373017d009e1c292a126a208fc16180270112010c03687e926522c32013c3852e0e1d4c3348089004e4c9c11f95e9031a0e0c445808b00a21fa497b89af265260443488e9b001a585c24684ba80a3014403680a901b2124cb4487e9265250d4c08843319da1a440209215123a4c12028c0a90b9a0144090803280a302241c2805081ab0e141b040a98fd250d43f4806d25ee5fd43cd8b9f10220354006932901526044164899902c65a2412383db19da074c1c1888b169a0dcc4e440d58fd250d4b6e40a99f4e5fd4c0d4095892a38fc24f408f8dba1c1c2a9960e810330bc2e98f2480f71aac94e865880ab0fd471786631e5616d42164031806200140474031815200c4b32807b012a45f404680d70062599403d80b322fa023481c84c504ca0b32018c0a900f63d34018917d011a020405980d524d6432c33182531096498c9338055102a132c26295a722ea035e24787a311d6283a06ad17d0a023ed2040c0a900f63d348be808d17aa020405e80d51f6a040c27c918f01ae432c7c582cc81af023415782d1022a23ec38640d5810202f4054807b1e9a00c48be808d24d6432c12b884b24c6499c06b80e101aa11fc3d1918f03663f7c2de918481c30234ad3812722e9035e04684a101ae45d44af84a3054e33bc8b640d7891e39943d140a99e9a45f48b1847b259e258202ac0551b72191c8b6407b9e9a00c48be86a30152458c23d89612b1e229c4509665257a38bc965865b2196241c03d40a9a2fa023406980d701c219848ba81271b563ed4b3280a881c302348be80d30d463d340188a9081af1a8c7a68031244a432a069c641024e0352054c0b1012b3ed48be8095000a14047a640959f6a4fac8b140818102023e8be920922c501ee03d8fb481033d34018966522fa020467785b5054e432c9ae8fb5003a095cb46884b2d8645d2040c005086101de97b80412502110a019c03300ee020476e93b48103022c043801d25ee57a41054077806650c497b8077017e3b74a3f407d99ae295c2618cf280f3325cb208c0f1c4657ec44a889712ae244436e898d0e822f6a03bc01d010e0642033c20506820d0c64a403d88ce01b4349819926d6109c64d4033803a02a2017cc3917f2534461d8be904661b743ae83d2804f0b0c11f829e802703fc0b88942801b004c036802f058600343e3806723e200cc23380d501b222d480181270366411400189d7004e1c3c970402780ce009c01794350fa2004c036803301aa003423390031eb647c445a904501b206cc093800313ae17c44868957256a214c45287c716120b0c14084c10a561d0a019c067004e004c8f8802f001a02c434a981116120b0c351803d067625e44008b2f17fe2ff45f880330462017c24880310ad255348ea4067805e1a54c0887c7001a0a9c00997f50b1a01dc01e806721ba0abc158807916762d042b8952b1662169c06e9729091e000a03cc0a100da4bdc02f949d07ea010409081b1092a3bbc9b240678d464b2c49c96f310aa4ad402f403d805e2c2416180132cae1a8c8a18113256e0abc86e8663244a578c01f805e805f004c211803d005e01dc03386a32bc501de00980d5002601b42c6848b090a0db40938002805f004c8f880270bda00f40d782c929a62ca2013c02f004e01463f49304807b020479b4027804e00be3fb80130d5e0e148a19327167631f443e8f36804f0b2400680b1002601b4bfa91f1161250d43e387d118722fe459d8a2304660d0c66c83d701c6225c609882b0f3e04249c88491095645f406c82af29f20462009c06d0d465fd400982c30d2a003458494350f8e604405887d1004e00bc01e805117f22cec511823307ae0a146aa405192f201da01ec283078a044cb5797512d7100ce400805117fd00be0138013001a02c434a98110f8e2c2403686a30f0a31045a08c3b1452017c142844b007e121428c94c6804f00bc00994350fa20034058869530221f1c58482c3054e01b4351807d011e009c03a8285297a12dc01e81e5109e0abc00192bd0065009e351801305861a54c08800d0162) (q (ReplayFast.packedGroup 6 0x33d40df42bf8bc66042077c02701dd03a61e680e92f5203d4378951c847b03f4848819881d31bc407a855101d2070c11e40e9879a31640748ad2847b1bbc3f38715047a08942708699265d053e3ee814e8317022c0c541e383c60baa0e6c0d103990aae00e8d3883cb00740f242a1801a3e4214cc01d25490a4e1c29706850b0eb43f68bb484df0a841dd412f825e1c420f1c18503c5090e73b903883bb0a0c3ac419385261efa0a8d2d3065e5072064c3e301420074240815d0865028612d826f003a13541ae834f0676333405083a3086248a40c98ccd043e090a050c01d02a208d40ee84e908660284064426f875e096c02884e884bb2cfc5ad814d2ed22de2126cccd04e1090e1c68039199a2cfc59a800d0486052413785a30211090e66680db29561b7440e80ca84530074240401386c25fd498282c900262be43d5406b845a08a40354227857e287a0edc4cd016503b60ed8df501da0b3a100d44f1e063f720feca492dca481c39b920083570b4c6064179a50a05de100933480d348a403441599dba06aa014c42103fa3bfc0144131a9e23ee207cd06104f103060958b3f0aae03045d640af815e12d43e640b580720034113824326ad012eb2b94d7007a5fd4b2b8ecb001a58ec91492ab02f210cc2a580bf02ee5e4c2da82a71db259a49c390b7221e261c7c98155048a4ac201ec033011100e601c9813007a05bc1f8940f070a57a201ec039016a00f40c7970f016a00f4a1880391c5610cc2189439120619dc9069657001a1a8c16480f90096056207cd43926a608d42408dcb29fe32ba025c33b2dc248a4023403d807204c4b8782c91a7e02fc07c803d084e595c3498033009650c4715824d02b64e7c3b3424d859203e40acc32d092d04c6045869300420e1409882c91a7e03e42138c4d007a0b2c0f88405171904c60bf95eb053d02d671590ae815348042919206808f1ee426480470499012e6d996a8808f040c1748f6080730bd499487f70fd21fd47158693003a011c05495730d26008499487f50fd202a402580391c561fdc17a8047003a1ecc00682ef27b2185409682dd05260e1c1c4812f016a0b8c47e8d7d04ba49b2096cfb301ae00c2054c0391c564ca43fa87e90fee0bd4023801d0f661ed43498021001a0f24200812d02a604c409786f90cda0e1c14c845310ae03e400380a90062035c1428cc11f6d02a637c869325260aac1628cef185e2d444584039a6521fd43f4801d00725ba49cf40399c564ca43fa87e90fee0bd4023801d0d26012cab98038809700742ec40399c564ca43fa87e90fee0bd4023801d0f661a4c010800d12ee0bdc0258039159e0b741818293070d00e67d99161007235749ed8031114e445442a80a880974ca43fa87e912ee0bdc3fb82f50f6a5314006815900950bde00e82ee82b3007416e9287180659cc289404b92ee00343518fb322c2464401c83fb27b600c444f911524aa494439a8dea808f0074023804b02b24e7c17785d90df225dc6388acf23210bd699487f70fd21ecc3498021003a0eec1db81530516056417f829304ba22e41c542f1893202ac683422f95c2085c5718a9e81db08bc07642afa70a0aba176c0510bb9038601d80e0839f4bdc9d3408d811a073a069c08d01a501de046807680fb023403e4079811a01e2017c08d005d003e046800e85cb0234b2042e1811a388a095c08d0255056e97b815a8467023411940cfa5ee033a10ed2f704390b7e04696d885bb023423641ff811a07fa16dc08d083103be04680ee85b30234651410da5ee0432085c08d021508ae046822a839b4bdc0e642d7a5ee21c2169c08d117d02ee04680ba85a3023445542cf811a1992166c08d192d0b2e97b86e4858b023431e42bd811a0cda0fdd2f703f50aee0468cec85674bdc7774061811a0182157d2f70c910ab697b8cac855302341fe42a5811a41a2151c08d0d3d0a8697b831e853f4bdc3844299a5ee0fda149d2f71bb100ae046802a8523023451c428f811a1f8a145d2f70e410a2604685f685030234561427f811a0ca213ec08d1da909d60468b4c84e702344fd4271811a303a137c08d22a509b60468a4c815f4bdc057426ba5ee469a134c08d241d099697b8e9684c70234a034261811a0ffa12fc08d0979097697b8b5284b34bdc17640c3811a030a126c08d1dc9092e0468b48849302341624247811a419211ed2f70d1908ee97b8d0e844f02344b8421b811a281a10bc08d13dd083e0468a70841702344ad4205811a27ca0fed2f70fc907d60468a0e83e34bdcb3a41eba5ee29ca0f4d2f71c39079e97b937e83cb4bdc75841e1811a48520efd2f727d1077697b92e883b70234afa41d9811a27e20ebd2f715dd07560468a0883a74bdc9d041c9811a57c20e1d2f7137506fe97b89b883774bdc4d741b9811a55120dbc08d29f906d604694f283634bdc41c40fb811a03ea0d6c08d12f906760468a36833302345174191811a29020b8c08d146105ae0468a2c82cf023451e4029a5ee00a20b1c08d13fd055e04689e8829b02345024149811a28a20a2c08d142904de0468a188267023450b4127811a280a090d2f70c49045e0468a7c822b02345404113811a298a084c08d1419041e0468a3281fb02344f640f1811a284a076c08d13ed03ae0468a5481cb023451d40e38d4246d416440e186de) (ReplayFast.packedGroup 6 0x2e52024c06d2cb2012202bc4930bb10126044838504521e9402b8089070a08a49a9806d00a25fd4219840100924a4c4d083bb0712215c037c0bd000e00c440d857e80db014437c81a70111017659f8add12421b7406d80f080ab029c07d404f846601e2026ccf129ea03aa01bc019058d007e5d9811b0aae5672000c001011200260018009003e50c401c84ba803f000c02a91248013119c0048c81003e3e5424c80371b5642e201bc037000644943559224803f019400191250d56119c08790b902aa09e401d92248013449423380030d56002413c804f2a85002600182e91f2a1aac04190b92596198cb79893128a60a9c928911b14d233bc83640018112000400480bf003e0174249806d01223d8c249848f084e013403781cd00fd024609a80b280ff109ca6c94d70f6a1ef43e28475185e10040638258809b1c940228de1080201340b7983f010e079a036c01f00ba124c2478427017e50c4bfa803300a201b403f8c2f299e5aa203fd1550f4244ba036c7250fd644dcb77858280bb007c02e807f01e6007c02e84271ec601b203fc47f08d644dcac087ea80db07d444d80bb01ee11ac088405d808a017200fc4270e4a007cb2b94d7215e02fa00fc01f084e02fc666807f02de5364924806d02de109c2a4854d0e321f14a6c9249010e074c0fd866f2bd2089a03fc725083a0132036c1f50176120c63d401f817e007c0368f6300da18b4213872500de08742ee8bf680df1c94192804c80db109c39294312cae3222026c1a514fd007e1008c4f0fd500260448009084e013400f80a5227244a47cc86370ca25a5c496401f803e00e4b2b966328620b9200fc04d083a01b4246815d04be007a036c0bf042261040da82050ea6003c03782db00c61b5c1058279087236845a2851d047e1aac1c68fa104da01b432f9608809b0114026848f00bb17ec05181e4809b109c00480a5016644e405291290c6e194449392bd008a50c4b2b803322e6598c4d081b7259642ea004c0bf084e00246278fa30f423e5a00fc0f31a4a1a6c0894009884e11ac330843502aa09e4af4803b09662a443518f6304c1000602f9143000244cc3308009003e109c8958637290a4cac9f284670ed90026899866107d2450c72a80bf008a09e401d800904a6212c02687250e661cac39c932b00fe44f42858427225618dc55b88490d4a017203fd6ef24821ddc2338c8480bb2354454803b0cc2049429a84370d7602642758415190a13ec2b5805d00fe06f410340098012013613c812f2a85002623b800b04f202fc392932b0c5a56048a085ff0a3a001415c947721c9000602f80bf008a02e48a28a61228200040268091001204be42692512286588c213912a81235a9c33b800a801309e4392851d007618b412a947710a6439400482b9000901360d9968d064100269a38abe8003011405c914514c2450421a8e552286017c05f8001084e4f9400f91112256119c2478637009a0944a42941d038a212c39587390cba197c12788a909f6002404884a7082502e68a1805f017e1b5c3998753017245043c0851b2f9902e636b805f1fbe44f428487b104f2007c05c8d6c81271e040494111a0e209ec89c40938a52054203fc7d30eb6167c3c3896912c6255c27886a50e7d00b63318093005a01fc3ff8813102e498c424881f03362eda07ac0a7189903be2d480b702ee291a074c64f01d101ee03d825a81d324f4b8187ad0e8901eea188c6b00f60032067c01d042207bc0f183e280f705c426184cd18c600e46364069979a076c0a24019801e523c7d5400f9f4e033c044800f1d32003c37486ef0bc6116a007c6f100f61bbc07a87e7003228ac0c283570f161da407483f5000a109c022924129320abcbfa8069119e003a074c0191456061403d80ef03861b3c6e6850d101e2bfcac88cb4819f1d244064019b0221bbc374807b0de21dec9ad83510ca600640749479033e06fc0678045248201bc14e8111039d033e03d86f10dd21bbc3bd935b01d2127c378865306a2585c37786e900f61bc43bd935b06a2194c00c81bf0e2e4e0ca3c819f08b2073c0438111019e337a088c169027900660df95172ba25ff400c82c508aa4904b0b40e98dde06fc07a80c780825aa44d0958280f71ba437782bf0f121e5437887e70222031c3ca80bd0fce1bbc37480ef01d237240ae87890e4a1ddc0188429138648a40eb865b00f61484748907e80f700c48af97cf08f601ea088c15d119e10a421993db0302323c4a894891f2103a60ae88cf0542000c8bc85db0a0e148421491770a8202f2063c0c70dd21bbc2ed85e3143d031e3ca88cf0dde1e243f38225037e196c38a8713145621b43ca80ef0dd21bc407a8777025e031c402866f052e234cbfe815d042a063caf48111070e0e04a3588df044209041e388f3190a03740a28bb125362f32063c8bd0de21e24515812f031e01d43f382250e2a03d462c886d0b1a03bc0768ad50aa203a4566817107e617045f181b9016e031a097c15d08661bc43c487e7044a1c5407a886d145604bc3ca8215070e31641e0813f0b1a03bc0c0895101be22f456a855101d203b45668c5102e2315c1f98165032e17042ad8be31076071a074c0ef0de203d4074823d099a604456b42158412084c10a818d12a24d3a067c587019e010c9a740ef81de1f9c69642c58e2a)))) (q (q (ReplayFast.packedGroup 6 0x595c9e294d72e7e10840c9802480530044014800d00a200c406b80470097014400480111f6e4c9400f858d005e003401c812b167e3b7c0258b6880a34c9400f858d005e003401c822f15c2085c5458ae4805300cc992802f003e174c2468029043e234c9c38047800a0362014c02f0066007c2e984010806595c012928f29b213cc27a80290b6a107c090829b261100960178033003e174c20084032cae4f140e894d709e600a4914826680234c940178033003e174c20183bb004a004416483b72bb20a5c14a80e3021a0dca015d7f52cae00249e280ae80230c14017801f0ba60b2419d802f001a002435183b72bb20a5c14a80ff002200ac023404b8dba01f2012c02f004a0eec1888033005e007c1dd85d308061dcc01782c9076e02246e0818106ed0096019802f003e174c24684032fea595c004847900960be474f81bb031a0824106858b004a13fc01494d6809700bc1dd401f803e0b2201ecb3f005e534454e8b6116b2155c3b7401f803e00cc004849b080200e4584957d1c8a00cc00f8b090df259c4200802f00a2582c185826f076e0b2c9c9401f807a007c0198009093600bc02883bb02a6012c05681cf0111012e00f802f00660b2402883bb02a60edc2018479007a5964bfa800d00721dcc1c5891f185e0b2c0f880710b02012a028c02f001a00e40048ebf05c2037416683950259013e0068039193209242618066807b0b240198403003e06140178183086205f4004849b2cae003401c8c2719ee01e432385e5296d007e99297f52cae00bc0068039003e0cec0ff803d084e0e0c28794d709fe0c441dd8096807b007c19d818e803f007c027803d007210c49e997f52cae00bc006816d26a60ce427f850f0b0e0204095404f87ea00bc000834f10d100f600f803d084e536201ec089003e0d3c01783bb058e01ba00fc009003e00f4906803d0066100cbfa9657005e003400486a303a2535c26b92290842011c02794cf0559013e017800d00720204060403dacae109ca6b401f87ea00f400080d5009e01440178009000a007c24b4051801200cc0178c2f093600e4028850f05b1014601c969b2fea00bc09c9558809f021c01984032fea00bc01c94cf29d209940368c4d09fe0ac4456831280970174095403d805e003400486a3086248a49068047022a087c0d08f0b1e4a0144081871d03821ccc78c402f807a0e140199657005e5254004804b019e057406484271911012e0178009009e01dc02580ce80ef0024274404f801213a4b2b959305920e3411a801d00660ceca4a8009001a00e434a943530220b3413882e105ca1f44027823307ae1b741a788932c1e0ecc4a487a71d7a163410c402f807a00cc004849f0b86126401c9657005e1fbc33382371dd2008c0248432805f10cc0198009093e007403b97f5007a0cec24c80390b865a6c2c68de7292a00341c282350116021c0bf80ab098e10a40e7838d2e76393c75b80d5301609c40398091005d01de019803d0012126401c843300ca08d40f1817f01560ad407d406d84fe313202bc19102ce03f4444819880a32b2c668404d871a0064567404b82ba5cea019c039006500de1c68036809303d40e74033801a50c425d4013848a0002004c0490082014401c80090fde2c2435796570d221a3c04395932cc60aec0ef8c452d7a31340c3817f053e073c16581a904762f7c22988370929002602480130066002404394310072010402896a913421e9404f809d0146119c00696572fea012c16187f7047e1abc3a7888b0d2237dcb0b8879023a079c617809b0972087a025d6a9013a027c0aa80a30082268404383bb076e0a3cb70838b02b65b8cb26830107ea04740008dff0a1e07fa004c01300120a4c024808700660144bfa80770bd25aa420280a3000a1252004c04902aa0144024801328625fd4019805708525f7c04380770526595c006858d0072002495b8cbf05ca090c166834300950026b26800d0092004c019943100720144351804d045e2a7c004827902220914bf9404dacae0124019943101da01440588031044603344cd86d711022da45b08b5902965c8a009c049188a004c026883303f25aa2026c0132fea00340248c45067600e4020807500a202c40438385030a05fca18808d036607e40c5806d053e50d406f82b525a21f442338493010602f4bea804d020a09f40958d972e81013602680cb0aae083a046c1470091004e02886f900923114b54801300920e1401c9431001a09d40438041188a03540d897f500a2062c036829f2bfa0ad401897cf2abe5db2009c049188a010402883d90776594c00982b280ff2e845bb8b3f011e2eb203ec07d2ee609ca03cc24325b20b82024d431011201e4024838500a210cc03f81f90f4901fe050805680f302241c28935011201241c280512fea01fc04c807901b20be41db808d086501e604c800d011201241a7835d070a0cec02880ed0072007c03c4099811201241c280a081072f9404184c3029204cc1c8813681070464065407f811201241c280a100720034095808900920d3c1ae83850676014456e807f0122020c5d64091967e09742ab9398810701fc0288add01120e14024835d167e5bfc01c800d02560d3c0588b5f154e2ddc4b2914d2922087c5d3819508664f14249968d080207a203fc089070a0144b57406d9d3a) (q (ReplayFast.packedGroup 6 0xa1c5e59419178900860118bd1179a08b401a80070b4a612448488f500321f9c00780212646009c1d08bcb179225d45df402780462f4400c838d179a08b401a80070b4a612448a8899280201ea011c02308ce2f342ab822d006a001c2d29849121e25040a289a51652193c465873d0d0a1a0c36e89d080470034013803306762f3401a87e1000e05145e189cb00460e3481a4033979a155c1168029806a001c5e6814501d22ca2013c1b3179a169439285d90df20af43d283dc804702dc281400b8016551a010c00f2659005e19d89ca8027004c0444007802e2f4445e8006802f008400b80072952064433a81068043005c00394a903221c940ce983b28564c9c07e824700f616c411598410b761e5c0724017999a13345e64005802600a400b8033008a109c9878021004e481401d8467080200141008c4f012647742039200800b119c0098045261e109c0138023240a02c4249848f03fa47742ff8781000a038487182d10d2e072ca15800d2c9200f201dc0130052005c019930f0042109c01380450046034c60140278e6a1aac15b91c88047008c9028c4f08d61b7482b8fdb01c2124c82a90e28043004c0148033261e109c00b873b004e04042a980210152313c2358f03023a124c18a80bb03ee31ca013c01300521cec01984270e6e47349878017007600fc9448255023e0494091884b23fe202491e86d3004e42ccb2e89f1054e0c5c17985470591009e02d803529e201240ea80e7004d00fe00980290e6e00cc9878427051a016ca78824c806700cc39b873b02ea26148dc403380660a0c39a91b32432563c23d84488053004c3a9803f00520584019c175130a46c2014c03f00261d4c213804b009e00cc99384270051013e8f791ed237e410401d81dc809700fc3a98bd1084e013c025841a809f0c4409d818929b2151c006403f80261d4c5e8803f167e0c4418a8283001a2d941ce85bf2af100fe3a9803f02c2004a01fc03f0ea64114666803280530b24a788028807f004c3a98bd1062a00fc027816102e9013e2918101007605845b280a923ea04747ef8fe330d2478201fc0130ea600fc21383f5167e017c025c00d00224c9ca7882e4807f00ec3a98bd104ae2614429934711e23a84abd855f023e14cc0b081892355008e90291dd20ae145c7ef91f880431cdc39d8b65020247847ef92068027004c4c280008027004c010800107ea021c16b817b03020a2c495911d2b2100860098043000202fc283803f06fa35fc0118f9c802f09e420580f90e6e414a005c00d075a1fb4142800b0daa1fc4bb2845d15be008400b80a3098d002e0068285075a4a8411c800b2c924e143b1804b009e19dc068801d012a3bf4135404f8032379c38f830928f5012e1d69479270a0a143f682391c160e9c0f9403d807a34c46b3843b022d008e01181e5018500ae1ac800c8017002c9a8800c8017002c246843300161734248848d0b8233343c78795001e00440158d2d01ba272c9ed8007280900aea538373303205bc00f8465047e309a005c78f0f2a012c5da87a50096003c027878f0f2a2ed466686d700a201541fc802b0e02163401a80dd00160a2403581ab05524b6c32781ae80ab5944008405188ae12ec15e800a809f1e3c3ca804b176a1e9400787950f1e33340258573176a1bd402780dd0056002c15281ab0552155ca02404fa9da2ebc015800b054a06ac15485570a59012e66685d1003a0144666804f0ba201843c787952f6a00340f6804b26210146176804f801e529c3ca8ef725da333414c85d0809734b4008834d09a5001e00380688093001c0984047800e018a01ec007184100e600384da806b001c0594033800e0a8a018c007050100be003834a8057001c1344029800e098a013c0070435009600381d8803f001cb374011800e287a006c00704b5002631c80531ffe195a003c0070fd2009c9824007800e0e140448007264e1fdc35796572d220024b3184272cae003401c824319122722004c033000e1fdc357868f00720024008820904260bc2008c0070066002424c87f70d5e1a441618039047e021c02a891a800f24d401780330012001c24f8ec12cae4d5c008858d007210cc2149617010e2c54308861d18f21bdc00f802527b601cc16c4025801a00e464580bf022a2e2c60f401facae0cec95b804e80230044b2c80330012001c24f84992cae00bc00680391d82174c095801f08a210cc7f6808b010e4f6c14584470069007e0198009093200bc24f85d308a2113cb2b80b5043d00460198009000e127c24c802f0072174c2bc80111c361a4476e84332c2e05cc0244011807200cc0178009000e127c76096572ce24d5cb0b4007805e03b40199657001a00e4200801f0b1a12342e99325000e1b5cabe88e50df24a2c6d48213002204ac59f8a9f004a0744a778b75007a053c03f4025acae152c10f401180661004992802f003e174c246800711ca084c104957d1b521be400893870406011a008c03308024c94017801f0ba6123400388e504260824abe8da900a2011cb0586050319001e992802f003e174c00880252cd2001c023938700a1001e01984030802007c246802f0ba6009401580112cd24c94006803902562a7c10f804b000a001c08181570212049c848814c804b0044014802f0066007c2e988ed091a36a446984010806) (ReplayFast.packedGroup 5 0x24000828300363f0200cc00706b24b9c00b800909d204a42924017800e0d6400b800f001231dcac840179902003e006842707ea4c9c00b805e801756444c293410a425bb2004c009002600640064009801a0cec00785e90eea00242df81c900160ea4003400f8022010419d81cd264e08fc0078277050605540f095e9111604a41b990aa801f0cec02081591342003a004c01d0011005e00894f10049002e00597fb002d006e99890d0801300246534017861a001a004c00903460824109824b013e5aa49a940098032002400b95410f660aac1c44017801200640448381047e53041c440098032022400b8009073a0b7c04e87cb0df2001200cc359000d005e1af87f32a8202241c0800f82160042005c315000d00261d087690fda1e6400580091395002e0308c9c80130e843b488290fda1e64ac081470865001e6668bc7006a2f3400481452676245444c800700f60f14bc1400796522f340a28231006a001c0058bd10aae193c39e8029002e1c8a005c8cf000f2f340a2800701ba0e3401c839f17a62efc3ae91a917a20d7c0ac4009979a163c2d1800701ba2f4c0058bca800f00d40038bcd045a1694c248909261a008c5e88021054e1a2400c8009001e0d540a2808512cd00265e685a5004200d4116800730921f8401392f116ae00845e685a5006a009c97e8023045a1f84003984925e21a24487894126024a6c484930d12ce48cc46b933f17a200643f983c3121a238431c893700a62214004801b005a0fac2974027804e2f342d2802317a2008400c822d006a001cc24890b129220f44848885261a243447381b3035a064402b8199032e0e4c3ae95270a4e4f0c33a935905aa05040a18523279a0fb4728816b0522058c02c92ee804f05141b18bcd0b4a008c01080350d1208b40039849121e25049198909261a1f8499f88d712ce4bc4980935f0c72494c4304019979a08b401a8007309206cc03d93fd0ab20e3400c8247138e057c62f4021979a08b401a80070b4a612448a88990042009c966807a804f00840118bd1179a0fb41af8bc90aa202fa010c02317a22f3401a87e1000e008401388cf071a05140778bc2804f008419d807b00462f445e68035000e16940d987e1004e511402680b707de05e403a813f031d009e03d802317a22f341168035000e1694c2489151132009c0c895650031009e03d8bcd045a00d400385a530925c7c48a402186762f341168035000e1694c24891511322ec4010802700f600cc03d802317a22f3401a85a5036600dca224033a8660642013c33b0042008c5e88bcd045a00d400385a53092242447a814517a60fb45e48b2927e2))) (q (ReplayFast.packedGroup 2 0x34018823f26a24c9c023888b2dde0b9c945821f0189000e0008003003e4d440174003803e0004008808b08ce563c993823f05822344121800280030034003835900020a0c00940018002005c0038011056a01941ac823f001e0024045959103d6002c62184688003001c00c8011054e005c07f8359001e) (q (ReplayFast.packedGroup 1 0x4d4400a4005800605ec0c0801d0496010c00080870022007c16b8dc126a21f2ca749429093a00ba001c02b000200140098003084e021c1c195e90c5a) (ReplayFast.packedGroup 0 0x3802b0112001c00283f500060004213801f0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38135 : (runProg 6 (evenMask 217) (s38135,get4 s38135 0) p38135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h54 h76 h82 h84 h86 h88 h100 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7100 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4771 u84 84),(R (R Z7843 u108 108) u116 116),(R u15 Z732 15)⟩,⟨(R u100 Z1750 100),(R (R Z5382 u22 22) u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2503 u108 108),Z6244,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3582,Z7344,(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z984 18),Z4890,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1939,(R (R Z5566 u26 26) u106 106),Z1939,Z1939⟩,⟨Z2806,(R Z6543 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z364,Z3746,(R (R Z7613 u104 104) u108 108),Z364⟩,⟨Z1321,Z5170,Z1321,Z1321⟩,⟨(R Z2134 u106 106),Z5795,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6699,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z602 76),(R Z4023 u106 106),(R Z7718 u108 108),(R u76 Z602 76)⟩,⟨Z1493,(R Z5281 u84 84),Z1493,Z1493⟩,⟨Z2341,Z5862,Z2341,Z2341⟩,⟨(R u54 Z3194 54),Z6921,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,Z7122,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R (R Z4793 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2533 113),Z6304,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R Z7379 u104 104),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),(R Z5062 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨Z2855,Z6580,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3774,Z7646,(R u1 Z408 1)⟩,⟨Z1366,Z5188,Z1366,Z1366⟩,⟨Z2151,Z5812,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6772 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4254 u22 22) u86 86),(R Z7750 u104 104),(R u79 Z646 79)⟩,⟨Z1530,(R Z5299 u84 84),Z1530,Z1530⟩,⟨Z2359,Z6000,Z2359,Z2359⟩,⟨(R u63 Z3232 63),Z6978,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R (R Z7153 u104 104) u108 108),(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4825 u26 26),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1893,(R (R Z5417 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2633 113),Z6416,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3680,Z7430,(R Z272 u22 22)⟩,⟨(R u88 Z1216 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2038,Z5719,Z2038,Z2038⟩,⟨Z2935,Z6616,Z2935,Z2935⟩⟩,⟨⟨Z466,Z3829,(R Z7669 u104 104),Z466⟩,⟨Z1403,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1403,Z1403⟩,⟨Z2229,Z5830,Z2229,Z2229⟩,⟨Z3094,Z6830,Z3094,Z3094⟩⟩,⟨⟨Z689,(R (R Z4308 u22 22) u86 86),(R Z7778 u104 104),Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5329 u22 22) u26 26) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,Z6068,Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R Z6998 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z7306,(R u65 Z115 65)⟩,⟨(R Z940 u17 17),Z4873,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1920,(R Z5533 u26 26),Z1920,Z1920⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6480,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3710,(R Z7479 u108 108),(R u15 Z308 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5134,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2093,(R Z5736 u106 106),Z2093,Z2093⟩,⟨(R (R Z2987 u26 26) u50 50),(R Z6655 u108 108),(R (R Z2987 u26 26) u50 50),(R (R Z2987 u26 26) u50 50)⟩⟩,⟨⟨(R u15 Z525 15),Z3868,Z7693,(R u15 Z525 15)⟩,⟨(R Z1442 u84 84),(R Z5246 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5846 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),(R (R Z6875 u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4680,(R Z7816 u116 116),Z712⟩,⟨(R u88 Z1650 88),(R (R Z5352 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7033,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z7109,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z4776 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5386 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z6256,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3596,Z7349,(R u76 Z178 76)⟩,⟨(R Z995 u24 24),Z4894,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u54 Z1943 54),(R (R Z5571 u26 26) u106 106),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 Z2815 63),(R Z6551 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3758,(R Z7618 u108 108),(R Z376 u24 24)⟩,⟨Z1330,(R Z5174 u106 106),Z1330,Z1330⟩,⟨Z2139,(R Z5799 u106 106),Z2139,Z2139⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4127 u22 22) u86 86),(R Z7723 u108 108),(R u76 Z612 76)⟩,⟨Z1497,(R (R Z5285 u84 84) u106 106),Z1497,Z1497⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨Z3209,(R Z6939 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z7127,(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4798 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R Z5404 u22 22) u86 86),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2538 113),Z6316,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R Z7388 u108 108),(R u65 Z237 65)⟩,⟨Z1142,(R Z5071 u84 84),Z1142,Z1142⟩,⟨Z2002,Z5643,Z2002,Z2002⟩,⟨(R u54 Z2870 54),Z6588,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u1 Z426 1),Z3797,Z7652,(R u1 Z426 1)⟩,⟨Z1376,(R (R (R (R Z5194 u22 22) u26 26) u84 84) u86 86),Z1376,Z1376⟩,⟨Z2155,(R Z5818 u106 106),Z2155,Z2155⟩,⟨Z3075,Z6778,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4266 u22 22) u86 86),Z7755,(R u79 Z657 79)⟩,⟨Z1538,(R Z5307 u84 84),Z1538,Z1538⟩,⟨Z2363,(R Z6011 u108 108),Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z6983,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7158 u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4848,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,(R Z5489 u106 106),Z1899,Z1899⟩,⟨(R Z2645 u116 116),(R Z6440 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z282,Z3689,(R Z7437 u104 104),Z282⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5095 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2045,Z5724,Z2045,Z2045⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3837,Z7674,(R (R Z482 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5224 u26 26) u84 84),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2237 u108 108),Z5834,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R Z6834 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4590,(R Z7790 u108 108),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5334 u22 22) u26 26) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2389,(R Z6076 u104 104),Z2389,Z2389⟩,⟨(R u127 Z3259 127),Z7012,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7331,(R u65 Z126 65)⟩,⟨Z962,Z4877,Z962,Z962⟩,⟨Z1925,(R Z5537 u26 26),Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z6503,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3725,Z7574,(R u79 Z328 79)⟩,⟨Z1268,Z5144,Z1268,Z1268⟩,⟨Z2104,Z5740,Z2104,Z2104⟩,⟨Z2992,(R Z6663 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3876,Z7699,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1464,(R Z5254 u84 84),Z1464,Z1464⟩,⟨Z2303,(R Z5850 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6885,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,(R Z4751 u84 84),(R Z7822 u104 104),Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5359 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7058,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R Z7113 u108 108),(R u1 Z16 1)⟩,⟨(R u79 Z746 79),(R Z4782 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5391 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2525 113),Z6272,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R Z7357 u108 108),(R u1 Z195 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4899,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1959,Z5587,Z1959,Z1959⟩,⟨(R u127 Z2837 127),(R Z6559 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3762,(R Z7636 u104 104),(R u88 Z382 88)⟩,⟨(R Z1338 u82 82),Z5178,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2143,Z5803,Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z6728 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4174,Z7729,(R (R u76 Z616 76) u108 108)⟩,⟨Z1504,(R Z5291 u84 84),Z1504,Z1504⟩,⟨Z2350,Z5955,Z2350,Z2350⟩,⟨Z3216,Z6970,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3415,Z7133,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z767 15),(R Z4815 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R Z5409 u22 22) u86 86),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3649,Z7394,Z247⟩,⟨(R u88 Z1158 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5659,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R Z7657 u116 116),(R u65 Z441 65)⟩,⟨Z1388,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1388,Z1388⟩,⟨Z2162,(R Z5822 u106 106),Z2162,Z2162⟩,⟨Z3084,(R Z6811 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z669,(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7760 u108 108) u116 116),Z669⟩,⟨(R Z1547 u86 86),(R (R (R Z5313 u22 22) u26 26) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2367,(R Z6020 u116 116),Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z6987 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R Z7163 u108 108),(R u1 Z90 1)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26) u50 50),Z4855,(R (R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26) u50 50),(R (R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26) u50 50)⟩,⟨Z1906,(R Z5510 u26 26),Z1906,Z1906⟩,⟨(R (R Z2668 u36 36) u50 50),Z6456,(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩⟩,⟨⟨Z291,Z3694,(R Z7450 u116 116),Z291⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5108 u26 26) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2052 u36 36),Z5728,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2956 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3848,(R (R Z7679 u108 108) u116 116),(R u76 Z486 76)⟩,⟨Z1424,(R (R Z5229 u26 26) u84 84),Z1424,Z1424⟩,⟨Z2243,(R Z5838 u106 106),Z2243,Z2243⟩,⟨(R Z3120 u108 108),(R Z6841 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z704,Z4619,(R (R Z7798 u104 104) u108 108),Z704⟩,⟨(R Z1628 u24 24),(R (R (R Z5338 u22 22) u26 26) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2396 u106 106),Z6088,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3264,(R Z7018 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7335,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z4882,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R (R Z5552 u26 26) u106 106),Z1931,Z1931⟩,⟨(R Z2750 u118 118),(R Z6515 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3730,Z7584,(R u79 Z340 79)⟩,⟨Z1283,Z5159,Z1283,Z1283⟩,⟨Z2109,Z5748,Z2109,Z2109⟩,⟨Z3004,(R Z6675 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),Z3881,Z7706,(R u79 Z550 79)⟩,⟨Z1478,(R Z5260 u84 84),Z1478,Z1478⟩,⟨Z2319,Z5854,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6892,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,Z4757,(R (R Z7827 u104 104) u116 116),Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5364 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,(R Z6151 u108 108),Z2475,Z2475⟩,⟨(R u127 Z3296 127),Z7067,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7118,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z4788 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),(R (R Z5396 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2529 113),(R Z6283 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,(R Z7370 u104 104),(R u1 Z207 1)⟩,⟨Z1065,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1065,Z1065⟩,⟨(R (R Z1973 u104 104) u118 118),Z5604,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6571,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3767,Z7642,(R u88 Z393 88)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨Z2147,Z5807,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6745 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4210 u84 84),Z7744,(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5295 u84 84) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2354,Z5972,Z2354,Z2354⟩,⟨(R Z3225 u118 118),Z6974,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3425,Z7144,(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R Z4820 u26 26),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R (R Z5413 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6347,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3665,Z7424,(R Z268 u22 22)⟩,⟨(R u88 Z1165 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,Z5694,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6608,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R Z7664 u116 116),(R u65 Z450 65)⟩,⟨Z1393,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1393,Z1393⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨Z3088,(R Z6824 u108 108),Z3088,Z3088⟩⟩,⟨⟨Z679,(R (R Z4298 u22 22) u86 86),(R Z7767 u116 116),Z679⟩,⟨(R Z1551 u86 86),(R (R Z5324 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2372,Z6040,Z2372,Z2372⟩,⟨(R u127 Z3251 127),Z6993,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R Z7171 u116 116),(R u1 Z101 1)⟩,⟨Z917,Z4868,Z917,Z917⟩,⟨Z1913,(R Z5526 u26 26),Z1913,Z1913⟩,⟨(R (R Z2673 u36 36) u50 50),(R Z6468 u104 104),(R (R Z2673 u36 36) u50 50),(R (R Z2673 u36 36) u50 50)⟩⟩,⟨⟨(R Z297 u86 86),Z3701,(R (R Z7469 u104 104) u108 108),(R Z297 u86 86)⟩,⟨Z1254,(R Z5114 u26 26),Z1254,Z1254⟩,⟨Z2084,(R Z5732 u106 106),Z2084,Z2084⟩,⟨Z2966,(R (R Z6643 u104 104) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z499 76),Z3861,(R Z7686 u116 116),(R u76 Z499 76)⟩,⟨(R u76 Z1432 76),(R Z5235 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2263 u36 36),(R Z5842 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3124,(R Z6865 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z708,Z4638,(R Z7805 u116 116),Z708⟩,⟨(R u88 Z1643 88),(R (R Z5346 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2400 u106 106),Z6100,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3268 63),(R Z7027 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3559,Z7339,(R Z162 u12 12)⟩,⟨(R u18 Z973 18),(R Z4886 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1935,(R Z5558 u26 26),Z1935,Z1935⟩,⟨(R u54 (R (R Z2775 u22 22) u50 50) 54),Z6536,(R u54 (R (R Z2775 u22 22) u50 50) 54),(R u54 (R (R Z2775 u22 22) u50 50) 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7604,(R u79 Z346 79)⟩,⟨Z1315,Z5166,Z1315,Z1315⟩,⟨Z2128,Z5791,Z2128,Z2128⟩,⟨(R Z3014 u106 106),(R Z6687 u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R (R Z7713 u104 104) u108 108),(R u79 Z557 79)⟩,⟨Z1482,(R Z5267 u84 84),Z1482,Z1482⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨(R u54 Z3182 54),(R Z6896 u108 108),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4765,(R (R Z7834 u108 108) u116 116),(R u15 Z727 15)⟩,⟨(R Z1734 u36 36),(R (R Z5369 u22 22) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2479,(R Z6159 u116 116),Z2479,Z2479⟩,⟨(R u127 Z3300 127),Z7072,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7106,(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R Z4772 u84 84),(R Z7845 u108 108),(R u15 Z734 15)⟩,⟨(R u100 Z1751 100),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2504 u104 104),Z6248,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u76 Z172 76),Z3585,(R Z7346 u104 104),(R u76 Z172 76)⟩,⟨(R u18 Z985 18),Z4891,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u54 Z1940 54),(R (R Z5567 u26 26) u106 106),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u63 Z2808 63),(R Z6544 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z366,Z3747,(R Z7614 u104 104),Z366⟩,⟨Z1324,Z5171,Z1324,Z1324⟩,⟨Z2135,(R Z5796 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z6700,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4034,Z7719,(R u76 Z603 76)⟩,⟨Z1494,(R Z5282 u84 84),Z1494,Z1494⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨(R u54 Z3195 54),(R Z6925 u104 104),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,(R Z7123 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z4795 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1801 100),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2534 113),Z6308,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R (R Z7380 u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R Z5064 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R Z5633 u106 106),Z1978,Z1978⟩,⟨Z2859,(R Z6583 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R Z7647 u108 108),(R u1 Z414 1)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2152,Z5813,Z2152,Z2152⟩,⟨Z3068,(R Z6774 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4258 u22 22) u26 26) u86 86),(R (R Z7751 u104 104) u116 116),(R u79 Z647 79)⟩,⟨Z1532,(R Z5300 u84 84),Z1532,Z1532⟩,⟨Z2360,(R Z6003 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R Z6979 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R Z7154 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z4827,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1894,(R Z5457 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R Z6423 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3682,(R Z7431 u116 116),(R Z273 u22 22)⟩,⟨(R u88 Z1217 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2039,Z5720,Z2039,Z2039⟩,⟨(R u113 Z2940 113),(R Z6619 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z477,Z3830,(R (R Z7670 u104 104) u116 116),Z477⟩,⟨Z1412,(R Z5211 u84 84),Z1412,Z1412⟩,⟨Z2230,Z5831,Z2230,Z2230⟩,⟨Z3095,Z6831,Z3095,Z3095⟩⟩,⟨⟨Z690,(R (R Z4310 u22 22) u86 86),(R (R Z7779 u104 104) u116 116),Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5331 u22 22) u26 26) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,Z6072,Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R Z7002 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z7320,(R u65 Z116 65)⟩,⟨(R Z941 u17 17),Z4874,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1922,(R Z5534 u26 26),Z1922,Z1922⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6491,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u15 Z309 15),Z3716,(R (R Z7480 u108 108) u116 116),(R u15 Z309 15)⟩,⟨Z1262,Z5136,Z1262,Z1262⟩,⟨Z2095,(R Z5737 u106 106),Z2095,Z2095⟩,⟨(R (R Z2989 u26 26) u50 50),(R Z6656 u108 108),(R (R Z2989 u26 26) u50 50),(R (R Z2989 u26 26) u50 50)⟩⟩,⟨⟨(R u15 Z530 15),Z3873,(R Z7694 u116 116),(R u15 Z530 15)⟩,⟨Z1447,(R Z5247 u84 84),Z1447,Z1447⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5847 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3151 127),(R Z6878 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,Z4694,(R (R Z7818 u104 104) u108 108),Z713⟩,⟨Z1655,(R (R Z5354 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7035 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z7110,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z4777 u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5387 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2518 49),Z6260,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3601,(R Z7350 u116 116),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1023,Z4895,Z1023,Z1023⟩,⟨(R u54 Z1944 54),(R Z5573 u26 26),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u63 Z2824 63),(R Z6552 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3759,(R Z7623 u108 108),(R Z377 u24 24)⟩,⟨Z1333,(R Z5175 u106 106),Z1333,Z1333⟩,⟨Z2140,(R Z5800 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3031 63),Z6715,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4158,(R (R Z7724 u108 108) u116 116),(R (R u76 Z613 76) u108 108)⟩,⟨Z1499,(R Z5288 u84 84),Z1499,Z1499⟩,⟨Z2347,Z5870,Z2347,Z2347⟩,⟨Z3210,(R Z6943 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R Z7130 u104 104),Z35⟩,⟨(R u15 Z761 15),(R Z4806 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5405 u22 22) u86 86),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2540 113),Z6319,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,(R (R Z7389 u108 108) u116 116),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5072 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,Z5648,Z2015,Z2015⟩,⟨(R u54 Z2871 54),(R Z6591 u116 116),(R u54 Z2871 54),(R u54 Z2871 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7653 u104 104),(R u65 Z434 65)⟩,⟨Z1381,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2156,(R Z5819 u106 106),Z2156,Z2156⟩,⟨Z3079,Z6782,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4270 u22 22) u86 86),(R Z7756 u116 116),(R u79 Z658 79)⟩,⟨Z1539,(R Z5308 u84 84),Z1539,Z1539⟩,⟨Z2364,(R Z6012 u108 108),Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6984,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7159,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4850,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,(R Z5492 u106 106),Z1900,Z1900⟩,⟨Z2652,Z6446,Z2652,Z2652⟩⟩,⟨⟨Z284,Z3690,(R Z7441 u116 116),Z284⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5103 u26 26),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2046,(R Z5725 u106 106),Z2046,Z2046⟩,⟨(R u113 Z2952 113),(R Z6631 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3842,(R Z7675 u116 116),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5226 u26 26) u84 84),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2238 u108 108),Z5835,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,Z6835,Z3110,Z3110⟩⟩,⟨⟨Z695,Z4606,Z7793,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5335 u22 22) u26 26) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2390,Z6080,Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7013 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z7332,(R u65 Z127 65)⟩,⟨Z963,Z4879,Z963,Z963⟩,⟨(R u54 Z1927 54),(R Z5538 u26 26),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2743 113),(R Z6505 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,(R Z7575 u116 116),(R u79 Z331 79)⟩,⟨Z1273,Z5146,Z1273,Z1273⟩,⟨Z2105,Z5743,Z2105,Z2105⟩,⟨Z2995,(R Z6664 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3878,(R Z7700 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,(R Z5256 u84 84),Z1465,Z1465⟩,⟨Z2313,(R Z5851 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R (R Z4752 u22 22) u86 86),(R (R Z7823 u104 104) u108 108),Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5360 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7061 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3351,Z7114,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z747 79),(R Z4783 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R (R Z5393 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2526 113),(R Z6275 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R Z7359 u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4900,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u127 Z2840 127),(R Z6560 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3763,(R Z7638 u108 108),(R u88 Z385 88)⟩,⟨(R Z1339 u82 82),Z5179,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2144,Z5804,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6736,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7731 u116 116),(R (R u76 Z617 76) u108 108)⟩,⟨Z1510,(R (R Z5292 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2351,Z5956,Z2351,Z2351⟩,⟨Z3219,Z6971,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z7134 u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z4817 u26 26),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R Z5410 u22 22) u86 86),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2595 49),(R Z6332 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z249,Z3651,(R Z7396 u116 116),Z249⟩,⟨(R u88 Z1159 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R Z5688 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6603 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R Z7660 u104 104),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1389,Z1389⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨Z3085,Z6817,Z3085,Z3085⟩⟩,⟨⟨Z671,(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7762 u108 108),Z671⟩,⟨(R Z1548 u86 86),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2368,Z6027,Z2368,Z2368⟩,⟨(R u127 Z3248 127),Z6988,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R (R Z7164 u108 108) u116 116),(R u1 Z91 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),Z4856,(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50)⟩,⟨Z1907,(R (R Z5514 u26 26) u106 106),Z1907,Z1907⟩,⟨(R Z2669 u50 50),Z6460,(R Z2669 u50 50),(R Z2669 u50 50)⟩⟩,⟨⟨(R Z294 u86 86),Z3696,Z7452,(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5109 u26 26),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2053 u36 36),Z5729,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2958 113),(R Z6639 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3849,(R Z7681 u108 108),(R u76 Z488 76)⟩,⟨(R u76 Z1426 76),(R (R Z5230 u26 26) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,(R Z5839 u106 106),Z2245,Z2245⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6856 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z705,Z4630,(R Z7799 u104 104),Z705⟩,⟨Z1629,(R (R (R Z5339 u22 22) u26 26) u86 86),Z1629,Z1629⟩,⟨(R Z2397 u106 106),(R Z6091 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3265 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z7336 u104 104),Z139⟩,⟨(R Z967 u84 84),(R Z4883 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u54 Z1932 54),(R Z5553 u26 26),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2755 54),(R Z6523 u116 116),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u79 Z341 79),Z3732,(R Z7590 u104 104),(R u79 Z341 79)⟩,⟨Z1285,Z5161,Z1285,Z1285⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨Z3006,(R Z6676 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),Z3882,(R Z7707 u108 108),(R u79 Z551 79)⟩,⟨Z1479,(R (R Z5261 u84 84) u106 106),Z1479,Z1479⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6893,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,Z4760,(R Z7829 u104 104),Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5365 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2476,(R Z6152 u108 108),Z2476,Z2476⟩,⟨(R u127 Z3297 127),Z7069,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7119,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z4790 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2530 113),(R Z6284 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R Z7374 u116 116),(R u1 Z213 1)⟩,⟨Z1069,(R (R Z5059 u26 26) u84 84),Z1069,Z1069⟩,⟨(R (R Z1974 u104 104) u118 118),Z5607,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z6572,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3769,Z7643,(R u88 Z396 88)⟩,⟨Z1345,Z5184,Z1345,Z1345⟩,⟨Z2148,Z5808,Z2148,Z2148⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4226 u84 84) u106 106),(R Z7745 u116 116),(R u15 Z630 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5296 u84 84) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2355,Z5992,Z2355,Z2355⟩,⟨(R Z3227 u118 118),(R Z6975 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3451,(R Z7145 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z788 79),(R Z4821 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,(R (R Z5414 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2609 49),Z6348,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z269,Z3666,Z7426,Z269⟩,⟨Z1168,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1168,Z1168⟩,⟨Z2032,Z5704,Z2032,Z2032⟩,⟨(R u49 Z2929 49),(R Z6611 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,Z7666,(R u65 Z452 65)⟩,⟨Z1394,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨Z3091,Z6825,Z3091,Z3091⟩⟩,⟨⟨Z682,(R (R Z4302 u22 22) u86 86),(R Z7769 u104 104),Z682⟩,⟨(R Z1552 u86 86),(R (R Z5325 u22 22) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2376,Z6063,Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R Z6994 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7295,(R u1 Z102 1)⟩,⟨Z922,Z4870,Z922,Z922⟩,⟨Z1917,(R Z5528 u26 26),Z1917,Z1917⟩,⟨Z2700,Z6472,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u86 86),Z3703,(R Z7470 u104 104),(R Z298 u86 86)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5116,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2086,(R Z5733 u106 106),Z2086,Z2086⟩,⟨Z2968,(R (R Z6644 u104 104) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R Z510 u106 106),Z3862,Z7689,(R Z510 u106 106)⟩,⟨Z1433,(R Z5236 u84 84),Z1433,Z1433⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5843 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3127 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,(R Z4654 u106 106),(R Z7808 u108 108),Z709⟩,⟨(R u88 Z1646 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3560,(R Z7340 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z974 18),(R Z4887 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u54 Z1936 54),(R (R Z5559 u26 26) u106 106),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R (R Z2776 u22 22) u50 50) 54),Z6539,(R u54 (R (R Z2776 u22 22) u50 50) 54),(R u54 (R (R Z2776 u22 22) u50 50) 54)⟩⟩,⟨⟨Z349,Z3742,(R Z7605 u104 104),Z349⟩,⟨Z1317,Z5167,Z1317,Z1317⟩,⟨(R Z2130 u106 106),Z5792,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6688 u108 108),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z3986 u22 22) u86 86),(R Z7714 u104 104),(R u76 Z593 76)⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨(R u54 Z3186 54),(R Z6898 u116 116),(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u15 Z728 15),Z4767,(R Z7836 u108 108),(R u15 Z728 15)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5370 u22 22) u86 86),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2496,(R Z6160 u116 116),Z2496,Z2496⟩,⟨Z3316,(R Z7075 u104 104),Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,Z7107,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R Z4773 u84 84),(R (R Z7847 u108 108) u116 116),(R u15 Z735 15)⟩,⟨(R u100 Z1754 100),(R (R Z5384 u22 22) u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6252,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u100 Z174 100),Z3589,Z7347,(R u100 Z174 100)⟩,⟨(R u18 Z986 18),Z4892,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u54 Z1941 54),(R (R Z5568 u26 26) u106 106),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u63 Z2811 63),Z6547,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3749,(R (R Z7615 u104 104) u116 116),(R Z374 u24 24)⟩,⟨Z1326,(R Z5172 u106 106),Z1326,Z1326⟩,⟨Z2137,(R Z5797 u106 106),Z2137,Z2137⟩,⟨(R u63 Z3023 63),(R Z6707 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4122 u84 84),(R Z7720 u116 116),(R u76 Z605 76)⟩,⟨Z1495,(R Z5283 u84 84),Z1495,Z1495⟩,⟨Z2343,Z5864,Z2343,Z2343⟩,⟨(R u54 Z3197 54),(R Z6927 u108 108),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,Z7124,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R (R Z4796 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z6311,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7382 u104 104),(R u65 Z232 65)⟩,⟨Z1075,(R (R Z5066 u84 84) u106 106),Z1075,Z1075⟩,⟨Z1980,(R Z5637 u106 106),Z1980,Z1980⟩,⟨(R u54 Z2860 54),(R Z6584 u108 108),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,(R Z7649 u116 116),(R u1 Z415 1)⟩,⟨Z1371,Z5192,Z1371,Z1371⟩,⟨Z2153,Z5814,Z2153,Z2153⟩,⟨Z3071,Z6775,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4259 u22 22) u26 26) u86 86),(R Z7753 u104 104),(R u79 Z648 79)⟩,⟨Z1533,(R Z5301 u84 84),Z1533,Z1533⟩,⟨Z2361,(R Z6004 u104 104),Z2361,Z2361⟩,⟨(R u63 Z3235 63),Z6981,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7155 u104 104) u116 116),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z4836,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,(R Z5481 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6428,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3684,Z7433,Z275⟩,⟨(R u88 Z1218 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2040,Z5721,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z6620 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3831,(R Z7672 u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5222 u26 26) u84 84),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2231,Z5832,Z2231,Z2231⟩,⟨Z3096,(R Z6832 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z691,(R Z4378 u26 26),(R Z7781 u104 104),Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5332 u22 22) u26 26) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,(R Z6073 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7006 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7321,(R u65 Z117 65)⟩,⟨Z960,Z4875,Z960,Z960⟩,⟨Z1923,(R (R Z5535 u26 26) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6492,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3718,(R Z7571 u104 104),(R u15 Z317 15)⟩,⟨Z1264,Z5140,Z1264,Z1264⟩,⟨Z2096,Z5738,Z2096,Z2096⟩,⟨(R (R Z2990 u26 26) u50 50),Z6659,(R (R Z2990 u26 26) u50 50),(R (R Z2990 u26 26) u50 50)⟩⟩,⟨⟨(R u15 Z531 15),Z3874,Z7696,(R u15 Z531 15)⟩,⟨Z1452,(R Z5249 u84 84),Z1452,Z1452⟩,⟨Z2295,(R Z5848 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6880,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,Z4696,(R Z7819 u104 104),Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5355 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7056,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7111 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R Z4780 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,(R (R Z5388 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u49 Z2521 49),Z6264,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3602,Z7352,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1038,Z4897,Z1038,Z1038⟩,⟨Z1955,(R Z5577 u26 26),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3760,(R Z7631 u116 116),(R Z378 u24 24)⟩,⟨(R Z1335 u82 82),(R Z5176 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2141,(R Z5801 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3036 63),Z6720,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4162 u106 106),(R Z7726 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1500,(R Z5289 u84 84),Z1500,Z1500⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3213,(R Z6964 u104 104),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7131,(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R Z4813 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5406 u22 22) u86 86),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2575 113),(R Z6323 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,(R Z7391 u108 108),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z5073 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,Z5655,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R Z6592 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R Z7655 u108 108),(R u65 Z437 65)⟩,⟨Z1382,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2159,(R Z5820 u106 106),Z2159,Z2159⟩,⟨Z3080,(R Z6786 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4278 u22 22) u86 86),Z7758,(R u79 Z659 79)⟩,⟨Z1542,(R Z5309 u84 84),Z1542,Z1542⟩,⟨Z2365,Z6016,Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R Z6985 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z7160 u116 116),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R Z5493 u106 106),Z1901,Z1901⟩,⟨Z2656,Z6448,Z2656,Z2656⟩⟩,⟨⟨Z286,Z3691,(R Z7446 u104 104),Z286⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5104 u26 26),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2050,Z5726,Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z6632 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3843,Z7677,(R Z484 u26 26)⟩,⟨Z1421,(R (R Z5227 u26 26) u84 84),Z1421,Z1421⟩,⟨(R Z2240 u108 108),Z5836,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6836 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z702,Z4610,(R Z7795 u116 116),Z702⟩,⟨Z1606,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1606,Z1606⟩,⟨Z2394,(R Z6083 u108 108),Z2394,Z2394⟩,⟨(R u127 Z3261 127),(R Z7016 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7333,(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z4880,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R Z5539 u26 26),Z1928,Z1928⟩,⟨(R u113 Z2744 113),(R Z6507 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3727,Z7577,(R u79 Z334 79)⟩,⟨Z1274,Z5157,Z1274,Z1274⟩,⟨Z2107,Z5746,Z2107,Z2107⟩,⟨Z2998,Z6671,Z2998,Z2998⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3879,(R Z7702 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R Z5257 u84 84),Z1470,Z1470⟩,⟨Z2317,(R Z5852 u106 106),Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6890,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4754 u26 26),(R (R (R Z7824 u104 104) u108 108) u116 116),Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5361 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z7063 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z7115 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4785 u22 22) u26 26) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R (R Z5394 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2527 113),(R Z6276 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,Z7361,(R u1 Z201 1)⟩,⟨Z1063,Z4901,Z1063,Z1063⟩,⟨(R (R Z1971 u104 104) u118 118),Z5600,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z3764,Z7639,Z390⟩,⟨(R Z1340 u82 82),Z5180,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6737,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7734 u104 104),Z618⟩,⟨Z1516,(R (R Z5293 u84 84) u106 106),Z1516,Z1516⟩,⟨Z2352,Z5960,Z2352,Z2352⟩,⟨Z3222,Z6972,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z7136,(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4818 u26 26),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,(R (R Z5411 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2596 49),Z6336,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z258,Z3661,Z7422,Z258⟩,⟨(R u88 Z1161 88),(R (R Z5077 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R Z5692 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6604 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3814,(R Z7662 u108 108),(R u65 Z447 65)⟩,⟨Z1390,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1390,Z1390⟩,⟨Z2191,Z5824,Z2191,Z2191⟩,⟨Z3086,Z6818,Z3086,Z3086⟩⟩,⟨⟨Z676,(R (R Z4290 u22 22) u86 86),(R Z7763 u116 116),Z676⟩,⟨Z1549,(R (R Z5321 u22 22) u86 86),Z1549,Z1549⟩,⟨Z2369,Z6028,Z2369,Z2369⟩,⟨(R u127 Z3249 127),(R Z6989 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7166 u108 108),(R u1 Z92 1)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u26 26) u50 50),Z4857,(R (R (R u18 (R Z888 u17 17) 18) u26 26) u50 50),(R (R (R u18 (R Z888 u17 17) 18) u26 26) u50 50)⟩,⟨Z1911,(R Z5515 u26 26),Z1911,Z1911⟩,⟨(R (R Z2670 u36 36) u50 50),(R Z6465 u104 104),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩⟩,⟨⟨Z295,Z3697,(R Z7461 u104 104),Z295⟩,⟨Z1235,(R Z5111 u26 26),Z1235,Z1235⟩,⟨(R Z2055 u36 36),Z5730,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2961,(R Z6640 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z496 76),Z3854,(R Z7682 u116 116),(R u76 Z496 76)⟩,⟨Z1427,(R (R Z5231 u26 26) u84 84),Z1427,Z1427⟩,⟨Z2248,(R Z5840 u106 106),Z2248,Z2248⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6863 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z706,Z4634,(R (R Z7800 u104 104) u116 116),Z706⟩,⟨(R Z1630 u24 24),(R (R Z5341 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2398,(R Z6092 u116 116),Z2398,Z2398⟩,⟨(R u63 Z3266 63),(R Z7021 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3555,Z7337,Z141⟩,⟨Z969,(R Z4884 u106 106),Z969,Z969⟩,⟨Z1933,(R Z5555 u26 26),Z1933,Z1933⟩,⟨(R u54 Z2767 54),(R Z6524 u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z7596,(R u79 Z343 79)⟩,⟨Z1286,Z5164,Z1286,Z1286⟩,⟨Z2122,(R Z5789 u106 106),Z2122,Z2122⟩,⟨Z3009,(R (R Z6679 u108 108) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),Z3883,(R Z7709 u116 116),(R u79 Z555 79)⟩,⟨Z1480,(R Z5262 u84 84),Z1480,Z1480⟩,⟨Z2327,Z5856,Z2327,Z2327⟩,⟨Z3175,(R Z6894 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z722,(R Z4761 u106 106),(R (R Z7831 u104 104) u116 116),Z722⟩,⟨Z1712,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1712,Z1712⟩,⟨Z2477,Z6155,Z2477,Z2477⟩,⟨(R u127 Z3298 127),Z7070,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7120,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R (R Z4791 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2531 113),Z6291,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R Z7377 u104 104),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R Z5060 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1975 u118 118),Z5623,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2850 127),(R Z6575 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3771,Z7644,(R Z401 u104 104)⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2149,Z5810,Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z6767,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4238 u84 84),(R Z7748 u104 104),(R u15 Z634 15)⟩,⟨Z1527,(R (R Z5297 u84 84) u106 106),Z1527,Z1527⟩,⟨Z2356,Z5996,Z2356,Z2356⟩,⟨(R Z3228 u118 118),Z6976,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7149 u116 116),(R u1 Z44 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4822 u26 26),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1887,(R (R Z5415 u22 22) u86 86),Z1887,Z1887⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3668,(R Z7427 u104 104),(R Z270 u22 22)⟩,⟨Z1171,(R (R Z5082 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2033,Z5707,Z2033,Z2033⟩,⟨(R u49 Z2930 49),(R Z6612 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z3826,(R Z7667 u104 104),Z455⟩,⟨Z1399,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1399,Z1399⟩,⟨Z2214,Z5828,Z2214,Z2214⟩,⟨Z3092,(R Z6826 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z683,(R (R Z4303 u22 22) u86 86),(R Z7776 u104 104),Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5327 u22 22) u26 26) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,Z6064,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z6996 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,Z7296,(R u1 Z103 1)⟩,⟨Z937,Z4871,Z937,Z937⟩,⟨Z1918,(R Z5529 u26 26),Z1918,Z1918⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6474 u108 108),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R Z299 u86 86),Z3704,(R (R Z7471 u104 104) u116 116),(R Z299 u86 86)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5125,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2087,(R Z5734 u106 106),Z2087,Z2087⟩,⟨Z2977,(R Z6651 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z512,Z3864,(R Z7690 u104 104),Z512⟩,⟨(R u76 Z1436 76),(R Z5238 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2265 u12 12),(R Z5844 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3128 63),(R Z6868 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R Z4658 u106 106),(R (R Z7809 u108 108) u116 116),Z710⟩,⟨(R u88 Z1647 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6112,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7030 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3575,Z7342,(R Z164 u36 36)⟩,⟨Z979,(R Z4888 u106 106),Z979,Z979⟩,⟨Z1937,(R Z5562 u26 26),Z1937,Z1937⟩,⟨(R u54 (R (R Z2778 u22 22) u50 50) 54),Z6540,(R u54 (R (R Z2778 u22 22) u50 50) 54),(R u54 (R (R Z2778 u22 22) u50 50) 54)⟩⟩,⟨⟨Z353,Z3743,Z7611,Z353⟩,⟨Z1318,Z5168,Z1318,Z1318⟩,⟨(R Z2131 u106 106),Z5793,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),(R Z6691 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3995 u26 26),(R (R Z7715 u104 104) u116 116),(R u76 Z594 76)⟩,⟨Z1491,(R (R Z5278 u84 84) u106 106),Z1491,Z1491⟩,⟨Z2339,Z5860,Z2339,Z2339⟩,⟨(R u54 Z3188 54),Z6900,(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4768 u22 22) u84 84) u86 86),Z7839,(R u15 Z730 15)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R Z5371 u22 22) u86 86),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6167,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3317,Z7078,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,Z7108,(R u1 Z7 1)⟩,⟨(R u15 Z741 15),(R Z4775 u84 84),(R Z7850 u116 116),(R u15 Z741 15)⟩,⟨(R Z1763 u106 106),(R (R Z5385 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2514 49),Z6255,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3595,(R Z7348 u108 108),(R u100 (R u76 Z176 76) 100)⟩,⟨Z990,Z4893,Z990,Z990⟩,⟨Z1942,(R (R Z5569 u26 26) u106 106),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6548,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z3756,(R Z7617 u104 104),Z375⟩,⟨Z1327,(R Z5173 u106 106),Z1327,Z1327⟩,⟨Z2138,(R Z5798 u106 106),Z2138,Z2138⟩,⟨(R u63 Z3024 63),(R Z6708 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4126 u22 22) u86 86),Z7722,(R u76 Z608 76)⟩,⟨Z1496,(R Z5284 u84 84),Z1496,Z1496⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨Z3200,(R Z6929 u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,(R Z7125 u116 116),(R u65 Z31 65)⟩,⟨Z758,(R (R Z4797 u22 22) u86 86),Z758,Z758⟩,⟨(R u100 Z1848 100),(R (R Z5403 u22 22) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7385 u116 116),(R u65 Z233 65)⟩,⟨Z1129,(R Z5069 u84 84),Z1129,Z1129⟩,⟨Z2001,Z5638,Z2001,Z2001⟩,⟨(R u54 Z2862 54),Z6587,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u1 Z421 1),Z3795,Z7651,(R u1 Z421 1)⟩,⟨Z1375,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2154,(R Z5817 u106 106),Z2154,Z2154⟩,⟨Z3074,(R Z6776 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4262 u22 22) u86 86),(R Z7754 u108 108),(R u79 Z656 79)⟩,⟨Z1536,(R Z5303 u84 84),Z1536,Z1536⟩,⟨Z2362,Z6008,Z2362,Z2362⟩,⟨(R u63 Z3237 63),Z6982,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R Z7157 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),Z4838,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,(R Z5488 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z277,Z3686,Z7436,Z277⟩,⟨(R u88 Z1228 88),(R (R Z5087 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2044,Z5723,Z2044,Z2044⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3832,(R Z7673 u108 108),(R Z481 u12 12)⟩,⟨(R Z1416 u26 26),(R (R Z5223 u26 26) u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2236 u108 108),Z5833,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3097,Z6833,Z3097,Z3097⟩⟩,⟨⟨Z693,(R Z4419 u26 26),(R Z7787 u108 108),Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2388,(R Z6075 u104 104),Z2388,Z2388⟩,⟨(R u127 Z3258 127),(R Z7009 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R Z7325 u104 104),(R u65 Z118 65)⟩,⟨Z961,(R Z4876 u106 106),Z961,Z961⟩,⟨Z1924,(R Z5536 u26 26),Z1924,Z1924⟩,⟨(R u113 Z2738 113),Z6495,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R Z7573 u108 108),(R u15 Z320 15)⟩,⟨Z1265,(R Z5141 u106 106),Z1265,Z1265⟩,⟨Z2102,Z5739,Z2102,Z2102⟩,⟨(R (R Z2991 u26 26) u50 50),Z6660,(R (R Z2991 u26 26) u50 50),(R (R Z2991 u26 26) u50 50)⟩⟩,⟨⟨(R Z536 u12 12),Z3875,(R Z7698 u104 104),(R Z536 u12 12)⟩,⟨Z1456,(R (R Z5251 u84 84) u106 106),Z1456,Z1456⟩,⟨Z2300,(R Z5849 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6882 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,Z4710,(R (R Z7820 u104 104) u116 116),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6140,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7057,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3327,Z7112,(R u1 Z14 1)⟩,⟨(R u79 Z745 79),(R Z4781 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z6268 u104 104),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩⟩,⟨⟨Z194,Z3613,(R Z7355 u104 104),Z194⟩,⟨(R (R Z1045 u17 17) u22 22),Z4898,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1957,(R Z5581 u26 26),Z1957,Z1957⟩,⟨(R u127 Z2834 127),Z6556,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3761,Z7633,(R Z379 u24 24)⟩,⟨(R Z1336 u82 82),(R Z5177 u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2142,Z5802,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6724 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4170,(R Z7727 u116 116),(R (R u76 Z615 76) u108 108)⟩,⟨Z1503,(R Z5290 u84 84),Z1503,Z1503⟩,⟨Z2349,(R Z5942 u116 116),Z2349,Z2349⟩,⟨Z3215,(R Z6968 u116 116),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z7132 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4814 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5408 u22 22) u86 86),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6324 u104 104),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩⟩,⟨⟨Z244,Z3647,(R Z7392 u116 116),Z244⟩,⟨(R u88 Z1156 88),(R (R (R Z5074 u22 22) u26 26) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R Z5656 u106 106),Z2022,Z2022⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6599,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,Z7656,(R u65 Z440 65)⟩,⟨Z1383,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1383,Z1383⟩,⟨Z2161,(R Z5821 u106 106),Z2161,Z2161⟩,⟨Z3083,Z6807,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4282 u22 22) u86 86),(R Z7759 u108 108),(R u79 Z660 79)⟩,⟨Z1545,(R Z5312 u84 84),Z1545,Z1545⟩,⟨Z2366,(R Z6019 u116 116),Z2366,Z2366⟩,⟨(R u63 Z3242 63),Z6986,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7162,(R u1 Z89 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z4852 u106 106),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1905,Z5499,Z1905,Z1905⟩,⟨Z2665,Z6455,Z2665,Z2665⟩⟩,⟨⟨Z288,Z3692,Z7449,Z288⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5106 u26 26),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2051 u36 36),Z5727,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2955 113),(R (R Z6635 u104 104) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3847,(R Z7678 u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨(R u76 Z1423 76),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2241,Z5837,Z2241,Z2241⟩,⟨(R Z3119 u116 116),Z6838,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z703,Z4611,(R Z7797 u104 104),Z703⟩,⟨(R Z1627 u24 24),(R (R (R Z5337 u22 22) u26 26) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2395 u106 106),(R Z6084 u108 108),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3263 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7334,(R u65 Z129 65)⟩,⟨(R Z965 u84 84),Z4881,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u54 Z1930 54),(R Z5541 u26 26),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2745 113),(R Z6508 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3729,(R Z7583 u108 108),(R u79 Z335 79)⟩,⟨Z1282,(R Z5158 u106 106),Z1282,Z1282⟩,⟨Z2108,Z5747,Z2108,Z2108⟩,⟨Z3002,Z6672,Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3880,(R Z7705 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R Z5259 u84 84),Z1471,Z1471⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6891,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,Z4756,(R (R Z7826 u104 104) u108 108),Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5362 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2465,Z6148,Z2465,Z2465⟩,⟨(R u127 Z3295 127),(R Z7065 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7117,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R (R Z4787 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5395 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z6280,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R Z7363 u104 104),(R u1 Z206 1)⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨(R Z1972 u104 104),(R Z5601 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3765,(R Z7640 u116 116),(R u88 Z391 88)⟩,⟨Z1341,Z5181,Z1341,Z1341⟩,⟨Z2146,Z5806,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6741 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4206 u84 84),(R Z7741 u104 104),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5294 u84 84) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2353,Z5968,Z2353,Z2353⟩,⟨(R Z3224 u118 118),Z6973,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3420,(R Z7138 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z786 79),(R (R Z4819 u26 26) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,(R (R Z5412 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2597 49),(R Z6340 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z262,Z3663,Z7423,Z262⟩,⟨(R u88 Z1162 88),(R (R Z5079 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6607,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,Z7663,(R u65 Z449 65)⟩,⟨Z1392,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1392,Z1392⟩,⟨Z2193,Z5825,Z2193,Z2193⟩,⟨Z3087,(R Z6822 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z677,(R (R Z4294 u22 22) u86 86),Z7765,Z677⟩,⟨(R Z1550 u86 86),(R (R Z5323 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2370,Z6032,Z2370,Z2370⟩,⟨(R u127 Z3250 127),Z6991,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7169,(R u1 Z100 1)⟩,⟨(R (R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26) u50 50),Z4858,(R (R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26) u50 50),(R (R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26) u50 50)⟩,⟨Z1912,(R Z5521 u26 26),Z1912,Z1912⟩,⟨(R (R Z2671 u36 36) u50 50),(R Z6467 u104 104),(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩⟩,⟨⟨(R Z296 u86 86),Z3699,(R Z7468 u104 104),(R Z296 u86 86)⟩,⟨Z1248,(R Z5112 u26 26),Z1248,Z1248⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z2965,(R (R Z6641 u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z497 76),Z3860,Z7684,(R u76 Z497 76)⟩,⟨(R u76 Z1430 76),(R (R Z5234 u26 26) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2254,(R Z5841 u106 106),Z2254,Z2254⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6864 u104 104) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z707,Z4636,(R Z7802 u104 104),Z707⟩,⟨(R Z1631 u24 24),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2399 u106 106),Z6099,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7024 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z147,Z3557,(R Z7338 u108 108),Z147⟩,⟨(R u18 Z972 18),(R Z4885 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u54 Z1934 54),(R Z5556 u26 26),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2774 u50 50) 54),Z6535,(R u54 (R Z2774 u50 50) 54),(R u54 (R Z2774 u50 50) 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R Z7598 u104 104),(R u79 Z344 79)⟩,⟨Z1287,(R Z5165 u106 106),Z1287,Z1287⟩,⟨Z2125,Z5790,Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R (R Z6680 u108 108) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R Z7712 u104 104),(R u79 Z556 79)⟩,⟨Z1481,(R Z5264 u84 84),Z1481,Z1481⟩,⟨Z2328,Z5857,Z2328,Z2328⟩,⟨Z3177,Z6895,Z3177,Z3177⟩⟩,⟨⟨Z723,Z4764,(R Z7833 u108 108),Z723⟩,⟨(R (R Z1733 u36 36) u50 50),(R (R Z5367 u22 22) u86 86),(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨Z2478,Z6156,Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z7071,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R Z7121 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2532 113),Z6292,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R (R Z7378 u104 104) u108 108),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),(R Z5061 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5626,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6576 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3773,(R Z7645 u104 104),Z406⟩,⟨Z1364,Z5187,Z1364,Z1364⟩,⟨Z2150,Z5811,Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z6768,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4246 u84 84),(R (R Z7749 u104 104) u108 108),(R u79 Z645 79)⟩,⟨Z1529,(R Z5298 u84 84),Z1529,Z1529⟩,⟨Z2358,Z5999,Z2358,Z2358⟩,⟨(R Z3229 u118 118),(R Z6977 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3455,Z7151,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4823 u26 26),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1892,(R (R Z5416 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2632 113),Z6412,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3670,(R Z7429 u108 108),(R Z271 u22 22)⟩,⟨Z1181,(R (R Z5083 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2034,Z5717,Z2034,Z2034⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3828,(R (R Z7668 u104 104) u108 108),Z459⟩,⟨Z1401,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1401,Z1401⟩,⟨Z2215,Z5829,Z2215,Z2215⟩,⟨Z3093,Z6829,Z3093,Z3093⟩⟩,⟨⟨Z688,(R (R Z4306 u22 22) u86 86),(R (R Z7777 u104 104) u108 108),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5328 u22 22) u26 26) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z6067,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6997,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7300 u104 104),(R u1 Z104 1)⟩,⟨(R Z939 u17 17),Z4872,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1919,(R Z5531 u26 26),Z1919,Z1919⟩,⟨(R u54 (R u49 Z2705 49) 54),(R Z6476 u108 108),(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩⟩,⟨⟨Z300,Z3706,(R Z7473 u104 104),Z300⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5131 u106 106),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2089,(R Z5735 u106 106),Z2089,Z2089⟩,⟨(R Z2986 u50 50),(R Z6652 u104 104),(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R u15 Z524 15),Z3866,(R Z7692 u108 108),(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R Z5243 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5845 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3137 63),(R Z6874 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z711,Z4678,(R Z7812 u116 116),Z711⟩,⟨(R u88 Z1649 88),(R (R Z5350 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6120,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7031 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3579,Z7343,(R (R Z165 u12 12) u36 36)⟩,⟨Z980,Z4889,Z980,Z980⟩,⟨(R u54 Z1938 54),(R Z5563 u26 26),(R u54 Z1938 54),(R u54 Z1938 54)⟩,⟨(R u54 (R (R Z2779 u22 22) u50 50) 54),(R Z6541 u104 104),(R u54 (R (R Z2779 u22 22) u50 50) 54),(R u54 (R (R Z2779 u22 22) u50 50) 54)⟩⟩,⟨⟨Z357,Z3745,(R Z7612 u104 104),Z357⟩,⟨Z1320,Z5169,Z1320,Z1320⟩,⟨(R Z2133 u106 106),Z5794,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3017 u106 106),(R Z6692 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),Z4018,(R Z7717 u104 104),(R u76 Z599 76)⟩,⟨Z1492,(R Z5279 u84 84),Z1492,Z1492⟩,⟨Z2340,Z5861,Z2340,Z2340⟩,⟨(R u54 Z3192 54),Z6920,(R u54 Z3192 54),(R u54 Z3192 54)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4770 u26 26) u84 84),(R Z7841 u116 116),(R u15 Z731 15)⟩,⟨(R Z1737 u50 50),(R (R Z5372 u22 22) u86 86),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6168,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38135 ok38135)
