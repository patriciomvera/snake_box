import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 684626311150501904) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 860277698713649172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 1062970467734618124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (node (lf 127554490237064) (lf 8855256894083166552088) (lf 127554490237064) (lf 127554490237064)) (node (lf 16711950551) (lf 891817740988891178) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 91263223595046) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 981891931351760920) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550824083) (lf 954876376337989676) (lf 12550824083) (lf 12550824083)) (node (lf 843877) (lf 122610312052804) (lf 843877) (lf 843877)) (node (lf 974959) (lf 115460666966066) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 8707601867903835865096) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244315) (lf 134155988795496) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3277139) (lf 1597579) (lf 1597579)) (node (lf 2214797329) (lf 963849490866208784) (lf 2214797329) (lf 2214797329)) (node (lf 133604958691475) (lf 945860935041040404) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896979) (lf 882786895388934164) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 927827290380140572) (lf 26941055131685) (lf 26941055131685)) (node (lf 67626072629275) (lf 1826864) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130805) (lf 801734195918815274) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080987063388209196) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 1062972120894373958) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1802296) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 963877535123947578) (lf 1946378259) (lf 1946378259)) (node (lf 12027664488512300269574) (lf 1004400582565707784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 134149546344456) (lf 7181262891) (lf 7181262891)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 8855391997673941401616) (lf 352291) (lf 352291)) (node (lf 14832804051) (lf 1004411579561197604) (lf 14832804051) (lf 14832804051)) (node (lf 68727329415253) (lf 990907376675209236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 24740957888517) (lf 89619861700624) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142049619144025096206) (lf 7896044218846057807900) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 139103322218715) (lf 1004418177570586674) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 14764408880) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187346) (lf 107214866432044) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 8043735274921919152174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 15571083368) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281824) (lf 115461874925636) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 14698373275) (lf 14698373275)) (node (lf 127556637982856) (lf 1062954524547579912) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389533805) (lf 765688905688498188) (lf 8389533805) (lf 8389533805)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 954846689523761176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510330671253) (lf 1004400584578973734) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 7453286336677250744356) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239495) (lf 1080953530431176720) (lf 3154239495) (lf 3154239495)) (node (lf 7583703087) (lf 1008901980485435436) (lf 7583703087) (lf 7583703087)) (node (lf 794719) (lf 115461539381304) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 16375513136) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691192343) (lf 136350381572140) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8855446061760190873654) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 134155385667700) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 14765604938) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 1008926176385433690) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730061) (lf 122604942196748) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 120955674755084) (lf 7449960527) (lf 7449960527)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 1269903) (lf 8264825971336519286800) (lf 1269903) (lf 1269903)) (node (lf 47834460741651) (lf 860285395295158292) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991999184944) (lf 765693304271880212) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 9150512885654113337368) (lf 1400875) (lf 1400875)) (node (lf 1843413) (lf 1044940128319766570) (lf 1843413) (lf 1843413)) (node (lf 16577781943) (lf 111061815083046) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 1116999920173121560) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 963886874261880876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 1098986074036666436) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583))) (node (node (lf 10330428896601853558792) (lf 963877534855512118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 9150666047623862812768) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 9127198728) (lf 16175145189) (lf 16175145189)) (node (lf 3490077) (lf 1099008066215379052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 6509830161) (lf 1116971880478507024) (lf 6509830161) (lf 6509830161)) (node (lf 133605361344659) (lf 1062954525352886292) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1098959680723943444) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 107212852977692) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 1008892084880769052) (lf 59926403964965) (lf 59926403964965)) (node (lf 12765696389844702937114) (lf 127556167467056) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712114409) (lf 1062942977796014122) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1135039055815114796) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 122610312101962) (lf 7315726437) (lf 7315726437)) (node (lf 1056893) (lf 1098993765584617528) (lf 1056893) (lf 1056893))) (node (node (lf 6107127827) (lf 1008913531397734458) (lf 6107127827) (lf 6107127827)) (node (lf 15503843527) (lf 891817738707189768) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 7231790286609372577804) (lf 15906726059) (lf 15906726059)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 9150666003643397701648) (lf 1400995) (lf 1400995)) (node (lf 121510330785989) (lf 11006631972) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681444) (lf 1098999265290518548) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328842320922066958) (lf 9150422815860589019164) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 139103053766813) (lf 1062954527366152242) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 945863679390810160) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876947) (lf 117658683621420) (lf 10268876947) (lf 10268876947)) (node (lf 8120639513) (lf 8855419035764380090414) (lf 8120639513) (lf 8120639513)) (node (lf 15906676901) (lf 16376389748) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 134153572876356) (lf 3219847) (lf 3219847))) (node (node (lf 10477894764999764770828) (lf 963886881576763476) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5302214667) (lf 860268902083624972) (lf 5302214667) (lf 5302214667)) (node (lf 110016824881924623630630956) (lf 990885385905455116) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195187))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 1080947480969183256) (lf 11745419399) (lf 11745419399)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 120957285367844) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 837769590141796396) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843423) (lf 129755190755384) (lf 1843423) (lf 1843423)) (node (lf 17249050861) (lf 129757136912432) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268893331) (lf 878301994572759086) (lf 10268893331) (lf 10268893331)) (node (lf 16980074653) (lf 9150566947541339553850) (lf 16980074653) (lf 16980074653)) (node (lf 16577781959) (lf 1099008066416705644) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 990907380299087946) (lf 3457297) (lf 3457297))) (node (node (lf 14832345237) (lf 1135026965952036954) (lf 14832345237) (lf 14832345237)) (node (lf 182523896823820) (lf 1004411577950584844) (lf 182523896823820) (lf 182523896823820)) (node (lf 16175194347) (lf 990899679556829196) (lf 16175194347) (lf 16175194347)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 6420169578360718196752) (lf 1564815) (lf 1564815)) (node (lf 102157552558725185994768402) (lf 1004410478975811604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 81367618945044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (node (lf 102816082649227) (lf 9150566928849641881624) (lf 102816082649227) (lf 102816082649227)) (node (lf 1745049) (lf 105015306240048) (lf 1745049) (lf 1745049)) (node (lf 66528440393833) (lf 93462246850602) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662170764) (lf 85766403620892) (lf 87970662170764) (lf 87970662170764)) (node (lf 12013838485) (lf 1117009263874179116) (lf 12013838485) (lf 12013838485)) (node (lf 1876131) (lf 13289119814) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 120959432949816) (lf 2056431) (lf 2056431))) (node (node (lf 10268893333) (lf 1080963977066709046) (lf 10268893333) (lf 10268893333)) (node (lf 11953940565910645915652) (lf 860268901815189512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908965) (lf 9127264264) (lf 1908965) (lf 1908965)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 7822203192758487072784) (lf 15100813469) (lf 15100813469)) (node (lf 8929206032956583854226) (lf 1004393987374891044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 8707745989688981749780) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 123158389325859) (lf 13624369291) (lf 13624369291)) (node (lf 59926672416781) (lf 6862972507520915324956) (lf 59926672416781) (lf 59926672416781)) (node (lf 138003542139083) (lf 882810542271004722) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 129753781469226) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968597014) (lf 8043618181331607306286) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7852630117) (lf 1099000918181838922) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1099008059235991608) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 1116999922454822970) (lf 10537361555) (lf 10537361555)) (node (lf 1630405) (lf 12818907144) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 9002677717688710758412) (lf 16846250155) (lf 16846250155)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069726666786) (lf 6715317487938654404632) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 134704470319253) (lf 120959098191908) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 765702100364902436) (lf 16712114419) (lf 16712114419))) (node (node (lf 85771571798154) (lf 927831143100301328) (lf 85771571798154) (lf 85771571798154)) (node (lf 855780147877691534) (lf 8855446047466539712540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103053717661) (lf 107764957872184) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732084845) (lf 13288128560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876933) (lf 123151745122339) (lf 10268876933) (lf 10268876933)) (node (lf 67623924949035) (lf 9150666020136072118318) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003074085041038983332) (lf 1062964973599031378) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 1098999268511744068) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 1117009268907638868) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 120410416439435) (lf 1004393985764278284) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 9395634188) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 7822203197156533583896) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430134471) (lf 1062972118746890278) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 14765293604) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 107212584615960) (lf 13892706443) (lf 13892706443)) (node (lf 32439284424723) (lf 1008906378532012076) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843297) (lf 1004411581708681284) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 1099008059235991600) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 7896161339924160348238) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 990868892962357256) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 9003074068540780544074) (lf 3195157) (lf 3195157))) (node (node (lf 270359) (lf 1135030262339436640) (lf 270359) (lf 270359)) (node (lf 43435743043599) (lf 1004418175020449804) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 990902978091761676) (lf 16040943823) (lf 16040943823)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 819734300642869264) (lf 2214830105) (lf 2214830105)) (node (lf 133605092925651) (lf 1004413777510744084) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663525096) (lf 120956211560468) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422562) (lf 9298239960631389061144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16711950489) (lf 108864469516336) (lf 16711950489) (lf 16711950489)) (node (lf 13872496543863466164280) (lf 945849385739485226) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 878301993364799516) (lf 1812111379) (lf 1812111379)) (node (lf 2007205) (lf 1117010363385823276) (lf 2007205) (lf 2007205)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 120959567183928) (lf 2023615) (lf 2023615))) (node (node (lf 10268876937) (lf 1135014320695902262) (lf 10268876937) (lf 10268876937)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 111059801817096) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837687255184) (lf 9150368766067990708240) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 46734814781461) (lf 1004400584444756004) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 14765162516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957195) (lf 878285499884830736) (lf 1140957195) (lf 1140957195)) (node (lf 11068532859376786292748) (lf 8855220867485170778140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9224371956933029675162) (lf 909832140035276850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 107756703383600) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 107214061027372) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 8265069182209072152622) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564517) (lf 1802335) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 111063828348996) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 1630345) (lf 1004418174752014344) (lf 1630345) (lf 1630345)) (node (lf 7584194667) (lf 90169349013516) (lf 7584194667) (lf 7584194667)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 1351813) (lf 783709901133545496) (lf 1351813) (lf 1351813)) (node (lf 16443416773) (lf 1062972118612672548) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028069) (lf 11006246948) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 981874338628845584) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 837765192095219756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1135030266232520860) (lf 111063492804664) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1711438235534573684) (lf 14093533232) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 14295408773) (lf 131948911886371) (lf 14295408773) (lf 14295408773)) (node (lf 12550824107) (lf 8265096208204882935862) (lf 12550824107) (lf 12550824107)) (node (lf 7047274567) (lf 127558114336872) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 127556637229126) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576127045770) (lf 122604942131212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 97865930522636) (lf 138554573168868) (lf 138554573168868)) (lf 3359035))) (node (node (node (lf 1188963496369373188) (lf 3309941) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637733513) (lf 7600878297068635340824) (lf 15637733513) (lf 15637733513)) (node (lf 9076798001593970114710) (lf 801734198536060970) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 6567806593440074252326) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 878304192119652376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 954865381221548076) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1585337444088922144) (lf 14966882372) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056887) (lf 108863597101106) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 14429905047) (lf 14429905047)) (node (lf 175930450772000) (lf 8265123246295321624660) (lf 175930450772000) (lf 175930450772000)) (node (lf 1621357445551800420) (lf 7748299118475156291592) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375385) (lf 15571058792) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 1135039060579942512) (lf 188431) (lf 188431)) (node (lf 1071978770998051014) (lf 1044957718492545036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 127552744914956) (lf 16040714415) (lf 16040714415)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 6420151563962208682000) (lf 1564833) (lf 1564833)) (node (lf 1728595) (lf 1004393986301149204) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 6272631656766815633428) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268778631) (lf 3506553) (lf 10268778631) (lf 10268778631)) (node (lf 127554490237064) (lf 9150404799263056248856) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101255833) (lf 909832139498405930) (lf 15101255833) (lf 15101255833)) (node (lf 16577880279) (lf 11140464678) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872716) (lf 1008913529116033048) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16308986035) (lf 1008919572671741996) (lf 16308986035) (lf 16308986035)) (node (lf 942181) (lf 1044942878508122180) (lf 942181) (lf 942181)) (node (lf 14093889000144529899614) (lf 14765408306) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 31338296188937) (lf 878304194132918326) (lf 31338296188937) (lf 31338296188937)) (node (lf 614467) (lf 9150666042126304673878) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 990885385637019656) (lf 16712016103) (lf 16712016103)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3293523) (lf 1335443) (lf 1335443)) (node (lf 270361) (lf 981863889644126224) (lf 270361) (lf 270361)) (node (lf 133605361377491) (lf 120959098060820) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 9932570644) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 107212047671312) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 954848888547016732) (lf 26941055131661) (lf 26941055131661)) (node (lf 12765696389844703002698) (lf 115461539381296) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712130793) (lf 97867943788586) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1117015860944044076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 1098987173548294214) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 15570108472) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 105012487716872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 9002956938666584981512) (lf 16040960235) (lf 16040960235)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 8855401004873196158992) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 909832139095752740) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867109) (lf 8707809040083765051412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946263557) (lf 107212047745040) (lf 1946263557) (lf 1946263557)) (node (lf 11142328842871013457958) (lf 8043618171436002656284) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 123709890977949) (lf 120959098306610) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 127550328602672) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 113260637044780) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655833) (lf 8265096203806836424750) (lf 3825655833) (lf 3825655833)) (node (lf 15638241445) (lf 15839256684) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 14765555780) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 1062972116733624328) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 6567806579146423091212) (lf 68727060930605) (lf 68727060930605)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 963853888912719896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134705007206549) (lf 122606687027238) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 97867541135396) (lf 16980549845) (lf 16980549845))) (node (node (lf 5301723143) (lf 1080971122617221136) (lf 5301723143) (lf 5301723143)) (node (lf 62125695688721) (lf 1080959575597105196) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 122609640030264) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 120960372588592) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838675991) (lf 136352529055788) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 9150593966940080570422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 1062977068226936936) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 127556905664586) (lf 3375377) (lf 3375377))) (node (node (lf 14832378013) (lf 1080983770423492698) (lf 14832378013) (lf 14832378013)) (node (lf 7315480589) (lf 882810539720867852) (lf 7315480589) (lf 7315480589)) (node (lf 7449960495) (lf 1062926485121597452) (lf 7449960495) (lf 7449960495)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 8855121781696298680336) (lf 1237135) (lf 1237135)) (node (lf 63228026216531) (lf 105013293023252) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242032) (lf 8560054943508725055508) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 8265096191712208519192) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711950549) (lf 1062954526829281322) (lf 16711950549) (lf 16711950549)) (node (lf 16577650871) (lf 127554489745446) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 1135014318682636312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466533) (lf 981901273039798316) (lf 1466533) (lf 1466533)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 909834881834975288) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 981891933365026870) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 9298240000213807661152) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 1044909887320358920) (lf 16175145189) (lf 16175145189)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 794657) (lf 1134986279256424464) (lf 794657) (lf 794657)) (node (lf 8929206034056162730178) (lf 1062972117538930708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 107762072190996) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 107214597963811) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 1080949679992438812) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825607806998102042) (lf 129755190755376) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 107763548586026) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 1080953531236483100) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 1135043453861691436) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 1044946177043005514) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 127558113624120) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 1080966176089964602) (lf 3959644171) (lf 3959644171)) (node (lf 13893165191) (lf 1004411577682149384) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 9298239956233342550032) (lf 1466531) (lf 1466531)) (node (lf 134705007206611) (lf 14966620196) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724918087124272316500) (lf 9003074038853966594068) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103322218709) (lf 1062972119552196658) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 120959432949808) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 117660831105068) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908952) (lf 9150566940944269787182) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16443547845) (lf 120960373481554) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 990907379896434756) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635348) (lf 981901280086278228) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7181393995) (lf 1004384090159480844) (lf 7181393995) (lf 7181393995)) (node (lf 139104396091627) (lf 8560054939110678544396) (lf 139104396091627) (lf 139104396091627)) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 15503581351) (lf 1116976278525018136) (lf 15503581351) (lf 15503581351)) (node (lf 47834326425623) (lf 12819152934) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 1062939679261130788) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 11745239183) (lf 11745239183)) (node (lf 7583703057) (lf 954863182198259756) (lf 7583703057) (lf 7583703057)) (node (lf 1827035) (lf 134153237332024) (lf 1827035) (lf 1827035)) (node (lf 17249050845) (lf 134155183489072) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 10268893319) (lf 10268893319)) (node (lf 2072733) (lf 8855446063959214129210) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 9002956974950468698186) (lf 3490065) (lf 3490065))) (node (node (lf 14832345229) (lf 1080987066810892384) (lf 14832345229) (lf 14832345229)) (node (lf 182526178574348) (lf 909832137485139980) (lf 182526178574348) (lf 182526178574348)) (node (lf 16175194343) (lf 8560172032700990390284) (lf 16175194343) (lf 16175194343)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 1826959) (lf 7822122127965194256400) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 891817739512496148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 882786895388868628) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1253513) (lf 3506557) (lf 1253513) (lf 1253513)) (node (lf 129205167055019) (lf 8855446045267516456984) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711852185) (lf 12818251824) (lf 16711852185) (lf 16711852185)) (node (lf 66528306077753) (lf 882798990016774186) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970662170760) (lf 107212853051420) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443138213) (lf 1135023662652096556) (lf 16443138213) (lf 16443138213)) (node (lf 1925351) (lf 13288333382) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 1062957271447273528) (lf 2056383) (lf 2056383))) (node (node (lf 10268893321) (lf 1080971125167358006) (lf 10268893321) (lf 10268893321)) (node (lf 15369674949) (lf 1004384089891045384) (lf 15369674949) (lf 15369674949)) (node (lf 16712081641) (lf 107761266884616) (lf 16712081641) (lf 16712081641)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 10805780625) (lf 8043564121643404345360) (lf 10805780625) (lf 10805780625)) (node (lf 8929206034056095482002) (lf 860280998322323492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 138551552344099) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 7600842270470639566876) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 1004410480989077554) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 97860293378096) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496403) (lf 1134996726765027356) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512780695877238806) (lf 8264979110216524578862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 1056881) (lf 7453376426261984362564) (lf 1056881) (lf 1056881))) (node (node (lf 10537361547) (lf 1135009371618508858) (lf 10537361547) (lf 10537361547)) (node (lf 15637995717) (lf 9127583752) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 6862891440528599253016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832804037) (lf 122610311790628) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576213) (lf 93469494558756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85771370446980) (lf 954870333050617872) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 9150593952646429409308) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1135030266232520916) (lf 122608700391480) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889558125) (lf 1044943972181000240) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14295441557) (lf 123156241842220) (lf 14295441557) (lf 14295441557)) (node (lf 1414162721943142426) (lf 9298239972726016966702) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 1062972121699680338) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1135023667417153620) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509461643) (lf 860280996711710732) (lf 129206509461643) (lf 129206509461643)) (node (lf 131957302051044) (lf 120955674689548) (lf 131957302051044) (lf 131957302051044)) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 8855220865286147522584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577650899) (lf 1099000915765919782) (lf 16577650899) (lf 16577650899)) (node (lf 7986896983) (lf 127554355527716) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 11745222791) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 1080963973643681836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 193522637217886) (lf 909834889686761540) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980484317) (lf 11945836594) (lf 16980484317) (lf 16980484317))) (node (node (lf 14429642899) (lf 981891932828155950) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 8265096221399022469198) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 6051198663690790535176) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 14765670482) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 1135030264486920288) (lf 270351) (lf 270351)) (node (lf 12322920488879339946054) (lf 120959097995276) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 8560199054298754662412) (lf 16040943791) (lf 16040943791)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 837748699420786704) (lf 2214830097) (lf 2214830097)) (node (lf 118211795902611) (lf 12819005460) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 1044916484390125588) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 1053937981793255562) (lf 783712100156801052) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2039961) (lf 111063492804656) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259417144) (lf 1044928579018031146) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 3422724115) (lf 3422724115)) (node (lf 2007189) (lf 1008926169741606956) (lf 2007189) (lf 2007189)) (node (lf 1990891) (lf 120959568175174) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 13556596792) (lf 1958111) (lf 1958111))) (node (node (lf 10805780617) (lf 927843788759089210) (lf 10805780617) (lf 10805780617)) (node (lf 56630687948871) (lf 860280996443275272) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 14765064200) (lf 7449976939) (lf 7449976939)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 9297942718657935556624) (lf 1335331) (lf 1335331)) (node (lf 64327135158293) (lf 882810541331480612) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 11946156082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 108856349229104) (lf 8255266907) (lf 8255266907))) (node (node (lf 46730922074117) (lf 100066497314860) (lf 46730922074117) (lf 46730922074117)) (node (lf 1107989974220161190) (lf 8855364992568851546158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560549) (lf 1827036) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 7748542345840383574084) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 1908933) (lf 120959097962504) (lf 1908933) (lf 1908933)) (node (lf 62129722712109) (lf 990882087370522636) (lf 62129722712109) (lf 62129722712109)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3260777) (lf 4764803079) (lf 4764803079)) (node (lf 1876133) (lf 819738698689380376) (lf 1876133) (lf 1876133)) (node (lf 14295802005) (lf 1098983323445657636) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 1044925280483147812) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 5301739535) (lf 5301739535)) (node (lf 3288719405) (lf 927837185984806956) (lf 3288719405) (lf 3288719405)) (node (lf 1135028616763703452) (lf 1564728) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1711438235534573676) (lf 1802288) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 7822122132367603810436) (lf 131952334995500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16845856947) (lf 9150539923744552026166) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 129757137592428) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 129755660517446) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1117010368419266646) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173196812426) (lf 860285394758287372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 882782497342423052) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 1188963496839159814) (lf 3252619) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637717129) (lf 7822239225953552613400) (lf 15637717129) (lf 15637717129)) (node (lf 1761493) (lf 105014769418282) (lf 1761493) (lf 1761493)) (node (lf 16712130803) (lf 765703199876530214) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1008908577555300396) (lf 12550856883) (lf 12550856883)) (node (lf 17248821469) (lf 945863686705791044) (lf 17248821469) (lf 17248821469)) (node (lf 1056879) (lf 990900781618610226) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253261226016) (lf 8855419056655101018196) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1621361843598311524) (lf 9002677715489687502856) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408153) (lf 15839494252) (lf 3408153) (lf 3408153))) (node (node (lf 10551960966120767406094) (lf 1135043456478969976) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 999912930287337614) (lf 1062972117002059788) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 129751768203276) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 1826977) (lf 6715299469142098378768) (lf 1826977) (lf 1826977)) (node (lf 50033618231379) (lf 860280997248581652) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 90169885884436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 15570616456) (lf 9150422813661565763608) (lf 15570616456) (lf 15570616456)) (node (lf 2040023) (lf 11409285162) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 107763280150566) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436872712) (lf 1080953530968047640) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 133603213631667) (lf 1080977167783411756) (lf 133603213631667) (lf 133603213631667)) (node (lf 942183) (lf 1062957277017636932) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 127555295051826) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 927848737836482614) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 680003) (lf 8855446081551400173658) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 8707628889501600137224) (lf 16712016103) (lf 16712016103)) (node (lf 3391773) (lf 1062970472432238674) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 6509830169) (lf 1008885487811002384) (lf 6509830169) (lf 6509830169)) (node (lf 120410953375891) (lf 122610311659540) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 945837291111645204) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 89619861889040) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 963856087935975452) (lf 59926672416811) (lf 59926672416811)) (node (lf 12765570287405265141786) (lf 122609640030256) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956283625) (lf 11408965674) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 1135030259721961516) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929278100447367282850) (lf 1099000917913403462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 15838576696) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 882810539452432392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 6051198665889813790732) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 8855419019271705673744) (lf 1351843) (lf 1351843)) (node (lf 16443416787) (lf 1004413778584485924) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 1044956069761974292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3020136461) (lf 783715955024183312) (lf 3020136461) (lf 3020136461)) (node (lf 11142328842871013457934) (lf 8264979100320919928860) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 139103053766869) (lf 122610311905330) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 134148203675696) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 116559171977260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 8855392014166615818286) (lf 8120639543) (lf 8120639543)) (node (lf 16443613413) (lf 15838576735) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1117005970372755534) (lf 1286173) (lf 1286173)) (node (lf 6107553867) (lf 1098983321566609416) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 765688906225369100) (lf 7584194605) (lf 7584194605)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 981868287690637336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134704470204565) (lf 1004410480183771174) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 990889785562644516) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301985295) (lf 1116982327450206224) (lf 5301985295) (lf 5301985295)) (node (lf 3288702993) (lf 1116988373152940076) (lf 3288702993) (lf 3288702993)) (node (lf 778327) (lf 14765514808) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 1098993765584617520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691175955) (lf 138549404860460) (lf 3691175955) (lf 3691175955)) (node (lf 1532061) (lf 9150666024534118629430) (lf 1532061) (lf 1532061)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 129755928952906) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 1117012567442522202) (lf 10537312397) (lf 10537312397)) (node (lf 7315431437) (lf 1004410478438940684) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 1098955282677432332) (lf 7449731119) (lf 7449731119)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1564823) (lf 9150269686876188377104) (lf 1564823) (lf 1564823)) (node (lf 50033618214931) (lf 122605479067668) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209264) (lf 8707628896098669903892) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10268844169) (lf 3391869) (lf 10268844169) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 8855392002071987912728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101239449) (lf 1062972119015325738) (lf 15101239449) (lf 15101239449)) (node (lf 9150697582724241866934) (lf 129753513033766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 85764860043292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466517) (lf 1008922871206674476) (lf 1466517) (lf 1466517)) (node (lf 1990885) (lf 909835989198389318) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 13153894456) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345582600) (lf 1008906383028650038) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 860264503768612872) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 1098953083654111240) (lf 16712016101) (lf 16712016101)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 6862972500923845558288) (lf 10805813401) (lf 10805813401)) (node (lf 8043744303020015894674) (lf 1098983322371915796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 990899680093700116) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 117660831105059) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 1116978477548273692) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733439179) (lf 134153237332016) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 8560172049193664806954) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 1080971123422527516) (lf 14161436819) (lf 14161436819)) (node (lf 11437233557518980268054) (lf 8855256906177794457646) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 7047258181) (lf 1062960575552520266) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 129757136912440) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 6107389979) (lf 6107389979)) (node (lf 14430036103) (lf 909832137216704520) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 7748299120674179547148) (lf 16040943787) (lf 16040943787)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 702645107706527768) (lf 1351717) (lf 1351717)) (node (lf 121510330785941) (lf 945860936114782244) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 6272640672762163413028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 8265123215508996046876) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709890928797) (lf 1098983324385181746) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 1044942872669356080) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408787) (lf 119857706909740) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 122610312167506) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305635340) (lf 1008922877850550356) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 58829174300683) (lf 860277698176778252) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091621) (lf 8707628891700623392780) (lf 139104396091621) (lf 139104396091621)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 1134990677302935576) (lf 12282290311) (lf 12282290311)) (node (lf 12618104422856248672278) (lf 14966636582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 107763145932836) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914795126800) (lf 963870381587218476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1827031) (lf 134155384815672) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 1062977062656868400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282175639) (lf 927848737299611694) (lf 12282175639) (lf 12282175639)) (node (lf 16912957596) (lf 9150593969139103825978) (lf 16912957596) (lf 16912957596)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 1062970471895367754) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 1080987068958376032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 182526178525196) (lf 1004413776973873164) (lf 182526178525196) (lf 182526178525196)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 8264843985735028801552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 1004411578487455764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 9932505108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 9150593950447406153752) (lf 129204361715851) (lf 129204361715851)) (node (lf 2040033) (lf 107764957872176) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515496) (lf 891806189405732906) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87970662154376) (lf 783715955829489692) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443138197) (lf 1008923970718318636) (lf 16443138197) (lf 16443138197)) (node (lf 1990887) (lf 14966898758) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 1098986069003108408) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 1116999922186387510) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295801989) (lf 860277697908342792) (lf 14295801989) (lf 14295801989)) (node (lf 1974505) (lf 7748515291257270468616) (lf 1974505) (lf 1974505)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 15100813465) (lf 8264925050528321617936) (lf 15100813465) (lf 15100813465)) (node (lf 1744981) (lf 105014366699556) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 111060607123476) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 138549404860483) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068262641749675245580) (lf 8043564128240474112028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 11945787440) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 1135014318951071772) (lf 46730922074131) (lf 46730922074131)) (node (lf 100617327796375) (lf 9150422825756193669166) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 1056865) (lf 108864805060676) (lf 1056865) (lf 1056865))) (node (node (lf 12550643867) (lf 1135014320964337722) (lf 12550643867) (lf 12550643867)) (node (lf 13356277897) (lf 14966390792) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234301610) (lf 738667307924226060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 1315106069256880132) (lf 8264843990133075312664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16443482325) (lf 1044940127917113380) (lf 16443482325) (lf 16443482325)) (node (lf 16980549875) (lf 8707628904894762926116) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771571798148) (lf 963859940119330832) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 9150666010240467468316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008927827197329564) (lf 108864469516344) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025499227619436) (lf 13556596784) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312389) (lf 123151745310764) (lf 10537312389) (lf 10537312389)) (node (lf 1414197357163462682) (lf 9150422830154240180278) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7449944167) (lf 1098993770618060882) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 111063962566726) (lf 3482023) (lf 3482023))) (node (node (lf 10537361557) (lf 981902379597906006) (lf 10537361557) (lf 10537361557)) (node (lf 1053962173398212802) (lf 1004396184787566604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 1044912086343614476) (lf 138554573168874) (lf 138554573168874)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3195253) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9150368770466037219352) (lf 11208532105) (lf 11208532105)) (node (lf 14430134423) (lf 105014769352746) (lf 14430134423) (lf 14430134423)) (node (lf 7986896951) (lf 129753378816036) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 1116992771199516716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1585337444088922144) (lf 13154902084) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345131228) (lf 107764085456946) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 12282159239) (lf 12282159239)) (node (lf 175925618933792) (lf 9150539936938691559502) (lf 175925618933792) (lf 175925618933792)) (node (lf 66528037642341) (lf 7231790284410349322248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 129756465823826) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 1117024662070427760) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 122610311593996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 115458116829196) (lf 16040911055) (lf 16040911055)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 927820693310373904) (lf 270365) (lf 270365)) (node (lf 133605361361107) (lf 9932890132) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 1053944578863022218) (lf 819740897712635932) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1117015867253227672) (lf 1564720) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710125199416) (lf 1062942977795948586) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 5570207763) (lf 5570207763)) (node (lf 16443023509) (lf 1080983764853276716) (lf 16443023509) (lf 16443023509)) (node (lf 1925315) (lf 1044943978019749958) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 1062960569982206008) (lf 1958079) (lf 1958079))) (node (node (lf 720660063086346376) (lf 927848738104918074) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 47834057990151) (lf 122604673695752) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 127552476479496) (lf 7315742795) (lf 7315742795)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 8855256889685120040976) (lf 303139) (lf 303139)) (node (lf 64327135043605) (lf 1004410480049553444) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 129752305074196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 1946296333) (lf 1946296333)) (node (lf 26941189349415) (lf 9150404801462079504412) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956382669815962) (lf 14966734898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 458800) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 107214597963820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 9150512897748741242926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15906709733) (lf 15570821224) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 990902981849858116) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 1008919577168183374) (lf 12550627467) (lf 12550627467)) (node (lf 1613961) (lf 122610311561224) (lf 1613961) (lf 1613961)) (node (lf 8389501035) (lf 8707601870102859120652) (lf 8389501035) (lf 8389501035)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 837753097467297816) (lf 1368103) (lf 1368103)) (node (lf 16443416725) (lf 1099000915631702052) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 1062939679261065252) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 1008895936393117712) (lf 3154239499) (lf 3154239499)) (node (lf 26941189365777) (lf 954858784151683116) (lf 26941189365777) (lf 26941189365777)) (node (lf 1135030266232471708) (lf 778296) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1711438235534524524) (lf 15570108464) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1237015) (lf 131948912074796) (lf 1237015) (lf 1237015)) (node (lf 12550758555) (lf 8855401025763917086774) (lf 12550758555) (lf 12550758555)) (node (lf 6912794663) (lf 129757339156588) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 134153707094086) (lf 3260681) (lf 3260681))) (node (node (lf 10805813397) (lf 1135024766928781398) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 1004400582834143244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 909804095509299212) (lf 7584211023) (lf 7584211023)) (lf 3440955))) (node (node (node (lf 1188963496839159812) (lf 3375481) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11141415048) (lf 8043600154838469885976) (lf 11141415048) (lf 11141415048)) (node (lf 14430150809) (lf 93464864161834) (lf 14430150809) (lf 14430150809)) (node (lf 16712130791) (lf 93469628776486) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175837705) (lf 963859940656201752) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 1080966172666970156) (lf 12282388627) (lf 12282388627)) (node (lf 15101304993) (lf 1004418178778546244) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 111062620389426) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098150) (lf 6272631650169745866760) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424537) (lf 16376365172) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 1135043458626453624) (lf 1319067) (lf 1319067)) (node (lf 1071978770998050958) (lf 1098983321835044876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 134149814779916) (lf 1974385) (lf 1974385)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 1269911) (lf 7822104113566684741648) (lf 1269911) (lf 1269911)) (node (lf 63227757764691) (lf 105013292957716) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 8707601874500905631764) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 15570600072) (lf 7822347312344609701912) (lf 15570600072) (lf 15570600072)) (node (lf 1761433) (lf 120959098241066) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 108862791794726) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1080971123154092056) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 1117005965339246636) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 1062972120760156228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 129754318340146) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 954870335600754742) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1614019) (lf 9150666044325327929434) (lf 1614019) (lf 1614019)) (node (lf 1908967) (lf 74770549178376) (lf 1908967) (lf 1908967)) (node (lf 3440925) (lf 1098999269451268178) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 270353) (lf 1080943082922672144) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 1044940126843371540) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 120956211626004) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 107212584542232) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 981870486713892892) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765696389844703002650) (lf 14765514800) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018101) (lf 120957688021034) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1117024657037197356) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 13556768842) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 16375513144) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 14430101703) (lf 1004410478170505224) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 666609714423037964) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 8855446040869469945872) (lf 1368227) (lf 1368227)) (node (lf 14295916693) (lf 12819136548) (lf 14295916693) (lf 14295916693)) (node (lf 68727329300565) (lf 1062970468271489044) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328842871013425166) (lf 8855274910680699322396) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510733455517) (lf 1044940128856637490) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 13153894448) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046451145187332) (lf 116561319460908) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 9150539919346505515054) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 16375513183) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 129755526299716) (lf 3195139) (lf 3195139))) (node (node (lf 10477894764999764770828) (lf 1135020368882270286) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7181295691) (lf 1099000913752653832) (lf 7181295691) (lf 7181295691)) (node (lf 8389500973) (lf 93467883945996) (lf 8389500973) (lf 8389500973)) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 12282355879) (lf 1008889885857513496) (lf 12282355879) (lf 12282355879)) (node (lf 9003002017000365523092) (lf 1004411579695415334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 11006312484) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 7583703085) (lf 1135002771930857516) (lf 7583703085) (lf 7583703085)) (node (lf 778319) (lf 127556167467064) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 127558113624112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 138551552344108) (lf 5838921751) (lf 5838921751)) (node (lf 2072763) (lf 8855419042361449857082) (lf 2072763) (lf 2072763)) (node (lf 16040911015) (lf 1099008064269221996) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 134153975529546) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 121506572181645) (lf 121506572181645)) (node (lf 182526178574404) (lf 891817738975625228) (lf 182526178574404) (lf 182526178574404)) (node (lf 110620845065368920025317422) (lf 107761535320076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 702640709660016656) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222141603906) (lf 882810540257738772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 9002776801278559600660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532266470469812234) (lf 9150539907251877609496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040021) (lf 1098983323848310826) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 801734195516145706) (lf 2039929) (lf 2039929))) (node (node (lf 79724123619464) (lf 89620667007004) (lf 79724123619464) (lf 79724123619464)) (node (lf 2007219) (lf 1080980466318344236) (lf 2007219) (lf 2007219)) (node (lf 1876163) (lf 1004413780866187334) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 945863679390810168) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 1004379691844468744) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 97865662087176) (lf 16712016101) (lf 16712016101)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 10805813393) (lf 7600842263873569800208) (lf 10805813393) (lf 10805813393)) (node (lf 8929188018558074372242) (lf 1099000914557960212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 8560172037099036901396) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 119859854393379) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416805) (lf 1134992876326191132) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733439131) (lf 134155384815664) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 127554758180906) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1116982328255512604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968695318) (lf 9150404811357684154414) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7047258149) (lf 1098989372571549770) (lf 7047258149) (lf 7047258149)) (node (lf 1056889) (lf 134155183489080) (lf 1056889) (lf 1056889))) (node (node (lf 85232590957988797898440714) (lf 1116994973108994106) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466157489704943750) (lf 1004413776705437704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 8559955859918876213260) (lf 16846250187) (lf 16846250187)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 1315075282931302404) (lf 6420169582758764707864) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 134704470319301) (lf 1004418176631062564) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 765702099828031524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971407) (lf 8855419025868775440412) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103322218653) (lf 1099000916571226162) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 1098986069003108400) (lf 2072701) (lf 2072701))) (node (node (lf 10537345173) (lf 119859854393388) (lf 10537345173) (lf 10537345173)) (node (lf 32439015923739) (lf 9150593962542034059310) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 1044950575089516626) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 1062970471492714564) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 1080980471888609364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99740291233317385788735498) (lf 1004392886252634124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 76969572433932) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 6715398552731947221016) (lf 15503646887) (lf 15503646887)) (node (lf 12618104422856248573974) (lf 1004418176765280294) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 108862657576996) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 89620398571544) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 981884780365135916) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 891820491177246788) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 1099005860212703280) (lf 16980549869) (lf 16980549869))) (node (node (lf 14429659287) (lf 954870335063883822) (lf 14429659287) (lf 14429659287)) (node (lf 1564859) (lf 9150666026733141884986) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 76974940848136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 1098999268914397258) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 9396019212) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 111060070252556) (lf 16175194287) (lf 16175194287)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 783705503087034384) (lf 1318945) (lf 1318945)) (node (lf 102158438020456222074355730) (lf 909832138022010900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 945837291111579668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 837765199679471754) (lf 9150666008041444212760) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843353) (lf 122608700391472) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515448) (lf 11408900138) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 1351829) (lf 1080981565829988396) (lf 1351829) (lf 1351829)) (node (lf 1892547) (lf 945864786217418822) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 13288128568) (lf 2023647) (lf 2023647))) (node (node (lf 10805780629) (lf 1135007172595253302) (lf 10805780629) (lf 10805780629)) (node (lf 1026937276495052932) (lf 1004392885984198664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040041) (lf 9002893888271801679880) (lf 2040041) (lf 2040041)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 64327135158341) (lf 860285396368900132) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 7748542319452104507412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 734170311808974864) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 8264925057125391384604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 1044932977064558640) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944596496389) (lf 95668450738220) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 7822347324439237607470) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 1802431) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 7748524331441874059332) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 954876383787122766) (lf 14698127515) (lf 14698127515)) (node (lf 1908935) (lf 945860934235734024) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 738667308461096972) (lf 1941613) (lf 1941613)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 9150287705672744402968) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832803989) (lf 1062954526426628132) (lf 14832803989) (lf 14832803989)) (node (lf 16443662549) (lf 90163711967268) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 819750793317302316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9298167940976811344028) (lf 122608834625592) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227619436) (lf 120959835652144) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14295474325) (lf 123158389325868) (lf 14295474325) (lf 14295474325)) (node (lf 1414197357163397146) (lf 9150512902146787754038) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7986815079) (lf 1099000918718709842) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 14765572166) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 1008923977362178134) (lf 10537361549) (lf 10537361549)) (node (lf 981897982089117834) (lf 105012756086796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1098955282677366796) (lf 138554371817700) (lf 138554371817700)) (lf 3277113))) (node (node (node (lf 1188959098322862084) (lf 3277173) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733541) (lf 6863008534118911098904) (lf 15637733541) (lf 15637733541)) (node (lf 14430036119) (lf 860285396771553322) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 134151425392676) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892968591) (lf 837759151089598488) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 1135007169977434156) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1585337444088922144) (lf 13154115652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 7453376416366379712562) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 14429642887) (lf 14429642887)) (node (lf 175930450837536) (lf 8265105231896812109908) (lf 175930450837536) (lf 175930450837536)) (node (lf 13282196226605860044900) (lf 81372987424776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 134154512400466) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 1135039058432458864) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 1044940126306500620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 14765096972) (lf 16040911023) (lf 16040911023)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3227987) (lf 1335435) (lf 1335435)) (node (lf 6509830173) (lf 954842291477250064) (lf 6509830173) (lf 6509830173)) (node (lf 120410819158163) (lf 14966489108) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 3473791) (lf 5033385995) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 837755296490553372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 778288) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1098971775351783466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 5570453523) (lf 5570453523)) (node (lf 134152365310100) (lf 1117012562409111596) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925283) (lf 1062958376529264710) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 14093533240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 860285394489851912) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 129751499767816) (lf 7315742763) (lf 7315742763)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 1531287650685304852) (lf 891817740586237988) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 66528306159701) (lf 134150351650836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3020038157) (lf 79167790276624) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 7822257242551085383708) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709890978005) (lf 945860937054306354) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 115454224302128) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980732527781374738436) (lf 102265520603180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 7896161322331974303790) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 15570108511) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 8560199085085080240196) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 1908873) (lf 1044940126038065160) (lf 1908873) (lf 1908873)) (node (lf 7584194661) (lf 91268860657676) (lf 7584194661) (lf 7584194661)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 56628540203047) (lf 927825091356885016) (lf 56628540203047) (lf 56628540203047)) (node (lf 134705007206597) (lf 765703202493775910) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 1098968476816900132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 1008913528579162128) (lf 5301723147) (lf 5301723147)) (node (lf 3288719377) (lf 963865983540641836) (lf 3288719377) (lf 3288719377)) (node (lf 1826911) (lf 1826872) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 15838576688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910035) (lf 131954482479148) (lf 1677910035) (lf 1677910035)) (node (lf 16845856939) (lf 9150566945342316298294) (lf 16845856939) (lf 16845856939)) (node (lf 16040927463) (lf 134155184103540) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 115462277578826) (lf 3293449) (lf 3293449))) (node (node (lf 10805813389) (lf 1008926174237950042) (lf 10805813389) (lf 10805813389)) (node (lf 7315480645) (lf 105012756152332) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 9395699724) (lf 7584210991) (lf 7584210991)) (lf 3506491))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (node (lf 15570616484) (lf 8264961083723387158552) (lf 15570616484) (lf 15570616484)) (node (lf 1843415) (lf 882810541734133802) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 8707628905994274553894) (lf 16712130775) (lf 16712130775))) (node (node (lf 82208726765350394861289480) (lf 963877532842246168) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308953267) (lf 1116994970222805036) (lf 16308953267) (lf 16308953267)) (node (lf 1153045214564941984) (lf 120959433957444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 8560199075189475590194) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 1135014320159031342) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 9150666041026793046100) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 90169080578056) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490073) (lf 129757942218856) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 5756068777307456864272) (lf 1319063) (lf 1319063)) (node (lf 1071978770998018190) (lf 1099000914021089292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 990907376138338316) (lf 62129856946281) (lf 62129856946281)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p30115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c837506b89d641aa843c22b20c91d4627587509adb0e1c6b6503f870e40fa822c249208940f61c6903ca10b08a427b4fdd8e6a3f7280fc5a1203d40061c59000a0070e2c801500b8c6e402a7f5c38b1fd53fd61c58ff49fa30e047e84fbd80963ef27f4c4eb1fd13e4e2648f9285a70dcc16942d986e60b62200c4ef08010a5e12482968537092414d429984920a6225ac4eb09690e5e1c3839687bb0e2c1ee43d787160f5a1eac38b07a90fee27783fa87f313bc1fc43ff89de0ffa19dc37106750cfe1b8833e86830dc41a0442b871a10aa1b1c36f06c509ce1238272853b092414e4433871a10ca216c38d085911e6276847886730dc419c433d86e20cf2184c24b06110a7e124829e875f0e241d743d987160f621edc38b07b510c61c68430897b13ac25e44b989d612e225bc4eb096d12ee27584ba9e3b0e2c78e44ff89d213fa834c38920d140e61c69038a0570924815419586e20652232c04f08c9420e0c3908190861df6440877c8f1f1e3c0fd507f80760e42417c849105d1f4e44087d2a0fb03ac83dc233022541e6325907787221fdc43c507582363b92839c77510f141c62b585630d5941be2a38396a0db172c2e68524a0d706fc3a8506980da15b41d7506781e603bc013439186fe0e42832c4e10e6a13d2831c735027241347fd9060885f0e342175061843a068c0e5505f88763d2a82ec72d09ca4154202883110662264447883f105613d40f8846ca0b71cb48269059843e212c0e5878b8fde1e2a82bc22b209141560d686bd080a129a27cc4e109f1414e2f585e90a4941461b8816d0671413e421887f910221fa826c4e1043e13d27c3ce491ea210e47c34ee586fe00ec0a1901d072110be31b842e985f30bc6ab84391a1538767678e1d08723b92217c12d085d412e39c8fd7206e1492824c4e10e6a13d4823cfdf06f141161c585b30a49410e0fe820703391ed63f087b4a0830814107819ca07f01441cb503d824e10c281dc4ed09d2127281cc4eb09da10aa81bc56b0ace1c7a17bc24305ed40d6116819ca0670e34093842e9faf1ce47eb5031871a10ba817c55900b615ec03c885d0ebf20f43af502d81b20b1a815c5b301660a7216bc37305ad40a6296857aa04f0b4c700c5f70be614926f8cdf11bd20f7c70050258a5a0e42811c245067a09ca810c3e11e9d407e12080a1051d1fde41e87f69f73047401c843b1f723ecc0a14775907a1dd280ec7f90eef1f843bb501b8a7a158c7fc50198bbe0b8c06c82c4a02f1ca41bb44f789c21cc427b50158f5e1e62809cff90e6e1c7a808c38909de13b41d7500f846e3fda806c0a105191f1e44387c6822b17142e08b24821f0454100810ea01704b421950098eb61fca803c0310056379a802c38900d203dc1d74ea38482090c751500381520f5a800c1b703660f5a7ffc4ed02e6009c0d882148f7b22643de4ffd89c213dc0e48ffb90821e164478784900f201c4074ff98d821afc2924ff781d6044a06ac5ab0bf50346068800f01a93fd605483d89fe73b7c1ef8ed49ecb37bc7a38fed1e7137be6f783e107be37ea6f7cf6507ca37ba7f8c5af07b20f5400f86c50a4936666c98d9f07be36627f7c1a509513fb61f183df1bcd0ff627780f707f93fae05483da9fd31b1420e84b89fcf364c6cf83e51add3f966fb8f7b07ca3d0a7f1c53d1fc3169c2e94fdf8fd6211e42488469fbb08ac1bd4fdb808e3ea40134fd98d7a06b41aa4fd78bd21c7a7eac43d023605127e9c52f04a93f462ae805f07493f3e1298fcd80ee3f2e3cd875b91121d6a30ac5ef0c293f2611e879904a93f1e0f580d29f8b20a444c87789f871d143f84fc18de6175212bc23d006a0acc12b4fbf8196074c0ed821490c321ec430474d8e9a21dc32641958d1605e419e418f832a063c10a4fbd8a4214341cb4fbb887604740a24fb98a72095a7dbc21f1f6b07ec27a878d113220fa7d9c79f0ee721943b94fb18d3e1a9438f4faf8efe21244414fad8bda18527d5c1610ce20cc434d87d1113221f23a8c6c309711aae05380ca8d471a8c355871e8c330e2c3a846138c261c2430c47518b6602cc1ec47498a561d6c3af87490ea221d442e864b0a0a15ea7d4c123024208527d3c7c7110e21ca1fec5f907f90b561b982d49f4b05b40ce486789de0ff23d6c3171c291d4e3a987ac900720f440148079132219a3fdc887100d1d163a287fa9f471fec443885688cb0e1c23247af910e1eba7d0c16f042920863a688209f3f15641d14f9d8af621663a488588f971d343e547fd8e921ff23d3c7a711121f227cdc8890f4d11962a58465072d0b461b982d08f4b221c3d247b190f61ec27ccc55b0af51da642285d990da1da20b9c17302ee009a2eac5d90a1617527cbc17502e2009a7cac16b02d2009a7c9c6c3036e12e23abc0d905be04123aac6150a7a185a043c5df0e62138c06c822909ee20fc42287570eaa20c43b4886b0952040c1f1860a80ff01fc04380269f2302ec07f4f8f9cba37041598e9c9cbb0abc15682a11b9936d66da8e5d0556393a78ec1b3036e0f6a789cf131e3a0f947854f1387c60f847894253847a094a7c6cf8d12f60b7c4714f8d85c20bac4634da580ce01ac10a4d7385c20bac51c4d6d80960e5a6b5cd6d1ad600ac0178da49ad735b46b980351ad535b60168033007235b27c5c22b06ed) (ReplayFast.packedGroup 6 0x46463969081844a42025b3c6b50d662d9a8c7c00d002e034a0dac36f036a08521d5c0f50bda0eaa8c6c7050d8e1b2c3aa8524a31717e407b83fea2c3059c8b051898516434a8c3c1dd1f511eee05387b78b520a6a15cc5df05160ae43db87bb0f7a1fa416281f32169461614d80ab014e0442857c22b215d460e35e81ad0fb20d5a8c0c28b05721edc3dd87bd0fd20b1437d83788ed31da4081517f81e609c416b5137a26e040a8bec22922f744040825179807e032a7dac4e102c63ed28bbc05904c9458e2fc9162a2eb0b441058340a2e716c414e51718d661b6a8b7c2e30c1545768ae81caa2db05c419c516b87ea20544225169844a459e27c90250db1409e3939026a2cb419c16b44b7871a0e2c25b516381ee0b5a8b0c679065d457e1fe902b211d20663c68818a2bb1e243ef515b9bee0ab4738515990b221328aac26705a60b4438a9154a2af099c16b915584160cfa847c0f7211d1ece00587b2a2a715ec42c87f2a2a301c48a7c25d229b15c4142514b8122044a86fc16321bd4476118911ca293012c83751478412044a8a2cff31d8d424e84983f487570eac1ff5143906621028a0c379227f07343c487eaa27b036c0815103a2060e4289dc73f21e13ffe414883f09f106ce0648ffe836306c40d98026a273097414251378bb21e42408c833102144d61e29133901e0fd2341c6830e3d44c61e2912f8bca0fd2318c6310e3d44b62f282c4a25715ec894c8590f35449e76583e11dad44963948378a127424c08151238bb22114832512181b20b7c081511f83461ad41ab511d8e7e13fa88dc5a9053144661568dc69f4313b47d051178e5244561bc86db222721943f25111844e0b9405f90b2a21f16dc86c510d85160d5a863c73b218d420627c90810315442e16882d70be60a72884c0710225441e0d19105839a1e144209064a2071e8c3fc51018ed213e287fc7bd0ec543f6046823321da43ee105819ca1f31af41e284a8a1ef0ddc84c818aa1eb3e5c19f50f38d9a12f2878c5950c2d43be04890d6a1db0234119810aa1d705b419e50a98bba42a2874cdb91b8e0a846e850e785be036485950e5808e0332859c3792166040a183c6c7060d438e0748112860f06e41838362a1c3024480750df8f0a1e3a3c5c78b112943762ca8fd4a1b7024408750d98b2a184a86bc0ed022543561598dc6a1a706b435e8356a1a306b425450cf82da0cfa866c08f20f5432e14d8362a04f409c27c50c982c6062a863c231099e13fa862c1b70975430e2ee83f4821b082408650c18d6612a284dd09b0c1542fe1d383faa17b04e40e550bb86ae0a2416a50b9843a42d285bc7eb108e13e285ac73306f142ce3b587eaa16303ac16a50af8e6a0de2856c1a5039942ae0759090a153036c1fa50a790d61832852c1a30399428e05480d29ff707347fd84f8a1431b0c25d509f8dee0de2438c7ed10e1427611b84fea13721bc27c50998efe1faa84bc1a50d66425620284a690df211c4375093901e1d8a848c5ef05a9423e2fc82d4a11b1794163508b8eee1e5282ec8210fe9415635984a6a097219442a50278db640964328840a0431fac4239086a0371fdc3c947b58f6a1e52031c3af0781018603080630429403600587929ffb07ec429476d817a1704392821b0206182c3b688709fe317b41ff4fef8a6e41e27ebc6b310d93f562f686169fa71c9c27c4e13886e384a7e7c6ab019603bc1684fbf8bde0b4a7dcc6d90a621b6a7dbc24720953eae29b8fc89f3f011c7df4f9189c23eda450c66f20b9227e1b99026913b087c7fe489b805e3f3a27ac72d09e922661a38faa912f086c7c8488f89c64152446c3e3204122260189024910f1b047eb4881848e406a43dc23d1f7121de2d0900c90db138c7f7484987023e7a41ec23d1fa520e61c58ff08fdf00ec7ea42f384860bca127c23d049d0a3e120828e851b090414643cf87060f3a3abc2270ead0e7e1c0839e874b0e041d24265847e0992130c23f04c1098e11f826284ab08f412a4251847a094217cc24305f10bd612182f488270e1420943a187020e821d1c3810745103e1c2840e882f0e1420b4411870a1042252c4e3094912a627184a887eb139c1fa44a389c6128a3c6c7ef0f191fb63f787ec8fab1fbc3ea476d8fde1db20fdc84903f51e264248788902f212440b47e1909220e23b5c8490ed51dfe424877e8f471f843d147618fc21d823e7c7e10f9d002e41e800a904720f4411486b90da21aa40ac86d10291f0643687c08f7721b43dd48279102209a416c88110592196447888c9067223c419480d911e20323edc88f0fb51ee644787b8909f2264427474f91321d3a418c899106120a644c8828901f226440747d991321f623e8c8990fa1218e43288768faf21943eb41af90f606ba404c87b1011179e44485e68f2f221c3cb4743910e1d0a40dc88710351c0e44f870290ab226c381485391421c0a428c89d0e05213e44b87028bcf218c2f3450790a2141a426c84f0a0d1e5e42685068f2b2154283479390a6141a0fdc79503f51e463c981fa8f1b1e5c0fd47818f2207ea3a7c78d03f506be3c081ae80171d3c005474b8e96002a3a3c74700151d0e3a1800aa113013c23083968957138c25544a789c6129a236c4e508d911be272846e87e7139c1f943f789ce0fda20ac385082913ce27084f2a0df)) (q (ReplayFast.packedGroup 6 0x2e6e01e823d0ab20dfc12a8fab0f421e6c3fb8859072247a42bc863f0b721e5a022d23106de0dc40228c33198e2e6c00c8065061218b46848d23178a316c6b3803119152e6e6638b9b18e92f0602d818100f12e6e1b7837106e609cc28a8309024a48249188c29173630fc68b8bc1182530a662b8d5118522f0601e883d0872440a5cdc36f06e20dcc1398515061200742a98513188e0dfc11e803d107a1e643d0879b19061d143fb885907be0e442bc8bc10b720f645cd879707de101c1cf4cc7a46232c465a8c37199200f441e85590f3621642bc8605192131d6684830f196130ce6b2830f198d01160228d3c8727144c2a98ff507de0e8a022c37106e648fc6199243072634245d28d0500ca32546688273055e181428485130a2a09443cc879d0f361f1c43088590aee1a3c63a8435088a117467d8c0f0c4a047c01c8045068e0bda63acd050cce1b3c63a85c90b3e31fa1c9c3931a8531d61b7837305310e4e01e924307be2f0414f83930b32167c91d8c750c0a48e4129439387be2f041c9861b0c4a2e6a5e0c03d248649045e04b9b853e00f41b88373248e2e6c5db82a904a61e843fb839107ca10d45dd90931719491e01e924306e20dcc03282730a2648ec129879b10b215e43028ca307ca329c90e8bd6a48b2e7c6494393807a0dfc921824307261e52921d23106e20dcc2a9855904e601945d452418e260dbc38e837106e648ec28985b504e6005c14b523b86de0dcc15782a9053231d2619d23f24620dc41b98c3b172a30fc62d8c5700ca156461a82730c0a14542bc885718660f7c6214c3386fe090c14f8c330b3e48ec3cb4d11a462344291fc071247b48c41e0523b8c4a31341b8837307ca31445e6844b212712b4054843107b6006465cc51304e5320e01883e507be320a645c3e507be20f4641c55900b61e643d0879b0e8a1d7c42c884900f201dc2bc822101b618142ff9092853f0dbc1b985b301660a7a5e0c2530f36326c42c8b9f8c0a15e21c9c7a3107900a6635923106de0dc41b980290a12149c285850d0a9e15042a5854704e6014c00b801900ca0a7c1848b9f07262f046918d65199a316c6b38c8f07021564121802f0b3e0aa412987990e8a1e5c1d2862508d231de8188d5497830dbc1b8830906e60a7c5e08cb5186e331c63b8cc90702156411e802f0b3e0aa412987990e8a1e5c1d2861d19712f066888d3d0702187c121836f06e60a7c2ac923b0e8a1e5c5e0884919160fbc2ce83d9190548ee3cc8c471a5b00bc41e4bc18ab20e043a28797109216842cf83ef07b234b25cfcbc517822ea45df8b9517362e7c2cf83810ab208f4154861f0f2e1e641285239a25215e291bc59f0f2d48d60088396a4671bc433351f18a5e44ac41e4087835a1af40434d378a72095204ccfcb00f100a6635809900512fae7e5825297a7139c07281fa940b0d14502409988a634da022c11b23e100a6918836f0e3a08441b88373207e0e5c006800f002200a40278045009609cc28985150aa6161c14f809907fe0f625d6c8230f4102661b7837106122f4c5d683830132306c5d88d11188e016c1b78371061208f45f587450e860e9408e811b197311a48188cbe97d71d643cc8077017e47425d6cc171a1a320c5d68c4319720e0412082a7012e016c08d923323a12f4e5fb8bc917ce2f6c5f58b8d179a2f4c1c082430236016c050883d2467002c3d0523186e20dcc917c56d00da09ca916c039030247c2915c5132453005c13952278b4e3faa912c0170199488e0f280cca4431504844521f8ab20e7a90ec4ad1fd5486e0f5836ca433152c8f1521783d60dbc90ac6f106d9484e21e8390a417152c905521188a641ba907c79f10c61922906c62b0ccd482e22f8d6ca4130dbc1b89207825a18dc18452058b4e173a901c3190d5948061b7837323e547fe0c0902ea3fb0dc48fdc34315e947e61b78373223547de30f811b23ee0bdc3e687c70eea21cc0a183490c9547de1a2834320e7050c839864aa3eb151c8f151f3814e0a5a8f8c1431f6620f28f7c55923db016c1d251eb8072050c7d98254a3d3156481451e788e240ca8f2c54b08b2478e0228396a3c3187c32551df8c5640f28b7c5df22dd477635a884ea3b71f443f151d98e66089c17590b2a3af092412382d2a3ab10141e28f688c6b1cf42c986108c6318d431851d38d6a1b6a8e8c039049d021e1718086a39f02f410d81cca39b1cfc84e51cb8ca6197c700512f81ca44ba283c8210a0d472638387150c21471e337816308dd459e393821f22cd45ae11480db22d613e28e2c02f0a72470e03c91c19f9609528dfc571078146f60e086cd097146ee3939166a373039c0748026a36f068c35a8354a36b0f147b0513d845244f28d9c67902ce0cc28d8c163235f19bc23651ad8fb621528d5c53b072146a6421884510fe21ac34d87010c0d1f5627c91a10faa212a8d3cf97004e0bf419e4fdb814e09247ed519b814e034a08ad19b022a2c828d2c21f034a3fea6f8c3471be1468e57991a1868e05843388330a33f467c6e782af1b6d467e15982b11cad46766f182ad1cd5466e08a85c7171546662e186dca32f05e423c50278d66409a7b6c22503153cf633786969be305848c8488d9be2223479e83e51ed904ae0958129042946562e285c11655464e53685c114d12a662e385c51531) (ReplayFast.packedGroup 6 0x2ec412a4bb783ca034a5d8c7a10fee1d7c1b883730ac609cc0298bb100f209e45db4bb184f22ec45dbc31b17892ec60be837106e6158c139801900a6003418d8077072203f421a8bfd03ca056a5d1c24f00ea0c6c684424f80ea336c1b883730ac609cc029827904ee2e8c61d8ba5192a303c017818100f21d6c3cd824f054233ec63f4ba386e20dcc13c856304e60064029827724622e8c60d803d0a7609543d087f7072210d421c8bbf176206045db8bba977f0dbc1b89209061218b46aa4bb1807a14ec12a87a10ebe2ec421c843518ea2ede5db8b91863e14fc5c84bb19a36322c5dd4ba384f209dc9188c3f172a300462d8031030214fc645875d0ee60a7c0a18435087231446268b918d5218ac919429f8236047461b9209189901d666d837106e6158c139801700a6003413c827724620a7c03a8537172230fc5ca8c010062060421e8c8b20120e425c8cba31722060460d4ba38a6e00f412a87a10ebe01e45c8cb91087a2e8a03acc3b174a32546078539005e060412a87a10ebe01d407d80fd019e2f8a14fc37106e6158c139801700a6003413c8277053e30ec5d28c950a7200bc12a87a10ebe33fc03b80fb01fa2f8c0f380cc853f0dc41b9856304e6006400b8053001a09e413b8537053e2ec421a8c511776329c01e8255238a1e840be875f02b601dc07e81e517e52ec629b8ba300620e445cd87f901f61e8c9118255186a03f45e64ba38a6e30a45ca429f86e20dcc2b182730032005c029800d04f209dc14f8ba303ce034a5cdc03117352e8e29b885f186a2e545e6803101fa2e6e1c8900900ed217e29b8c28853f10d40f4815b02fa311c8e28bb0808b00a4635829f00891ed63a688008c7f16843da901e8727068c82d429f853e32e413a9231072633bc5d2863f10ba1d7c64a8cd1177e00b418b8c0e8c7f48c4677855919a232e42bd869318a90e4e918837106e60e4c42f803104b218fc66a8b9b00b601dc07d80cf01a2005c054827319b2142428983df19d20dac2eb463fa4620e4c42f825900620dfc67d836f06e20dcc5d18bbf1902090431f807900fa014c07d80fd04e62f9c28a8553019e0c6400e80a91a460c246868693196a16848148bf78c3e456231fc1810c7d2efe386871900b6322c03b920305ca0d248fe4ba3806232646458181062e301a5cdccd519262f7c02d8b9a90bf0c6413a8bc517462efc13a9243205221743fb8391087a217a5dfc2750076217e18b8b9087271d8442f8275072600c401d924317220c745d19028872733ec13a923104b60c643b087f907220e4c691843d0c7f0c5c60943938ec21fe41c88393086a217c3ac874506fe15648f485790d262e8c2fe8c8f195a016c1208605074a2efc2348bf70ba61684050851b0f2e1d0c203811718ed0e4e42f837f19d6335463d83930ab247a412085790c7e17f43ca8c898b32174a5fbc55923d215e434985fd1fc234ba5dfcd671f56347a1c9cce919aa1564922429f9972340c14f8c8904ea2efc018839304ea339c5fb92311a3a2efc02d807700f203ec0c080d103ca309a1e4c5130bad0e4e13a829f1912339c6b18bf7048248c468e8bbf00b600c41bf837106e61d643b087f907220e4c139801701a607ac6ac4393886a1d1428a855307260e8c1d28d2b078e0f2423487970e86101c08b90311a9d2fde6548bbf041a0844101837117ee042c15180fd14320d0c50083170339358e6548bbf041a0844101804d0092309c0ce8bf70216060415180fd14010a7e14f8d2b23f20f7c6b14cfb86de0dc41b9829924560a5a65cccb91a0614dc18c8d64997314b42958c5586323422022c029008a3154297852d18753156681853b18a901160228d3c97531c743868616808b31ac0148c47008a1c3438c8cfb0d1e1ab42a2865b197200f412a8c330f3621645d48071050d2ea6918837106e6490c5d4857700ca17f4139923d8a26173a67dcc6b0052311c0228cfb247e0dfc01e82550f421e6c3fb8859247a222421a843d24620dc41b992410aa615641398c131a3600340298019238a05f40f4815aa48340a43498cdaa47b0114623803d04aa1e6c42c837106e6490c91e806504e61424289923b0af148fe014923f04a247e463f82a1192948fe3cd885918d648c40148cef0ab215ec3498cd0a47717f42e94cfb98d600a4623804519f610d491d8c29807a30a291dc0291a1215143318cb998d648c40148cef0ab232e43cd88590af217f42ea4cb986e20dcc12a802f174a175c0328cb899f700a46238cfb10be1e8c12a803d0072342418d8c0e99f731ac014923119f633bc2ac857918d600a40228d09247317f43778d178a8a199c28d85ce99f731ac0148c47008a48c401e82550f421fdc1c892391a4633ec18d8c1299f7151421c8d171a3618ac67d52398ab215e46358029008a17f41b88373050e019413991298a12144c2e9509386de0dc40928308a0eb058c79e8faf9f5e061a7d5c69323d1354618d8c5a9a87169c7fa4d118a8a33ee3768666999312b42154cc7887a41d2619c03d18660952645c05b00f12e8e5e28693174531d601c818123852e6e07e8076808b01145cd8d03187634149188cef0ab2325466882af0c0a1a4c12891290aed2e6e0228d111a7a2e6c62b803d19d209543498c338f3621648f44b9b9a7a2e6c62345bd8b7a1e5a614d10304a9))) (q (q (ReplayFast.packedGroup 6 0x35761f28d4b1821354e1f28c109a1f112c6704ccb991a32e46b483e519f1323665c8d41185632342968d691a0d32366a08cb91856357c6a98d5b191a31c427584ef07aa16646b48d07006e332c3f88391086e343c6ae4ccb8482332a6b4c45b1a9531c627684ef0ab615646384ccb870a1e5c312861d19960c546b45215806a14bc1568252a3fb153c81f4a4589da13ac5224d0fa38635a267fc405163932e68fe8cb919fe343a8fecd0f08ae32e2522ca41148a10145214d218a5e094a638cd2120d231c28e1c1e909d213ac2318d50a0df16a414e4cd5889a3352620c55b0ab230c6618906918814086115873520420dea22fc4e909d6117c8924cb99a1e3064837845319720f8c615506f87c23042687d06f1849300e27684ef0ab615646019069182931a627684ef0ab6156463490691a1d206640c83f4a2fb036c8be519789da13bc2ad855922b331948348cf09a4b13b42778c7320d23492837d06f1a52116c8ac506f9a52465c8ac804f809e41ba8cbc3e31ab945661f08d00a28316a42e8512d90fe2142893c4e909d61bb426c51258de2134a88ac05f0aba0e8a853c42d2072006428a9010a127413c34d5077905a1e0282dc457207540f60b182250e4e407e84184f89fc301643a14fab89d213ac0f584d49ba7143491a474d8e9a1fd21e4c5090791339627484eb19c9359e37684e909d6118c2694d658a8e42226b1c6f309b1357e27684eb09de0f5c1ea801d0a3610ca6adc4eb09de356605985b307b9354637884d69a9f1bc426c4d4b89d613bc1eb83d5001e142c1cb4d2f81be038c3a14d2b90fe1a6a691c8650dad347e27684eb17e9347619e833f05fe346e13785249a1b03948964cff89d613a40f484d499eb1c6c385861690df1cc4842886f0c1933be85387e899d32fac03e4bf989da13ac30d861d17e2049c219485b90c6216a5e7cbcf17f1339637684d299ab13b42758cd499c318ac81c4cd5824e10b25fac38d20152f3e66a852d17ea1fe43f987a310b232d45f0869317fe0c6412a8bce99b32fa48348bd099ab00f401d8bcf062e2f2a5facbf5197210d422b839100762f2a666c4eb09de330e2d383d4997313a427586f309a532d629684ed09de47a45f490691f322f4264cc7290d664452643d1271ba5188e31186b505f131de82784f898ab091c122827e989b138432284f5209e1a5a086c1fd021930fe02f8262985b0eec1434c278d8612d2611c5a90bad30862d485d2982f169c1ec4c138b660f6a605c4d3036e1372604c4d309ba30160db84bc97cf156c02c826297bf16e42bc4bdb8ab2016c1d14bc98ab215ea5d8c68b232d2e4600e80d28b9312b481e426184c217246238b91174714ec62a4b918a7600f421a91028c0721f434d4261988e0a7c13080288b93311c14f80290b9209866588be3181e480401c811b18fe180c5d18260971b007406748618a72187c12a82f70f4f1f1c3cc426190c21e6412a85030a020bdc3d3826090c31e943e38bb08c070a7c6588029064633422e4cc47053e00a401e853b0b922f6c5e4811b0c062f7a3ced1250e9e1f8a301c32304aa1e643d287c705ee1414132805900be2e341dc8be68b930dbc64085c9181210f46618c99199917266408c050b9200a41b7837106e6180c21c843d0f3a357c6ac8d4b0a7e18ac354866706d61bbc6728d5b06460aa45748a9d15ea2b5c1a7821d0e5e0af48a0479d8a7600f412a87990f8e0c7c014825d0de209fc21e8439023600a429f8b91187e338433383230c360bda301cc271846485c61680290f3a15741db8c128b931724301479d8a7600f41bf8029047e187c21b825518421e643cb85990b42487460b46038052156c29d803d18160c8c12a87990f4a313413045c98a7600f421e82550f321e942e481eb0052156c672832318ee09822e4c0290a7600f412a879d10c20dbc1b8836d0d9e321c37886ef19ca356c19182a90b3e17245748a9d0c0a180c1a78c8f843a4502643c36f06da1b3c6af86f31ace0aa42cf85c90c0a32b2602d20106de301421e8c87191e32660f59214990314ec6144c7b8a7600f41294c77857a329a62dcbd310a5315e9008c7e98a3169c2eb4c4d857a301a621c72f0d2e0dec600c7ed11091f3e17c87958f9e1e525fec72f06f52fce83b864c979b142c28d86668ea71d4c3fc4bb184c2208e28282f6853f2ec4185829f061e316a14fcbb124120c2c626861d17fa2f3461d8437053e424c600836f104619343678c42904700ec21b9076853f146c286829f18ae2fcc628429f90460a7c63b4823904631de1868c009047146c9048c4d086e187441188790c9a1b3c63b48238c3a208a63bc36f1887486c62848238872208c20a849f07be3fac6214c6b83023b925fecbb117fa14dc1858c3a97fb2ec4187830b18b52ec65fe853b0a722ec262ac03d04a930fe21c86a91aa930de00b80ce986b004400e80cc983701648e14bfd99ea00f4186920906de2ff46108bc9061e30b421b861d04aa1e7c431864d0d9e0db40f58c2297fb33d401e920904aa1e843fb9213185210e41878d5497e71bcc2eb4bc5868a0d245374bbf886e33825ddc6930c952ec61878d0897470af464a4b958ab215e2127c62b206101d61a18a18808b0d0c56b402998d600a4022827704f201d41278ba3176200f40188b94976309dc6a88c9d0a76) (ReplayFast.packedGroup 6 0xf34685843b19fa0e34805831e879b30f401c852f17d210d4098805700a613a427684eb09de10f4617842d2072045c00e861b0a360f746988c330d1e12741e68093178d0f36297823d0702016c12a87990e8a1d0c3cb83cd17b530f65f485711882318461e843d18b9318621a813118c631846324c63886a04c421e8c7318c309d42374c4198822fa421a805719c233f46278c6f0a5a00ec13a8c2b99c604c45dc9041185531065f4843500ae10e421d8c3d18ca342c6808275186330c42948ce51a0d30c65d3802d026241046698c2ba0760604347902e97d3015c5f4854f086a143481c854b18563eac1de8c3097d310d48f1843500ae13b42758be91a7635b46189235085930c66188bb90876117c5e34c31826235ac625852f186247046454c318a5e10d4029817d04aa1e6c42c8c410af530ae6b0843b1a9930666968bdb17f7200c3d04bed805a2f025f4c435207d11be38584e909da1c5c82086ad0939015e6308c3100ae14b460180510a4e0e5c02b852b1a4a14b4615405798322fb42b88c611862118c633805718c60e1c6348d2517f610d42b88c611862118c2378c1917da00b40a1877510f2192c3498be898d3318c22c805698c7300c02b843518322fb42b88c611862118c6318c6783022fa2631c46f1dc9015e68a857118c230c4231813118322fb409f8153070a318c02b805118cd015e6308c310ae2118c02b8d250a9a318c09f8153070a30645f68131072e319e60188890fe6216463390412075319e029868f2051318e09f81530872318a02bc13f02a615c46308c3108c610ec09f805702a504fe27684eb214d015e1c48bfb0ae23184618846308de30645f6802d09be0e14633868f0d2240ec0be83b1180622243f887f910361ddc3b08413082a04fc0d2805698cf30645f680530af621743fb888918c70ec46014c3189da13bc6184c61983215c4126828698831a3c81d4c2b88b2300e27684ef22b111be08e811b1806054c31b846e984b14bc916800718e930661dc8d14980713b42758117023a10cc0a94bff83ca43925fdc4ed09d6187430f8153201611ba5fcc36b01a12f863f8839097ab0c6c60f474985aa09ca237c4ed09de1d2202bc07d00f2086c02b805520ee11ba5e7c03b07221fc43e3811b05ee46847724b9f83ce13523a4ccb720d23182029c55b0ab22fa42808bff1a3e300c5f6805302a62fec08e843918d5054e27684ef18de41a468c405380a62f3c5ff40538ab615645f48c0317da2ffc68f85010aa615c46928749191a118c60f8be117aa2e7c0a9802f02fa09545fc87a10f3e31c43af88632292014c6319197086e34623a4c55b0ab22fa469286930e161c5c2b886ad18062fb427484ed026200b40c09041093a10d462080070e9201e2601cbff1a3e156c2ac8be90a0214141dc8d19184a300c60c8c2b18ce349434983bd20f2465a633cbff1a3e15641dc8d19184a300c6158c190a020ef48cb910318321404189825517a9318e2808505177530ae2ac855b086a10e421d919724323492612c199173d306601d83bd232d2ffe2ad855917d22ffc6018c2b18ce306401c802d17aa09d45d54c198ab615645f48bff180630ac6338c2517aa09d45ff8c030ab2156c5f48c2b196e046c5f68c19188306042ac855b0a02141421a8c6b0286465c3ba845910f22eec6924c1997fe30945ea8c190e161c5c2b89203207530ae2ad85010aa613b427584ef20d240441dc8c6117320ec400c811b0302465c7728439086a10b46374c2597fe300c2ad855917d214042a984ed09de09543d0875f184a41a41dc8b990302014a612c5591a293066049904097ff15c40988b7b173e06641434053a022014c03c4bed89da13bc5d5906917312e7e2ad85590ae204c46468be117da2e7c6388bf98ab22fe45fdd197076234525fcc4eb09de0f7c8018c6897db15c40988b7b17aa156c2ac8be90a02141438584e909da1c5c69286ad0d26127421a845b232e00f483c4be989da13bc66b906918c52f9611e87cf0f2e000c7e44be189da13bc66c4bdd8f4a1d625ecc51b0a1a175a5eac4ed09de31025e8c0a705352f3e18a8c1e97971d844024b9f983e359c69d4b8f88ca307a42dc4eb09de02a41ee446396f6118c61284e909d613bc8018c1910b630ac0f584d508a60f7c608485b83d62e3a2bbc64b10b615da5c7c4e909d6358a5bdcc2508c6079c27484eb09aa115c6124463984a32345e58d41179e2fec2948cd517e20e14107870b0e2e2f84231833f17a208fc2ad91c30d5a2ffc5bd869317f22fa45c7846117ca32d442b87971aba16745ea8d5b17d92e3e8e18bff19aa2fc45c78b5b06460c445ee4b8f886e0ec45f24b7b87322f846a0846317a2156c11f8bcf17f614a466a8bf1070a1c2c38b86ad17fe1a4c5fc845720b605f40cc8d530af6352c42b8bed0b3a1e5a522c19920b5118e27784ed20d22fa45e78bfb1a821c6c385861104ea2f6430285590a5233545f88385042608145c7810b00b62e7c42b8745074a118c6ae845717aa29146ad82e517da16744ac879688c733545f884eb0c3a2ffc205840708c62dea5e7cbcf1aca2f926aec2410a5248da6a9cbfb17ca2e3c5f48529006240ba666c18721320dda612c3171849332e2228ce09973047c31287ce991b32e46668cb9191a332c6af8d5d08a6354a6afcccb1849)) (q (ReplayFast.packedGroup 6 0x2b8c2fc8b0501b6139c113809314d2257401f80710b2202dc29385db019e029c83b810104ba099c3b3876315e61f4c407816106860cc41fa874f065a3c8c75285570cea16741a78be4a4bf289c16f8ae3012629a401f80cf20ee099c792834315e5496e50b8093007e1644067925b20ed4976049859124b7492492cca1704ce493481f834722423a2292bd0fd24ab093490c4c3f8aba30fa926c2eb143107c610e901683df029c75841d1906232da0e7c359063d06360e781ef03a106260c681f1031149060fa81caa46341a480282d0a1fb493404890fd2462096c6de8a37059a164413f5231a1fa49349208591246209fa929c2a51ca149060488275146e00fc920803f1a9e0b4287bc72f02c243da928c72f21ed37966f282b11e61493e79282a51d4949362c8924b84b60a1a51bc2e7146d492679286051e4548ce1b280d29b7b48cc6de50f7844643da923c05f1871491605480cea4870b94524524181de033a91fce75056236e291bc405079948c62859230a46b07041b14e558096034a6dece55054636f283bc0ef20ed35f61528d7ca4670ac41528db2a46339d491682b1059a2f446dc518d8e5e088c8c6522d9cea0a947294f8b8e221c247c550bb841242ec16841af835e1d2a915c2db169928de17282db146d2f760168bdca44b3e043028f82a4471d6403b521b81a6043a8c0ce3d0c0a38ea87ec25b21fa48642c88091012609fc5138a6904420b7c571826715e60d0c8908b270e5e460480852198b220a1a90bc67102c23ff2901c72d044a13e28f3c00d24491d4e3a98ccaa3c7079406851df8d66213a8edc7ab10063f428e0c0a503ae034a8d1ca17011a46661708a58a32f016c5cd518da34246068ed8376a2d30d24588515985c20d0c572826715e944c61a28a5aa25b3a240468a6aa24f0b8457251218e121c5432e858f0d5943f612d859121653ed611b850b0a12403c7da50f99a5e21ca859d0b31ce5439e43e88850fa21fb419881f106ed42ee1ae80af221542de1ae829ca167181473a4d2b86ee34ac3f350a784463e4a840c7ed06ed41e604a83d8a0ef029c168505b845e08dc554503f85d62802808c25d04ce468a805c49516413ffe1758a1e9f93082c0854fb5822603b42fd4faba10e3f7c6414f938e6a42dc6414f8b89961bd2744c2eb1451285e17082eb142d3a1e0f580d09ba70bac5154d6b82f2099c19f4d6981260a1a6b3c267219d21a6338869a8c0f181c34d887f10d1359607582d09ac7211443586069ac3289c6afc2df15c5357617382db16a1356e16685fa9aa703ac11781129a9f029c0674be785c22a6a5eec05917ce2f7403b4d4d807610f430f8fee9a97058c8404d318c3e046c17c4d29845e042a690c11b140d32e61c28cb88c7f14b46354383870618fa68cc2db2301341e388918c9a0308947da4cf5844e42ca5ddc52b177531363918c4c986714b46194ce58e4a4662670c72722d10ae617082b899b3089c873476984521da266bc03904a9332e296907e998b03948984cb7835a43e265ac227224113d627084f498cf0aac6334c4182ea3102650c02f1a41323622391e691130dfc4444877848221da641c7351f152dee0988b7a88a311448ef4c7381da3fc2638c4eb1f2531be0fe8209022131b62bc85590ab63a2474383b507c23a12634c04b2145319e04b859f0519319625683da98c7157c2b0871e98c319c41974c5d8986447262cc0a701460b52629c1b70971313e38a87110c72414a622c20703fe07b2620c26d067d30f611780e9042930e62ad826289df13bc07682149863088c0c348ff848e0e242b68ff891fb23f447f8524985f17c4292476985c603643b49084985718b433344b3816212cc1ed4c29814e0a72612c7090e221bd25f8c23702212fa611690fd011a03240638f9503392f560cf820921752ef60d28bbc9783087c0e54bbd843e07325d7c21d21492e7e17382eb14492a561a2834315292e5e3968f3c971f374c2164a8d87021d143cb83c717b5281e30f82f6879b1cb41128fff23610e961d28cf9171e2a341e68a071896309466f4a8da3ca117c5de4a078ae2118c09883cd172e479422c904119ea281c5da857108c6060466f4a0784260814546811319420bac5034b978ae2118c1e683a5199631b402b8cfd023a09d45d3802d19a606045e0875d0ee6050a1d2cbd506320e9429683cd007604741c887f90eee1e8c12a814509d213ac0e28d4f18a5216e8968f3c874b0e946658bf10ae23234019852d079a0e443fc87a30066095418c8c4e874b332c69a8bd506320e9429683cd007604741c887f90eee1e8c0a281c510b6449c12a8c5290b7095462c44078e5a46921d2c52d00a615c41d28463079a00ec1c887f310b215e43028ca0874b0e942968c2918950e9602b8435079a307c1d284e909d600c401e8b9718a629140f3865b09ad0e9621a852d0702014c42d8b9f0e8a0e943cb823d04860c5461c43a58a5a014c2038625074a016c18a8ba118723314522868f18652e7e27484eb0f3209545cf8c5290b714b42cc859d10b631146948c3304aa1a3c6418a45175d0f3621a83cd187a2fa402b8c2f185630c46804c2b886a338401c852f087230aa617c435187a00e4297825518821a3c6174c418f36216429780530af530be27484ed012612721e6cc3d049a2fa409884ed09d6) (ReplayFast.packedGroup 6 0x121c5358fab068a35ac52d4bdd97ba442c0c4929b0df2165c94f92951c014a7e49e929d86863eaa94dc5f30bee062438487150b2e47ec32886aca3f70bac9444bdda2163eac434c34923f51f560b08df10faa2f74434510b84ce062438a91550676092416782ff05f63804010910aa533165c94a529786320a1a94ac65121ed45463ea8df122a221a2949c8ef11e21492948c96112c61492947c95312ae14924a2c945128e1492946c2ff06791a7633c81670e221c5441687d30d394a2e17f90eaa2c3123c5934e8b844a3a2a1dad10907690f360b183cd1e7a10ec80f46039052180a37cc249048e359234ec46d22c2100c17786388d331a7437c8698a513230c4608524a50f19bc34d526994520b7c5725267a4d22892916d26724594a0639384f28313062494081eea50b1ad4941c6450db14a062c5825b1ad149fe07c8214a4fb0e0c1645279811e043a939c0ab0535420e112843d210520464088cc4a4cf0abc9335271844a0584841478b8f16072a933ceb1054239d28b8c22f01a5448e04882810782448623d90689cbb0d2480b4589888212f20c4c18903de162472e90158a923e4e04882869cbb16243094189a02a06240f785ef1cba3e4c16d8495147140560c48e5d03de162c2f7901505b6448c51d5015831207bc2f78e5d24f240547c94d858542361280ac72303de162c2f786130b6e088c16d834906ee1f944328f5d091228c27aec7230c8a1b7250ec0c50272499a0c4ce5d03de162c0c491231455062672e81ef0bda17bc93c8f9304b64484514858b0a1a142c30985b70a8a151c7ae80710912062236bc86522e1062650e8a1f0c8a06245078c5d08fe0f545118a2108560f142028f6a831319141a481390dae06227aed015050139761728f5c9b7b39746de4f5d83de162c7c985ef05be49c493985ef04b6162c2fe85270c2615147ae848915b949ee3f38376a4e7448c9364f5d8c8a3e0473b82510f3621645ca8f5d07720a1a7c9c1ef0bde49cc7c98a3514493e4e0f785ef24e649e4112927b05b644847c98a38a4f708948908a291f270d247c95279a4ea280293bc225189a191437e8ce0946b0b6c51a527585b6280a939c2e503de17bc934926b242a49c60f785ef05be448457250c589924312937c2df15b549b616f8ae6a4d70b7c52c526985be2b827d7cfaf0d2d499e2e3818d0f161b72891c5cd0c2504068918100a107420c832526585f60652931c179068121de0478876a4c302f46fb525f82ce11b25eecbdd203d416682c84f88ef7016c8f78bcb00ed1b5e391877b0efe219444186d70dfa1a5a87ecdf90d2637f26e2d0fd1b6e0a846e250fd855a0a8c72850f78e121c543564d4ba3b630fa1dacb21162e1cd46a541ef876a43f487b8091012607bc92bc2e5141507be0f7853d0a8a1c2438a86ad21ee43f40488a37076a01c40f785490a7a490c172925724be11fc92881631485497e1728091148e01c42a4853d24be37c451e525fa43228da92ec40508d9495e90c925586920d0c5b250f7876a43f40f785490a7a15140488a2705be2b8c0498a6900e2495459090f7092a2c9a87bc349243243dc57952558e121c5490a86ad164d48561a490a6a3231a4c8c843b5876a48541739255092a3a2292ac2e7242a491c87e807103de024c92a9257249a0b9c87b903ea4b70d1443452598f0a063292bc5490a7a486292ac5490a7a496413f5247946e285a1dac2e721fa07bc2a4853d0a8a1c2438a9215173e1ab4049903f076a429a90cc26704fd485604890fc876b0ed413f515982c231823a3c0770eb61d1a896c4bb096a06ec81850fd83de41e62a4853d050d40561e0847f20d13fb61728a3c9e7f1cb43ea4f13a13230c2757ca81214e2d823eac2250fa93ab639884f28c0f1cac3034e8b89f204e48414e7d892e40fa6f9c4c1097537ae7d58af09bbb085c58d8b25202e444c8b84ddb946e285c6b04dcb94b20b845344a7385ce0b6c5394d638ab247c2674cfa902f531b633883470d352f963988d6309f121de076907a8ecf00bc67441efa1fa09340f7809124310ed61da91a3225a099c898459d9e26378c6ed83df1bb915e61708ae08aaf0d2452c43b58692456212bc02f1942016c7e641efa1fa09340f7859104ae397413f82cd146d095e87e81ef0b3a289c92b82570bf2357a12bc7670a1614242fd82bb160a024c53482210b22149c12b82cd04ce2bcc1da8ddf0aae3a921dac34722422c9a12bc0710a4e176c1da887704ae1e643cd87af10b2319c63685790ab6186473e487781b604046df87630ab6203c2bc83f710ae1e9461f4767812629a42c885271bf63dfc90a879b10b215fc1a48f248ceb05e419f43b58a4e37e412b87990f5e1e946338e8b1d5e30fc30c8f591ec60ed47f645b98c323d922cec59d055e0ab46fd459da4aa0ef42c88a170bf20aec293859d006a094c3cc87af0b72181463383e307ca3cfc30c8eac8b730ee450b85910b3a149c01a82bb24ba094c3cc87a51eb63dfc9238e8c8b3b164450b85f90576142c2938dfb0c0a19d46f587990f5e16e41ef859d1be618646e5467584a6095c01e8dea8b3b319c43b828d20f237ca2abc257202a319a196c2eb143907be87e832d055e0a840f7832d146e43f415082af0b22093414082cd1d6107be01f81ef019d0cb687e925724b6289c16f925f144e)))) (q (q (q (ReplayFast.packedGroup 6 0x256604f9269013e12841a4809f1f56499a250d26b1401123616f8a9a865b1cb48a8416f82de027c2508497233105be04f816f094212448cc416f813e12848cc849b02de027c73e809f224e15e41968ddd0e6241344218345091922fe119871d0e221c6c384903704e6019c0b590ed042a067405b819f0c4704c40e4448d90fe1f4c04f8ddd0ce212848cc91a30d3615c4142825d2366121c4ac432d813e12848cc832d0466468c38a816d21d60c340ce416f813e15e425091990936027c23e88bf0e62138425091992346176c893848d17ce053c7569035107e05bc1b289590c4619bc8ee448d813e12848cc87310e2a4134421883f108221fc3ec8865091a30bc1a28ddc985f05b461744a1894212547c5836b1ffd404628e85fa9fff027c45f8579044a3e2c39884f9108221941b286230d6a128438487150b2e1ab431d85c10da93e2e7c5848f09413e2e04f857917ce11f4398904d10821e14421877d027208941968bc1031a07d405b818500e2043a617cc2f0679352e103836289430cb42fe809f0942145428d85fb01da352c11b914a9e631c4438484d10ca61bd273ec36b17cd37761708ad69ad7168c2e844a1894212246a54d658cc63e2a6a5c09f224e48542bc4cb981220a12626c24704960cea617c2ef05f646dc31147c5a482061a250c18909421f14573c36b0ccd1f1604f912708fa0dac57383490f892b9e04f88be8943027c23e912709422b9c4ac4b9f8d6a222c36c4b0590662152573c09f17ce0d2409c821902c619bc395832d030e1dfc441869b0ae2388c048895d862e0a1a4acc2e115bd22fe1708ae68f8b17f436786450b821754798462385c22b622fac7eb0f124182250c09f094211fc2bc44a1813e4854893448d8e62191409d86990dfa181436a447d85c22b721fbc5a30ba50ed62fa8c2e865b027c176c5fd248d027e0c4832d013e0bb424785ef0c4617bc07584a10bde2c9c396895b12be3804112847b162e2564579834707ed0bb6196809f03120bb487085ef117e17bc5908735161e121458b80eb12b6257c700871502c64a8c57983431d162aac11783b485db17bc19682bb013e03ec17687c50f8e03ac0c4848d08fa12868668a6888fb17bc5938b0f162e188c0b185f90bde2c1427385db044a1cb44ac8af3068e1284745847c92b317bc4ad895f254a3802246c5ef065a1234409c48714d112362f7832d161e027c0c4895b12be38042f98715091a188e8708b2089430584338813b110621f43bf87d1109e061c63081350c451236593872d044a2f745798161068e19c47458c4d08fb2aac1a0c36b1651027e2f7832d0312256c4af8e010e2a027c1a08a691ace2bcc23e8b1709262c9c250848d1641128651382270e6a0d141fbc4f90d3a210a1a0c5ef068212245904341891e17bc0d7d215164d027e2f7832d144e2c3c04f834082771c8c3228696813f17bc196849714d212542f7832d164e17e458280db0312256c4af8e010e2a088423f8b1702c60d2404f8b2925462bcc397866f09ce1c442ed869d10261e0442883f5033e12841e18df31639027e0c485ef065a256c4af8e010c8a1c8c3378163044217e42f78b0501b6139c4ae89590bb64a9457983470d3a41d4409878110a2046409c813b07ee0fd404f86b30d6a0e740d748bf893629a21a0c189065a0d042f7895b12be4a6470043418bf217bc5828b21144e036c2ed8b2704521cb427c883f101e0fdc42587ed10861f4c4ad895f1c021c541a08a691ace2bcc1a28c8286830e6459382bb02fa404424e84691a964684579817906822ec2199c0150042034a196c333092a0cb2303c1c106d915d68898376865b0ccc87083331cfa0ccc1758e89173e28846b283490bf20cb427382eb117e06242fb85f323f61ccc19985ef0bb61c54951924d0ba635ac5078ddd0cde15d40b186450b821a5c303888310fa15cc41787d1109e47748d88c610d6232e26b5c1610692088c3998d6a9bbb374c32a84cf184935962448ffe8d3b21fc34e863b1e792e7e23f8332868318dc1a044198e221c5420c86570c710cce2f985f703120ccc947929906662e7c04880eb1aca41ec53345758aea16fc3034d6583120ccc3998b9f20b62c8c58a817d0692088c04880eb0bf217dc2f9928f12ae254c2f787110e2a1274089810f03fa07fc1828af11fea49ec31591cb097a04546ee430584ce0d046b28305185149ee34e927aa10342044425195808e056a82dc33308f62c345918715031217dc2f9928f173e2f7457881610692088c04880eb0e66044c82d8d6b827233325eec09104ce05e46b28341060a30a4087433383122f74199849b0be617dc94c92929633099c142433397ba35ac19946dda18a2c7a199c715031217dc2f9929b25424a9c11584f71082219442187d3105a03ac39885f30e221c5494f8a6b163243b433c816708da100c19986390c76195459591950db90cce1778303066630a412e8d64a54f1c540c485f70be64a6c950822b09ee21043c2929b01d6176c9528a5b15ea43b405b8fab254e2bdc1b3836b15d22ebc54e52a789ee210443287310b822f9434986dca54b1c54951c26705fe0cea950c6f925224a4c2928d67127a4a7e1a28faaa53717cc2fb81890e2a3a2481f91fb1ace4934338873105d608ac1a28a2109ee210c43f869d0c761a5a6b5cbdd0e2a) (ReplayFast.packedGroup 6 0x1c542f485eb251e4a2c57883450ce21cbc2f68b0309ce2b8438885db043a1e04592865506ce2bec0d183770fce1fac3f1887f0d3a2f4c427925b162a057435e8571033a2c6c143831108450e4e0c2848d013e3eac1a28393029e23c449e893b17d2216a1c9c22b0e5a027c38a83930a42148c9458a9d10b64134119808d10821e1445fc8bf04fa096483d820b237225160a4819c8727062438a89591bba08cc046816d189a43ac0ce905305f604c44898393128123c60a7822d0e2a05b4945819d011a256244ac247048a09f2211c4230c71216e56b82df143120ae11484f88f9f062458685eb0bd2251438a928b253e2baa246c18502de027c4ad895f164e2c846af8a27091a2aac316c14f17d11236046823304561cb438a904d1086210443f8785091a2bcc45f914d24b512360b690eb033a0bec098906115f906160c28489091a05bc53485e9030a027c0c484a1239a1f3c3168a4c8f9f08dc8e68a6b0e5e29842f68a5f11e223bc82985db0e2a2be452d8671068a1e0453684c114ca2c041b38a5c8f0308742bad017180204ea246c1850912027c2468ae502de2c9c2f68b0701ca06244b1896120a617a40c2871524d247342ba8aad0c5b133c73e4575844608dc58884e702722be44348af50dba0584595818709821de458f81a50e9d12360c2848906920614246862d0aea06242f491cd099e175c3c0462d891a15d42f6836506d6027c4a885db10561c8c3e7926f09ce18b416f8ad715b219c435a904b25091f3e3918a1b250a22543f6822306ed18b63228723013e06242ed926f09ce3c9c333862d032a0b7c56f885b15b11e060f58613077e043a2bac16f161e0d061a082230e5e0d9457e8575250917d628a851b0bf512360c28489069217d40c287cf0bda027c0c485db091a47342608c610f022a845538a9d0e5e19c45808367153d2c062738cb70d7a2c123c0d1cd098230bc10c85eb0bda17a456e8b01128a2bac585872f01ca139c0b081a50f021a7423f8b0898c306143e7848d046e062438a8c4d18c2244c57c905298c317a42f58c2f030a08dc0c4871515f22512246c09f12a21234617c72f162704e4358c2190d620dda4acc5eb0bd2027c0c4928912b20b7c49b448d891a283a4acc5eb0bd2027c0c4928920a6255616f89388fa311fc55245f586921c440c4809f030a1f3c2f485ed0bb61c542fa848d15362a84489890f155e2a8c507872f044603942739053046e461457c8a9d02c219c43e8813a8beb1c440c4809f030a1f3c2f485eb0bda08642fa8955046e46141b68c2f16262bdc397837702722562617c219185e04e456e8b01128a2bac80b80e509ce0c0c0b087eb06c6067c0fd4c2f84321b74575901712b3058478945f58bd617a40c2809f03121c544ac8237230a17d46178af9a0ea4a322fac5eb0bd21c542fa8139128a4a340ae820b221249422fac2190bd617a438887150dba25142fa928d05fe352a2facaf90bea405a4acc09f12ab20ac36e89508fa3220c43e81fb0fa247740cf8c61153e0bbc1b1495195ba0b7c50f482ba4da28aa3e7c16f15560d24587872f044604e436e8b2906ce0ddc2fa8afc8f8b088c397816119991b7609c8223202e1ac63f387eb0efa1e243e241a182c219c47d7418582de027c0c4818514d229ac53381a104561cb447788f120a61c547d584f9068a210c32b8a5b105a0bfc94684190d6106862f68a5f14ce08ac5358a590e2229840d086dd14da13d441f880f225e33141e190c514c91b76115872d09ea2104432928506ca29720d0ca610bda297c0728a670e5a23bc47890530e2a29348268843105a068453686551f560d1452d82ff251a0654358cc4f02ba298c20191ae83431cb4826884110ca20fc3de87110bb61c547d59285068a29741818a5b06760cf412e820705920a241b1418592b205bc04f818903422c9c0c28aad0bda2c1c5918735044a2b94388905b09f220fc407912f198a0f0c36e418595ca17b458380e516461cd411284e112c2258c8298715030a13e47d5884b10d24a3417f865702ba313c3c6841d034a2c7a0c2cb230e6a089458884f91f5604e4421884110d21df43c28bc1031a4a340fa80b703fe082c0c28071021506860b7809f0312068490a86b1164112ae1e281ad0d7a3f6441584aa8d632b84358836b15511ac62f68b0301ca088c1a4872f0d621f3c578816106ce0ddc57d87eb03462f4a415c40305de313a3e7c95312ae414c32a85ed16060bfc20c8c4f162a100c20e836723622c6c57d882b106632da358c95312ae414c32a85ed1606139c58681390d622bc40b081870ef21d3c0d1836715f51ac64a9895720a61c5417f928d189e06540ae8403162a061c7e291b084bf0e341c48bb1129506860b7809f0312176c38a92151642254c4ab8b250bda1cbc1a4822320a62c0c27381a106ca2bec1bb87e323ba19c43378af1162a05e494641a189ce186c11183490e5e2c94570895112aa176c55483770fce1fac3f187d310fe1ef48898af102c219c48c68c6117a64774427825f03421ac43e786430d2d444e07287110bb61c5417f928d06760574103825d17a60b240d1828906c62bea83ac20b2295416e2f48e7c9fff065424e439b873640327c5c20b022539f62eb90d89bbb24f449d905290b71ad4337885a985f25944b38524865b089427a904f0659)) (q (ReplayFast.packedGroup 6 0x29de1a28a7691eb0d1447a499586862652612c5450b9d17ee28c851f0bf53006397837696d30e245b44be9867a290c13e4bdd824e056a5e9c54707812ef62e08f8897171ac4585810f0e3a122411b8fb508fe044c2778d6d01d22e1e1e08565075d2e061fd84bd09760e9c220849c96ff17048134b6f9b3a18146cf4b6987162b7c5b0c0ed07f5180e337860323612d763978d2a80df03a40374b4b80b6226a540c34515012d06337867116b92cf68c68b60966b31048d341ff83fe3f22582c50916092cce8118284964b0d545b74b1f9c6a38f41ef8e2a961707fc7c54b058a1617ea57cc1a503462da232fc65f18492b861ef8f1a95bf145c8084a438e3a1c4438d870914852aee2d583d8956b1c7438d8ab3814a028c10a4ab19b0a36023e2c5ad05350e4e0c28497013e0e4c0c287c5146e1c546b38a4785ca0b9c5248a3d253e10623e2c185092e1f12521d03704e51f160c2808d20fa027c16d82e7030a023411983930e2a48ac4bc897b0f8a027c17382db07262d4494f8b2c928b3e544a2802694730c6437a47c582da0cf40ce81250226043c02391b88abf0c2c1b144ab8abe159c14243938bde061404f81890e3a1c4438d87150f8a0e4c51c90cf05b612ac9458fb6947317ac2f7818901261654143828504b209cc03683c109220e5a1c9c393030912ae17288c687271c54119808d095616541c944ab8bd617bc046907b01d209cc20ec5950509061604f8185083a12ac539441d813e0b6c20e4a33a31e09ca478c5e90bad12ae3e2836b0f8a12ac0c488f1012216540878333050e09640698017048a198c2f585ed08f60ebc1e08443147123c63e284ab031223c4519824501221654087861322920f04199849d08e2414c32a8a398616313a519c4ab146302442ca8286945f011c516c0d3143b00740ad48f191e21f12508ce0b1c1e1a4c70448f18956473437990d88d6307f48a3441d91e2061404f86b116a2107455c8a11242a431c9154a11830a1ac44788b51013e2d4c2e382231cba1fac3f2884710ca3d745a28a11091248aa508c72309f1107647881850d622d4404f8189083a2d4c50883f7242a35949154a118d6223c40c28b51168a282e397895186922c4a20ec8f1030a1ac45a8809f12a210742448b4492a323c40c286b116a248545a646b18bda12ac0c2809f0f8a1ac459e8a1d169e4734505895109822d1c55d8b4b027203140c68783106232dc5084a1d943a0dac55d4a1d8e6a088c06284f910821e145d78a1186ce2cd2358c7c50956061435892150692088c39783770fd61f841b585ed15662adc8e684c1156a32dc1b38ab092a3133c8e646b1813e0864397834906ee1fac3c492150d622544505c4cb239925460628baf06ce2cca358c72f069208641bb87eb0f1225448e684c10d6204e45a080c5215925461a4872f16262d0a255c185013e12ac3eac2e524e912ae0c284ab013e28dc3e2c5e9031239f2255c09f05ca1f1404f81850f0228dc0c483490956429c51a44ab86921cbc11188c5118e414c2f68a2f0e1219541b38a2d06ee1fac3f187e10fb212ac51984c106d6284427f81fd1fd22c4c51847c585b6027a3c0c2db05ca28e2197c1a51f210c1670182a51c0d061604f85ef060a06144788a9305ca43845054185830a43840c2832f11e20c142f7809f03122e241a4872f04461be42f789ed1c021e048e583770fd61e241fb8f31184a2b4426280c5039a06945c247818df217bc4f68e010e2a2df43c092a316c11e061a487c502720dac5684185865e23c418285ef013e490c0c284188d3b20bc3f541858e2a027c2f781890f020614700834905ca088c397847f14864a8c32a927b1fd910661728a46865f0cbc870832f0bde23c404f924306920b9452582231cba1f9c43f84190912290220cc72f0c8a3cf423f8a42865f23c418285ef0be6027c0c48715171227b44f58b8b0e46380417283490446291c1bb87e710fe1f543e987230bde1c549518b610ce20584197869d05de10645c047d58e462df4322813b1e7a19c45c08bdd16c11f3e2f783f6883b1c8c3228a1c860b17bc2f987150f9e2544478841d152e0244182929f15011076478895101d61f3c2f785f30bf21c4438a87d50e6a02449518b6524aa0584089810f03fa08bc05b8ad51d16320c5bf87eb0f122ef45c3841d1fea12f23eac8f10f9e17bc38a92a324aa1c543e792a311e2254407d85ef057613c4757822509ea210c43f872d0fa92b668cf919c92c70abc1508e0c92b30c2c14349578caa18e2182c0eb0226043c0ff830492a317bc04f88f1248623c42f7809f24ae442c47885ef013e0cb47f648f185ce027a196c34706591f3e3e7809103121be47008021002a03ac0899171021d22fe27a866f21251f3e2f7809f03121e04700809f0bde06123c0c2e705ca23820c2c2e705ca238a0b7c249048e092c8ba409f8312061404f85930e2a1c2435685e90c26196c2eb409f813e061438480910b2e1c5494b86ac813f05bc04f8d60872705b4875819d06220a1a0c2c18509220e4a246c15101a5108e37685d687270e4c24b8184872712341c98b23013e49a40c485e90bd64a444b18961030a108c3168aac88471cd4115808d0466258c4b08715209a21043c2928b117d0e4e0c2848d0f9e027c0c4839312a6255c9338233011a108c3168aa88847) (ReplayFast.packedGroup 6 0x462a03dc3491fb9000603e800100f52fc60758bf087bb169c1ee4da38ad21c7a032d1d7004e419c03282d685b3091c16c4d97844e2b0a6cac22706f135ee01c82551af33ecc09e4d758c5610aa520ca4105d60b945874a4994920b945934a4194820b9c50f4d659d963bac21e8e189ab7142491e4cef9d963b8c21c8e18999b16942e84be98e221c143084baf9a1a44bc40b87c2874b0e946a04b918b262e2e39e8616828f14ec21c811d23d505060a3800302812e1e0fb83f4970b10f455a4b819baa0a9c74d45678b5a159a43bc1e710ed2db63618df296d71a149464b698d0a4a8a5b1c34722b12d7636190c48ceb1a2c33a481989ce2062546c55915192c9601f8b2496ab1bbc18f4b25a18e034a58dcf251bbe0f947864afb8bf20e2c57d8aba9627115c0f38a2e95bf03940628d1895972b2c56f8dfb054e39d2582c9d913c610144e74afb803e38023e2c7c51c263872155c2ab15912b7e5658eb095ab0f142028e3695a311248fe487190e2385a567c73316252b365d8849c8acf159c6ad42ab9ca20aac6db4acb95960aa486a4acb9b720aac72942ff8a5e016c17f4ac99cd6378c1538ea8958f36d41548f8e958b11c40974ac3a16a21c64388f1a956f41ac60b405f80be403255acc7b0a7600f48814a959cde2e547394a799c4238a421b8e2494ab047421c8ee4949f111c5ee4a39947210f421c8f2894733c5421d8f0e92af255c6ba8d79086e35ea4abc957087a10e46d149579b2e10ec6ca4877808e11345ee47c59c3a10ec21e8ec88ef700445c8462d8c3a1932301cedf05523a5a2fdc21f2209029605280d28be717c47f58b608aa30d1453c44ab859a1f12246c53505ff00bc7e68254857300ec21e8fee856f18dc66641ef8a6a095206ac0d503de436206ac0d5011a41f406a8877011a08cc56f85fb0c5a043c585848c855b087c52940d5812203520c2d23f055e37ec156923e81ab2db41b582b9030a03542fc85f303de03ec08786b1231e3fd415b83bb22890ade2fc82b705fe11ec2298b8685ff0614388849d08d2135425e8471078247f46c48e591da23b74017877a856f0adc14342b9a1c203560488b6d06d6035215bc7110e1228e206ac55116161ac40878b6907261c240f787110e2a39048c782ff01aa1bd4187831917d103561b380d5098a255a06ac4ab01aa2c141b380b70e22127426a8d6d097a11c41e085710bb60adc82b8603156e0ae217fcb0b0d62043c0f787110e1203b417f8ac30de90bfe52786630882131417f4a4f8be21c4438a849d09aa0e9c7988b808aa32c2c08783930e1207bc11b8d6509fe13040898ab501ae03a423f8b8b0ae20d9c05b871501a6096413e825d14860cf417785db14aa2a542a88ac9149e2ab2561c6610caa0ed2560c21f220d2ade3998cef21710ae655b8ad1158a0ae45544abf848a09640134abd808e0c7a52bc869226229aa52ac21d14ae1cbc1bc8c8f0fc606940d187bd14a92a5655f8ad494af087457c8b63191e1e0c37b87330fb22c920d0c13904320d1c0d04a5194a2295a529c73116a9255e54a87e910d61f8c3ec87eb0fc21e242ed9057159a255c78d85c516362bec35e8baf07c621b24abcb8516d62c848c48b4c92a31fb485a42b78bb62af43f187e50fd2415c3de87b910d62c8c5c485c5056d180e397905716fa2a4c4a88ad08aa3180c55f42ff8be23fac1fd83b1076e15441da895706160bfc52182828c07180c5278a4d154a088c1a48b5c949f294c1118a4f0573171415c4abf8e5e2b3c55c8aab15962b1c27186bd231219bc8d64a538b8a3c4a301c72f14a62b045618abf0692180a528c34914a13906009801f01a52d562e2909a8aa3096c2a84a958f162af4397837894ff2a545aa834914fd265614089949c5b390421b8e2c978306945e049578e221c544ab41ef86d607ba79ec25b0ba5385e399837a83df07bc86d48f59baa1a4c6eb4281869223d20f7ce170b4617e47fa85ef0ba607bc12d85470a7a024414082cd21c217e42fb87110d62448c1e0923108e212f426a8eda9e371ccc3054e1786d63c6c2e6860f0b461c5404882871616043c12c833301a6346c00b8a430509384e7098e1696db165c5b64f31a43a11e278dc5a30ba6096c29e8f9296db1c2438a82c2969f091c122828295a71cc484d46098fda0de2161c65b0d590ade5a78b2317122b4c5b687330c120a2c15c82c3056e03042ad91f09e271ccc3048871216934760168186959b2b145668aa923122ada68dcc4d1a392cc662681790cea4a3468d448d833a2ad42464abd8f1642bc85a8b88886712ec2194a55858e2cc23c5c22b0446087452a46db8d6a068c3c586da94af2af41a18a5696c72be40e64b55952a2d8a542ca8506862d524cac99512113abe1f08f1a9cfb114c8fe4c778e5a31dc5cb4e0f81260a125a9c2eb16a5383626286f49c0708a47014e078c8a46ea701c0bd1ff537766ef80fd1b2134060d28d009b0b017c1324d818b82474a6b9c8df05be25da5a9c2df16a5357e11484f49a971084213849c917f1cb445f4d2b877e09f2666c12d086128fe26086f4941b053c81a4a05941a0d245024a0d941a0d0c51f4c83899a4472630c1fd09fd2d763378b5c947728ec1708a4a8c0710143014c4f989e35cc16f8b50989f35cc5244beb97d601e2617c013003e0332528c34514a1))) (q (q (ReplayFast.packedGroup 6 0xe2c1c68c26a13344740665089817a429283ec4371ebd3c560ab84669e27130c25b4f058bf20e241c580f7080129be2f683f8896f06dc25b495592aa230c16d88c692ab0b944aa49c985f629ba4c3c987176227222c0c5090a2a16041b746338c6610aa781c5c115a52f5635a8bd4836b08b40da4f018e5a380a77fc1a3018a3fea0c7c18f03d93bf67a48e3f08723dda77dc5a30b4a1c7a77cc161068e3db277bcab324fd0fce2f783f29d13380429285a905a9399638286389cc70d9c2ea44d7895a135a730c5a30b5242c232cd1631576186416941c981e20722327c64f0cb2149270fce67055e3c926c7cc5922f1292652482e71d112f7e8b186188f271cf482e439b8b520e6a2e4cc59019d16f607680e707b10be630f82f887eb184c1c985d707e71ce430b43e998b2034a1e9c7070e2a185a1cdd06f053202ac16b41c987a6219a071c0eb05ad037e1e281a510da031425286ff0d6e1aec1f481c907d610341fa83f30a6600ec06f80e30735153e2d48c288a4f187c83e44b18d16498a15bc4ad056d102602d8559070a00ac2948241012e167c42687930ffa002c20491ee817302e41f28ef4847b16bc25883da817316f41c080b907c63c0c70f8efd2112118423292210a4e14342a78f091e0a172473185591e0208f4159861d077a363c6508f130f361e5c42c8bde8b7b0ec477c42578a6218742de862c817302e42298f0281730f8c12b8011003a0e5c28580b9080642b212bd0a721320f8c73080b9a13247f4019909b0762398c7808ef9047a0acc6508385023a016c12b879901721d0a730d1fd206211c47308f0321260eec77f4e618a5240c42348e6121263bec7324e618a52398478a8ef69df73bec78acf1523dd429e84c91fd0a3614341cb800f214d42b67818efd18ca3c02853c3e32136398c77e82b319420f641d8879907de3be43a28bdaa1370eec7825099877a363a849c4ad086141ce13382d688a312b4228468389da1a0a794c4730d1920de3188308902b15142e944a9818a323a0f9c3c50d7a06b465b84a9106e07cc40a83f49d5f15241434db58c3a0474839454b8a960e5a54bd255152d0e8602083a09b0305843c64d6181b64762682c3c5095313e48a184a89a070f7c7654a7985ba036408147258e4a3602403c807198921be17185df10dd28e651c8a7899e70e1c5d28f6499d3047c79447a7823e1e9c7944cd18a5e0942658c5a707b532561118db498ff164c309458f8b0a163c2924c5799d2085261dc51f0a22175a607cddf1d5e3c325f1c51f0a22173a5d2c51d0a1e173a16cc24905b129be340833c90b70bf419c436fa0a61842106c20d1a0a32541b782b1054a315c5f1436f992a0834682836f2126216a1b7c36f14dd216e64a820d19a2216c014821106e20dcc56b8323068632c452c829f016e43b250bc34314d1216e38e8373142e216c31a8d6090b70dc41b99269068a216a537d02b24022f8c1f18cf2841b340c5d28c9523f2424c63f8029041a080c1b8837321320a8c150829f187632c418b8c0f033a33440c0832314dd42661b88373192a47e48498ad70052340c12e820d0406334413e8343062e067452c4d03992a47e48498c7f06e20dcc681827b18760a8456b8cd1068a0d0c5728a590b26023450b8ae29a0732548fc909318fe00a41b883731a060a8c56b8d0919a20c2c84c4d098052097413f4d038052097413f829f1962340c014870d06e21c641b9831919a21ab468483230d262cba84cc3231961424e01482bd18fd42361118227141141f62ad83230af6215c3d287c704ca001c17b50758482025c3a1405f847e017a5dbc047176d41b608e843b082b187420a506ba10a3f7c6ea505da0a6185a7fdc21f1ff506fe2608750837706fc0dd4f8f807e3e3a82dc6ef0bad3fae7f5849c94fb0d241a28a7ca09702f46474feb874e3fac1ff4fd5876e3f52813c345112221fc09d501189ba46f2807c5110a46199a806c53f0ccd0f3e1c58545079d06ee0dd80269fdb0fe41fd87151fd7082c23c4fe98d8612f27eec1c121e5318639d84c118c22db2362c6c50d9214927ecc5ed10cd3f3607683fe9f5f14dc7d74fc981620f6a7e2c0130046056a50ec00f14393ede2388441095a319428d842a8b4302540e280ca879f169c29240a189ce138c05085a1079d3ed623f83ae9f6700640ad4bfb97f63cc2226c44d0b913ebe21b839120ba3e4627184e50c3a103a7c7c0a9004d3e2e05180a910cd3cc627384e5243d1ebe82e84e309ca047420843a1824e009a147c05b0741013e22d804e813b1ebc04e828f034e1d0a794c62505ed3c4e3cc8f129e2b20143a287a31e27215c65085c517292fc61b886810e3d2c962f78b908eab1cfc8558bf10c2a1d548078c59164a308a609c0b318253c3e33f86ac9d931cfc2f684ff04020ffa758c1890ea92e360088b8c9ca3004c00f80ce9b4b3694139441b871a106c8334e3786be45ca714c1a322ba447a314c6190c520f62317c6330c5e1c7a712cc170c3218a607782d48c4f18a4313871e9c431acc36a4e1d829605548334e19844e0b941bc4e1781ca4232709c139030e3f142364df38cfa19ec2924de38e7a41b433d864f0d5937561758e169b6f1cfc30b4db582c619bc397837b0fce1df4416887f186246c421d86968b1b426470b45838b0616347fc407d874e) (ReplayFast.packedGroup 6 0x139427189d487cf0e2c67943cb81b603648c2439d87160e3487641a9838a0466287851d070e0e2c2eb80c386663d92004c38707160e3427886d9073a00240e2811901863f7426c8467026206a490a89e4818704641ce80090e4e087c27c884110ca1e1441f87d9038a10d47d5921513621ad485291b720c2459c7dc80c323ed097e1c4838d130a2ec44dc425787120e3485c41a98e4e057e10f84f910821e145e04119873a002436c8727043e13e44208785038a13c41c3838b071a046445c9089017a23e47ee890109b2069431184668233046489388fa82331c9c10f84f9108221943c2883f1062203c3ec838b071a45cc4808fdd11f2429488f91d30e4a0a241f18907225e42ac4794009873a1c9c36c8387071a0024476815708ce131c48086b3023223ec279883f106232dc1b288f88233242427085210a1e147428b8389071611ec89388fd117219bc11484f9035220fa004c39d0db20e1c1c680091262055c23384c713ca046423d89da8233089439384f9107e203c359816302be1c0408c89c51a0a0f145c34119844a1384782912712fa239c06c874f035a04620afc72709f21acc41f84e107120e2c0af89c50353213c2ed83f882bf1c9c27c883f106232dc08cc36513610026004877d1086480a004c225073a1c9c36c843506fa0e1c1c4838b071a095c5d8834907ce055c23384c709f2210c41f887f10620024335866d0cde22b44ea81190d32190c0af8f6d030e00b40d4876f0ee61d143cb87f507960e448f68f32835305147dd81a920a9046633786fd044a1c9c27c884110ca1a4436a85c704bd0026112872709f2210c43f882d07120e345d8838707161a6c08c8005001222bc4568163207a471c7b681450ede1dcc3a287f517b622241e28f0a82331c9c11284f9108621fc34b86430c7a1a6c41f8831105a0df42f186ff0aaa057c7b68187005a141c8d889d520aa128c08c83cb21160512283c02d0aaa04747dd876f0e8a206c3cb84130bc22f6c8e3415f86fa07d40b1815f13aa415486084130796141a2f1c727044a13e4421887f0d2e20fc416884709c2178c45586210316058c45448ab844a1c9c27c883f09c240f4454d1df13a9178e8d885e313a918860168847023a3eec3b7881b082a178e359885287cf089439383870712426c49181631eda01c4131c4f9108621fc8df869a84af2654112872709c210d41be838707120e34131846709f2210c41f887f04ae20c477c818b123222ac0ae81f502c6057c2638989131611e435990c120aa19a442783cb0c421a5c34d85550826190c28342638262055c0c381611231095e112872709c20df43e982630c42095c0b0867116c631b48d081870d2e090c08d852b0ab601640168fbb0ede1e943e3879709f230e417c883f0bc6477212bc72704c618844168225086a0df445584f910822034454811d005a05143b787730eea206c3fa88790826471c5cb92870ab2332c3218257151a0f9a310c6210c7a1a5a454d03d23f5098e3e9882d044a46c4131818702c247ea131c2250e4e138421a8387071a04c4016846709f220fc4258263023205143b787c7115222cc0d691fb05f319c45b182f90d2d22a61be838b071a3f74263891d115224640d58fe12341098e418802d086a0e2c1c6905511663f74263891d213624648ee869b16c636048d082bf0aaa046c02a8263028a1dd43d548b388f627521cec90b13fa0894396913109f2210c41f877d105a22cc49a84c713d2416423d890b202e08944fe89dd236210341ce83491a3a3db282cc935035a0d944da48b387160e3445981a5034627a47ee89b49167242c11289fd0e5a13e4421882d0efa20fc82c8133026e11ec1cec90b202e27f411288b309c20df44ee91c7235e25fc78289c706920e743a78f6d01b634bc91151af8e9e036407291aea0b308943969058a263242c80b89fd044a1b641c3838d08ce04c490188430efa42061a48186a02f0e241c6816302c244c236cc6d913fa242c31d872d044a0e241c6834921021a5c5cb8e5d8ce244c236cc6d908aa18ec1c5838d1cba12d411590871082212c43287ed23e2405c8b88349120147ee23d8988a3f30e241c68969176225c284dc389071a19bc338909a9cbb1abc31d916698b7179462d46d98c76115484384b70e4e210442588650fda1b641128e5d23e345c44f246d9896e240435986d8a3970d2460051bb93aa2ec44c54d239a4621028b3d1672376089447651af91d6449c4e351ad8b260a0a8d1c7350e5227ca8cfc76911ad46760768400a33317742ef9185937e3c144bb45cf94de173a5f2c5dd17c945d606b83faa2e70f147eb51718d661ca436c5137817a44da647c2e50176323a8aec681067545663d28d84882f13942718416820308a4080515181aa42c28a6cf0512f9451e78980cc9b0b15746c2514387260412898c99917622772563c2b1016e16dc563512787120e2c5b04fe987160e347f4512387120fe284bc21f0e4e425c8a184f890230f144088fd6a2270e1c1c4838b1eaa3cd41ef8f5a94df0e241c58a6ea21717bc3aa5109871646d2883c091078144162608c26a207034c7b250f381962b2a876c9011fba23e286ac1c509b143164c78bb113ad42e64658bb111ad42d639684f2a15b42b44f7873113e942b6395872d13d9429e1ef8f60a13724645d88922984f)) (q (ReplayFast.packedGroup 6 0x13164f182e7129d07ce0f981330c422c0224fc6ff0bba27b44f1822b035a34120fcd0ad026600144db89bf138626ec27088a10d7a097c27986711086211c429887f068a496c300902082670e2c0fc89ef098a134424f89f51d5a20fc420883110ca04cc4d887250b7d04ce24f81f9000a0e2c1c68fdd0c46134c099462386d213422f1c2e714a516fe4fe8b5d13ca32dc89389c4893f13440fc89ef07160e3424f89e51fba31c44d889fd0e4e4a04420886523a613441c6849f13ca31c44fe85210a1e147428b85c72521127e0fc89ef0712131463989c509a208bc002849f0b7e134c843883f101e33144be80eb07e60efc08945bf8712131463991091389134626281f9000a0e241c585bf09aa27942688c73236a2712268c9310b7e27940d284d103f2178c4f745bf87160e347ee85be8bc742b47fd45bf936213440fc89ef158224c2268c9310a42143c28e8517018a4a42262c8e70a3a143c2908517252207e44f7822920ca21142ec80bf14f225f478289c5081b0b9489e440b87160e3425e8c0b09690fae8b5837d87c644f2131cfa3179107e60fc8a6f138a00144e8838b071a11fc4ed82631e2627941e284051ebd098e0fc800513a211fc4ed8497121229bc4e28025002a0e2c1c6893102b604e4131910515aa2792131c1f9000a125c48489310432098c8e6838b071a136c7ee89b1034607e453789c5221625f407284e7000a274424b847f1212276c86f90bc84c707e453789c5004200541c5838d06fa098c7af83c507c227948a38df486fb07e453789c511ce00841c3801507163ce41e289e51e2624c406680bd1bcd098e0fc800513a21484012850f002a10dc21c849708fe276c20289e5220a3174333815b1c7d07e600289d10a4200841c3801507160e340fc826313fa431c498837d11ce033405e8f651bea379c68883cb886e37f21bec26313fa44144f2800513a20e241c5838d16c227141e28f5f080a11fc4ed426393ea00144e885210a1e0e1c1c686cf0b82199c5d28f831e8e10dc7ba41f980420054099873b218e427449880cd24c2239a099c0050a42143c3338132830f0e2c1c691d4826727d400289d1070e0e344fe8ba50b8200267c28f4f086e3e22002c0050cd604cc00281870bc600220c3c0050266239c06d848913de002600284911212002426289e507120e3439a8fab132a2ec434c89db1a0224c2099c005091227bc7d58005091227bc099897d092200244ca826701aa038a099c0050a42143c28e8517252200142488909044a1cd427982db208d0016248847b091204cc39680050012131421a85210a1e14741c38517071223f44ea8225030e27640fc83c10ae2480c420880d06fa26e42ee83c522d6098c2db8be484c70e1c1c58389078215c41be89b9078a3ce47b291131b3202dc02d82630b7e2e6a1bec38907163c145b0897110de235a131c3eb078a26e47829127233e25c20fcc3bf00e200140c389d9091204cc28e85170a1e148447e8225001213144ea83890716480c6f888450bb207e412f8b6107f60fe446b80d7228507e6901883f101e46d41e290c308aa3d8c0fc91911ecd061e24481330a3a145c002850f0a4223f41128009098a2754456872d086a0df41c383890716061c53789b9236a0f1427c84d11eaa3ce441f8923077e115c418886d1ec638d435d86b70a5a332c2ac901a830f0e1c1c481378b2a0f02099c623000b124400240df87120e2c8ce4005801213141c4838b0dae001448088ed026e203c41884891206087c09988410f0a20340c380d501be467447d40df914e1484287851d06fa145c06f9292830f23b445c80bd098a240420388ec826f00242628901034a198c1c3838d107e1e0c09989030996119c098821d039504ce396904c800b1b5c00484c5070e0e340b18663000a249410c81330ef220fc09b84670262420209bc4c5099613d44f041338012131436b8005124a20a48d884c5026612244f041338d9e10d41a4872d0432058c80f8c77117e04cc20a852b103621cc316400582c600141a49250800b04dc36b866f09ca0024367843506fa061c3bc877d0efe20a43f388832362471c205805b04c603ec1a4872f0d2e1a6c29585590db21934439887910ea1d7c42c8077172a00142ee87970d76214a131c8292362102c8e3866f0d9e10d4348872f06920dec34b869b0a56193443a8859172a0bac24488de830f01c409b800902c61b5c27281870d22198c1c3838d069230c40988467099624a446f81a507961e3c3c291ce830f1b5c0108015243504de337838707121cb4112813701220d2413141378dae0024112816309ca13d409b883f117a061c3a780db01b2247c7828916830f06b41b3891c826f089427a8843105a46c4206840b0e5a058c0d2832f044a13d4421882d238e1b3c78088a3069201741128163086a0df40c38c77117e04dc29586d921f2193236cc52b0f6a2122262c4c5184d1b5e004869989a20e1c1c686631e29061e11281870efa210c27a46918432088445e466d87120e343378e5c8c873714321466b891227ba321ce911cae0a9c6e7463d81d641ca004c491001206a424489290c7a278426384b68c7b002424489f313de1c8c48185210a1e147428b834904460ddc94787e50b8e1b5a311c47b13ad18861c4838d0cde19c486245e391ce271406c914c8a0f) (q (ReplayFast.packedGroup 6 0x260d4813302320014290850f07160e343338ba503a23f7426981f3001217144b34009870e0e3400441f38c8a2ef20e8c5210a1e001433381330e5604640438387071626a44da86450b823dc47a98f890276134c357840a835306a45d282eb05c2148428780050cce046409981d10c8a17047c141d192fe438447541a98186021c17582e1119e43844b540c38a1e14741c3838b06d2174c0614119810e04cc002899f0232274c0e889cf0e560da449081a905ce251a0d4c38d07163f744e581a9128d0746099872f000a0e341c58087133e3f744e5894703a224840d280c50352323c7fd82db0726234c4e6875512dd0746002811913a6021c1b4899e83530694254411982321b3c0d44119800a021c4cf83651241021e099800503e6074439181191242095c1998f131396021c2db85c1139e1cfc53789b71602179430a896e810f046400281f3010e143c28e83cd0bae3dea1e6c49f12410cce00281d102661c8c08c83330b8e251a199c9cd0503474c812908682770f7c69192808233074409983cd02320ccc310872306664a14813898e823304cc04381d1079a046478985210a1e001433382810275127e287851d070e0e2c0f585d71ec90a0632283870cde19c4268413b8c8a1c8c942889110fe04ec1a282811316120c2628988879b074409986450a42143c00280870cce00941c38015071a173c24f84b71f0e056c24b83cc893f18042e78389071a2ec40e881330e461ad40f986231e26248c272860b109e176c27d849f21e224b2311c389071a2ec4002808709ba12740b68093141918062e781d1026607cc84d8f13066618822e7c32103a204cc32285210a1e00140438667070e180433784d189a23d241c58f670a1e14741e283df04be173c7c1460183a204cc32285210a1e001404386670a3a0e1c1c586011ede3d441ef85d71f1118061c4838d1762074409985210a1e0014043866709b6134c30081eb07cd180628387230d6a29bc30089bb0c16213c2f289732216236c06d9111129d182e3228723173d18063228723098a26e465b883111164a12262c6b5070e0e2c1c68405111e3d347b5883107be222c36a43cd83e604cc0e88929000a2484199c6b50456381a0e8c08707120e340e88bb113ba04cc00289d3079a27a4450888f080a27cc41a882d23620cca1e6c087000a274c0f9893507120e340e88bb113ba139430081330cda0e2c7898c050cd627cc38789c70e5a13cc421883f10fe213c2f2897f079a359c48543cd84561cb41a483cc83a3021c0f9893503a227cc78989e9026600144e986011332182c4e3866d196e20d441684c48c17138c336838907160e347828a6f12fe27e4311872b10a620bc1be8fed13b9074604381f3126a1804099866d000a274c1c4838b09c21cb434889e911422774305883f109e176c0e883f9138d074645089dd0c16074441f469182661cb42708087133207cc49a86010cda0e2c1c68c050cd61c1438889c709e6210c41f887f109e17744fc925b0ae2185a335c08703e624d41c5838d180a1c4489146238bca177c4e38a6f13f113161be84c48c1713d41128487121518061c5838d0d5e1af460289e8898b11fc4ee4333892e242a0f9c1c50232021e043838d18e2008400a80d303e6021c6378fe883e707cc1c6808718e222f48828929045204cc39684f910961fb43968e19122507ce099872f010e3fa40cf910503e6237c77f88c283e71484287851d0a2e380c647928e830f0d241118dd4810f07cc043873b004200541c4838b218e0ccc27f909d040208d406683fb030e46d448f4187800a061c93088d2830f04cc290850f0a3a145c2628a0b11fa061c47d44c5843a04cc39781ad07120e345d88483132a0ddc3f587890fc2072c65b813911f5095e099800507120e3412b449f87120e2c2ed85dd07f2247a199c087218e0e1c1c5833308110f2e6f383cb1be910263798f6483e7021c0108387002a0e2c863910303e6278c04390c70e7604cc39589250de6068c84e88db05d6412a0f9c0870266253c1c3838b218e24940d183331eca1bcc8e6872f191e236a043c133010e07cc4f0894f0e5a102446d822909f2212c3f68e1888130d34010851d053a42ac4b982db20ad07ce04381f3210e20fc4188cb714de04cc00289b711424a7c12f41f3810e04cc397834d0a42143c010851d0a2e29bc4df8cb703e620ec2f287ed12ee4a3c14e8e192156237a1bec40524bd095e3378671130d07e61c38389220d021e2628133000a0e241c6837d03f23c1404389cf13da278c4bd88e3114213840d680d9045227646af8bb11096264c6c08487120d021e1be81f91e0a42b409980050812138c35e80870c4227344bb919911be1c0c42a80d905c6176443588330c16434444783e313ae040c24382211205021e0d686bd09c63c148568133000a0e241c584f31096211c04388530bb6177c200896f118e035c450822923f225c46c0848711e5021e337867123f2021c12b4409826600141c3838907160e344e589e112e6134446d84e109e60364171886f0bbe08a43b4883f108a2b4c3de884f0bb20f8c1f282c50d72041479984091e750df6856849f03e627844f188db09e608ac175916b108a2b4c2ec837c8b7f0b8482b44d187120e3433786712375131689381f9215a127c0f989e113c608ac2628a53129d) (ReplayFast.packedGroup 6 0x41244bb828b1d323a4c21b83191d3d00561c5838d1fba0d0c012898b002a232c00d89690186263c043c2df20ad006e0028f05130a006c59289928037232c39985dd0186263c1e2916a802b0d0c012800502160d0c012838d07163f744c59127130a005400d81191326177411184f7226a20fa00dc0050036145c1398969010e264c2c98cb8810f088c0028087021712544c7408785c213dc4a8884a804b001400a838d07163f741c489c905f60d9c0ae820b22ba099c01280c32346042c2008365010d042e00289c9040e0bec010851d0215021e4dd89bf065e247a012c005002a009424a8005071a0e2c7ee808711b6037e2cb81f8810f00141b391a305f64574133825d139205741c6838b1fba0e245d8850704460d3404389d712ee22c44f985e50d660d9449481a502661d3c3c7879118b60b6c44588330f8219cc33b8fb924fa3f5a043c00506ce468c4e4815d065e13cc00282fb22ba099c42587ed06ca42bc48b82db122500960028025010e005400282fb22ba09744e4815d06ce088c1c6838b1fba030c8d180df105620fc3de813512e60cbc1b28916826b0b7c70b40df800a0d9c4e4815d01f60e341c58fdd07122ec428389e11ae627cc09983651251030e24a8004810f0054043800500420e241c589c905f6081c105915d01be030c20040df800a27240ae8367071a0e2c7ee83891762141c111896d1376271c16f80df026706943ce40df86ca247a00ac34304460054782800501be261408c89930bba12544c785e312790466592800481bf0d0c1118015010f0014012c2fb04ce457200ac015010e0d9c012408781ae0014010851d07120e2c06c80db12da272417d8118804b005404380df004903962c981f881bf0014287851d0bae31fa012c01501ae0014010851d07120e2c01280e5118e272417d80df0233081c200810b8e22432a072c005224e037c24a897681bf1ca400281f7071a0e2c7ee80e5137e26ec12f89c309160b844db840520aa182441d4087800a00844bf88eb01ca272417d89c7040e037c8ae4025802a00140108087004a25ec4e482fb01ca081c8ae89c301bf037c061c71109560d8a043cf8d20ad00961c6838b1fba16fc5bf8972802b0e241c5896901b203944658b6113090026202846d03ea4152002c00502320e1c1c5838d1e723d7c00484391ece0c6c71a4009870e0e2c1c6907d1e71001608c80870266001429080250a1e0e1c00a838b071a030c0048fdd220a3c4c33389b50c8a3d247bb8439066638fa004c0c3001229bc08c8133000a148428781350cce04dc322810b0042005409d91cd213104ee1c3838d09b6079c77e410b870e06a4085413793d20f144e34135810e00245378367134a0f144ce40c3810e0e2c1c680c31fba26a409a838d07163f740438c71123a087c7f4819f02661cb427988410f0a0e341c58fdd123a250406281cc826b04cc043838d0716030c7ee89a90e5a046400285210a1e0e1c333840b136a1abc322813b1e91030e0048a6f010e001409a80c3133a26ec09b81330e5a046400285210a1e0e1c0e88667138e1914359813b1ea107460438367133904de1b284d481870f141c480c300120e1c0e888db011e04da0e8c3c502661cb427988450bb2253c05f840c818700240438a6f018623ec1e2839c818704cc0048a6f026a046406181d1078a48dc12f41d1800a0e241c68acd131504d64f083c5137d030e09983470ce200242fe8119010e0e1c1c4838d0e5a13cc9388843026a1f4c43f82f918da1a5c3e4852b087610f442c8b951e6d002608c8087026600141c5838d001226b47ee89e303a242b44f680c3160a0e1c1c4838b071a3fb44e183c51e7213cc8278389071a2ec44c98671090e241c0b0834721061a5a061c1330232002404389ad0186095c00285210a1e07cc1e6c3670ccd095e322836913f107ce1c68f7683a3030c1c6838b010e00244d68fdd023204cc00285210a1e074458290c70cce27e43228f7683a300240e881f313850746004838d0716021c4d68fdd13c600141e281d1071a0e2c7af40c380120e341c58087135a3f744f18133000a24b40d280c313da095c4e183c508fe2c144ec84a5106a20b424b91b1120d095e004838d0716021c4d68fdd000a449c4968021002a0e3406688e3017a07cc5828df483e70e241c5838d1fd9074623f8b04818700241c6838b010e26b47ee89e3125a069408c8133000a00841c3801509e21cb482684d5107e203c0e8897b198a270c89380cd11c6030c05e8de9087222720e8c38d07163f744f18f05236a270a0d4c3e11e91042e1c3838d0795030e1c3838b071a3da47a583e11bfd002608c80090186042c0f986ef093d030e06180090232021c09980050a42143c3338ba503a226d2085c0c3001204640438133070e0e3437887c502160f342678257135206a41a29020879b001401280150799042e09881330e56021c0028025002a0e348828c711fd226a448e815b033e07f4104889d016e02f446781990215030e00480c309520e341c58fdd02320014290850f070e199c26d87c503ce0f9a254c119000a148428783670cce127e1c3838d1dd63b8c21b8eca879b1354199c49702b5095e2348005099e053c24e41f3870e0e2c7748d031dad074632285c11de106a61c4838d13422ec44c14009810e002417383671281)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c0b380d702fe22ec4688adf119905fe06b8249017e371c145899b01b6268a0b3c0d71182243c4a680d902ce05fa311c01f0026032c06b82450492102c16f88c083f3097c4604133818604cc1b680150c4504ce06b82df0186007c00980cb06da005406b80d9049609141238249193e3a0c74b8eb51cb23744153894d121e25940fc821b0265188e06b88bb11a223a440888d8818709141248e510c46431c06146239182250c31190c712c9188e06b82df0e5233646ca87eb0fca205c4328cc5225e25341f18015078e24fa2d9c0bb05ca33d21e2c0b30b660a6a06dc0db05ca089c05f9111078a040c37d91330ec503d607a80268c430d146004099807a02645d146158e5e0bd41a2867121cd15fe8ed8d848afb158c123853f0d4a3ec431385b1081914062bf85010af915962b28da2800b00143c9460b800a3a22304c0050c9d160600285808c0700148b243a1800a0e822c7c0050b1d18060028f8e8be70014362436f800a0dba0ddc00503751796002905c80cb001403241b3800a06ca0d8c0050361160e00285828bc300146f145cf800a37ca2dfc0051c39163600290f48abb001468d4525800a2cc2290c005157d14760028b348a2f00144a243b5800a0ed2287c0052371141e00291a689e700147ed44db800a3802268c0051a0d133e0029052898b001444f44b7800a2202254c005202512960028ff8893f00147cb4483800a3e520b9c00502e501fe002807e804f0014013440d800a1492205c40b05424462205ce53054636e2204c24b048e4142155c24504920aaa200c7110c2d0a06394828087cf1ca46ca43c78e52474a1cec6c31c190e36115906a871717bc83943898a5e335a1c3c22b21190e0e0b8885a86fb029c71b41c98be207221a8c0050576035c833434f86922cf2199c5f31f990cbe10c90bc865709041c142f98686463217ac72f24b50b6684792308587180c72c42a9848a0924727418381da219a0b3c24b048e05740c1816102ce23bc2418948846b08d427f425f85b6035a12bc981021626ba0b7d0af1b2a2372085c24b048e4572072c245003e092400990f281af035c072810b048e092437c91d71f7e176c4708245049208ac46082e71d2e39641548ac28217035c11480e5021605ba0fcc24b048e05741948183867224ea0b7c1f9048a091c8eb871502de26447d5834304fa024c482410b85d6412206bc10b01ca060c4de81f913d61774273824b048e092437c91d705a2237438a871101ae08240b78363131a269c125824704920bac39982271d6a3a5c741834f06a20ca41958ffc83f3091c1248fbe8383474c64c88d9002a23320c1c0f70bf20b62085c249048e039416891d70402035c38485db1f7e1be429182450a222bec0858c2f09fe060c26581c08307039437c824704923efc8eb870905a20804291851115f6042c27f8c2f01ae176c1228183098207065f18acb12b6243c460809f0eda25920c1c0130a220e5c07286f9048e09247df91d70e120b44100852315f6042c27f8c2f0812136a0bfc4e3034a086c89b410b8e12144400990c709fe2f8c266839703d63d92072c5110a3e24dc08589790ba60b9c2e280e51c8207ac77440e5926e042c28f85110ba6039209bc51f0a22174c12282491ca22b2a085c93702fe231405f8137021637420bfc10b126e0914124817f12ea473456586f3187505fe82b8137821624dc12282491b7a30ec3798137122a03146e482a11b7504de49b82450492042c6de836b1875042e49b82450492390472881eb239a25d482b836b187648b2072c24504922b2a061cc3b159500560e0801480ef187c2ae853700620dfc02c823f064636143d587a91f36200c3af87cb109a44546458077140e0bd42f083c701b6060c0bf81a71031017e35086a70e3d00862ae805e802b092c12486cd06c5001600a81f9018608ac835873301ca0014247849b026e148428780210a3a145c4a59293128e230c0b18e8b1226042c170809f127242c41b2829c83f3039400284950a42143c28e8517251d0746111858d186103960028597091e1254072810b03a107ce29b839081cb0b9c061c0050b2e123c24a80c301ca07464e68015000a1a3c1c38389071a3b0c75c8ebb1d7e30cc21c84371cae384418e8ec481cb042c061c00501862c9406180e512a9030e06188e305ca257a072c0e50009042e00a9020820319e41be40df8bbe201c78d4015802a030e06f8004802b001424d80050b2e0e1c1c483c1002a030c48188b90a42143c28e851700e2042c4838a6f11f6036c08080bf2525042e114838907161cc484282eb108a042c2ec88fb22ea04120d4c15b063d04ee39e85930d5900560028597002a0e1c1c483c0802b024400a4137890a001209ac737058504662cb82848217036c8bd401b9cb230cc7634015802a0014010851d053a006c8aa8343127a232c1729057021500961458dc08037001408c8597002a008428e829d0a42143c28b834312aa006c24a8135004a415c947402584460094111828b209225da09ac0050d1e0e1c1c48e951d26393c6198e9a803725540028275091e125400d8005070e0e3449e894722ba0c4c18887c4823300141c383890b2e0f0200dc2230042147414e81190036233a08cc9550042147414e82210036009682489a88037255400d90491399006e1c3838d12aa) (ReplayFast.packedGroup 6 0x8fc19f8a570556095c1c2861d177615dc43987970b3216ec91d8bc28557187c1918d211f4e2eea154cbc71a16355c08e863e840b070469d84572081070610784e909da08140fc81c1033a12720e0c1f91a7613a427581c1207507e60d587170e1607be2cb86ac8383053c26a41ab83de07040d58d40838334ec22a857108c62dec0fc8d3b0382117c66941c18ae22dec23181f9038234ec68782a923fa33f2154c57108c604740c080e5005a34ec27484eb00f21d743b9813d038a35420e0c57108c62dec0fc81c11a7507e6102820f033a014c69d8d0f09d213b401d852d03de0aa45dc843903f21272154c03b040a083c0ce805309d213b4072849d0d1e40a442e875f0fee01e444481810872338a132c11d0ff21ddc86a814480a3014490842638a6e331a12bc4ed09d62e845fa8bb884771d4c6c241c79f96071a0fcc68f22a60e420f7c4551a75071e017805900f1070622f8ba6835b007414e416f9a7611540b741ab82de470c69d41a98fe20d1c8ac41a7834e00ec0188b92834f30440168ba682ff0c8c674416f841e0814354903b077e06720b3c61b0c3a187c81c8cc0826f0b8456141338a3614342e941038dde175207fc5470ba5039602c805b00ad03860068c3681bb187430f8cfd1a3e32ca065c4c12139030e90c826716d2096412d83830183136c301400991261f84448882d001102ee33c925e810f1974328840c804b2e442c99295099d008e0ef86aa803f098c8f74015830236d2009c53b007a10dc5f9400b81ae030c00a88e906ce0dac46688bb118208740d1825f00161f7c3f5909f2219002e00a80c311d20d9c466824b048e1e24417801300160bc408f88c90962102408588d5116e46c44724013802a030c47488c104be035c1b388cd0516092c1248e8e801708ec00a80c311d223041b588bb0492091412588a5003e004c065821d01ae0d9c466828b0346008c07080dd004a030400587cd0f561d0c3cc8247010e02ec69b82550a060bdc0728ac9064639fa072c015018623a4460825f01ae0d9c466828b04921bbc74f40bb802a030c47488c104be035c1b388cd05160aa2043c245048e09242db82b31c9a0aac191882304c900966d98dc3038e04c401c811b16aa1d0c6e6879903dd008e00a80c311d20dac45d8367119a068c460825f02ce035c145821d0496091c12480231192009473c8c7901c900961238249004a05bc0fd4025848e092462f832318f9008e00a80c311d20dac45d8367119a068c460825f02ce0874125824709620ce446a815d09ca07ea00ac1f901ae0364043801506ce0dac1138025121e246c14580231b2a1f8c3de901912561ce405f8d190b6e3eb2011c36b0496008c12280130e5e1cd449789270932196c24581a8804b00541b3822703f2035c06c85230a22147c28c8025127e068c05d87c30fbe1fac6ca83750dee1bec3978355058e4a44191810b127502ee1b3893f0346089c05e817e804b00541b3822703f2009407f80bb0fd503fe6ca90af06ea1cbc4d389af04ae12641a188f6817702ec06b876b1969009605d801506d6007c00980cb03f2035c1248024802b089c061896503f2144428f80ff136600541b2813313ce24cc0d289650176035c06c8103112e01c489f813682ff1e240e64137848a091c6ca872f235a27ea081c9e7126606944b280bb0eca1e140e640ff818625940fc80d701b20a2c08181a3035606b40d3893313ce04dc07f87630bb21ef43f482c50df6386209bc13712c903fe06b828b116a07e406c823b18ba27c485787e30fca1ef43dc82c1017e346407f82b5005e016416e410381ae0a2c06c824902ce3214125824703f605740818339132d040e1238249020605be19283291cf5059e06b828b0f861f7c16286ff2219040e125824704920d4c73c87df01cb07ec1938ea08187035c0b380c30206238436780d70a22147c12488c10ba2170c0728e9d06ca0a2c46641038d9e021c1b4872911ba05bc11587e510ca443c0e040c38d9e021c0bf83690186040a1b4cc3b0e7e3eb20bfc0d70e52336482b817e8187035c2ef80c285bb002c3d081ee82ff02fc4a941338ba20392081c13712b5036e1148102818717046cb408781ae030c06c808705c6177c122824901b6365c8ec8ac71285036e06b80c301b2021c17185df0e66365c8ec8d950fd6205c1f190a88187021c2fe81371181021e0bf81330186036c04380d681b726f44a989a7002a036c4ef417f81862374460825f20ad04ce0998245003e092400980cb02fe07e420588c083f30b7c06b417f82fe04cc06180d71176234446e88c1043e068c1458d0d0f861efc42387db221a1bdc27c417f8266030c06b9057137a254c493828b043602ec68690ff14f104ce0bf8133018607e482b88dc83f3035c0fc905713e226f41b489a712a60a2c5d78d0d07861efc5ae87db2312277a0fcc0d70e5236543f5876b0eae091c03882450b2a0a0a0bfc0d702cf0b7c0fc4133818627ac82b88e105ba035a061c0c30266059c0bf42dd85ba256a0bfc9f711c224ac06b80d90e5216cc4ad416782662384061892b0436270406b895b05ba02ec53c87630f7a34341458367135504ce06181330492091400f80130196059c565890f1182188c05e8dd082cf007c00980cb0c461cfc125851f049216dc37086f307b213fc630821703fa)) (q (ReplayFast.packedGroup 6 0x5ec12b45af8b5e039238dc2bb01ae06246c7441985ce106238bd183107d1c2e025919a869f2a4c1a78b88831f08b40c741b58576035c165829103691c0e184801d20dd1bfe34680e48df70ef4143439b87360b4a37bc5a908191ae6009831e8b930a1c2e486c504fe099c0498085012217541b58367090a125411c840906e60b2c35c906f01ba1b6600e817a8daf0b2c15d80d706e60a441b28013004e08e409f831e8d8b0a1c048809304fe1af6133857d04ba137c52445c9850e024404582bb01ae05bc2e446bb8576035c1b985a9059a162226fc2e505ce137a0d4c0e506c606a434641a7834e07740ea84e88d730d74057906e8d6f08241058351158a4012351c36b0ba91a6637086e901c91a5e5fc85d48d2308041058149033919ce1018211022519b605580f88cd72cbc1a18a748cbb1c3438e86108ca3175c35f840c8c9f1cf4043864d8b9e1ab2325c191032e0372324d0fd1bbd149e349852b0a4d18c622b8a2e8c5f01247e74627868628f2311d02b1ec917de0b782d30b760d9c1cd416f8bee05ba2f8d07722f1170e87b86348b7715248a045b3891e47f22c4c1450ba115f6173925685d310541748a04866f097401481a9066e0b04206457789b213742f985888acb097401480dd093e083a0c4c18909e5148e309851985ce1052279c393252a136a276c70f0e0a1ab2275cc5909d507860f081d901b913ae0678d5301a501ae053806b21c9062e238906882df1c5438481890726168c6b586090d5901ae053816f03b601ac0c544e982f6037226fc2f91479108e2a28422828b173c0a241b5890606d225bc6e5042512c673085d2895316546ed4499812228da245c485075d11be29e8c20833700fc6a741938326066c06e446b83620372092c125004d118e50c8345145111860dd84b888bf080c1088110882b49545408a9688270d0c5ab440b8a72335a161d22d0585102687480b7081639641538e96837b17cc25d41b9837a06e401343f18a7a48120f7c1ef231d0ece12d85d6874b080487d4375a4063f7c03d4149829205441a8436980d6019c06e43558412400478e85f107fd0d4e2959212867f112c6ba43298a563e62193c53720fd0c9621e87ef203a07ca17bce2d1c910bc605780dc85df0f641eb85af09710b7629e84b71999094629a8250800f001c2be42c7800e159202fc00700bd0b160038ef6831f001c0c742c1800e3bea0dac00703690ad60038c568557001c3514265800e20da12bc00715650856003862e8427001c313420f800e36920fcc00717e107be0038c3c8383001c63141a9800e18c20d3c007230d062e00384f28257001c0954061800e01820b7c0071f3d059e003888682a7001c81b4145800e12a209fc0071f510396003871e81bb001c10a405d8e464a0a02bc52b056a192a029c45b23f9004e1ac82fb0e91001e02b8d3b00ba1a3c24780071a6a343c66a8d1f1a92004c60f400780ba1a3c00383bf1a82014c1dc8d1500ae30cc8148c4b10ba118c3fb84391995017602b8007077e350429683b91a2a01c469d84e909da137c5228c1f007607e40be849d086a115422083911a9234d43f887f90fea187408e874510361ddc4318413082a05145dd862d08d6069410c818b0ef220c43a78fd700ba0fc4424405799f20ef4003c0071769004e0b382b8800f05bc69d84e909d6001c26a8013077607a42374013800e05bc02b802f01ba2e8c3d0875f002603940be8c8b038103963858717027d004e02b8c8109d613a469d800709a61b3c0b7870b0e2e004c21e80e502fa04fe0f7903a81cb2e8c3d0875f0a7600bc69d81a91916054c66a813f1829037627584e91a76001c26986cf02de337c02b802f09da342c06e853904aa1e843cf875f10c619243478693093a35040be83b7191633c2003c16f19be015c69d843508ae114c6408c111a16060402b8435190234ec29c91c50352001c072805b23d6350460183b308c23052009c61d002505be69d91c31a76117c69d805709d213ac0b78c81086a44920b7c05719be30440b78181034d015e02b8c4a840b0dac26a41f99a76295469a8d0f1a3e35241318cbc838f1e6c42c8b9483833494685853b035106ae21e8c80835300bc60d41a79a820e940e38d2c80af015c0e084411a75015e02b8ce31a7613ac27481ab00ae33b40e084350c3a114c669853708ae069c0f987f510c6193436782651819015e02b827703f22e640d58bc7038210d469d84530882115c1db81a7174e2ee45c98bab023a187429b81f31dca06a415c41f9838234ec0fc8457183d07e60c0825700ae09dc109871b05ae1c5c107833f040a070421a8d3b08a611040fc8a570b2a29cc6528c97023a0aa629b8c6a84af015c13b82130e360b5c38b820f067e08140e081ab195e123c52b859514e5015e0e08435035634ec6a0846300ae1a4c22984410551015e23181ab0e2e1c2c3568d41040a070421a820f04ae060401682ab06160cf46678a8302360c8c0a180570ee21d6c5f642ab88c6095c0c0802d1a8214ac817913900ad095e6a080530356096c0e08435178e14ac155805707022e7412b8ba10486187c5dd857710e617f4302879719122f0a12bcd4103562f1c2958053038210d417782570c3a2eec15acf9d10e90aae6a081ab178e14ac02984630e2e1c2c356825b040a070421a820f04ba) (ReplayFast.packedGroup 6 0xf043c0838f23fa12442b242e585ca28d22b2c7d524060fb6420880d07d913ae036922f032a41a486e8f8b0e0e141a0ebc0a50c26043c275836b045e029402e80c70192075c1e48c3b050e0c2c142825d0aca00a410580e920461c1c291c6171d6223c2275c0a509d60db4279c73901aa185a275c10f00ba029486c836712b21eec1438049076647042d2836288031c1420044438e3e1622203cb4d15722d242038b5086d30e4c3a080e4814b017451b80a5021d0a9617382db169a4a7459640a580ba0a1c12d80a5048a0a14152826f094a25640ca804906d6034c0548a37231e03542798b0b1f162dac834840d078216d402885c905ce0b6c59d91b516910a96052836b231e0174143825b146e0354142825d005209cc289856b0ba604d4275805d050e012451b82450ef6143c279907b0a463a941528f2c814b0a1c02e8a3712b22574142825d0052029411780c703ae43bc1b485210be2065483484428be301744ae8a37050e029414281d704ba00a41178369018e14844ac922f08872c2c1e0812f069f110c8fe40a580ba0a1c142825b12b228dc18c8049048a13cc1b680a506c61c3c38286cb0d8e1ab4206826f0ef6143c02e828504ba28dc089907b046e14641738fab069d173e55882af1af916fe91783c089d71b8c275455f99f608042af44f380ba13cc0538297050e0124919459da25a10aa2afd2730a26083a279c05d021e28da0a4c20102923e92268c71b01c907e61b684dd09b211047ee4111845e04420c4c6810269061639b81f881af024c348405d81ae024c02e81851f7e099c06b8189212203bc8558b250116033c32182e514090d7e17b843d1f0d035e02e83f300ba061484882090576035c1af836d0b7e25641058fbf00ce03bc1438521025e0964348805d0bde36dc15d80d7030a42441af836d0b7e03bc100820921562c9406781ed0882127421284d286bf0174309835f00ba06147df826b212203bc10485ef0576035c045806509a20c041b1435f850e01740c28fbf04d6424410482bb01ae15242af85a50d8e10320c2c18507e60172158c6830d0e10320c2c05d0c260ac41af4013802606121afc05d0c2613cc1af808b00ba17bc6db8093010a024490c827f04d6308c2868545063e1b5c38144f380ba0dcc13f835f010a0b2c049826b011617bc6db809106361b5c1b681e900d6456a1afc05d07e6017430982870563096c611417b842a119a02ec17b00ba062415d80d7062e0c2c12d825909e6030c85882d305aa097413583a506be1adc24783970781062615d80d704ea062416942958c1243da00fc693003d07fe0248d4e82df19647b2405d82de05ec15d80d704b613cc02e836706d640ac0ff827501c617c436241ff852a05ec0b7825b04b20aec06b84f301860174142825d059609ac25281ff092e126c52341ff86d60c6418b837303fe123c1af41ff8d5607fc375810d01ca0ac4239821509fb04ac81842b18d5629042be8397056107fe37a81ff0e6e0ba2158c9571472060427e82b11c62390c21b8e4a89fb36a46d884371b5913ae37580e4852b05ec02e836b04b60aec06b84f302d3043c12c83e8821b078c27e823880470aec06b8c590046145a02ec2bb01ae05ec061831904b613cc12c830b062e05bc02e82750122024c8b190bb0c060b5c26f820b025e04340b48295091e0ef424a84dd06ca188a14aca4905d237943228a41083e11246ac859c82d307ac6c7410da2c60ef46a7874e80bb0aec06b817b0186096c27984eb02d2043402e849b0afa125420c8fab05ca0b9c313405d82f60aec06b825b09e613ac0b4810d050a09740618a490e9205ec15d80d704b613cc2758169021a292426f80c3063205bc520864500ba125c1748de480bb05ec15d80d704b613cc2758169021a290452484df050a09a4135825d018609641b9874108320d7c26e822d06ca145c8158295081a085485a884110ca01742e786af1809173e322805d19ca2d9a26fc2e505ce292a1afc4df1491043614282cb04d209ac8708d29021a123c26e416989d605ec142825904b605bc0b4849b091e1254087835f06ca40ac1cb888c86bf0b2c134826b0632096c18582bb01ae0dcc1b6823905260a441ae835f01ba10342e78521025218e23a7c619111905a6275817b050a0b2c134826b0576035c061825b09e60c2c18b816f06e604340ff82e9092e410c243874102d21484148836d045a07b20b4c01d02d238dc09780e5042a1a323a4c49109bf137c2be41ff9e5a0ac46f0410d84b60c2c18b82bb01ae0dcc870810d03fe34a43a0836d05260a442068521042a04ba392cf11087a3cba275c17b0576035c12d84f304b213aa38fc71f0e490a8e6b882a31b051c9670582a31b5d1c7e5088693054636c22fbcea7054637822c4cda7054638220b7c17b02de0aec06b82750bed05be142826b0576035c0b7817b062e15241b9830b04b21c7c35d848f0b120b5428d85a70b4a1214104820b06a204bc2158fc109751c7e0bd825906160a14133826b0576035c0b783170e3e0b54104820b06a204bc2ea83730dc21ba407282151e511c7e0bd854918411c6e344868508191b161de8f648337066c16945c98be606ec25d430592c60c120c2c29d0a360c220bdc17b0b9206120bdcf93050e024c362871b03be09fc1348267007e0dcc2428b8d019e))) (q (q (ReplayFast.packedGroup 6 0x2ec2317d18b0c31189e35086a705823092311c50d0ba1182e26d82d68ac708642b1425f8a8a1b9412f460781aa1a62035ccfb00d5005621d80148c07173c30545b5843216d22afc2cb0abd0d4e01d8352864b00ec19242ad80260ab22fbd1d70c05149634585248be3004c82b44c58b9e13122f2c16d1419032e39d80ca8bc300f48d545cf8df2002a218c4ad0892142c1ed801d0a1a10c22e4c08b010a024400580268b8717342e58051001610320a9c25d02a5037e17080de84831cac8d4409d848202722dac1631c25164e222920c8b1b384475c8e57170a3b122c4c60705b5027e009809e8b033b1c76a83e11ba115f65708f248ad73c34711843d1e4d127e19e8c4d093d15963a18be08ac704e436d45199ec237dc1f08f428a2f374476383e51dbd14567338ab51e191426626858c89e70d0c5ac44eb87ca2f5a1afc73d0d590bde7c3835f20be0bda0b3c8ef0692258209ac59318aa04d462a87390cba47242c085c302ce1822274ca6706922c8a26fc5891b3513465ec85e487e71cf430b8c5507e5066e39c825d0052091c0cd42b185620392184c31f06ce0c22258c0b107ad129606380c9004d106e1cc91c68833052c0aa8026854b06c415241358bc219f409a43f38bd217ac04390f6840f46f421782ae82a700a40a940b5840e02d424f4369803a02c41b442b583620ad21e6c5450ccd0e960dd8fc886fb007460b40058e7a0f4c00285450d590da603084e886bb0db417d90ea860b0d2464a42e9802e0eba16ec2130ccd0a9e6eb8e5f054e3a7a16dc36d05f60d8a152c1b906d90a8e28485150ccd0056016801483f307ac8514021870200820d4c5610d19066e13785cb0b9a1294268405d8dc216942eb4051a1b601748558091146209140248595238219cc585861303de15244ac84f307660f2428d80510e0e179202ed0db21b21eec04885a90b2a0a1c1f983b280a32ccc143401380a20efc02885970546004c02e83930d220b520b7c25717fd01760288597072613ac02e8a37002607e4169401380260144275846e81e714f42eb4023815e42da009c0510b2e004c24b802301e60a8c275805d00a22b6417482671a5503ce01183930546014413b82d701de0eec0b7402389d6017402882a3077e0e4c011827d04ce0ba470f402384ee01246a782d28027008c049802301e6004c6de84eb07260a8c1b9805104fa158c1658591090e12441dd8f6520560d740d482a50c960c7a011c4eb01e60a8c02881f91a55004e0798393054613ac02e80510336024c62c8bff06e609f4348856304ce09a416a80230022004c18f853f09220a94614851b15ce0342152c367079a1d04109419b81e60e4c15184eb00ba07e40cd827c83f3017435e40f380a209ec18b82a3072609dc16b83a509d607e4151839300a209dc16b80f301de082c16990bb0a860c5c1858521025e161c1dd8d4b208a3d920fcc05d08322924028827b062e0e4c13b82d7074a15f407782d31c6e03cc10590bb06e6002c024862f03f20c2c1b2836b070604bc61483690e82137c17482150a2649dc346841b14810a8e275805d1bb505ee109817a85430a9413e40818102438a046d0cd01d2039c15083a480bb017493c805d011a0b6c18b827d04ba00a40f280470466064415142db80ba02341d2907a854b158c10742a182a2145a02ec09100ba043a12fc2c10ba5017602e80510a7a13ac2588091054a014402e853d09d6097c13e825d05ba00a41fb82aa84bf13ac02e80b700a214f412f83930b0e0edc3588fcd1a86175437486f3213a06f41b582a0854b13ac02e8051061609dc13d8a7316160ce42ea86e90de6427415241478302051a02ec091021e0244028859700b907e613b90770a410176028805d0726038c133827709d6146470f405d80a2165c275856b0d6219cc585805103f208dc13e8563041e0c1402e8bd10a16146c24482da860b01445398b6b0b22122416d85cf03020c140f28a2e85b747cc2b28359079a2af20fcc4eb14e615ac33981f91aba1cbc16d8a7300a215c4161920306fa47cc421887f0d3619a41b3836883f301441dd82c323e60f142b2836506ce366402381f90b13060471c456b89d6014413b859700a2150c02485650616097c1c9856b0a3201242b2924e8ad70ce419d849f0e1e1c6c05485b48acb029c91991f286b70b3413e41a986b20d9c1ad82fb0e8206a2291c68b0a39141e36386cb0b1d13ae2ca80508933053401344438d8e0d8a203cf0d0d263d22173c2c10ba10b9683886ad0d0209ca16dc2e7245506ce06381b2855f1b3491a42a185ce0b6c20340a58e721842028c0510c26126202ec05d1d520a84735405d855e494a028c2e500a21bbc37480a50016017451b85cd0b961932172c39300a21ba4052805d0c2e28da028c5d50886029402e85d507261e046db805101260b9490a87d48933014402e849888871cf429142a384ae034a052c09100a30294028861283af005c36c4051850a097401480a500a21ce4370815303ae002c2e582870a92193c1fa4051850e09642a48319050a25744ac84eb03ae002c052805d004a0e4c3c086170e0e0ecc61184430a0e0f048fe805109221f5415181810bed141e036922f0a0e06540e4906889d70a1c18c84eb21ee0e4a275c05d03ae02946db82e5001625641428287009213ac05b85b71722) (ReplayFast.packedGroup 6 0x99c41541898b2e02440c3817d031213f458c81858e4a06120c4c5970122061c555807b155e036455482251e0640842ef871f16322a6a0c3c165155a025c5c8418581b23eac554407b81b22aa40be8097121e01ec507908710961fb40c48aab071a061c3928aad020b04140c2418982ca04d4556416581b2485455441058d7e1b042c7818880f70364554805115561cc4112809709f2212c3f68105155a01ec27e80e304ba099c417410582fa165c08281890e49041606c8aa9044a0144555873109f2165c04888430fa6025c81084fd01c62c6412e8a9d2366121455240db844619bc1a48c4281b311fc552809707d644ec0828aab09fa0bac8708a0e812f036404b409d8cde1acc20291b1105a214204bca4d012e036c5268097013a1f4404f830481b3121c06c409d955a126c5568a4d092a025a015c02b22dd025e554809d012e2ab204ec09d1551036606c8aa502ca0fae24a8aac82cb125c526809f020b0c1406dc4891545025e4878097155617a42f5808710a5025e3478225013e176c04b8a0f1e06035455740d9813e0eb204ec09f06e9025e1128731013e176c488890d210a2b4c41f884510961ef42ec886b0c1a00ac54d85f907d62a82015c529044a138406c902d2032036c08280590ab6167c01580970af6215c3d28743013a45dc0b2878c90a71c5409d48158b4e2052022c84f05c20112427c08d00a2285c579484d86462182424c80d086604e427e439d8cc60e722f9c3f907fe082c2f9484784ee09ec20e42cb859601aa41dc02f17d51de6917877904e520de02583e8906b1c1c732472d8e5a20d214dc5b1053520d63988b268af3004c2bc8b20906708dc86b46bd8ba6169c35e482f80260234415caad153a293479f8aa8902311241cb43ada0ae2aa20b9c08d00a22a62037c173075a01ba27ec013102111f6028847c88eb11d427e4433802602340288dca80bb0fdc2ea81330ba6017434c85a708e610ca40cc02d205d1d1e1c0805b0e8d205e29885291ddd2036009880c88fb004c04f8b0f01c611f226ac0530df50d8626a83611fc90f8e58d877f181d023e1f18f62811b023c04642a19c463c3421c8f1e84670a84143408d84662254046481197ce2aaa406c47d161d0bfe7bc8d9b1eae0bfc73842c78dbe1b94163474d977e33aa058c0b107b11bde12e80291f4a410c10746c9a0ae2c3225ac5370e990a768de902b053a1b2425a46238dee188a156c5df0559188e6b58d5b0c45086e10c821a900f1ff43b848039702396a3f4ce5b19023b323f2cecf1902397a3f0c01324d1006e76e801b1da11dae3798eda86fb0df43b547d5813e41cc6ed47cb813e376c1b980e48def44a409983f70d1a1a6207cce250b4e48a41ec40a3814603e216ec54505b9071e0e382528cdb36846fe80fd1dc1189e143827f010a054c139457788b247f225ec3bf083903c60788ff085470a8c90684bc89b313640dd85768c170b2c33646018c4e345a0f7c1ef01c1104e1a484128b5b479c300455f8b9e182a061c5cf01850b3e104855e849716b4167412584960492124c2490ded1f26005805112b500160028612866f092c19b46ff80a22fe2311c623199a1d0437f478f950e2dcc1ba8b748d97374c59444f58d9613d2223c4470f1d1f0e1dc87be8f83004c54d82e315551efe1db8286871b2aa4555838d141d1ee605e8a1e8f6b027c1698dda8f5728941758b208f5300b45f6843d201207ca365c2250d951b665ef83c4859f0b3c93945f38be61b64658479d84ce19d2194c69306511d8e28a85098ec63c9a138d17f04e21c54284471b9a5609fa37dc3bb0df515762038f44898b1c6c2ae4443a45e0a0a1dac0f5076a219a0eecf7d1ee610ec71c41d5898a0b44104844280c307740ea80608c03002c61a86008f27160476d84c119611e4639d909c860f2d4c51d42b5898a0c1c15a444b8896483215ac35105a105560aa82b48d4f1a9c1e0478f88e210ba3c0c35105a91dfe0568c1681eb03c407a477980ce0ffa3b9cf43156a39c23b6c3ff01e232c233ccb4116ca19e45c1476b956e330a1bec42b20620df4896438586fe0e147a046338d8618ca34ec69d238d1da60068fb28ecb00dc6dc45f38b4e3f221b0ccb109aa14620d6c5b106c206b413244bd8be612f23b1cf0d086e3c7a3aec34515ad0bc62419034815702ac1784755855e0f147ee40158d2614ac00a42e983920ba23a9cdf5087236aa3a7c34316b51d26009926a8e571cf404f86168e4b293438fc343153901d603a8a008e07299c1a18af08df33964375cc811d8d1b8e3928e26865b28045148a25065a28621edc0ad07b502d619d83390e36082c2d380b48db728a41a48a008db302b406e40c5817e031482b8a148daf45a4530421b84362822365c229043e27fa34ac87d0d29033612b80cc8427084c806457d8afa3c32363c0c5017e284a24ccddd1d790b1e07282c70d1905660ac84988d8b004c75e46bd876a060a35bc3b507f11aae22a84dc8c47146c31146a787fa41a2350c1e51f8911e60b983b908f11a6e02885d484bf097c2ea468787722ec22b7c5eb0add1a0e38c870d0d5919f6297912b04a51976632851b2125190e2d583da8beb1cdc356458d8c8616322d7c5f5042516ae2d585ae8cb312b4216464f9ece0f846fe462f8c5e0f1231cd18b0b710ade24e8195056e)) (q (ReplayFast.packedGroup 6 0x451202bc0290dda1802022c4130aa22a22014c2110406452c014871d0e1a0dcc8788dda8053324c0148ca907760112014c17f19220c3c0bf8c91061a301c9048ca30052156c65686930c3a10ec02b417f805209840bf8527195909868a7802882ff4794022cc9d02fe15c4389870d0e3201145d487ca808b011466d420d81060224013417f993a05fc1ab8373041a098405b845f095108361ab8c9d0e261c3438c827b108e19cc3e5404586e610cc0098371008905fe1ab817f06fe2f5c25a8cab0b2a08341f08ca719361bcc1f844b5841a0d5c1bf817f09d50dfe0bf845f0e261c3438c87cb0052097425e43579a1232a4009802904ba0dc4673828506321a0c0498a56864b18ac64642bf88e2093a15cc6931791086607e8dfa83f70dfc02d8564803b11c400e40558a62187c01684b505ea0ae436986d10fe201543f9409b8092466a00ec4410cb200747db4055864a098c10c87c71a62068c690861f0236090c21e803b06fe07ec1ab859f0f2e01542a78555242d015602a809b0e8507ee33881610236090c01d837f0fba1f7c3ed87d310fe07ec42a8bcf18da34bc2aa85ff0b360afc2f3454f9b02221463644b5896a07ca218c05110910e5e777861f1d6d003e2188449072e003c008865c89fb14d4412881b0f4621cc2a78252815b02b407a83d8811f023c7b183df1e8a3de427e804b1a7a114c1de83b10af638ec0f380cd145915ee6ce8f5900b614d463a8f228adb029c7e3454f8b8e18b227ecf7909fa3d8c1ef8f4489fb39f473944b1830204f20b9c173011a01448c9408f811e37e2085c10b096106b638281ac89e31cec278421f8bde44ea10dc21f0435019e033860a88eb014423a4155829e0552062c013018913e61f28752836708bc0d9416f82fe05ba0d6c7110359057e398815e89e31b0c51f44b18d0214721b7cbe900a2002c39c86f50ca60dba24cc53d0b4e16542e94475a1b6030606085d488cf198c02e43fd8a8e31421fdc3fb1ce614b473643fb8a5e14ec7a243f9a2c615b48c543eb863e073c90343e7893601d20e3c03d0a5e004c0e343ad8b4e0fd21cdc275012e376a1cac03f24890e3637987390b2a185c1bac09f1db50cde0ca83370ce90c9e834833a847f3ae411f8ec482eb05d419c42e58e7a0b9214fc457143905fe0bf8317188d05fe0f2817f011a03420bfc0b7064e0a7c1068ba30f421fdc3cc87c703ca0c6c02385e1005210d45ee815b0e9a045c1ba8f0902fe35521bac03d005210dc4268cbe864f0ef4014825d07760a12141c5a7084508fe13d8d87006214dc1bf83171c2210f419387f10ff21ddc13b8e81047e01645cd80fb093201241858eb302361fbc2d0874284970fe412583fa81ff436c02ec0ff06d601441b8918f22520dcc139805d197103fe141836b0de612241b380510a8e0e548e080ff2142308405b805d091e11ec31191551db615e427e85fb1ef23df4790869315f10a0e02e809100a244a4099837508f60f045a782830a92075c1b5918f075d0dd623d805d01220f04123805102660174834901503ad0176048810f00ba0244339405d80a20dd404886f304fa0c5c12c836b23821dec29e83bb00ba119a1c5c08d00a229fc20a8a510e62469453e8b5f06862a421bac6f3086a09dc1dd8edb00261dca0ebc0510d7903fe2d380fe8157075c05541978dda11542118bd90792168c688805f8a8a065c02f43518eda330a0cbc5a50ca1064604f85f6819b02340cb819101990bd621e8326856b0e240c082b485bf14e40178254856b3f2c00042818082066452742298a5e016c41d41d58d0217d20d2ce870de61a6a0cdc75d0fc1062607a90be804730a401141858dea160c0c24023804607b20c3c47501b9061627686f482cb14e490782548277400c25881ec81b317e41fe8c1305a9033e0d29094812f152404b87cf0735025e2a4809700860c2c1b3841d0b76075204bc549056a16a41b383b280f7025c03d80c186ce153a04bc0490a92025c62c85d500a2033a04bc5ef1ad501ee024854922a22e343e78780805701ec554802b092e293203dc02b149a0234507822901822abc7e9884b0fda01ec54d82df07cd01ee0b2802b149a0234507822901822abc7e9884b0fda21044328843105a03645558373153a00ac526808d141e08a403d8621155901ee0158a4d153a2abc39384f1012e18d42db813b0cfe2a941408a9f092601ea09dc73d155e025c072813b0d5e18ec36a4165818213c40b2416d81120d420b2c02b149a05b40468a0f06da0eb417d82df02ca0ce209ac5cb0b9a1312060c02b149a036455581872042421c42285d9108621fc39c808d141e025c09a8aad068a2a740608a9b0eae01c42ca861103360a12060c135155a03042b88184830f00ac52680d91556421c42587ed108621fc0468a0f04520b7c54d8135155a03042b88c01030b0d140618a9c818300ac5268739012e243c17a8a9d04ce359c1c586850d12170c308858b0706052404480c081b313c406c416584ce2a6a06cc02b149a023450782eb075901ee55180bb0202100c8088aa68057025c0b28aad00f61a048ab802a80f705f40c2402b81b22aa411281871556062450784f7108a21ac2ec883f0f7a212c0b2807b155e1c9c488890d15361f042ef802b10dd06260c48aad030e0364554817d012e0dd427e80e304ba) (q (ReplayFast.packedGroup 6 0x1b9436f81c10932092469380a11909042622c854a8007041c0018cf6820f003c060920b1a71000e00184390212041c02e4109983a01f600783151975000e00187f10e8a01f2001c4e309ca041c208840f0006140c1c84107903a1ff403ecf3100fa0efc69f40c197de030400783e51a8a34e41f082831a4d033626181b7046207b2060c0c119ee003c8f28bb308b230748fe83bb0762312469f8d130a5e016c63a8cdc8183003c2328cf680bb189408f8416806f11cc3738412801f01746a38bef1a72003c01b8d33019a33dc21e8c1d008e079c06040cd9a8e01745f78d39001e00dc69984351ada2b442a08c491a7e139c1de83b11766306468940c1819a21da01bc435086e10ec67b8c1d0096079c0668a2c801f34e402e8bef1a8e00dc67b804b001e34cc7c8881f101215b40f58c85014231a4693400f9a7201745f7803719ee012c27384e309ca13840078449102214440608b7316f22ddc2128188818300dc67b8d3900ba2fbc22484e709ca030423f8b70818311247de847f096a40c421584af025208dc1b840379a72351c01b8d4500ba2fbc0608c49020e34cc08481eb07be349c90e851b186a080a084c3df1a4e12b4801801d0665041e01e84fd1f21030602e8bef1a7200dc0608d4480ff0f7c69380a90b5a041c084812b00fd030602483df03f2349a02ec0371a8a0f9467b8d3907760ef473e8d3f176631241d8805d17f6344a02ec2b3194100de6a3805d09de33dc5f780371f5e34cc1f08d270b4e030460e8d39095a113400e83d507b63fc409940c1806e3ebc69983e11a4e0bd421e87f10e8a087c69f83bf076e030210fc037043e344c00e8d3889df351c27183bb077a0ec469f8bb31a263cc440288010f4620840278c1d1a5a41b4624834f1a6507ce29b81f31fde1fcc2828f9c843f07cc7e18f308183344c03ec28f1765017664f805d0182087c9138d4300fa1754270908f019615e202ec0c10baa087c02e8d2709de33da02ec05d229113be10f808d1a8e13bc21b843d1a7234cc43b8c1c89df01f464280a10ff61fc440588211a8e087c0468f911a6634e443b82f51839087e34b80c1993e030439f809f21e1030664f807d0026014427384e11606423c933407d993e1eec03e821f018101f63dd801309ce13942708b0300fa2c52147c4e709ca0a3a275c01304a5136e30281c6885710ac81884c3186902ae0558e84897b0e5c2ea44b787762c6a25acb8f0855106e37b841c849700e46bc82528107023400580890106092a168c39321e104ee09d81128583009c2128460836706cc6944295a1b6106c14a808d21c20144160825d04ce0b44009809f161e298458684b715d642c479f84751622165c92442d1811a438414a82c104ce12d475e42c181d60b4404d82c0896b12d482b8013096f2bac1a18a60852b02446a94145852a0512160c0eb01c60b0416844b589e62a2a20dc051101a106c82b84951685106e25b8b43011a29c45a3834900a22d14399822315ba20342e2837b10e21f9c2ed85dd105a2cdc25a841b1f9912de0468a71242a2d1a1adc0eb04ce2da406180e305a2157c048854306b512d623f90e1167d11ae04f82d51bb5117e71f86931c350b7637782dc815736fc1f28e8c805300a4055436980520da2066c029019901860148060832f00a40cb405f8052017a20fc0290be50b1e01482c6846700a411942dd80520b720aac02902a9084e014821283c300a40f041ad805206b2209c0290c8506ce01481b287f300a42d543ed805216ba12fc02904bd0e5e0148698871700a430342b180520ac20bdc02902f5069e01481a686ff00a432541938052064a1b9c029096d0516014814483df00a40f740078052001a162c0290589063e014818e84cb00a413242578052095a10ac02904290dc601484ee86af00a47d041c180520702095c029025504fe014813e81cb00a407240dd80520372173c2eb20ad061e0148186859f09d404b42c389b642c2155c02905550b06048835a84c31954330840c849700a4116846a82db0b5c1c1816c848700a40e081530509083e82283f90789080e2209092833b00a429e86a50d3e1614160860905cd05fe8538f7a8233462c1e2824a81d3020c0ce40e7817a0fb483240638d8e1ee40154055862e0914024850f0412082c185812f069e082c185806304ee0ce418b8319020e039c66e856b1c4636447928ef31e4e015478640e7820e04ec046811914ad018e083828500c6041c07585be80c70914024850f01d2041c07680e7070609bc2918062827703ac076801302fe0914024813b041e039c101852320d1080e0738bb701d6041c009817f048a0124287813b041e09dc17e83210632080c11fcedd0ab23b42101c2770406166411f82431d6908fe1308d891dbe3b4475e8ee11c2a205c11f42619dda3bbc1cb8e1b1da63adc40b8d2107021e5211fc1810d262062101cbd10405083e014831904ee080410482cf041e48bc2a9830b04073b7476f8ed11d7a3ad47708ea31d2e205c2cf838117ee0ae209dc17f0632041c14283bb02fe041c1428013047e04ec18b817e8277041c101817f048a012428783830412082c08c8013025e0984244841f088203b410080b7071604ec8a2426181ce02341088fc71ac908461088349068a29ea108c74f151d080e185817f858603ac1e280130df6) (ReplayFast.packedGroup 6 0xc8c0ef8d89005a060402c807f0eb201e20efceb50646046c0f18e590072218477091e506463b1c5d181df0f31078e13d8edd1d6a078c2938ee083c715c412e831904fd077e3d28d8507723b420cec6ed033a115468b40bf8a3e14442e940bd817a02fc01541d78b2e0752078c08d00a203c20e9c5dd0bbe2b6c2f88b38831f15ac0c741c98122075c1d38bd2832f1754340825f03a9063e362851482f3155c5724109877a042200ace151d7a3b746c48ee1002a3b62084c04b02120eec616805301e739f41a780f2827b29fc52b85e3082903ce71c8f211ee6366c7bc80151ef903c60e98a5714a210541568a7e81bf023414a90210f1e2df406f8b78816b1a4416b4045808a2a12045c507055501fe3d287c7104645da038c013094101a635c836c807f2c1c1a48a5e806719d41378336800b00142ca8051007e030c01986db00d203cc3f040698066014400286db044e0dac1b290d900e216dc019834914ba01a45364071a1b216dc028800500661b6c1b5836514d62cac57f822100d31ad488b40338b2a184c078801300d205e42ca808b007e0d94061911b00e20c84028800b038a23d403f825904b60c5c185845f016a3c240198275023636340c0813d0ede1f1c179828b0cda280a0bcc595007e01a41b280c32236022c009832100a2002c0e2869302f223d4401825904b60c5c185845f1d6e02d4019811b1a4209d43e68d8b0eea12c20bcc5950026022c34981eb1dcd03c60f580131db5022e2ca803f000a01a41b2819704fe09b414380c300a2002c04581b1039205e4291868708e203c4028818e83930a1c045827f04da030c028800b07a614740e483350f8603c4028800b050e022c0d8818f831e184c88d840883930c7c0ab81e9223a12720cbc595007e0dac034825904b60c5c18581750392077c0cb827507a60cea0efc195075e15a419341c980a2002c1e986130a3a07242eb4197802638546c48ee11dba3b440c0802d0a5640ba060c73f00a2002c268861280e33a6c3498e9e808b0d2453b403f8b2a184c200836b007e1c242f785e90766189a01fc051000a281452b80bf0b2a004c00590f10e421cfc1c38a7f008a37440708f8b171a009c290803f050d01a62ca80690c2501160228013017e440489e4069800a065c52b801300a22814060859500160dac2a283c917b2175c1e78249017e01c4847805100161adc6e881c91fb21de40348b8d0a4209fa038c36b00a22f6400283cd032e281452b80c10b2a01148788c830e4229fc18c8013050e01c48be4197832e055c0608595062a00140ca81de832f165430981e3061e1654028800b07a60cf40cb8c4483c7165406181eb000a014476d80130fc21b6c079c3490e9103060f180f3223a0302079c0510016195c33284ce818317bc00287110e1216540f680c103c617bc00283930e221c242ca836b0c4e08442a68259241a03ca060c595000a17a41b580c1079a184a0f6c31d062a3ffc31341e38bd2165421186128183143432b80c0800b0dac63f8bd90b2a0144005800483bf36dc24e410194ca040453141db82c649720bac26d02e9074e5e2866a814b16541c680a50cbe0dba0e0c4752161051e75e8d891c2a3b1c0a38ed8836f415c590418f83be0b120c4c2191dbd05fe0bf8f42830f30d48ca41858f4e0942092cf751cea3c9471e8f47028e367a086c45d093900462a58011049d027608e824a8007000c04e410783ca2b2a07ccebd1c2a08fc6c48ed123da2f2c5f640f38a9633ba060c525093902c6092849e810708b40f68c450412020c82140ad8e6e061203fc013054d01f607c805101820e54058800b07720d4403e81b700fe0eac1e883ff040210640f6407f816203041dc835100fa06dc2d3805101f201fc31783950bae1524079805d07b21dfc00b818f212202b417284091db63c8493387e10db648543a440ad8b4e175c2a4871a80ff18bc764807e80fb014406083b90c5e03e42d380b10016024c03e820104720ffc03fc07f07a901f604285a701160e941b68093077218bc5ec807d0d9a0abc2c491bd025a1724056836908f6061a07cc0c10b4e014400584b3020e0ee431780f90126022c1b682db021a0d8c18085c9015a0da423f847b09b903e606083b90b4e175c2a480f3079202c40f1807d18ba12b426383d317160ee4049871b1fd60adc07c41078b4e03cc20040c18b4e175c0798eae8163169c2f6860f07aa2aec30c80b11fea1dfc1ba84ad07fa01742eb85491d5e183c04f81930772030406ec1e9053d03063e287e90fca006c349858c80ff3174244847f040e0db203ec41f198501762a2905a806f37e43028dfa801f11141274003801e0edc0018d12801f000c6898d3f020e0ec467b8037189214bc66e80c1001e0174699832502ee307408b8181056a35ec07d807e80bb037460e807d17462eb402e4177888a0afa083cbb300060ee468940dd88721ebc44440a1824e011c0468bdd0d42074c0ed84a50a1e05dc06e407f838a30d201bc319001d000e08380030182003c67b8d33006e142c2a28d4507be349c90e8d38806f000c699810719ee00dc048800b0182003c69c81291a8a028403f41298016065a050c1eb018100de00780031a661114315810719ee0e640608bb307820a3c35487ff241a20240508d4507be349c0548d39095a00dc66440a1801e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de0098077143101a6009903f14d100a600987aa800f027c31e80e3005202440e090b104d6001c046801314ae01fc0438069050e164432a90450af901a61b58068810f01fc00380870117198c8fe4087813e18f40148091011a004c0038a5706d607041438837096d01fe04f863d00520234009800714ae0dac0e0807f096e316472a8029011a027c31e8013000e295c071807f04ee070425b836b21620fa4023857d039e40aa034c09100d101fe04f8091050e001c1b5816880d3026c0874029800e027c0e085cf0122165c143865b015a39f404f90b101c609ac00380910b2e1cdc24282870cb61ab433d825b208a1a9a003c091021e354c04f863d0052004c00388692162070441b809b0afa1f0c3174007812200a4009808d021e02dc0038a6b0ce2027c071825d0c7a295c6a98a6d005608740f887e70fd61f4c3c4833103ea0732014c48f011a004c01490e114ce08ac0288a6914da001c04f80e304d242c407581c10b9e0aec14a817309ee210443283c714ba0a44034809102e606cc26e8f7a80d302340098a6d02e6299c0288a69045613dc4208865078e2974421882d14c6040405d8403053a0d9426e4029891e027c071826901d618f42e7802900d208bc0aa8091036501a6048809f0b9e00a44ae808b06d900a615d8295000e058404f863d038202446a990e1002600ac09c805109ba391c08a85970e6a39147458605109d001e04f863d011a004c03f800721c21c0a003c09f0c7a004c04c8af5011a296c8588289038200a401580070e6e0d9c574906315d60e74843871715dd001e00980290056024404f863d01322bd40468a5b044642c414485cf15ee001c0988e2915d2021c0458286800f004c04f863d0052024404c8af501c609ac13490b101d6021c143800700d1021e009809f0c7a2bdc014802b01322bd485880e304d609a42e7827706da096c15d829105261484043840d0c9a0d6441a8427085210845768aef212e0a52014c091013e18f4009808d14b6088c0288af301c609a485880eb0b9e0dac11781b31a522bdc01484a502562dfc57781eb053901fe009809f0c7a01fa04cc013013e18f40468a5b069201fe8708dea80ef0bac579405980261b2a02bd2810b82090200fc0130029006e2ac867c802b005476d8441013201dc2ca83bb1d8e006c770845100ae3fca00dc09900ee0eec00f8059003616546c48ed100b6396400a8edb088247140be88770a2e16041f885a718ca0dac50e407780360164143401f803601643df401b81320c7408e801f076e01fc00d401f823a3b1c04c831d1dc23af402c8d891da2007c13b8e8300ee04b200fced1002a3b6c2208099063a3b8408e8ec70a6e01646c480311d7a049c76e8693003e40bc234817d0cb221dc2c040998132005476d84411c2a016475e81df085e11c476884691b12060401681770eb203e43a282771fa23a0a04cc0591b12005476d84411c2a3af40ef842f08e23b4402d81811cb21bec04c8ec6823b0d3c00a40f58d26358a03fc04d048a3b7421a801501ea3b6a00dcedd00b2080a00ac05900360054770845d1c2a3af403f831303bd01fe00d80151dc2117422c8059028e396200ac01b023a005472c807f08b6102c70a407f802a006c21a86f8802b18ec02c801500fe3b740f687ac802b0eec02c801b08b618ec00a411d8f421fdc31d801b028604740f68e1508ae3b6a08ec11d0035050e00d843500b2362476e88891d8e04762298eda803704740a181f91dba3b8472c853900b2362475e801b05be3b1c3cd88590572078a0fcced9023a3b840a183bb1d8e10dc42f8e5882871eb408e8143077607b20a1c0591dba47f403f411d9db204740a1831b1c2a10e48fe8ec68287050c18d8e14828701646c48e59005e3af40988181028e0eec76e83890f421d7c64581e2823b047470a84651d8e320418e8e58823b3b6408e80591b1200b475e818102861dc43ad81f91dba18fc64581e31d8d07e602c83b702ef07e46c44059877a3af40bb8e151d8e0efc76e80591d6a081c77086931a99081e1df8ec70632006a02cc3bf1d8e006c02c83131dc1016676381771c2a0efc76e803b087a01620bbc3bd1d8e0efc0bb8ee1063a006a0bbc3bf1dba05dc13a8e831d7a149c0964177877e0ef4763801b850e0e3c00d8edd1cb200f476d81e905023b6402c843706363b8200dc01b1c2904b61888eb480ff080c2b883c1048a3b1c21a807f1c2a013418e8ee1086e3b6c76c80f588e2049c21684af0cb2111c75a8ee10ae23af42938e83031603d41bf886702b643dc261849c80ff15c41e08d891d8e10f421c8ee11db205dc75e812d00fd080e7638d890062016676382031c2a320472c8ebd040e3b841898eb5023618fc6c4827500b23a0a103c69303e5080e763852d072232043fa8e5910c60c4418e8eb51dc2187c5dd8ebc83db3b841df8ec71db210e408e8d8905523af200dc2871cb23b1c5d181ed1dc21e643a2801b0d1e1bac21a8edb08723b641dc862b1da208fc68891450a2e332425680a908d20f5c1f7839e80370ee400d41ed9d8e10f437c41df9b1200b40c081df050e39640f68ec717461e843af83b703f3322c76841ed985a077e0ef8d89030200b475a811b23fa10d40a187710eb62fb40f1c3b11da1077e6c4807f9d6a3b1c0c0826306323b8202cceb50236) (ReplayFast.packedGroup 6 0x2f34264841514fe08441b38a510e6204e402281a31139042e7908d910afa3c3478b8f25200612b4299805b17360a84246831d1ccd041600f80b08207165400c86970b2a161c00c800b033a0eec00c800b0baa09842d385188173376405c8f0681ff088c34e8bfc81e32dbc07e803681bf0bf409740d599a231ec8e88e2e811f026404740bf87263f3202ecc0b00ba134a05dc5951f8102967c0801501331814035c013004500ce00980bb02f1009e25f883307ad006600c80510205006602885d500d6006402880bf004e13b409985d50de61cdc78780330b4e167428581d52252024423a8115050e0c5c8fe82f7101a321c0528284806701442ea836b012201442ea9129017e009c00c81d5028a15240878133023a1dec184402780a2175406a81c10de61e4401980270266023424e801903920dac1c5878b03a61a2c09e8f20806701442ea80d503821bcc3c8808d093a004c1b5838b0d1603c476040198d36035400c82ab0e1e0e5a00cc69b0dde1a6c07f86f300d600cc3c880d5012201447f18183077601447f1836706d60354383870f0382158404685b70d6212ec00c8277062e127423982f701e211f406f401984fa09cc00c8769013103fe1c5869a80671a6c374869b01aa14f4019806b0d361bcc3c8808d093902ee2ef81368163015424a8027816201945348027162e008c1828b2681632c3c244805480cb125c02ac023036d009e409847f164212140d7402381fe2c8401180550912009a02ac09f011a1f546ed80ef0292099c044838300c9009e58780ff1642008c0828b270f9229a41a480bb00561b7409c8b291c4628743b4804d17ba02c401385230cd2048c02a8b168177041459383490681008e0118a6901fe125c590402381fe2c8424480ff16422bcc1a1817d004600ac58781391c4601345ee815b0246125423f86dd162e19e459480558b6a06fc67f402381fe2c841188023000e024408781130d6202ec02a8232804703fc5908ddb15e6125c534834304460dac59487290462027c0828b2702162c3c266815706ca2bf41bb82f90fc609743ec87b517aa0a24011902b21a616c425d8b1c821719c407f8b21092e29a41a1822306d615d45944105a01603fe0828fab02222c9c07f8af30686124c53440ff82222c9c07f802b013e1a048ab8ddb02560324063810a8257027c0888b270d02455c86d8dda822303fc0158fab013e0d24096834514d22bcc133816d0bc903fe07f8a27000e0414096916081ff03fc5348491020903fe0be80fb038a044459384f510961fb407f4111891e0416095849b1f562c3c095809f0f9229a41a18af3210e1a046208843107e21048ab882d0f7a20c43c28ddb020a2ca409a86410c8e04ec57e90630056044417e84a521b504463408c41067a082c0b884a5022104ee5718681069a272493282fb02ba2c5c19d825d027604fc23687010cee050c58e82af06ca0a2401582c903ee0cba0a1c4a7094607dc19582c8827f100c2028755163904ee37e86b308da2c742018754826b1f2404f812b1f560d0c579810516522c3c34091571bb6421c421882719c204d435a840315fa10fc1b28430826b421c420886519c245c435a8b1d15fa0bec3aa412b964e04ac096cfab1bb60d2406e412b964e001c7d58349068a29a457980930d221f52090c0d10a3104760468467145d033e06786fd03b5046628982e881c3146c0d483f88147014406885950c2601ec2a48119009201448f186170e720144309924500162e3407083c917b20ed40d880a3023a00140f58f20823b08b40c9841a823343642f486ff076501a606e806880e30374038400d801a09c2074c16b01d104562e782c28023113c0084101805e13aa07fc223239503760038432814b02ec519406f8026066a035c6ef01fd019e006806e80c30dcc163405da01e0a8a020c00b00d601040cc805d06d6052c03081e5004e175403e80dc80bb0664052806b00820a040ad8187143a0efc091805d092a0fcc2ea86f30ea20d8202ec041033202940ad812302420c5c38d83b9143a061c3b48281001601ac02e86f30dc21ba43a8815300ce09cc2918135093a376c3c94067a3160f7428c405d80820664052815b02460c5c1df83b900d6040402e811900ce36dc2ea410186da0c341b1870f0e22100425e40a58202115c0208085077e0dd40ab814d061a1e0408a80a51bb63b6a08ac00b0baa10041b682a506c5040618b806b00ba0ee4244811900cd01ae22d91f480bb01743db82cf09561c6a02ec05d059a0b3c38d405d833216a414c805d09120d9450e405d8b520a640cc83b902320ef41df80a701661c443848715062e0d6438d86270ace065402e835f02021272033c199022a1c1c042871b00ce01ac08e80b301b904760058041004e0e84058813f08f2069c11c41158b52066408a906f185240ac06ec0dd0a3104568788e628203115c28c40f985f60ce207bc13b021d03ae378879081b3016c8e240bb80a21a8a056c6f30f21026e7f292050a3101360208047021e026c020804d050e09f412e85951bb6099c03b85950ae2125c2cb806914921cbc44c409b808201341438595013609f46ed826700ee00a412e85710026165c524872d11320544034409b8082011c087409984ca0c7a01ac099007a00d46f340998eca39b2043cc530ed2118203fc0f701b1)) (q (ReplayFast.packedGroup 6 0x1f60d28045809e16541de806d00fa024c00385fd000a011203ec04f077a165402880150e560b4439c807d0241013e04380150b2a0a1c8fe84531e42004c02885470b2a0a1c8fe838d018212442d980a3071e16dc027802b0436004c36d80e709d1013e0278004810f16541e0806d8112021c1dc83b7011e0f2420e806d03163ed424580950802005475783ad1811025604383b707720ec475785d70b4e0a1c0518518811f0ee4890841c81130ee47ea8707083a0ea41d383b7010e01440058eaf050e308c2eb82d9023248bc12c851c810f1ce486e808707721072043c5cb0e721734028800b00da23fc83482b108ee17bc2628a4280bf151c39d8489092a0fdc16e803a807b0f0400d80910e560e6c1e0801b01221cac2478007062e004c0119181148210f418c80a51f05006e1e0872b0122004c003868f0046006c8598c7b0f36216401e83e50132023c1ca8df8807b3d6c8f48f7e8037027c1e0872b0122002c00980070d1e010413f801b007a39bc73991e910ba1fdc894835300be39da01ec09f07821cac04280910016004c0038b850baa44a40cb836b00be09cc068864f2316389200dce3b1c0a38cc01e801a810719d4217916d206101ee007828680e303ec7388b4b1ead000600380190122049429980fb0ec600040c083b71c0a2d2c719400181f600043b387611c0a39dc3fc82f480df001c07d8f170ad6465a033c037002900e626a8006806706146fa402f96de0052003c00701063d1c00c8015013e001c0178b8b00ce00cc13a8d9301063d1c01c8015013e001c0178b8b00ce3c340098ddb04ce0f9a017c0150066001c0418f471e8a004c00c802f14520c64203402f800e020c7a3802f00320054033803304ea364c01cc0fd1bce01ec04a402f802a019c01982751b2600bc0038f0d013e004c028861707a6028c39c8de701fa1b6c1ae8462806700cc00380831e8e0a1c0488040806739b400a8013005e00ac00380831e8a019c715803900de00cc34787c31e8a358c79a4033802608747158f0d14ae099c03881390dae021c01987e100a202c2043c40708aa3d0a037c0071ad100be0038f0d00ce005404f8013038a00bc5c8800502fa053c1168e2b010e39b41fd806f013a092c7a0811b0c6e3bd2043c0511e1a004c13a80a31b263e946f380fd08c501be00a800701063d1c786802f000a053c11680e91c5605f404f8b9100a20dac0e28067048e004c1438e6d07f6022406a809d049606c43d08f41022e1dd41068141086a0f34818855d06ae03bc3f0402f86d6001c04185d51e8d001e00a80130b2a02c4003802f1e8e17047a1806f06d60c1c0f590da80df3d0c0038067002a09e478685951bb6037404690db0c62021a017c0bb1e85001e00a806704ee39b478682791b2601bc2ca8013000e099c1db918b005e003c7a4846f0b720b2c715808710f60fac7a0406f82020b7c29a8f4902063d1a017c015013e0b5410582011d5601bc03382791b260edc79a805b0702001c13b8e6d005e3c342ca879900d2021c0268781022e41d40b78de680df05f403382791b260edc79a805b04ee39b400791c51e91019e03780671a5501be1428091002a3a1404d8eab057a027c1698f0d1bb6027c00983d3172205e4867806e813700540418f4704fe0a1404f8475012e0e6c5c883190aba1f82033c59504f6150c04d806718423d1a04dcf0d1d0a005404f80131d560b4c15e8095011a296418b8086812b376c00a4067810609dc2db806704f609dc2ca80a7012a0a5c14d8f0d002a027c0098ddb011a2c2c07c82ab14ad02567868015013e038c05a91e3010e01a2041c5b7002a3d14309809880cf1b647b2405da4923af2027c14f010501167608e691e32071c795403b877a013c1dd80f30df500862be80a91635003e1db800f231600ec033400f801e008402284550a7e1aa402e4021808a115400786a90a7e00842c984ad0409008602286f10776003c01d85950c3201140948455077e0edc354853f0d56199c6158bcd0c363a8c7fa83d91fce02e404a90070136008415d874107d9026e7ba8f5b023e06243a34021a00e0e140108de71e6a3aac7a0805b18ce047c3d94021a00e0e141f285331b8e37d46f6859f023e016c010874b03f602ac3d884f904ee041c146404580760eec354853f008a164c2ca85d501360edc1dd806701a2462c0bf80a906aa0bba022c03b0776040c5fc8fe4801f040c1dd80451fca0284054847f00760edc0688b8d00ce0d54007918b05dd028602283bb020605fa033c4a90029012613380e0808b13ec35484890de2084c1c98014807700ec244801900a20efc1db83bb0d5214fc870804516363c842be84fb008e032c333883307d9011e1999002808b00ec11b8019011a0efc35480f714ae14fc354803b09120efc44a8b0b098a03ac5e6403b877e043c1db86a9007602fc00a403b8d5214fc01d8455008a3fd402e40458de22f3201dc53f0d520eec1db83bf0032161c07d810b008a05fc41c8ff52006147c0238f43077e366c71c803b077600640bf80a9011a03ec1df80010ec21d6c3fc879b1ef614cc66b83911ce210d413b8049093a019c1604045808a05fc41c8ff52006147c02384de810f364c0c08e2a808f023422e810d008e0284043404588aa011402ec6f100b9011622a80b7011a01447fa9003056e) (ReplayFast.packedGroup 6 0x4031400b80160bc203ec00b037101e6000839480eb00041c3407180021f52037c0010db5019e00080c480c3000403a4055801606f2029c00103fd014600084a8809700046ed4047801606ea022c0011491010e0008a40807f000474340398016120a01bc00101a100d60008a1e80670004515403180022892017c001140100b60008a28804f000450c40258002286a010c00b081900760008a2280330004510400b8002002a003c013000a008c04b82ec80030244087801d005e00940c08007004e000400c808d16262c7a000c021002a1f0c7c9800f004a004c00380270152011c2568bb70001001e0108027000e005400980251ce214ec3e1807080430084017801d005a005400c802503020c5c8c04021803a02440878b0b002a004c2cb8020805f037400a40278776135400e802d0122005400c8b6f2302060406e401d803a006479285310a523c9c0078f22803b00740488d91005a00540138317001e0edc1dd806e803b399c017852f0a760074791402f8122364473380fb003e226c02d8f17076e00b400a802780324922010c051016202dc0468a57004200bc06382570056085c11b84e909ee009c420813124b100be04886b1011a295c010816703de00c4013c091002a137c06e4021811a059c01780270042079c0f081d9019203b42879003095a037a010c08d06b600bc01383c302f201440588c690ef6463c01580210a42087427484f7107e203c897803f01220a1c00a83b7017d00be0468051016202dc06382570056085c11b84e909ee210400a878501ba00940c0818c804f07ac046835b02f2014405880d3009600641709144804302340108167012208dc7fb90db005e2c2c0408257002a009406e818100622c7c01384de806310640ac8a2e804f08dc0488b0b04ae20cc11e83c52006032c26185888043024411b8ff700a202c486d802f1e4215f4010811310663af401385bd20064924406851b019612b48068508805f014405685d4804b024400c8025005a00541dd8b6e804b0094048802d011a007c6c88a570032165c017402581220064003801f005a02346cf8d991b363f9c2e080a903d61dec5db802b004a35dc6bf81ab156a368409c86f114d900b60288104803b0eec003401b803a37f400d800f009d00760168d6f0c76006c2fe80331b72007406c82df1bda1e6c1db88591bf21924280402d8c760efc01c401b9bbe00c401680331b7214ec1c78035006e09543cd88590f3e1f5c00d801d1bf219248f4834b1bda0c8401c8442806301140198db9006e37f400e80d9006100e60198db91bf2192401c4037805a0e3c01b85d5102a1bb428c4037803e02c401b83bf00cd00de00f800f1bf235bc0198db9003a08a401b8dec8037010c01b802d00660e3c00a85970035010e00a82bb005a00cc6dc853b071e00d400e8013006e37b412987990f421e943af8c3f1b7e322c6b782790086021a01bc7c3006700cc01b804f800a184a01bc037002a014c019810f00aa013c62740558066014c6fc8015013237ec1428ddf006e027c016838f0782043c00982671492295c324848700c2175201bc053005a0e3c01980150782043c009801d0936121424a872b14020154171803714b21524142826b0d760b62036c00521b1014e1dc80150126004c0168033003a0e3c01e8a6b009f0c64324403384f6003c6fe83171b56377c01680331add01161df8d6e80671ea4018401d803a0c5c019401d9b5637dc022800f1bf200cc2a68455003a1a3c0be802d1bbe0d1c0c08d6f04ea36fc1dc8ded047615fc21c84691bea0cfc24e844b095e12b45b64045806600746ef8649030209ec6b74033806636e400e868f001e0a1c021c015001e37e401683b9190237b421a84db038e48e46fd4033803a19241df801d1bbe19242ca834702fa35bc0c08dab006637ec7e08df68067005402680131b7200b41c785b71fca07a41868a4f00663762018c3b71bd90076021800f1bf200740168ddf006209d46df855b2052215c3d283b91bda361419183131bb100c600f8043003a36e4016800f1bf214b41c7803504a61e6c42c91e90061010e00e83bf1bf200b46fe801d1bbe00e46dc82751b7e0ca4293885d1bb21fdc17a83111b5500e60168c3300630ee46f6401d82fa00b41c78d6f006200e46dc8ddf030236ac0218df91bee0c6c1868dfd010e37640f9861f0796059400e8c8d0d9e2f646f740439b72003c6fe82df0f3e218c016853b071e0c346ec91e1086a0f2c6fb812703d2056c0268014807335bc6ef8181062e36aa016cde7008600e46dc80530059010e01684651bcd00b66f38dab005a003c8f28df91ade013c6dc80451bda016c021404f9bce36ac2bb802d9bce00b41de8d6f07760ec46f68dfd1bf214ac6ef864923fd00e66f383bb1bf2013c01c8daa809f379c0168571049a021c022c3b11bcd010e6f3802d107a1e843af80790302377a020c0050ba900b601683bd1add0096290830b02e9001602783bd0b2a01b4028800b00821524051804304ea009400a83d30126021404f82d10ade0fd489d87390b4e1464607800509b1010602780510082013c1de807d006a16541fd800700da17f4022843507221fcc640885915290116022804f077a16540288015013e1cac1688093025244ec39c84dd000a063a043cddf1bda37e46dc80f51bf9))) (q (q (ReplayFast.packedGroup 5 0x7f40df800509e20e7432a847f0022001a002c02318c21cec26084ff03fa06fc01384890b4e00e40109033085e001201ec01f14ae030c025403180620ee41de83bf007e007c00a8f65013e012c01e80170c5e462c06182d510d20f8a01fc0150096462c0324031877a00c403c803f02fd01960008489004200c40478041004e019428c400596aa001418f40658dc20df202fc01506d60142019c06d00650166036810480ab01b4058402980da00a200bc06d002d014e036807680a301b402c404f80da0202026c06d00e1012e036804a808b01b4022404380da010a009c01500da09742b88051002e01ac022873304ce226403b40098026002c52b40038e4619bc0ed80030012388441485ff0d29011e023836b006e019c00d404780da0dac015849b091e196c0eb804700861b22023c0b100ea011c832873110961fb41bc837700ee0d0c00b404794ce1c0c567403b869203fa002c0051a2d00e60028f3c8067017c0004031800a021a00bc00b00d1003600b800c804f00140994023892a0002010c47f0001000e3918002801700840278031013e002c06b82d48017125c0098065093600c401080c30002024c707869104d2008c0199249001603c40168345004d002e010828704b200c404f8c5900161c2a019c033012600841e04033812600c434880211c1e09a40119043050e0964135924b090e124400083b1075e1a9c8af820f0166014c0da83030a4200e47f2836709ae04ba018c021009e012a010c5950ae2027c0258021010201c416b807704ba09dc134800f00460c7c0d682ab0c2a0112011c04d029e0dfc0578123008e01f40e140218b2a035c0254001800a3f0476d8013004600040108435000a3f043b940238df600060208001011600ea000c0210082008c0028031013e1ba437986e1062e03940bd847b0002012c0a9827701861a32018c76b0081008e2478021802a0014009802305d60254009800500420efc1dc91f5007a1274044879d009500860098031012a00bc112800500461cc4048809f20f202340158139209a21043c2803300422f0400e40218d8641e437486f30396090c0cf80550972169c10a8020806702440028013004600c43988095005e0234015904d108221942db85d1228200cc2d38563004a025c00e82af1fba10bc7ae84850059025e04880050026008c0188095005e04e40af40958126001402580950b0e09ac1424095800a04cc002804b20f21a443014091800a010a047c0051f8102361b58040800f3d946648fe480030004003408980020cb2043c0010d2d02160008120805300040144077800201da02cc00100b10206000846a80c7) (ReplayFast.packedGroup 4 0x11fc1dd83b71fca3d948c5863909f618a402482d2802f0154002802b01861ccc02280510086006c00b400f801e00da00dc0530c8a0682007c031001e0c6403d400f803e122424b84950212003c0f581e505ee1b8c52b8b6904ce020a007c0b7092a11fc24b8489003e006c007803680371224021400f838a016436b8b111612298401a87331ac2003a001c6450005004e022801700523cfc02940018026007c02a8005004215c413b85970002295c274806f070609644378015032205e2000c01b000a00040134021800a0004010801f00ba0152013c037163500860108025807a0052010c005008d006e00f8055000a000401883bb0212011c00d806f01e2005200dc05500020172009c031003609f42cb8012803700c41434011802e0052007c22706f61f9c43f882d0efa058c864928701b600ec8d881d100b601cc2b983a3100e3eea003c031050900161b58007000a003c00a807f0095003e0198cc3011e0212003c49706d600dc00384cb000a0d9c00f802b0036018c05e801d005e009409c8a0b20c200b43c38783090220b441880cf0031001e23f873b09fe0804003804f0029001e1b580370e7608d40028c13091200c4003800f003602f47b2808b07620bfa003c6f51c6e18cc50e803700360774031400586d600dc39d84c109fe)) (q (ReplayFast.packedGroup 2 0x9424a801f00220184381801f05ce0152000c36b0001000e0018004801b0034002401181860012007c0ef0009002602582670011001602580148007001400f8055001e125423f8489006201040088015013e006c00b8b6f00be17040c48035003200b40018645003a489418d80cc80370014020800f092a) (q (ReplayFast.packedGroup 1 0x14402b80288013007c0038a57002a0024026800d0706003c290871a800f165c002c003000a005c003825d0022004c00a4017803e0154011805c800b) (ReplayFast.packedGroup 0 0x100160052000c0050ae2007c02a8009000e005402280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30115 : (runProg 6 (evenMask 217) (s30115,get4 s30115 0) p30115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h46 h84 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4735 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z6102,Z2029,Z2029⟩,⟨Z2866,(R Z7032 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R u100 Z174 100),Z3861,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4988,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u108 Z2274 108),Z6314,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3051 127),(R (R Z7308 u88 88) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4104,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1267 90),(R Z5390 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2509 49),(R Z6556 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6762,Z2678,Z2678⟩,⟨Z3445,(R (R Z7831 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4793 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2119,Z6146,Z2119,Z2119⟩,⟨(R u49 Z2926 49),(R Z7108 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1077,(R Z5080 u86 86),Z1077,Z1077⟩,⟨Z2315,(R (R (R Z6376 u40 40) u88 88) u104 104),Z2315,Z2315⟩,⟨(R u108 Z3100 108),(R Z7411 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5412 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2537 113),Z6596,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R (R (R (R Z7669 u40 40) u46 46) u92 92) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),Z4492,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1787 u36 36),Z5980,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4886,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2163 108),Z6200,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2971,(R Z7159 u46 46),Z2971,Z2971⟩⟩,⟨⟨Z264,(R Z3986 u86 86),Z264,Z264⟩,⟨(R Z1150 u31 31),Z5132,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2377,Z6428,Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R (R (R Z7508 u46 46) u88 88) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4268 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨(R u113 Z2570 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3316 u96 96),(R (R Z7748 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6022,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2767 38),(R Z6932 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z939 u20 20),(R Z4945 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨(R u90 Z3009 90),Z7219,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z317 15),Z4038,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u32 Z1191 32),(R Z5323 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6470 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3212 94),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4306 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z5647,Z1491,Z1491⟩,⟨(R u113 Z2622 113),(R Z6700 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R (R (R Z7799 u40 40) u46 46) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z712,Z4696,Z712,Z712⟩,⟨(R u38 Z1931 38),(R Z6056 u92 92),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),(R (R Z6978 u46 46) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z4747,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2087,Z6118,Z2087,Z2087⟩,⟨Z2881,(R Z7070 u92 92),Z2881,Z2881⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6338,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,Z4116,Z390,Z390⟩,⟨Z1287,(R Z5397 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2525 113),Z6566,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4448,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5869,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2685 100),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3456,(R Z7851 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u15 Z767 15),(R Z4797 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2128,Z6162,Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z7117 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3902,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R Z5084 u86 86),Z1083,Z1083⟩,⟨(R Z2319 u46 46),(R Z6390 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u108 Z3111 108),(R Z7432 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5416 u86 86),Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R Z6616 u46 46),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7677 u92 92),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4500,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1797 100),Z5994,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),Z6891,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4901,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2167,(R (R Z6207 u40 40) u104 104),Z2167,Z2167⟩,⟨(R Z2987 u26 26),(R Z7169 u46 46),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨(R Z1155 u31 31),Z5136,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2384,Z6442,Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z7525 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4290 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u32 Z1413 32),Z5500,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2574 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,(R (R Z7753 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z693 u46 46),Z4652,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u38 Z1875 38),Z6030,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2775,(R Z6942 u46 46),Z2775,Z2775⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z949 84),(R Z4949 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨Z3018,(R (R Z7234 u46 46) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1198,(R Z5340 u86 86),Z1198,Z1198⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6486 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3218 94),(R (R Z7562 u46 46) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4320,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1536 94),Z5700,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2634 113),Z6712,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7804 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z716 94),Z4708,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6068,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u127 Z2834 127),(R Z6997 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4753,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2105,Z6132,Z2105,Z2105⟩,⟨(R Z2907 u88 88),(R (R Z7083 u88 88) u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3876,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1063,Z5049,Z1063,Z1063⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6350 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3073,(R (R Z7399 u88 88) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4127 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R Z5401 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2529 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R Z7648 u46 46) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4458,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1736 u36 36),Z5958,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4806,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2134,Z6172,Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z7135,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3958,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1092,Z5090,Z1092,Z1092⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨(R Z1366 u31 31),Z5449,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2546 49),Z6628,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R Z7687 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4508,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z6002 u40 40) u104 104),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2744 113),Z6900,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4908,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2172,(R Z6218 u46 46),Z2172,Z2172⟩,⟨(R u90 Z2995 90),(R Z7190 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4018,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5187,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2393,(R Z6454 u92 92),Z2393,Z2393⟩,⟨Z3182,(R (R (R Z7532 u40 40) u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z499 90),(R Z4297 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1465,Z5506,Z1465,Z1465⟩,⟨Z2593,Z6666,Z2593,Z2593⟩,⟨Z3326,(R Z7765 u46 46),Z3326,Z3326⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4668,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1912,Z6040,Z1912,Z1912⟩,⟨(R Z2801 u86 86),(R (R (R Z6952 u40 40) u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨Z960,Z4959,Z960,Z960⟩,⟨(R u108 Z2217 108),Z6288,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7274 u40 40) u46 46) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1247,(R Z5348 u86 86),Z1247,Z1247⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨(R u94 Z3222 94),(R Z7566 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5817,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z6727 u46 46),Z2647,Z2647⟩,⟨Z3413,Z7817,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z727 15),Z4718,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1990,Z6080,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z7012 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4786 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2112,Z6140,Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7091 u46 46) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z5055,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2287 108),(R Z6366 u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3095 u44 44),(R Z7405 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5406 u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R (R Z7656 u46 46) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4468,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨Z2700,(R (R Z6856 u40 40) u104 104),Z2700,Z2700⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z810 u96 96),Z4811,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨Z2961,(R (R (R Z7154 u40 40) u46 46) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z251 38),Z3976,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1100 u30 30),Z5099,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨(R u63 Z3137 63),(R (R Z7502 u88 88) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z472,(R Z4256 u86 86),Z472,Z472⟩,⟨(R Z1388 u92 92),Z5484,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2550 49),(R (R (R Z6639 u40 40) u46 46) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6008,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u38 Z2756 38),(R (R Z6910 u40 40) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4937 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u108 Z2176 108),Z6228,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3002,(R (R (R Z7208 u40 40) u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5315 u86 86),Z1181,Z1181⟩,⟨(R Z2398 u102 102),(R Z6462 u92 92),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R (R Z3200 u30 30) u46 46),(R (R (R Z7546 u40 40) u88 88) u104 104),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4301 u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 Z1478 94),Z5634,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2597 49),(R Z6690 u46 46),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R Z7779 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨(R Z1920 u102 102),(R Z6048 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6964 u40 40) u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3848,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z4983,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2241,Z6299,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z7294,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4076,Z349,Z349⟩,⟨(R Z1260 u26 26),(R Z5356 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6544 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5843,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6742,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3432,(R (R (R Z7827 u40 40) u46 46) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),Z4728,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2024 u104 104),Z6092,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7019 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4736,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨Z2870,Z7038,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z175 84),Z3863,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4989,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 Z2275 108),Z6318,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4108,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1268 90),(R Z5393 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2511 49),Z6558,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7614 u40 40) u46 46) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z582,Z4424,Z582,Z582⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5860,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2681 100),(R Z6789 u46 46),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3451,(R (R Z7832 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4794 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2121,(R Z6154 u46 46),Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3894,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1079,(R Z5081 u86 86),Z1079,Z1079⟩,⟨(R Z2316 u46 46),(R Z6378 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u108 Z3105 108),(R (R Z7416 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5413 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2538 113),Z6598,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R Z5982 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),Z6873,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4891,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2164 108),Z6202,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2976,Z7161,Z2976,Z2976⟩⟩,⟨⟨(R u38 Z265 38),(R Z3988 u86 86),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1151 u31 31),Z5133,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2378,(R Z6434 u46 46),Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R (R Z7509 u88 88) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4282 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1400 32),Z5490,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2571 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,(R (R (R Z7750 u40 40) u46 46) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z669,Z4640,Z669,Z669⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨Z2768,Z6933,Z2768,Z2768⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z4946 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2181,(R Z6248 u92 92),Z2181,Z2181⟩,⟨(R u90 Z3010 90),(R (R Z7220 u40 40) u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4040,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1192,(R Z5324 u86 86),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),(R (R Z7553 u46 46) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4308 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5648,Z1499,Z1499⟩,⟨(R u113 Z2624 113),Z6702,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R (R Z7800 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z713 94),Z4700,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1934 38),Z6062,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2821 63),(R Z6980 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2095,(R Z6122 u92 92),Z2095,Z2095⟩,⟨(R Z2883 u40 40),Z7079,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3873,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1025,Z5038,Z1025,Z1025⟩,⟨(R u108 Z2280 108),Z6342,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3063 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4120,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5398 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z7644 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4452,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2686 84),(R Z6803 u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4798 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2130,Z6164,Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3922,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,(R Z5085 u86 86),Z1086,Z1086⟩,⟨Z2321,(R Z6394 u88 88),Z2321,Z2321⟩,⟨(R u108 Z3114 108),(R (R Z7446 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4178,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R Z5417 u86 86),Z1356,Z1356⟩,⟨(R u49 Z2543 49),Z6618,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R (R Z7682 u46 46) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4502,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1798 100),Z5996,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4902,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2168,(R (R Z6208 u40 40) u104 104),Z2168,Z2168⟩,⟨(R Z2989 u26 26),Z7172,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z4000,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨Z2386,Z6444,Z2386,Z2386⟩,⟨(R u127 Z3165 127),(R (R Z7527 u46 46) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4292 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5501,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2575 113),(R Z6658 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,(R Z7755 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4656,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u38 Z1879 38),Z6032,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2781,Z6943,Z2781,Z2781⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z950 84),(R Z4950 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2204,(R (R Z6266 u40 40) u104 104),Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R Z7236 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1202 32),(R Z5345 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6490 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z7563 u46 46) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5702,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7807,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z717 94),Z4710,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6070,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u127 Z2837 127),Z6998,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4761,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7085 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3878,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1064,Z5051,Z1064,Z1064⟩,⟨(R u108 Z2284 108),(R (R Z6354 u88 88) u92 92),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3086,(R Z7401 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4128 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),(R Z5402 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2530 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R Z7650 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4460,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u100 Z1752 100),Z5960,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u84 Z2691 84),(R (R Z6841 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4808,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2135,Z6174,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3970,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z5094,Z1095,Z1095⟩,⟨Z2330,Z6412,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R (R Z7489 u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z460,Z4186,Z460,Z460⟩,⟨(R Z1367 u31 31),Z5450,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2547 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7733,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1847 100),(R (R Z6003 u40 40) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),Z6902,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨(R Z887 u20 20),Z4909,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2173 108),(R Z6220 u46 46),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2997,(R (R Z7195 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4024,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5188,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2395 u102 102),(R Z6456 u92 92),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3188,(R Z7536 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z501 90),(R Z4298 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1468 u30 30) u31 31),Z5507,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨Z2594,Z6668,Z2594,Z2594⟩,⟨Z3328,Z7768,Z3328,Z3328⟩⟩,⟨⟨Z702,Z4672,Z702,Z702⟩,⟨Z1913,Z6042,Z1913,Z1913⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6955 u46 46) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3575⟩⟩,⟨⟨⟨Z152,Z3842,Z152,Z152⟩,⟨Z969,Z4963,Z969,Z969⟩,⟨(R u108 Z2218 108),Z6292,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3030 63),(R (R Z7275 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4064,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),(R Z5349 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6538,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3223 94),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4352,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5819,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,Z6731,Z2652,Z2652⟩,⟨Z3417,(R (R (R Z7819 u40 40) u46 46) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),Z4720,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1998 u40 40),(R Z6086 u46 46),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),Z7013,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4787 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2113,(R (R Z6142 u40 40) u104 104),Z2113,Z2113⟩,⟨Z2912,(R Z7092 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R Z5073 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6370 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7408 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5408 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2534 113),(R Z6586 u46 46),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4482,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1782,Z5970,Z1782,Z1782⟩,⟨(R u49 Z2701 49),(R (R (R Z6865 u40 40) u46 46) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4812,Z811,Z811⟩,⟨Z2146,Z6194,Z2146,Z2146⟩,⟨Z2965,(R (R Z7155 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨Z2345,(R (R Z6423 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3138 63),(R (R Z7503 u88 88) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z474,(R Z4262 u86 86),Z474,Z474⟩,⟨(R Z1389 u92 92),Z5485,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2551 49),(R (R (R Z6640 u40 40) u46 46) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7742,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6014 u46 46),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2757,(R Z6913 u46 46),Z2757,Z2757⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4939 u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u108 Z2177 108),Z6230,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u90 Z3004 90),(R Z7212 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4032,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1184 32),(R Z5319 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2399 u102 102),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R (R (R Z7548 u40 40) u46 46) u88 88) u104 104),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z507,(R Z4302 u86 86),Z507,Z507⟩,⟨(R u94 Z1480 94),Z5636,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2598 49),(R Z6694 u46 46),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R (R Z7780 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z708,Z4688,Z708,Z708⟩,⟨(R Z1922 u102 102),Z6050,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z6972 u92 92),Z2806,Z2806⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3854,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),Z4984,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6302 u92 92),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3045 127),(R Z7295 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,⟨(R u90 Z1262 90),(R Z5359 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2492 108),Z6546,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3234 63),(R Z7601 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,Z4360,Z562,Z562⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5844,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6747,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3433,(R (R (R Z7828 u40 40) u46 46) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4730,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z2025 u104 104),Z6096,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R (R Z7020 u40 40) u104 104),Z2855,Z2855⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),Z4738,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2084,Z6110,Z2084,Z2084⟩,⟨Z2872,(R (R Z7046 u40 40) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3864,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5000,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6323 u40 40) u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4110,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1274,(R Z5394 u86 86),Z1274,Z1274⟩,⟨(R u49 Z2515 49),Z6562,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4440,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5863,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2682 84),Z6791,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3452,(R Z7838 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4795 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2122,(R Z6156 u46 46),Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R Z7112 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3895,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1080,(R Z5082 u86 86),Z1080,Z1080⟩,⟨(R Z2317 u46 46),(R Z6380 u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3108,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5414 u86 86),Z1344,Z1344⟩,⟨(R u113 Z2540 113),Z6600,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),Z5990,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),Z6884,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4895,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2165 108),Z6204,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2977,(R Z7167 u46 46),Z2977,Z2977⟩⟩,⟨⟨(R u38 Z267 38),Z3990,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1153 u31 31),Z5134,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2380,(R Z6436 u46 46),Z2380,Z2380⟩,⟨(R u127 Z3162 127),(R (R Z7511 u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4286 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1401 32),Z5491,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2572 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R (R Z7751 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨(R u38 Z1873 38),Z6026,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2769 38),(R Z6934 u92 92),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R Z4947 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2182,Z6256,Z2182,Z2182⟩,⟨(R u90 Z3011 90),(R Z7223 u46 46),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1196 32),(R Z5325 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6478 u46 46) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R Z7556 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z524 15),(R Z4310 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5650,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R (R Z7801 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u94 Z714 94),Z4704,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1943 38),Z6064,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),(R Z6981 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4749,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2096,(R Z6124 u92 92),Z2096,Z2096⟩,⟨(R Z2884 u40 40),Z7080,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u84 Z184 84),Z3874,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1046,Z5039,Z1046,Z1046⟩,⟨(R u108 Z2281 108),Z6344,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3068,(R (R Z7381 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z401 u104 104),(R Z4125 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5399 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2527 113),Z6570,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4454,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2687 100),(R Z6805 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4801,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2131,Z6166,Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R Z7133 u46 46),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1088,(R Z5086 u86 86),Z1088,Z1088⟩,⟨Z2326,(R Z6398 u88 88),Z2326,Z2326⟩,⟨(R Z3119 u92 92),Z7450,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),Z4180,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1362 u31 31),Z5440,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2544 49),Z6622,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R Z7683 u46 46) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4504,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1800 100),Z5998,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),Z6895,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R Z4905 u86 86),Z864,Z864⟩,⟨Z2169,Z6210,Z2169,Z2169⟩,⟨(R Z2990 u26 26),Z7173,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z4002,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,Z5183,Z1168,Z1168⟩,⟨Z2387,Z6446,Z2387,Z2387⟩,⟨(R u127 Z3166 127),(R Z7528 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4294 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R Z6660 u46 46),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7758,Z3324,Z3324⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4660,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1887,Z6034,Z1887,Z1887⟩,⟨Z2790,Z6944,Z2790,Z2790⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z951 84),(R Z4951 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2212 u44 44),(R (R Z6268 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),(R (R Z7250 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1205 u20 20),(R Z5346 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6492 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R Z7564 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z544 79),Z4340,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5703,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2636 113),Z6714,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R Z7813 u46 46),Z3399,Z3399⟩⟩,⟨⟨Z719,Z4712,Z719,Z719⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6072,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u127 Z2840 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4764,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,Z6136,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7088 u40 40) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1065,Z5052,Z1065,Z1065⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6362 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3092 u44 44),(R Z7402 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4130,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z5404 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2531 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R Z7651 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,Z4464,Z602,Z602⟩,⟨(R u100 Z1753 100),Z5962,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6842,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4809,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2136,(R Z6178 u88 88),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3971,Z244,Z244⟩,⟨(R Z1097 u30 30),Z5097,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R (R (R Z7494 u40 40) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,Z4188,Z463,Z463⟩,⟨Z1381,Z5452,Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7734 u40 40) u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4512,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1848 100),(R (R Z6004 u40 40) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2750,(R Z6903 u88 88),Z2750,Z2750⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4917,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 Z2174 108),Z6222,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z2998 90),Z7200,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4026,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z5190,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2396 u102 102),(R Z6458 u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3198 u46 46),(R (R (R Z7539 u40 40) u88 88) u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4299 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5596,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2595 49),Z6670,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3335,(R (R Z7769 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u94 Z703 94),Z4676,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1918 u102 102),Z6044,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6956 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3843,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z4964,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z2219 108),(R Z6294 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3031 63),(R (R Z7276 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),(R Z5350 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6542 u40 40) u104 104),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3224,(R (R Z7590 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5821,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2658,Z6738,Z2658,Z2658⟩,⟨Z3418,(R (R Z7821 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),Z4724,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z6088 u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4791 u86 86),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2115,(R (R Z6143 u40 40) u104 104),Z2115,Z2115⟩,⟨(R u49 Z2920 49),(R Z7094 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R Z5075 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2291 108),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3097 u44 44),(R Z7409 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4144,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1334 90),(R Z5409 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2535 113),Z6590,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z7665 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4484,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1783,(R Z5976 u88 88),Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4835,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨Z2966,(R (R Z7156 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u38 Z262 38),Z3980,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1130,Z5125,Z1130,Z1130⟩,⟨Z2347,(R (R Z6424 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4264 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1390 u92 92),Z5486,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2568 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R Z7744 u46 46),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4634,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6016 u46 46),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2761 38),Z6915,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z917,(R Z4940 u86 86),Z917,Z917⟩,⟨(R u108 Z2178 108),Z6232,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3006 90),(R Z7213 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4034,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1185,(R Z5320 u86 86),Z1185,Z1185⟩,⟨(R Z2400 u102 102),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R (R Z7549 u40 40) u88 88) u104 104),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z512,(R Z4303 u86 86),Z512,Z512⟩,⟨(R u94 Z1481 94),Z5640,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2610 49),(R Z6696 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,(R (R Z7781 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u94 Z709 94),Z4692,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1923,Z6052,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6974 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3858,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4986,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u108 Z2272 108),(R Z6303 u92 92),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3049 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z365,Z4098,Z365,Z365⟩,⟨(R u90 Z1264 90),(R Z5360 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2493 108),Z6548,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3237 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1659,Z5847,Z1659,Z1659⟩,⟨(R (R Z2672 u20 20) u36 36),Z6749,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3434,(R (R (R Z7829 u40 40) u46 46) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z4732,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u104 104),Z6098,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R (R Z7021 u40 40) u104 104),Z2859,Z2859⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4744,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2086,(R Z6114 u88 88),Z2086,Z2086⟩,⟨(R Z2880 u40 40),Z7051,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u84 Z179 84),Z3866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z5029,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6334 u46 46),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3061 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,Z4112,Z380,Z380⟩,⟨Z1280,(R Z5395 u86 86),Z1280,Z1280⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4444,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z6794 u88 88) u92 92),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3454,(R Z7839 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4796 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2125,Z6158,Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R (R Z7114 u46 46) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3898,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z5083 u86 86),Z1082,Z1082⟩,⟨(R Z2318 u46 46),(R (R Z6386 u46 46) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 Z3109 108),(R (R Z7430 u46 46) u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z5415 u86 86),Z1349,Z1349⟩,⟨Z2541,(R (R Z6603 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1796 100),Z5992,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R Z6889 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4898,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2166 108),(R (R Z6206 u40 40) u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2982,(R Z7168 u46 46),Z2982,Z2982⟩⟩,⟨⟨Z275,Z3992,Z275,Z275⟩,⟨(R Z1154 u31 31),Z5135,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2381,Z6438,Z2381,Z2381⟩,⟨(R u127 Z3163 127),(R (R (R Z7524 u40 40) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4288 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨(R u113 Z2573 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,(R (R Z7752 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z692 u30 30),Z4648,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1874 38),Z6028,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2773 38),(R (R Z6939 u40 40) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),(R Z4948 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3012,(R (R (R Z7231 u40 40) u92 92) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1197 32),(R Z5326 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6482 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,(R (R Z7561 u46 46) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R Z4312 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5699,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2633 113),Z6710,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,(R (R Z7802 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z715,Z4706,Z715,Z715⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6066,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2829,(R (R Z6994 u40 40) u104 104),Z2829,Z2829⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4752 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2104,Z6130,Z2104,Z2104⟩,⟨Z2886,Z7081,Z2886,Z2886⟩⟩,⟨⟨(R u100 Z185 100),Z3875,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1048,Z5040,Z1048,Z1048⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6346,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3071,(R Z7398 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4126 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5400 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2528 113),Z6572,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z7646 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z593,Z4456,Z593,Z593⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u84 Z2688 84),(R (R Z6811 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4805,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2133,Z6168,Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z7134,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3954,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1089,(R Z5087 u86 86),Z1089,Z1089⟩,⟨Z2328,(R Z6400 u88 88),Z2328,Z2328⟩,⟨Z3124,(R (R Z7471 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4182,Z455,Z455⟩,⟨(R Z1364 u31 31),Z5441,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2545 49),Z6626,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7684 u46 46) u92 92),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z643,Z4506,Z643,Z643⟩,⟨Z1817,Z6000,Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6898,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4906,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2170,Z6212,Z2170,Z2170⟩,⟨Z2992,(R Z7188 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4004,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,Z5184,Z1171,Z1171⟩,⟨Z2390,Z6448,Z2390,Z2390⟩,⟨Z3177,(R Z7530 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z497 90),(R Z4296 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1464,Z5504,Z1464,Z1464⟩,⟨(R u113 Z2577 113),Z6662,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,(R Z7764 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4664,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1897,Z6036,Z1897,Z1897⟩,⟨(R Z2800 u102 102),(R (R Z6947 u88 88) u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3561⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R u84 Z952 84),Z4953,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2214 u44 44),Z6272,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5347 u86 86),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6534,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3221 94),(R Z7565 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4344,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5705,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z6724 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3412,(R Z7814 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R (R Z6075 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R Z4784 u86 86),Z758,Z758⟩,⟨Z2109,Z6138,Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7089 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z5054,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6364 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3094 u44 44),(R (R (R Z7404 u40 40) u88 88) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5405 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2532 113),Z6578,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4466,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1763 u102 102),Z5964,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6847,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2144,Z6182,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z7146,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3974,Z247,Z247⟩,⟨(R Z1098 u30 30),Z5098,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R u63 Z3136 63),(R Z7498 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z470,(R Z4254 u86 86),Z470,Z470⟩,⟨Z1382,Z5481,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R (R Z6638 u40 40) u46 46) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7735,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4624,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6006,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2753,(R Z6905 u92 92),Z2753,Z2753⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z889 u26 26),Z4919,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 Z2175 108),Z6226,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3001 90),(R (R Z7203 u88 88) u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5314 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2397,(R Z6460 u92 92),Z2397,Z2397⟩,⟨(R Z3199 u30 30),(R (R Z7542 u46 46) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4300 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5630,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2596 49),Z6672,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3341,(R (R (R Z7778 u40 40) u46 46) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u94 Z705 94),Z4680,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1919 u102 102),(R Z6046 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6958 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3847,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),Z4979,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2224 108),Z6298,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3035 63),(R (R Z7277 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4074,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R Z5351 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6543 u40 40) u104 104),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3232 63),Z7597,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5839,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R Z2669 u20 20),(R (R Z6741 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,(R (R Z7822 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),Z4726,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),Z6090,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),(R (R (R Z7018 u40 40) u46 46) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3701,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4792 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2116,(R (R Z6144 u40 40) u104 104),Z2116,Z2116⟩,⟨(R u49 Z2921 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3884,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1075,(R Z5076 u86 86),Z1075,Z1075⟩,⟨Z2295,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2295,Z2295⟩,⟨Z3099,(R Z7410 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5410 u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2536 113),Z6594,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R Z1786 u36 36),Z5978,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6198,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2968,(R (R Z7157 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u38 Z263 38),(R Z3985 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨Z2375,Z6426,Z2375,Z2375⟩,⟨(R u127 Z3151 127),(R (R Z7506 u88 88) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z481,(R Z4266 u86 86),Z481,Z481⟩,⟨(R Z1392 u92 92),Z5488,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2569 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z7745,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6018,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2765 38),(R (R Z6925 u40 40) u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z935,(R Z4944 u86 86),Z935,Z935⟩,⟨Z2179,Z6235,Z2179,Z2179⟩,⟨Z3008,(R Z7214 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),Z4036,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1190 32),(R Z5321 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2401,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2401,Z2401⟩,⟨Z3208,(R (R (R Z7550 u40 40) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z513 15),(R Z4304 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1482 94),Z5645,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2621 113),(R Z6698 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7797 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u94 Z711 94),Z4694,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1930 38),(R Z6054 u92 92),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3860,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4987,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6310,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3050 127),Z7305,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z374,Z4100,Z374,Z374⟩,⟨(R u90 Z1265 90),(R Z5361 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2504 u104 104),(R Z6554 u46 46),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3238 63),Z7609,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,Z4368,Z573,Z573⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5850,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6757 u40 40) u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3437,(R (R Z7830 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),Z4733,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u104 104),Z6100,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z7023 u46 46),Z2860,Z2860⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30115 ok30115)
