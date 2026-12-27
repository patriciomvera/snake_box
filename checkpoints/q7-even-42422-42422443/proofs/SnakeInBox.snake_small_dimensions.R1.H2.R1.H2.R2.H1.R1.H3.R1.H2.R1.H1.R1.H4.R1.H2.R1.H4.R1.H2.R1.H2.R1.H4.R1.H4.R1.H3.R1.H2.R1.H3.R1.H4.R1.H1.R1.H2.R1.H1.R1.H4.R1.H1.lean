import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s30999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 1826977) (lf 13825065012) (lf 1826977) (lf 1826977)) (node (lf 15906611397) (lf 1004418177570586674) (lf 15906611397) (lf 15906611397)) (node (lf 68727597867093) (lf 891789699013197836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 688195) (lf 13624270987) (lf 13624270987)) (node (lf 1581201) (lf 9150666030031676768320) (lf 1581201) (lf 1581201)) (node (lf 119311441748119) (lf 1098986069003329604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 1098997066267262996) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 122608700391432) (lf 103916399583387) (lf 103916399583387)) (node (lf 876579) (lf 76969572139016) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 1098976173398360114) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 105563585773596) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 882786897200971796) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 118760543928328) (lf 8389533805) (lf 8389533805)) (node (lf 3326247) (lf 891816087292264508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 873778601320824964) (lf 3211625) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346513) (lf 105565330604086) (lf 4362346513) (lf 4362346513)) (node (lf 1974479) (lf 122609640030264) (lf 1974479) (lf 1974479)) (node (lf 138554908754148) (lf 945837291111497748) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 119860592590926) (lf 133053122240658) (lf 133053122240658)) (node (lf 136354006221000) (lf 122610043666506) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792886373586534460) (lf 6979780646) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86321931657349) (lf 9150404799263056248856) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107771) (lf 134148203995144) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 990873288056143880) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 9002956961756329164850) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393167559) (lf 1062930883168428052) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960495) (lf 666609713215078412) (lf 7449960495) (lf 7449960495)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 138550679928886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 882810542942093372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 9002812830075578630164) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 102264245534736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508531) (lf 131956025983066) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 1062972121699680338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 129756868476966) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893319) (lf 10201235480) (lf 10268893319) (lf 10268893319)) (node (lf 105565801365660) (lf 882782499154460684) (lf 105565801365660) (lf 105565801365660)) (node (lf 135255904018630) (lf 882803388063301640) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375377) (lf 990899676335603768) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 1116988373153251374) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 122609640030246) (lf 13490512069) (lf 13490512069)) (node (lf 13577380161132323242088) (lf 765688906225369100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 118760409989188) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 164930771042316) (lf 131953878499386) (lf 164930771042316) (lf 164930771042316)) (node (lf 64327135158293) (lf 1004411581708681284) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477912) (lf 7305793440084505690132) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1812111379) (lf 136349106503696) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 122604941836296) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 1062970471157170268) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 9002857878166480322602) (lf 2105591) (lf 2105591))) (node (node (lf 10330428896601853558792) (lf 864776894657495068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 122604942589964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960523) (lf 134148203675656) (lf 7449960523) (lf 7449960523)) (node (lf 3375389) (lf 14496366648) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 900822184887795764) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 118760074985514) (lf 14698504331) (lf 14698504331)) (node (lf 8255332435) (lf 1062926485121597452) (lf 8255332435) (lf 8255332435)) (node (lf 3260747) (lf 1098997070428012626) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (node (lf 1826971) (lf 131948912214068) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 105015306682418) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582389332) (lf 118756651892748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 6715299469142098378768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 13422461000) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1004418178912763974) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 1062930883168501780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004497941) (lf 900803493190074392) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 122609640030216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 945832893064773640) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 8707709977384637136946) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 900805693018800156) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 909808494965243924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177963) (lf 118761349333000) (lf 16175177963) (lf 16175177963)) (node (lf 3457325) (lf 8117513251714218213436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 900819986669961270) (lf 10805780625) (lf 10805780625)) (node (lf 1646737) (lf 14967046200) (lf 1646737) (lf 1646737)) (node (lf 8121147479) (lf 6567806583544469602324) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 819734300642934800) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 14362001492) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006106264) (lf 1062960569982378058) (lf 136354006106264) (lf 136354006106264)) (node (lf 139105067180221) (lf 891816085010481190) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83572884127876) (lf 9297996766251510611992) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723839311925) (lf 105012756004876) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941733) (lf 3758407688) (lf 1941733) (lf 1941733)) (node (lf 3293443) (lf 882808885621522488) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 9298275991627431346204) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 122606955348006) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343)) (node (lf 3178809) (lf 8707755023276515573828) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 7181033515) (lf 864793388674187322) (lf 7181033515) (lf 7181033515)) (node (lf 133605092909203) (lf 945859282216828988) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621122665) (lf 945837291111645204) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035172900632860393480) (lf 9150449830861283524624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 122610312216668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 801734195918815274) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642899) (lf 117657945423896) (lf 14429642899) (lf 14429642899)) (node (lf 138551351550108) (lf 909804096918732812) (lf 138551351550108) (lf 138551351550108)) (node (lf 66528037642313) (lf 97863514603528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 118760543928376) (lf 3490065) (lf 3490065))) (node (node (lf 121508719763613) (lf 138550143057966) (lf 121508719763613) (lf 121508719763613)) (node (lf 118760746303684) (lf 129755190755366) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657395039200723048) (lf 801717703244398604) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227973) (lf 8707854102468317904964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9150485886046581620800) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 945863680263340100) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 8117450179329202356244) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570256915) (lf 702645108243398680) (lf 5570256915) (lf 5570256915)) (node (lf 11511308765289750364184) (lf 12818104328) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1826911) (lf 129755190755432) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 9002893906963499352106) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394325) (lf 1080949679992504348) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953559201) (lf 1098955282677751820) (lf 12953559201) (lf 12953559201)) (node (lf 16846266603) (lf 945859281344233480) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 1062970465587003448) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 900825483422728244) (lf 221207) (lf 221207)) (node (lf 1810635) (lf 93465468461098) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 972880883000770572) (lf 16846332147) (lf 16846332147)) (node (lf 3440975) (lf 1098993765584797778) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 16107044916) (lf 1564815) (lf 1564815)) (node (lf 16040714443) (lf 1099000916571226162) (lf 16040714443) (lf 16040714443)) (node (lf 112434676543674628493180980) (lf 8707854071681992327180) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946263563) (lf 83572547584016) (lf 1946263563) (lf 1946263563)) (node (lf 92484965266054652776169490) (lf 117661166649416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191327264458147414166) (lf 122608834904134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 97860293378086) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46732801187861) (lf 1080947480969248792) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 120952655151112) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1062926485121237000) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 7748515314347014651954) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 113260167282716) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 118760074805268) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980517101) (lf 129756868476936) (lf 16980517101) (lf 16980517101)) (node (lf 3440943) (lf 118759873118268) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 981884780365381686) (lf 352291) (lf 352291)) (node (lf 47834460741651) (lf 6980100152) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 765693307493105684) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 1080943082922737680) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 16643981396) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 118761350226002) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719037) (lf 1062952873400696870) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910035) (lf 105563317338136) (lf 1677910035) (lf 1677910035)) (node (lf 4094074909) (lf 801717705861644300) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 846770192460890120) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 990895278289027128) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 7084369475098456277038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 14965735462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 8707773037675025088580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 108861718642823) (lf 3219847) (lf 108861718642823) (lf 108861718642823)) (node (lf 128655344124075) (lf 109963645616186) (lf 128655344124075) (lf 128655344124075)) (node (lf 1089988771729391762) (lf 990895278490615868) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259515448) (lf 1062930883168108564) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971768328) (lf 9298059812248247402512) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 122605479125012) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605853) (lf 129756869156972) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 909820588183715882) (lf 1007735) (lf 1007735))) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 1004418175020449804) (lf 516151) (lf 516151)) (node (lf 13282196222757368004680) (lf 107756703383560) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277077) (lf 118760812396600) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730829) (lf 100061195714612) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500754599946) (lf 93462716678186) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 846753699786588172) (lf 17248952557) (lf 17248952557)) (node (lf 3162439) (lf 9003074065242245660740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885804043) (lf 9664225296) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 1116998268757901376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 990899676537126980) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 891794097059708948) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 702645110390882328) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 122607492284424) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 134148204068959) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 9003074050948594499626) (lf 2023663) (lf 2023663))) (node (node (lf 118757524684948) (lf 100066027552796) (lf 118757524684948) (lf 118757524684948)) (node (lf 565315) (lf 765693306889125908) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1062952873400696840) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 1099008059235991608) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 1080969471201902644) (lf 778263) (lf 778263)) (node (lf 15906611403) (lf 1099000916034355242) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 7305793435686459179020) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 134154915053672) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 102266795671606) (lf 2214830097) (lf 2214830097)) (node (lf 16040714383) (lf 107758515421240) (lf 16040714383) (lf 16040714383)) (node (lf 1135043461982863588) (lf 801722100888158228) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887580933094851559428) (lf 702640710196887568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 138551887888456) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043081) (lf 945866978798223434) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419772) (lf 107756703383590) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840614172431630340) (lf 7379517368183718068248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124085) (lf 129755190755336) (lf 4094124085) (lf 4094124085)) (node (lf 7315726437) (lf 846758097832804360) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 9002893911361545863218) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1134992876326518812) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 1004423673115541524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 1098999263142838280) (lf 7584211051) (lf 7584211051)) (node (lf 3162419) (lf 9003002003250161090620) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 129757338239032) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7748434233061047418900) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 100065222246416) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 1135043453861691476) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1004423677276291154) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 107759119400998) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691175955) (lf 900803493995544600) (lf 3691175955) (lf 3691175955)) (node (lf 106115557187741) (lf 122604942196748) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927719) (lf 93465468026888) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 891820483057057848) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 105564793733166) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259987013) (lf 107758515421222) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 846753699786440716) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 945863680867319876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (node (lf 4093992973) (lf 1116994970223018042) (lf 4093992973) (lf 4093992973)) (node (lf 64327672045651) (lf 122608163815484) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 972880883537641492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187981) (lf 1134986279256752144) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 122610311200831) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846287716380) (lf 134154915053663) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974943) (lf 1062942977796014122) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 7379481341585722294300) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 990868890211549196) (lf 1564855) (lf 1564855)) (node (lf 7449976939) (lf 14495973384) (lf 7449976939) (lf 7449976939)) (node (lf 3473689) (lf 990907372917112888) (lf 3473689) (lf 3473689))) (node (node (lf 8117414157133615939724) (lf 1080963973643681844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698537163) (lf 1004410480452206634) (lf 14698537163) (lf 14698537163)) (node (lf 7986913395) (lf 945832893065134092) (lf 7986913395) (lf 7986913395)) (node (lf 3342663) (lf 1098987168515031110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403029131) (lf 426019) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 9298140903429819285568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 122608700686404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 9297861658262689251352) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 14965735432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 1099008066416705644) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 118759201636402) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 837755298235498524) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 81370236256276) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 990899676335603720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 8117450201319434911804) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 13422362676) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 1004406082942500914) (lf 1613965) (lf 1613965)) (node (lf 9224480056519836713138) (lf 8117450174931155845132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 9003074078436385194076) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 117653516222516) (lf 1269911) (lf 1269911)) (node (lf 1062970471896088716) (lf 118760075051058) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867061) (lf 972892977628856332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (node (lf 1974465) (lf 9298239982621621616704) (lf 1974465) (lf 1974465)) (node (lf 135804250415303) (lf 1099000917779185732) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 990873288862040084) (lf 16846119099) (lf 16846119099))) (node (node (lf 29138736029715) (lf 819738698689445912) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001394393259) (lf 111057050353672) (lf 138001394393259) (lf 138001394393259)) (node (lf 942115) (lf 846753699786227720) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 7231970451485188653106) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 8855301932278463594524) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 1004410478975811604) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8389501029) (lf 990900775847247880) (lf 8389501029) (lf 8389501029)) (node (lf 3375405) (lf 8707755018878469062716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 8855301946572114755638) (lf 10805813401) (lf 10805813401)) (node (lf 1695889) (lf 14496030776) (lf 1695889) (lf 1695889)) (node (lf 138555110105316) (lf 81370840088596) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1171471) (lf 9297861653864642740240) (lf 1171471) (lf 1171471)) (node (lf 133053390676114) (lf 131955220676686) (lf 133053390676114) (lf 133053390676114)) (node (lf 119311374549144) (lf 990902975072010314) (lf 119311374549144) (lf 119311374549144)) (node (lf 139105067245805) (lf 129749620293670) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 7084387477402337886232) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570860061) (lf 134155384815624) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 81370839941128) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 118759202029618) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 1062972117538930708) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 6567707499954620760076) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 7748524331441874059332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 882808887433527356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 846758097833099284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 864770298930003984) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 136354072559706) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 1099000918718709842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 134154915053606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282175639) (lf 1080947480969510936) (lf 12282175639) (lf 12282175639)) (node (lf 138551351550138) (lf 1004410478438940684) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642343) (lf 891810587452260360) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 107759119401016) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 117659421818926) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125765) (lf 14967046182) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323242088) (lf 7231889365801174908940) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3547567) (lf 1062968272469459012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 164933992415274) (lf 136351925076026) (lf 164933992415274) (lf 164933992415274)) (node (lf 64327672045637) (lf 909834889686761540) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200461528) (lf 7453367392674450538516) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 105013292728328) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766813) (lf 1062970465587028060) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 7305793452179133595690) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598984) (lf 900805692213329948) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 1062926485121916940) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 882808885621522440) (lf 8255266891) (lf 8255266891)) (node (lf 3391773) (lf 129756868476984) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 102260219002932) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 990896932791222314) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 1098955282677432332) (lf 8255332403) (lf 8255332403)) (node (lf 3293515) (lf 990907373722501202) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 138546787287092) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 122607492726834) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582389300) (lf 1062968268711362572) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 7084234350616960499728) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 1117002666804412488) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 118760544133190) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 1098959680724336660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46731190542357) (lf 927825091356950552) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 14497079304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 118756651139080) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 9002857882564526833714) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 109961632350236) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 1004413777510744084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 990907372917112840) (lf 16980484331) (lf 16980484331)) (node (lf 3506477) (lf 945859282820808764) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 109963377180726) (lf 12953329817) (lf 12953329817)) (node (lf 131955221397648) (lf 120959097602104) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147447) (lf 765693304271880212) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 864770297587728400) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 14630469716) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 1062972121162809418) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 118759872757798) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85771907383428) (lf 7379562404179991855128) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575901) (lf 76972189597708) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 103358119854088) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 909830483788398648) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 95663149187118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 105015306240038) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 7748299120674179547148) (lf 16175194319) (lf 16175194319)) (node (lf 3359035) (lf 9002902928456405270596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 105565599039546) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 1004418178241675324) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926621122617) (lf 118757188370452) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1224988445433233416) (lf 9298023783451228373008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 138554572243056) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 14497079400) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 6936777505910978658346) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 119856968712216) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1004413776973873164) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487820872) (lf 1062947375842476040) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522833) (lf 108858631045176) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 9298239972726016966702) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 129757338239014) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 6936777489418304241676) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260741) (lf 9003002007648207601732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 9298059838636526469184) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509879316) (lf 1004418178778546244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615707) (lf 882786897804951572) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 6715317487938654404632) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 14965587976) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 129749620686943) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 891806191687614506) (lf 2056431) (lf 2056431))) (node (node (lf 87971199107220) (lf 1134992876326256668) (lf 87971199107220) (lf 87971199107220)) (node (lf 17248559293) (lf 1099000914021089292) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 118759872757768) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 1098999263142838328) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 105558753935412) (lf 221199) (lf 221199)) (node (lf 1941707) (lf 122606955855914) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 846753702739410956) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 120960775422044) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 16643981364) (lf 1826959) (lf 1826959)) (node (lf 13893197967) (lf 105015977410616) (lf 13893197967) (lf 13893197967)) (node (lf 112434676557187076642734132) (lf 1062926485121990668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140957189) (lf 8855121781696298680336) (lf 1140957189) (lf 1140957189)) (node (lf 92487031319406406334308386) (lf 119860189937736) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571222) (lf 1062958370959122502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 846774590507466790) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83417800140907063963435012) (lf 1116976278525083672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362575931) (lf 122610311200776) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 1098955282677071880) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 972885283597484082) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 981870486714220572) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 118757188689940) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 134154915053576) (lf 16980484325) (lf 16980484325)) (node (lf 3457327) (lf 1062968271932588092) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 417827) (lf 12214501430) (lf 417827) (lf 417827)) (node (lf 63228026200147) (lf 14966128696) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130791) (lf 801722101290909716) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 1134986279256490000) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 16912449620) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694859) (lf 118761349439570) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224653501) (lf 1098981670956531750) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910023) (lf 8855301930079440338968) (lf 1677910023) (lf 1677910023)) (node (lf 8389107765) (lf 1004400582834143244) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 882798990016725000) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 103361072824376) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 100067235512366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 105015977410598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 9002677717688710758412) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 9002920942854914785348) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 128654538793098) (lf 9298059835337991585850) (lf 128654538793098) (lf 128654538793098)) (node (lf 1089990970752647314) (lf 1004423675799896124) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259417144) (lf 1098959680723943444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956877) (lf 113259361976336) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399894) (lf 14965792806) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725718556701) (lf 129756868477023) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 118758664765482) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 118760074739724) (lf 516143) (lf 516143)) (node (lf 13282196226605860044872) (lf 108856349229064) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293461) (lf 990902974870536248) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 963870381587218484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 105014769418282) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974509) (lf 882782497342423052) (lf 1974509) (lf 1974509)) (node (lf 3211591) (lf 118760544206918) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033385995) (lf 83568521142296) (lf 5033385995) (lf 5033385995)) (node (lf 11745452175) (lf 1135012667535818816) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 1004423676336767044) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 972892978165727252) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949019) (lf 4228317192) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827031) (lf 134155384815720) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 846774590507515954) (lf 2023647) (lf 2023647))) (node (node (lf 118757994471574) (lf 8855256896282189807644) (lf 118757994471574) (lf 118757994471574)) (node (lf 581699) (lf 1004396185324437524) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1098981670956531720) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 7305793462074738245692) (lf 3473695) (lf 3473695))) (node (node (lf 516111) (lf 1116998268757737524) (lf 516111) (lf 516111)) (node (lf 14832722061) (lf 97860763189298) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 7453367388276404027404) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 1099008065946943596) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 9150422830154240180278) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 122608700391480) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 81367618863124) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 7084252365015470014480) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 9298276015816687157320) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441666201) (lf 1004418179181199434) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658288700) (lf 108856349229094) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371454885892) (lf 819738700702728216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 129749620613128) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 882786895388639240) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 891810589734125618) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 105013293416468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 129749620686856) (lf 7584211023) (lf 7584211023)) (node (lf 3277107) (lf 1062952873401057340) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3178869) (lf 1613957) (lf 1613957)) (node (lf 56628540137479) (lf 9298140897932261146678) (lf 56628540137479) (lf 56628540137479)) (node (lf 63227757748243) (lf 134148203733048) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 972875385979420692) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 119861129461846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 115455701016658) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 1062957271447273510) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838659603) (lf 109961363914776) (lf 5838659603) (lf 5838659603)) (node (lf 139101174472891) (lf 846753702135431180) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 1098971775351734280) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 909834881834975288) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 109962840309806) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 122608700391462) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 882782497342275596) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 8707809066472044118084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315365931) (lf 117660227125306) (lf 7315365931) (lf 7315365931)) (node (lf 51132995624981) (lf 1062972120223285308) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477940) (lf 846758100785922068) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319057) (lf 117657408552976) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 14966128703) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043740) (lf 134155385634932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 909407) (lf 1098971775351849002) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 95667980976156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 1004423672578670604) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 120952453529608) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 1062964968028782648) (lf 3490073) (lf 3490073))) (node (node (lf 8117414155484147122316) (lf 1116992771199516724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772278987) (lf 1004411579963850794) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 118756651499532) (lf 7852679251) (lf 7852679251)) (node (lf 3162443) (lf 990910679370924114) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476770955) (lf 548916) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 131954281152576) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248573974) (lf 1062957271447494724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 990910675210174484) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 6715398552731947221016) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 105015977410568) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 666609712007053320) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 990889780730855474) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 102265050841116) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 122605479067668) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 107759119400968) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 882808888037507132) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 1080973869248479284) (lf 1319063) (lf 1319063)) (node (lf 1941725) (lf 882810542271004722) (lf 1941725) (lf 1941725)) (node (lf 2007157) (lf 882782499758440460) (lf 2007157) (lf 2007157)) (node (lf 3473751) (lf 1099008059235991656) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 119852807913524) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 118759201955890) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 9002956940865608237068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 9298276011418640646208) (lf 1974417) (lf 1974417)) (node (lf 119311441649815) (lf 909835982755938374) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 8707854076080038838292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46730922074131) (lf 837753097467363352) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 122609103093768) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 882782497342062600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 972880885550907442) (lf 8658034801) (lf 8658034801))) (node (node (lf 85232590957988797898440714) (lf 9150449837458353291292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953868501719538221060) (lf 891794096455729172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788193594314408036) (lf 1062958370958917640) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391789) (lf 9002902924058358759484) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 9150449851752004452406) (lf 10805813393) (lf 10805813393)) (node (lf 16174932169) (lf 14497079352) (lf 16174932169) (lf 16174932169)) (node (lf 2023543) (lf 1062930883167961108) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 7379481334988652527632) (lf 1140973579) (lf 1140973579)) (node (lf 1089973376620322962) (lf 136353267253326) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354006220952) (lf 1004423676739420234) (lf 136354006220952) (lf 136354006220952)) (node (lf 139105067245789) (lf 134148203675686) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 702645114753925252) (lf 7379535382582227583000) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362575925) (lf 666609717040283660) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 1062930883167813640) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 8707854092572713254962) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 9150666010240467468316) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 1099000914557960212) (lf 127008023060679) (lf 127008023060679)) (node (lf 110620845065368920025317422) (lf 666609714423037964) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506487) (lf 972886384317087812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 3959808043) (lf 9298276005921082507318) (lf 3959808043) (lf 3959808043)) (node (lf 102158438020456222074355730) (lf 1004410481660166204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 882786895388934164) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 138553095848026) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 120960776134748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 1062970465587003430) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429659287) (lf 1116976278525345816) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730652) (lf 891789698409218060) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 62129454243913) (lf 945853783786012680) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440913) (lf 1062957271447273528) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682645) (lf 131953073193006) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270279) (lf 122610311200806) (lf 14564270279) (lf 14564270279)) (node (lf 1657386792662171752) (lf 765688909446594572) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178821) (lf 1098997069488488516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 3408255) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351139265865924620) (lf 138550948364346) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51132995510293) (lf 909834883244310596) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 7748515297854340235284) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 9150666003643397701648) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 81370235961352) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 1062972122370768988) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 7748515309948968140842) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345582600) (lf 85767544537116) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705601568) (lf 1062972117002059788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 891816085010481160) (lf 7181262891) (lf 7181262891)) (node (lf 3440925) (lf 134154915053624) (lf 3440925) (lf 3440925))) (node (node (lf 516129) (lf 12482723892) (lf 516129) (lf 516129)) (node (lf 8634058124478159274122) (lf 1004423674591936554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 7231970430594467725324) (lf 7718199347) (lf 7718199347)) (node (lf 3342667) (lf 8707854110164899299410) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 1564823) (lf 14362001460) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339913230) (lf 1062954527366152242) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676557187077582258228) (lf 1098997065730392076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15944059559947) (lf 7379382255796850196496) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439150206995) (lf 1135017065582329928) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116066455) (lf 990900776048754758) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889492573) (lf 93462246801446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801155093) (lf 83568521281560) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 14496292872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 990868890009567240) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 7305793456577180106802) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 9298059818845317169180) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 945837291984273428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 1098993765584617480) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 9002956967253887303740) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 9150485880549023481910) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1728595) (lf 122610311200824) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7231889370199221420052) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723147) (lf 79170474770448) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834773) (lf 1135026961187029076) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 1098989367538212938) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 990895278289027110) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85772108734596) (lf 7600923333064909127704) (lf 85772108734596) (lf 85772108734596)) (node (lf 8389140541) (lf 122604942049292) (lf 8389140541) (lf 8389140541)) (node (lf 2007269) (lf 129749620146184) (lf 2007269) (lf 2007269)) (node (lf 3326211) (lf 945859281344233528) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 11677368366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 122607492284454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194287) (lf 972858892767887372) (lf 16175194287) (lf 16175194287)) (node (lf 3391803) (lf 7748542345840383574084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 9298023806540972556346) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 118760075132988) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 990873288056438804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784716) (lf 900799095949033488) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 104465887019158) (lf 138555109113976) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725718605909) (lf 14496366687) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 846770192461004842) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 9298140881439586730008) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 945860934504169484) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 1098976173398310920) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 1062958370958917688) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 864791188308672564) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 134153237332006) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 7231925394598193938444) (lf 16175194349) (lf 16175194349)) (node (lf 3293509) (lf 1062957271447568452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 113262583201856) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509764628) (lf 118760409915460) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615675) (lf 8707745989688981749780) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 7084252369413516525592) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 105014769303560) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 129757338239080) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 118758665158698) (lf 2056415) (lf 2056415))) (node (node (lf 972865490711134356) (lf 7084369465202851627036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248559265) (lf 105013292875796) (lf 17248559265) (lf 17248559265)) (node (lf 15906726059) (lf 990895278289027080) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 129749620686904) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 981890277923356724) (lf 778267) (lf 778267)) (node (lf 1663117) (lf 1062954526829281322) (lf 1663117) (lf 1663117)) (node (lf 16443662515) (lf 8707709956493916209164) (lf 16443662515) (lf 16443662515)) (node (lf 3539279) (lf 1098999269853921372) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 16912449588) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 122608163455032) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028083) (lf 1098955282677825548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946296333) (lf 9150269686876188377104) (lf 1946296333) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 131954818023496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 1062972120894373958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 1098976173398310950) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980732527781374738436) (lf 1134990677303001112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 6980100104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1089999768121016514) (lf 801722100888010760) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17248952513) (lf 882803390479368242) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 10469670940) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 122610043224084) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135039063399416036) (lf 120953259130888) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506479) (lf 1098997068951617596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1876101) (lf 1116992771199762486) (lf 1876101) (lf 1876101)) (node (lf 63227623530515) (lf 129755190755384) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130775) (lf 6936777493816350752788) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 7084369458605781860368) (lf 9731956871) (lf 9731956871)) (node (lf 64325524332597) (lf 1117024657037197396) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 122610043732050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 945863679390810150) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3691192343) (lf 9150449835259330035736) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 76970042261516) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 891806189405683720) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 1062952873400696888) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 7084387489496965791790) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 122608163455014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 801717702841647116) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 972892981386952772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3391869) (lf 40133315338247) (lf 40133315338247)) (node (lf 128655344099466) (lf 113262180548666) (lf 128655344099466) (lf 128655344099466)) (node (lf 8929206034056095482002) (lf 103361072848956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 7231970434992514236436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187983) (lf 9664364560) (lf 1187983) (lf 1187983)) (node (lf 35737953558581) (lf 122609640030271) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287716436) (lf 129757339123820) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007711) (lf 990885382684344362) (lf 1007711) (lf 1007711))) (node (node (lf 13745439023113) (lf 9150666008041444212760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 118756651819020) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028488) (lf 111055640920072) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326229) (lf 1098989367538040888) (lf 3326229) (lf 3326229))) (node (node (lf 8117288054694580748428) (lf 981884780365135924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 122606955462698) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2105585) (lf 891789696731381772) (lf 2105585) (lf 2105585)) (node (lf 3227975) (lf 990900776652734534) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033517067) (lf 10469269532) (lf 5033517067) (lf 5033517067)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 107764958167108) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599019) (lf 8117513229723985657876) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 8855139800492854706200) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 12818251784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 1099008064269221996) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 882803388063350834) (lf 2023615) (lf 2023615))) (node (node (lf 118757994471572) (lf 9150404801462079504412) (lf 118757994471572) (lf 118757994471572)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 945863679390810120) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 7453367414664683094076) (lf 3490079) (lf 3490079))) (node (node (lf 778255) (lf 1135012667535654964) (lf 778255) (lf 778255)) (node (lf 1810629) (lf 122607492333618) (lf 1810629) (lf 1810629)) (node (lf 16846315699) (lf 7748515293456293724172) (lf 16846315699) (lf 16846315699)) (node (lf 3424597) (lf 1062970465587101788) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 7379562420672666271798) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 108858027065400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105330) (lf 846758097832951828) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10537279629) (lf 7379400270195359711248) (lf 10537279629) (lf 10537279629)) (node (lf 102266796662930) (lf 13825114190) (lf 102266796662930) (lf 102266796662930)) (node (lf 136903762043033) (lf 118760813355082) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672121417788) (lf 14495973414) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840616371656237060) (lf 100065759117336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570860085) (lf 129757338238984) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 891794094777597960) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 972892980178993202) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 81370840555540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 134148204068872) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 1098981670956892220) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 131953610063926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020456222141603906) (lf 134153237332024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 801722104512135188) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 7379535378184181071888) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122609640210514) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 1098986069003108390) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5838921751) (lf 9150485864056349065240) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 1004406080392364044) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 97860293378056) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 945863679390810168) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 113261375242286) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 122608834625574) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946281) (lf 891789696731234316) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 9002956971651933814852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315218445) (lf 119859250413626) (lf 7315218445) (lf 7315218445)) (node (lf 64327135158341) (lf 1099000917242314812) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 8707709960891962720276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 105012755791880) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287667228) (lf 120953259155548) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 115457138689183988937637950) (lf 7231970447087142141994) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330320810210796666888) (lf 819740897712701468) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581121) (lf 105012756545548) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 6979780616) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 1098993765584617528) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615890572) (lf 1135007169977434164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197963) (lf 945860936517435434) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 990868890009927692) (lf 7852679219) (lf 7852679219)) (node (lf 3195211) (lf 118761349513298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624254603) (lf 837769590745808950) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 1062972120760156228) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 118757188763668) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 6862972505321892069400) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 107764957872136) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 765688905285599240) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 97863514652722) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 7379562406379015110684) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 846758100181942292) (lf 1663171) (lf 1663171)) (node (lf 7584194667) (lf 1062957271447273480) (lf 7584194667) (lf 7584194667)) (node (lf 3260711) (lf 8707746011679214305340) (lf 3260711) (lf 3260711))) (node (node (lf 1319055) (lf 1135017065582231604) (lf 1319055) (lf 1319055)) (node (lf 1810573) (lf 882803389875388466) (lf 1810573) (lf 1810573)) (node (lf 68727597867123) (lf 8707745985290935238668) (lf 68727597867123) (lf 68727597867123)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 688180) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 1004423675128807474) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 990910674673303564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 684626311687372816) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 113263120072776) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415255) (lf 945864779774967878) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 29139004465171) (lf 864774695634239512) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010609527555859234970) (lf 115455096930312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 891789696731021320) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 846774593460338738) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 9298023790048298139676) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1004411578487455764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 1098987168514752520) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440941) (lf 909830485801779260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 9298023804341949300790) (lf 12953329821) (lf 12953329821)) (node (lf 1974473) (lf 14496292920) (lf 1974473) (lf 1974473)) (node (lf 8121147507) (lf 1098959680723795988) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973575) (lf 95667175669776) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 138552290541646) (lf 33538930286643) (lf 33538930286643)) (node (lf 1117012018962432152) (lf 122609103339594) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067245757) (lf 882808885621522470) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85772108734610) (lf 102264782405656) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738221977629) (lf 1004384090159480844) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676933) (lf 1098959680723648520) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1098976173398753330) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 9298239962830412316700) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 105014769303590) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194347) (lf 6936642381429482881036) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 8117459212916736180292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 3154468875) (lf 7379562422871689527354) (lf 3154468875) (lf 3154468875)) (node (lf 120410953375891) (lf 909830485197799484) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 909808493555810324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143082815497) (lf 8855301925681393827856) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 9298276025712291807322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 120960775348316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 1098999263142838310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 1134990677303263256) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198940) (lf 1004411577950584844) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642341) (lf 118759201587208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 1098986069003108408) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 136351119769646) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564270277) (lf 14966128678) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723052) (lf 9002776796880513089548) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 990899677141106756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143287027277828) (lf 3441023) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 164933992415244) (lf 109964048269376) (lf 164933992415244) (lf 164933992415244)) (node (lf 64327672045589) (lf 1004413780731969604) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615731) (lf 972885281584218132) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422773267) (lf 9298275985030361579536) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 122605478772744) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 1099000919389798492) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 882798992432857130) (lf 2105535) (lf 2105535))) (node (node (lf 119307280507029) (lf 10469408796) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806492703664705568800) (lf 1098983321835044876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 909830483788398600) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 120953259130936) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 1135009369000722484) (lf 778273) (lf 778273)) (node (lf 1663173) (lf 105014769811498) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 7748479264659274694668) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 9003002015344788996178) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 1826967) (lf 14630469684) (lf 1826967) (lf 1826967)) (node (lf 13893198023) (lf 1062972119552196658) (lf 13893198023) (lf 13893198023)) (node (lf 112434528969722038816768052) (lf 990868890815528972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957195) (lf 684626313834856464) (lf 1140957195) (lf 1140957195)) (node (lf 63225878437907) (lf 8043744296414825070664) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571270) (lf 108858631249990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 846770192460890150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190509573) (lf 10200973336) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 14967046152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 76972793364488) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 7453367409167124955186) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 927827290783072284) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1004418175557320724) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 14496366600) (lf 16175177957) (lf 16175177957)) (node (lf 3408175) (lf 990910677894529084) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 113261912113206) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 12818645048) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 8117333085738890510356) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 9664102416) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299827) (lf 16107044948) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978123) (lf 1099000918181838922) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719069) (lf 103361072824358) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 864774696976515096) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 765688908842614796) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 93462246801416) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 118759872757816) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 6863008546213539004462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 12818251814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 666609717644263436) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 909834883848290372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 102266259726474) (lf 900822185693216826) (lf 102266259726474) (lf 102266259726474)) (node (lf 981902380672499858) (lf 118759873044540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515496) (lf 81370840236052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971784712) (lf 109960827043856) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252682399922) (lf 9298276037806919712880) (lf 135252682399922) (lf 135252682399922)) (node (lf 51133398294557) (lf 14967046248) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 882798990016839722) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 131951596797976) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 103358120001544) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195157) (lf 1098987168514752568) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730837) (lf 900819985864507444) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 134155384815654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974511) (lf 801717706465624076) (lf 1974511) (lf 1974511)) (node (lf 3342661) (lf 1098986069003403332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 9663963152) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 12885590080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 122610043617348) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 9002893894868871446548) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403094675) (lf 7379400274593406222360) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 93464864047112) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 134153237332072) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1098971775352242218) (lf 2056383) (lf 2056383))) (node (node (lf 972865490711134356) (lf 819740899725983772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1153027620231151776) (lf 122605478920212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 103361072824328) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 134148204068920) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 12885426228) (lf 188431) (lf 188431)) (node (lf 14832722117) (lf 1062942977796333610) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 9002857861673805905932) (lf 16577880275) (lf 16577880275)) (node (lf 3162451) (lf 129756868477032) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 7379535399074901999670) (lf 2214830105) (lf 2214830105)) (node (lf 13893165199) (lf 107764957872184) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 9003074034455920082956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946263557) (lf 9297843639466133225488) (lf 1946263557) (lf 1946263557)) (node (lf 92487031319405306755432466) (lf 136352864600136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 1098987168514957382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 103358120001574) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371656237074) (lf 7084369463003828371480) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723839311931) (lf 14966128648) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 81367618715656) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 8707746006181656166450) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698373275) (lf 1080949679992766492) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 990873288258060308) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 1062970465587003400) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 990895279094595644) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 1867908) (lf 117659958689846) (lf 1867908) (lf 1867908)) (node (lf 63228026216531) (lf 129749620613176) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 7231925398996240449556) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 819734302656217104) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 1135039055815114836) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 990907373118521426) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 118760409694246) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 9298023787849274884120) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 105012756152332) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 990885382684229640) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1098981670956531768) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 102266258800686) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 107764957872166) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 76969572352012) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 8117513256112264724548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944579064422538) (lf 12482936890) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995625029) (lf 105015977771068) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 7305757411287486660628) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805715085) (lf 1116971880478834704) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 14497079391) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567303803656110108) (lf 134154915668084) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 974959) (lf 93465468141610) (lf 974959) (lf 974959))) (node (node (lf 18143619751945) (lf 9298275989428408090648) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 122610043158540) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 115454224302088) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 118761349333048) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939732) (lf 12214255668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 882810541734133802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 909804095509299212) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 1062958370959196230) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 119859653066816) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672326) (lf 107759119622212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599003) (lf 945837292588253204) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 9150287705672744402968) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 6375800840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1099008059235991647) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 909824986230226994) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 7379535384781250838556) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 81368088772628) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 118760409694216) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 972885284268572732) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 109956800512052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 860290894866645042) (lf 1941701) (lf 1941701)) (node (lf 16309182643) (lf 972885281047347212) (lf 16309182643) (lf 16309182643)) (node (lf 3359063) (lf 1098999263142936668) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 4362346521) (lf 864791189650931766) (lf 4362346521) (lf 4362346521)) (node (lf 1695945) (lf 122609103093816) (lf 1695945) (lf 1695945)) (node (lf 136355885498596) (lf 882786895388786708) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537246853) (lf 702640712344371216) (lf 10537246853) (lf 10537246853)) (node (lf 133053390700723) (lf 117661569302606) (lf 133053390700723) (lf 133053390700723)) (node (lf 136903761928345) (lf 118760812568650) (lf 136903761928345) (lf 136903761928345)) (node (lf 114852565098911132447113276) (lf 120952453529638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86321931657363) (lf 8855256894083166552088) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094124061) (lf 134153237331976) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 945837291111350280) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 945853785262669874) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521685) (lf 131951865233436) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821735768159698950) (lf 122605479460884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 1099008059235991560) (lf 7449960527) (lf 7449960527)) (node (lf 3424565) (lf 9003074060844199149628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 134155384815672) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 8707664924895688933396) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 837748701165731856) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 1062964968028889170) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131228) (lf 1098993765584617510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 113259898847256) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472861) (lf 882810539720867852) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 846774590507466760) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 118760409694264) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 11677630510) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 122609103093798) (lf 57729259970569) (lf 57729259970569)) (node (lf 70926084186217) (lf 1098955282677284876) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506497) (lf 990910678431400004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315365901) (lf 9150566947541339553850) (lf 7315365901) (lf 7315365901)) (node (lf 46734814781461) (lf 891820484734795844) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437720) (lf 9002857866071852417044) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 76972189384712) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 122610311299164) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 846770195413827626) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598996) (lf 837755296490618908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 76972794044428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 129749620293640) (lf 7315742763) (lf 7315742763)) (node (lf 3162395) (lf 120960775323704) (lf 3162395) (lf 3162395))) (node (node (lf 270363) (lf 864793387331960884) (lf 270363) (lf 270363)) (node (lf 15772377291) (lf 1004418177033715754) (lf 15772377291) (lf 15772377291)) (node (lf 7986896947) (lf 76972793724940) (lf 7986896947) (lf 7986896947)) (node (lf 3244363) (lf 1062968273408983122) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476787339) (lf 688163) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 138551351017536) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 1098986074036666436) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1062968269248233492) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 7379481339386699038744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 107758515421192) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 801717702841434120) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1062947375842525234) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 864776895999770652) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 882810540257738772) (lf 1728707) (lf 1728707)) (node (lf 7584194661) (lf 1098986069003108360) (lf 7584194661) (lf 7584194661)) (node (lf 3309863) (lf 9002893916859104002108) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 113255335444532) (lf 1564833) (lf 1564833)) (node (lf 1941645) (lf 1004410480989077554) (lf 1941645) (lf 1941645)) (node (lf 68727329415221) (lf 9002893890470824935436) (lf 68727329415221) (lf 68727329415221)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cda821c22902e51e36821878ca14f02a4138430d86ae0c32852c3570cf20c32851c18b03b142862bb808704a9427e2968236a13b14742a8509b8b6a16c428a438586e20e127e9c3c9082a0ed27d2cfd31f820ef47d25099a01e0f227e9c3bf07763f4a84bc8e1012a26824f9cddb02b236b24edc3bf0a3a0e224e6c41107c9244e48b891313e6273417389da93e70b6c16f89f29227245c489890305ba241a84ac0370245424e37486df0cc142460a28492a11f0d5c2f485ed061d42360169086a117080c0b6508986ae17a42f68308a10f14841c547cd901e1f32842c1f9040605ca841c52d0c351d4e4078752a10300cc11b507f8a4a1ae430d507d8d76187283dc371034a409c39990798f9e1d563da87549b17362c6cc845d1af141de38786c4a0eb16741a980a904dd41ce42a8857105d41c62ce85810b8d41be3818362a0db05d43a6506ba0b21c2c37d479986f613d427983b482eb213c3cc417182e207ec0ba506981fa1152163c351058d419e014838700be419638f87c6a0c700a41c3506190c61e323b1c8570ec5417e115905b828a05ca82cc6750ce6145282ac56f0b71414e0f580cca08f19dc27186c4a05f050c7a4c22b02e53be6338818305ed209e1ab86811043169c37d47d189e20d5c34186fa8ef317dc07e82a083bb179c28a86330c3d076e0ed81f903b91cce158846901c6046a391c53b00960e7238fc8510e651c6e01881cb0255150e7b08d590a5e3cfc1df8f490fa23d441ba85170a523d8c1c387c90e46209c2ae871b0a86161238dc5170a5a3d946ac8f490fa23d442948f630a5e3cfc1df8375070e1f1438d88130f8e1c7c4108e9d045e14dc82a85fd0aa1198e33c86fa8cbf198c370865e8a87411c2948f631ab214bc79f83bf1e921f447a883750a2e0e1c3e2871b10261de42968f650a1640bc74e85430086090482a82bd0bba414c1508ef8a08f08bc74e502f8a2e35647a487d11ea20dd42978f3f077e0e1c3e3871f1042411c2a84f49805214bc79f47d18fa20dc47a450298e1a1afa3e8c7d11e930f9c79f47d1a05e35642868509077e41643e2871b0fa240a47a483e4a0530fa42968f65205235641df90590f921c8c405905b1c960fac2558f5f1eca3d8c34784db034a41761f68ddaa0b712ac1f48f5f0a5a3d94814902f1ab20efc82c87c90e46202c3e3871f0e661f1438d87ef20b6037482980f308863d5a82dcd590a5a3d942868529006e3d8c010868f007a136c031819902a6048a814c46908c611747258f5f1eae03cc81450598a2e0e1a82bd03d0f8940a6286850b08ba40a282ac3750aba1412829c5db0bba3d5c07e8ef8a0a3066408d504f844605ba826c0a1036e070410a504b8f92412642088269e9310142078f490a6a01141cd47278e4e20f430850478a6e3a7281dc641029e0b4281bc50b20670bec151502f810e01f47698ddb04ba14a47b150299eae12dc22947db8fb6213c3e250278a4600bc234838aa0431184072811aa02f19040a784928ea320ac3a8484b8eb620444254faf86a204d431582c90ca62ede3d08863108504b633b84c4824f04b400b8126921701ec05046c98d020c2202cc0ef01da0852003c0590152001c36483f9204200a401182370a2e14b42948fd11e8a193475d853720761e062a8877ba06e1de2364d02f202d001e054805900ae02ac06180a3000e409a363c4f50b6e1072004c6c70dbe1b22003c00707f200a4013800900061e041f68e630aba0f4c3ee871f0ef640ec70f4781804608dc29680290012000c3c083ed1f6615741e987dd0e3e1dec81d8ebc8f03008c0148781206606dc0e581c10136242c27a841f0a1a2edc7538e99042a0ad45128908921714345dd8bb71d4e3a6410a82b5144a242a3c0c5190012000c29b903b0ef21dec38d871f103e1f742a8864d07da40a479d400787f2001a397c72f0f011f5e40787d6800f008c11b8027005239ac00480030a160fb47a18faf0aba0f4c3ee871f0ef63ae40038001047a0af415f86231e29409e054902f204d411636e85c910c2410e431882ca0831dec42887dca07f213c3ed502780b2405e0148025204e405a81ec71b0fa140ee00380010a6e08fa81cc7d1206f213c40f5027a04e36ea81ac145042940ce01480270046028400f8e1f004604aa3f9c7270fe540c629a839aa05f008c815502d8e3e20823cdc7270f351f4e38f87d2a05714bc11b50298aba0f4a813c001000e14dc11f87790e36207c01480250046374c11b85170a5a15443268dfea04b1f7c42087f0871b0de41c6502390a21dea810c0292042008c11b50218a5e14a47e647e381e204aa395c72b0fc5407e1bc83c50719407642787788f531de442787a89f5f14bc7d7501b8a6e154280bc029004a008c80b501981e604aa80bc2370a5e37ea3a3c8350e8d40560a4814d0041404e0a58147004128960a0813f0041248605480ce83e707cc0f5866d05f21a743d5886310a50d961a683648c4703c4150461d8c46142c30e49179242289417282d9122d28964908a2505ae24d2490c2e305aa0b844904a4986322922808cf3f08ae3d5a807c3b3083e0ed2806c0f1201717b4150500983f6080c0ec50078446050c0b950058dce1b940dd81c50429400e0fe820503b1400623184571eb936061dc83bf1b013ffe37386df03160c2a7fec0310255) (ReplayFast.packedGroup 6 0x454e12282f8a2a31fac40d514f8ff211ea8a6c05b019d445e0c69116a29702548a3512f8e1244ba8a4c7570e89451e0548245019a41d48a2d0610e81450e105816aa283404c169513f8162103289ec219012a02a42ce87012277160481851398d06132289bc391226b18bc09e847aa267142c150513186ca4434066512fa22244b688185c6a2571d8c3b751298d3a1dae3b5885ea24f060c33882f8a1f306c487c80cca24b0a64166512382860b4a829d053036144868868364a23f04dc0b1511d8e060d9288dc18d098d44662cd840aa22f0f64263511587ba022287fc66d10aa1674122882d20c21eac87f826e83e719b434e81f310a64184137511387b21b360cb8683098d172e08581ae8b8b172c36685c4a223086c887c70906c944363a487bea2170d9413391098f121ef2883c8330b91441633b84c6a2071f0441c51018e321f123adc75b0f7d43fe0f582f8a1fb10bc25a500fa01e033a87dc7e70e8143e63a38766a1a71fcc3e550c18cd612d2855d0730d39429e1058172a10f005c856507b813a0752838c38720df1f343b95067826e057a831c7290ee541360fb881aa06303342e3900f8e9620e27d7c52321d1379e05580ce93b703f42fb82a2939b1e14131486d80260074095486b8432434a434c0312099219e1be8de690cb0df44e6486386fe4302430c3bd2155215e1b8906690ab1c04838485185be3eba427c02913b5208633a882090930d4c8534841869a41ba41ac371210d20461b89062901f00bc83d480386e640c2399c02f0e650a46119829086cf0d341b3426f86a609ba1ebc37507ad0e5e1b98396873b0dcc1ce42c986a20b22120c22f048108fe117823e847b08bc11e427186a609c21e9c37507a50a5e1198296852708cc1494363869a0d8a1b0c34d06c10d7e1a6835e8f870dec807438786e20e1a1c1c37107050e2e1b8838a88830ddc220439986e60e621cdc37307350e7e1b9839e887b0ddc21e444586ee111221fc377087d102e277840a8edb1f0c3b647c18f861f023d9c7c30f651e9e3e187a68f2f1f0c3cb475d8f861d723a5c7c30e9507de40881f68ed320443b447eb90221faa3dac81110051d2640887488eb720443ad40118f6a004239fc7b50e7d1ce63da87388f3b1ed43ce4729901e1ca2419c83510651e4e41a87928f1320d43c447f590921fd23cfc8490f3d1fe642487f8907b215c42a47ad90ae1eb23c2c8570f09205e43188168e5b218c39647ff90c61ffa3fbc8630fed1f9e43187e68f57218c3d547a190c61e82415c82b10792036415880c9017210440547df90821f7a39dc8410e75169642885a48eef213c3bb4185909e061238cc84f0e311fbe42787ee8dbb21a436e482990da1b7240ec8650db9206e43586dc9033219c36e481790c21b722d2c8290b49141640c8504902b205c2824813902a14123bbc8130a091dd640e85048ee7206c28241f78eea07da3b8c77303ed1db63bb81f68ebf1dc40fb472d8eda07da0c2c75f0309004639680108e531ca400847258e4a0042390c72100211c7638e80108e331c6400850f7881e0f9217ac34f05e90bde1a782f685f30d3c17c44b589d612d223bc4ed08ed11e6276847888f713b423d440d89de10321e8c37507a10f561ba83d4879f0dd41e7444386ee110a86ac35721a904b6278812ca15f0d54857509189e64242858c357216142ee1bf90baa0d317dc834502786e2409a77cc34f1df11c8e1b987228d930d5c364427986b609e220ec4f50839130627884c087cb0df41f242cf86b20b3a169c35905a511361bf844c861f0d5c187430986ae0c22183c357060d11561bf8454889f0dfc22743b386f60eca24bc4f3092d12562798494892713cc24942cd86b20b32168c35905a10ed61bd83b487630dec1d843ad86f60eb21d7c37b075d114e1bf8452891f13cc247449189e612421b7c35506dd132627884c8898b13c426244c389e2130a263c4f1098d42de1bf90b6a02f13cc80b503b86b240ea87ac1cf024d1d5e4248756a1e707ac0d550f19b6e3a8c12e8e8c8edf1dbc0fb50ef83720852876c02f071143ae288861a8ffb20443fe47a390921e8a874c60f07121f3441f4ebf81c6432a710ce211d7d439e13990e580fe094a871c753107d43862c3858d0a29437e33c8673054902de05d80b700410e261b88388a1bb0d6431b814305a13ad675a846108ba399a75ace7308d23ed2228c37f08a1388686e8e2108d23ad286ec46108ba387a86dc17d035d3ede2308fb6a1b311a42308fb88ed71f0c3b541ad835e097c0d650d7845205aa86ac6790611434e04a90530359434627984a0a19f16a42d385149a430d640a182cc908f21244234d0da19e34340d381a919f5343669081a31a19433e68c8d03034a35b27f3ce871f96117c7f350cd8dc21ba435f50cb86e200bc08c9079071111462fb8450a19313cc31e83a509293afe7138ebf08be3af2863cba51986117c641445181fa11426f3c3c9081e0ed26d3cde71b4e117c6f250c58062242a185c3570615430e0fc820302d54306229844d0292126c24a50bf8402083c0b550bda16a088c10181d6a17703cc22950b989e6129285bc4f109e6113214ac233052942d6111816aa1670dfc0798450a16319e418548218e1a2082857c70f06dd42b61bf8450a15714d4022855100c642a64118737901e)) (q (ReplayFast.packedGroup 6 0xc3294dc5e30cda0a5a94cc7110cc1198e3868662a0db038c2ee82b1023241b414b5297a32e153a94ad1d721591e9e025823e8b4308fc12085a10c561e9a926c06f24994a4e27f8442a5230a8c2898254a0430ae40d19020a51f19dc260528d82a61292074c01504a501ae1bb80e900d61c62945c4a90c6a128a944c537008608fa943c06f25054a1629a83bd008a0e6a941c55d07a54a0633c86c0a4ff14dc8de527d8a6a0ef42a8527ba0461c7293cc7550231476e32091da975f0d5c1aa81cf175d49de383836324d2194288ed11d0e5a1eda93ac421050d461e10d9186a4e70afc61a527181d61794221526f8a4a1882936c04324d70efc03152698f822132933c2970f3a1dd2932c7070ca221343e08366a4c71c1c1b3526182361d443e5838a808f08bc03880470021497e1ab8355068945d611091748e5f1cbc3e744fd89fa0a5292ec35706b2496e14e829f24b3005c2858236907720ec305525782b20efc865525586ae0d64911405d8086056402e525386ae0d648d8525188be0e2a927c0d92411493625683d4a497492c0148025167d492e57e802d15b949261e3838ca48f14d42a752458bd642b2921d06507114906036806f17ae48a46314cf580521f3c3e38739205a018c16f909c99c333d42318ce0a47f1e8c3af5215a42a2b72425c84b02bd48f68fe878d109148ee415860ea47300a44305237896e113275fc4691d7d48d60228062a467193450952318a26186a917c013003a04a2916c6b90c4148ae022815900c5177e0148535077a01141b982330aba0e1c3e287cf0f8e40f43bb87390bbd48a61ab835b23cf15dc04382568bbf40b4401839d0bca178c2ef80630a9e15442cd91e70e0a489e3fe881aa44b157c3bb52218fa61c7290fc88905ba222a90ac35b06aa174c06c8286a30b46140d752138c8a12a21cbc535072d2f3603a856507a92ece23e84a2975f1aec1a24bab86ae0d645d3c0fd0bee0a925b6c35706b64842594c35706b64572574c11921c6183a482cba716da2ca45d98bab041a0d5c0ff835515d205ac5d78159120e0c4c4824b29974e2ca410683570dce07fc10383590dea0d549098bcd02d62ebc1a0891303aa1aec32d4bcd8dde0d5c373835521020d0429681d10d7d2ca61ab8355179a0d0c5e68bc916522db41ab81ff040e0d545d981d3034648545d5c35706b22eaa5e6cb6d06ae0d649108bb3243e2eae15c82ad179a2eac911c5ed053d487e5e48b2916da48845d981a303fe081c0e98355243e2582910cbc906ae07fc10383550d7a485a90fcbc906ae07fc1038bb30656074c189895e979314a48404ba7806e2e9c8c58bc8974f2e9c90e8bcd06b20d5c8d88bab0dde1b9c1aa857b243e2ecc36082af0d2227d44b5831513cd487e5d3835706aa0d025d3d21d06b20d5c8d88bab006e1bbc373835b06aa08dc284852904a22f245d3921f039e1afc1a1521f8af62f3437783570dce2ecc36082af0d220bb44f3521d806e427a90dc6b90c3948660e68ffca42f07541a0521592c2257c18b896aa4270d5c1aa8342a42301ec127520f877a14d4906c0450739482e1dc8535213948261ad8355050d481e23e90b2a40b03cc0945203939e242416d89e8a403177430751ff8bd642ea8fec59d0b8d47ee1a7866d102d210618b813d0c5e0a2c16a82c710821e843db51f98e1244c6110913093c3258c4fe832313c117c62fa85f0a3ef19b434e5171816245c28fac09d044a07628f9c0430052018c8328384a3e3065c34184c4a3df02cc05a8020a3db44341b351eb82fa19b417b51e98c5e04f416451e7826e18a423c51e58f461eba894c3232251478e2cd85c6a3c313442678ab2a3bf0b7c09a862b059136b60d381a91b5947762c086a0a3b7053c24b51d98c5219428ebc0fb01ee08528eac357031608528e9c18b061947460c683df098d45fe02d917ea22b02e488a51ab827a46aa8e7c1c300b1473601c8128a39746641c351c98ada094a8e3c18b2161471616a88baa38717b430f51c1844241d438490610f6e0d9a8dfc671234145e640b9178a0a708643a4876920a545ee8bd80cca37b010c120416380b6058a8ddc50b210146e62ba8254a36f19ac34e51b5828e0b328d9c0a9201e215277cc28b1df146c6078829ca35f053c24a47a7858e1e9c41441f3848a07ca8d0c24520ea468417c51ad848a41d28d5c62f058d46a61f08195098d469e00e8122a34b1c0410c8581229f025481847e9a29e1fa28d1c76b036146863d6878ea25305f433691290361467e021853720c546763b5869aa33700c405051998aa2465e81687c6a2df0d5c8b751958eae1eec1b351938a7e0eca8c8c7630361463e0a1816ea31b1424289861ea31714a411b518984860c328c3c365036246163b487bea30714b430f5181830e0624010517f826a058a8bec18d03b145ee3a38770a2f320b42e351698dc20b4a3f6c52b0c3d1d2e2ce80a90fda1f9c3a58797105a41d48b480cca2ef1b8437486c4a2eb1c0c18b9130a2e718e437d51718b46102a8b7c67d061617c62f886faa2db168c137516b844e428a8b4c25d0b8d459e01b8236a2cb02a42ce9030a23b0cbc88e50fba1f603328b1c0a90199458609687792161457e0be866d05f145762b68250a2b714ac1c6503589e640d28acc70306ca1a748abc83d0f714556090811f0041) (ReplayFast.packedGroup 6 0x142c00b924898b31b943798c5898f3329c6058ced19424abc63c8cdb0dda1b942788cb508b212b41fb86bf2042335265eccbd19b5328663c8ca0a4f314dc5df515f8c8a482a0d0c02d0342031c04c475d8eba20a2679c439072a1c62676c08b2546100a007c4ad06ea49343f0872b0fe61dcc007844299bf14dc5dd4ccf896212bc8264cbd8c9a30a2653cc0b01164a8c2018cc918f31b9437983c718b3196c8684c0ba43a302a619c56d0b29302e5c58b9925522e3c25684f115564aa45c7845717062e545f5d0bf09692e7e2569270903303c415148058f96203426b84d5042e1a342034527908e20621c9cccf0726201463c43938a4e0e4c95a921d173d2b6e025853b07350e4e1c98c33041e1bcc1698a3305ae281a402c39302a612d627984b4900313cc278844f216e007428887988f671c843ef9286896b0f1c25140478bba1d54291837105621ccc07186110c1e085c0bf929b052e0a5426884b5064604d440088050f461ecc3b691df008e457a325c7f90ebd149e1c981530dca1bcc962439397d6329c293855d072631e43258cdf18b232f4256845700062b6c67985db0886003400283d516c31f6c41a4adb98b232f43258cdf17d6329c256839318f2115c293800324e2302c56d8b9f16c24032001c55d0fe21fcc3ef87cb07aa000c41a4b61841e1bcc1694adb872631e43258cdf18b232f422b8beb194e12b4293855d005e039441a87c5207e1fbc926844316c2176c56d4c598c96337c293839318f213cc278837f20d2302c9578b9f005e119407188350f9e1d5408a8119034a0ac45b08adba5b233ca325c527072631e427883fd16c2192c2738adb256a4af45cf4adb89e2192c2738199072631e41fe8b61005a149c27988350f9e1d5412f8c59039e2e7c2398115197a0374227464b872631e41fe8b61005a2fac653806f0a4e14842ae92b915b613a43438ced0d7633cc93c88350f8a1f2c3e4903f105641241ea92870b0a166c61992bb197a176c25986090c52192c82252bb872631e493c85270a424ae427984f106fe41a495792df18162e7c1588610a4f311a422e92e1173d33b695d852687270fd41c98cbd19da33cc293857b17d6329c37686e509e2337c35f8459095a40863478aac87274abc1c9820f09e60804278844f216e005c285838d078e05b2676c393199e42fc518c52b00724922407c3c107191c9e39387ca8a4f149c5b083ff19d9149e6768beb194e083c37984f10a4e0fec66f83f718f24aa465e84ad101e115c5cf8c33178e0b4c8068a31057e302a407c08b040208242788101034a0754256845b1325149e676852719be4a8c6798b9f00564b1c65e90210ea21f2c813880ea043039493c802b09e20454810819918b21af427352c7a4f213cc278837f20d2113c60580dd0562100408c8c790ea21f2c813527988d2203e2008c788a4f33b4407802d0a4d203e679880f07ee49e497052b78a220a8293ccbeb194e12b46798c7908c613c4555480f973e203c293cc790a4e49e2407c467034a203c8138c0b0f9e4b543aa8cbd01ca045293cc03b046d324693c87ce97d72fac1f68b6097d72c5c5f583eb04ba33b258bc4f109ea2536043857707c921ce078874d8bda0a8a239c02b01ca0ddc22f92b7211911c635d84e6880f11cc2388409080e413221bc01b01410e4e66784f3094610dc6538393078a324221bc3e9258d0e4e95c874d197a253463c92e316c213cc66784a3076e4b1c1c983fb19d90e4e037802d06ee14842ae83870f8a1f3481f928707aa0e4c217843710e61dca4a6c3f5258d1d363a692e316c11d3627890b70a2613d4279844f003e0f9465383750a2200743cc8c91255e2e7c2f58cf308a2302c158823301ba4b1c4a6868709ce0664015806f02261d3438c8045162d4b8e1fe92c6a5c34abc65e52df89e613c421b85dd197a41a4605494da58e25345cf83f518f24ad44a040ad815a02bc38c494da57213c49578cbd25be25342178946a5bf4b1c2728126a5bb080410492dba5462f240ea52d98a5a420296bc2fb06854b5627984f125494b4e27984f109ea0eb41d7850f25a3006c1f252cf85f60d02966d2a32597487435f52c981e204a2871d0e30c214b1e37286f3258e4b1632d92c4a58f337c96392c38a5a4b0a963c52d21022d840938b9f034a23ca961d21d25854b1627984a5199d4b0e1008209210207528b6c0b122d94b0627992bf9336025446d52b989e613c495c92bf19be4b0455d90bf255e32f42568457194e0f9c63c52c189e6252295fc3f518f24ae495a8b9f255e32f422e8cf309e20ff41fd8b6119da4af427386bb25754af60e792bb84be316295cc4f315514ade83c8114a56b11a422f8cf3255232f2959c7090b360884958c367220f441c3de5157a2ae1a6a90dd21b16ad4aae27984f10bae176c5a892a181e6115290dcb61253e147490d8b3d25462c9c01792ab07121f1c81692a10c8a00bc95583890f9e1ce43aa90b902a64ac45b582b92196002c0318ae0a563149430e861f0d6e17ac2f68b5b16a22ccc0d380e5055a046a957c4f309e24a9a956c0f121294aae234845f16d62d44954c5eb216d4a9e079844ea54b0dfc834521ba54a4a7c28e83870f8e40b49508b390c8a193490d8b6aa54b00bc59392a38a52459a950c51d165a14dc2a8929f877e2b8294ec683032e))) (q (q (ReplayFast.packedGroup 6 0x337a582c0e508be495a573c5370a6a2ec45708ca1177a14dc27b853109e613c427a83ad0f322eb457583b707860074071815919be432c22f844f17812b86080813895ab13cc27a83ad0f320edc01e806294f3196c25249d5a03a1cc24e9c03102511f6602185510ef608fa2b0c07b04a510ce292922c87df1ce43ec4035806a0e3209cc13907fa0fba200c60907050fbe09c800f164e0e4c10786e50de62ce41698b2d0802196c5b583ef0c9a2d1c2008b6b255e2d4401b8433146a0afc59980f10256284c0e782b5167910ce22e8b4316ae14bc80f4401a55e2d4427984f10866403459e8b33054e0afc4ea89d3085e27421f7c38f16720e4c5968537045e10045b28519255e2d441bb86e50de6196c5b5864d25562d5c85c8c5902a60edc570855107de207c5a5855d0eed100690d840116850e6e1188519244904e637686e50272158496585610272003c1cd8a7916b62d94347921d16d529e610786f305a600dc3728201213e459c2858ad5006e29e256ac36f15aa33e4673869518b92b865b28b4315c22d1c28c923895ab2b9c347869316ca2b5462d4ae796b633943488c5315ab072c1a4439b8ac200dc00783930dca1bcc84f865b0736339c616864d185a083c37982d3178a291415f8c07158f03c4556d13322cd0e6e37286f3006e427c32d8393041e0e6c8b385170a1614bc1698a7916d62d0c5968ae1253e14dc02188111672193467a8a4494f31bb410481cb06920d1c140919b1216007c51dc2a1061d0e6e37286f3006e427c32d839315aa28ec9578a79155a0e6c5664aad895a0e4c55683ed195d2ab63268459157129e661083ed095a307a51dc2010dca0dbc01b909f09e22b1c53c92af073628ec61f8459155928ee10786f309e20b741698a3a95ab2dac3248b3895a30b840af875b06c51d7665584ad198115865cc8139174615845d2868f0dda1b9435f8ba507261b943798b7b0cb619263268acc8ac3003c96c8b268273003c9518bc9164d003e00783eb027215840078b1704ba2dca313c4d11555158609c800f07d21582304d197213915861f383930a322c5c2b0825d17ca2f641b892af17be115c84687cb0f8e20ac81686270bb61822313cb170726189c84e920b076e4b4c5ed46098d1e1822313c3930a6e48745e745618726487458b825d17e219345ea44718c0a2ada09cc393174604e428d8470881314248b341398272009458e41398726003c5d1813908120e1c63e852f22cd10265d181390f8e40b4204855118721934238d21d19f1102629b8bca879b007c0914139876e4b4c64a83bd163902be075829680930efc408400f879a003c0248139255e10241fa80ae8867073c2788470815f0e4c2198c7d006e427c0578c390f8a40745e58b1d24fe14dc0218501877e33d209cc049255e0e4c28c850124f248746578c1f22ce19342978c67160a04e41df91988a03003c1fa825f07261464007804908124abc10786f3006e427c2808c451896317460a80af0bb6117432687cb1056183c155916717f2142c078854b85a60a82280c049001e102401b909f039e157403783930a320124957820f0402049c095815302e603c462c83c5076e10a4280854b07aa15842efc9950b43025446a4561885e4b022a5c7e5207e1ce43e280af18c248d458045018a3213a456a8c6b19122c242ef8c0088130fd420444338a3a146c90e8c82881300b40128b00879b0fec007439b9986193461041ad8ada0952057c6e50de6196c1c380af076e434209ccc9b18ce2c14657837708ba213a057cc6f19b632d422e838a8093003c5c5804907ea2e0c01683930a3a0ee41c387c5207e0fec5d19287081201bc2ae83d50f9e1ce481e8ca115a2132c27480af02fe0254573804500be0e7410b8137225606b2057cb83005a0e4c28e83b9070e1f1c81687cf0e7e32842798099018602bc2dd84270a9619142508b94815f13d42158b83071e0e4c1e484f3217e457c2524049801e01241fa8b828093003c5c5804916de08bc1ba8393194214740168139070e1f341fd8ba30aba1dcc2eb90b7171e10cc0078b8b00922dbc1178393194200b428e838b0f9a0dd43b9866f015e04e61df8ae6815f2dbc1178ca1005a14741c587cd06ea1dcc3e2903f00de0f4c3e3902d0a9e2dbc6508ad109d216f42df87c7205a1f1480e85510c4e206c3f5840d015e02c411f404987ea2e0c1c98ae7005a14745b7822f00de0dd46508ad109d2010c1df8049070e2e943e287c72552407481f8719205a2e3c12083d5027203ac2a8854f19ea158c38285a08093146c021802500de0efc1c387c50f8e407481f902d048208fc1ea83d10aa2153c31580b10b3a158c32491510819003e1c984e9181631e45cc8b8b15a22e941ba806f0a36003c5c1802d08c60e2c3e287cf0f8e407481f87390e7e40b4650804907aa14042b0856316de2b9c02183bf03421c6484e8063048204e4323864d0c921d740af40499942118c28d802d07161f2c41587c5207a0dd456884f309d213c425684af171e0dfc8348b75046617745c386470c921ddc2b083cd10361ff4653847708f20ee4024839a994f13cc27a8a9e994314dc5b74b878bba183c1558b7a801f2e941c98b950a3632845c785db08b20f1c6538b870a6a003a653c4f309ea0eb4298800f801e0fdc2ae8ba2994313cc27890b7089e) (ReplayFast.packedGroup 6 0x2c409e8390a4571804301890ca44b1a6c90dc76b035d10363038a1287230e44317840ca3d7042c0b244e389c6446a8eec84b0ca1474617d8250a36f007c00e80c0a35f04f423c51a3a35e468c4b451af8212042c50451a3821a265a8cbc95d021627421f7c045241e0fbc030517f8dc61bc432d515f86760a8a3f4c7d70f4d10363f4840ca2a310bc23c4c678e0a319a5c3c01f03122e1a899c135058d44ae030871f8e3e1c7288bc4c7098206448564fa58c5211ea422c83d10890b263d182c89aef3e946bb50ff8c560b7c32950e98d2a1a447b54ad58a1a2b521cfc53b073d43460cb818f08a5432e0a782d29faf366c7e683bb1fad1e9e29d87a6a03f03e480f504993aa4a220efd1d708a506d60bf91a3236d06ce82484c682cb06cc0ef81b482c305940f08160a17307a40d750b78f460b1a854c8b505b222aa521ca431426276416f89109487290c17282d9123d290e52182d712a9423649982e5150141fe7b68d5f077e3d12832c4df0d7d363e0cb830e9b034194033477b808632222a7c53725121dec2a744718c0611c26bbcd8f1b0235da834cd871b3a0ee46bf5049832e06341a35021809e12141d9501f85fa0a8a7d4c79f0ec933e63ab87a3108e0b1c0af82b10ca133d67358b831d1533b637f86030ca133963bd824099bf18ac09a904c886f004c21b47d78efe1f5c3914cdb8602095266acff11cfa0ac47914cc182be07a40d54cab80b2048a653c3bd077e3ea2650d0a900c1326e3268ff2992b007c0504c898052018463ed065102131e60c5830a8a4f149c3294c678b82194c630c847106131763e6804898b7275403042978bba038c14b4c59a52e0e1a629c72f2511312e3978386988b038c5694c2da5524a52432c56f10c9218e85b886289b7115c26d4c0b805e4942600c59d24792fc638091dc97bf08748bf4bdb864243fa59ec525167929e628e8a788cc70d5c3314bd9805a0e2a5e7c32323d52f2e27091d0978f138488b4bc386e24232427c371109d2f060cf8bc6977f0d0c1a4818b061d012628e8048977b00dc0e7812a977701640954bb58c8246ba163c62b058d2ec60c684c4975b013c1d74ba9840607ec0ea4ba38ade0f925cfc4e108a52e3e29e83b09717013410a4b87825207525c1c46308d23a0a5bac537047d2dce2f882a2925f087c0af44db895a2e7c26d87f190161fc2483cb73120e27ac084892e920f0444085890696e723b44b0810d12fd2dbe4e380a911c12d1e14582ba8b5f16bc28a4b438b021c042e34b2d8156166c2064b278dc61bac35f4aeb844e0dba56aca2502d52b4e2ee829494f30ee4876461b8bda186a402c49f0c3d200683c811a8d1b149483f86b90a2616522f0c739246913fe3e28386833f04e440083c315d62eec1dc8a790a3a0e243e3902d16862f0c0cf85e12195067e40083c315d62eec1dc8a790a3a0e245a187cf0eaa13c434681150332067c27f84e717891a3640083c315d62eec1dc8a790a3a0e243e3902d178617860a9915f217113fe27f8bcf033e2f1435d83311769067e27f819f179d13fe40083c315d62eec1dc8a790a3a0e243e5882b15aa2f045a18bc30bb613fc865860f02a62d1a27fc2b71761101e17d8346833f20041e18aeb17760ee453c851d07121f2482487cf0eaa1f143f7903f15aa2f045a18ad309d22c9c5968bbf095a10fc22184ff0bc20f541e7807307fe2f2c4028115033e101c2df868d0b092cb64008ad517822bac5dd8a7907860ee428e83890f8a40fc3f783ed164f132c5a184f109ea2cb4593852516ca2efc2b583e516d7005411b4b65895a4a4c9264b27965a2f2c2018b1704ba2ea2575c10117d62f0a56acbc315aa2bac1e38bba95d72b541db84f309e20dfc8348bad168620045e1851d14f24aa485b8bcf0bae0ac487490cb0c8a4a3256ac80117860f0c56a8bbb0a3a29e41dc8ad5177613cc278837f20d22eb425092a9216e19145e785d7056243a256ac4f309e242dc227850b002e0e3253cc02f0271203e22f8c20900320044078bbb08d22f3a407c80f25522f02407c80108be2eea400c3f502022fac40092a91992119c66d48019992116c65a4799804e48aa325c6e509e61bcc85f8a788c8f4aa4080845b17d632d21e1cbbd02722bac4008bc106ee0f0c5e7852d0c8e203c009803b0f322eec288884f0f8e40b4325861e901f04e41e18bcf0a5a191c4008bc106ee2bac013880f1776213c3e787c70e7240b45e1864b2172054c30f851115a9192e57583bf096a191484e464790022f0422f8bc316ca2eea1e1c801178204e4230880117820dec593813916862bac0138ad309e613a41bb8b6b0c8a191c5e190b90942054c1db83c31776192c4274b6b8bf61b94379865b15612d9601d901e96af0cf43614b478c8a42e25a1c0e501c62d0c5e085f717592d0e27984f101ba039422a8bc0967b1ae42ca4b338396466a593c4f309e2176c2ee8bc120d22eb258ec1cb024d12d629b84b515d52c1600e82a08c971f143e787ef0eaa1ce42208443022a05fc03380630432010401f864b08f512d609c85371762040485f81590a6e12d45e78bc3160a337c9548bc108be2502582c13902022faa25ac4b5056e04e2573c02f07121f140ba80e3052a477c865474f8e3e1d3a25ac537178614dc5d884f715ce4b545758139020242fc5e08b05096a)) (q (ReplayFast.packedGroup 6 0x176c9c88834a7271a3c26a5391a1a610f29c7c4ef09d615741e7439789de13b41cb538d80de0f429c5c1a509ad10fe27584ed01ca10fa9c4c3d1270f40fc40353858aba0f52815c02500c1140629b80430f8a140480e91bc8ebf00ec8154067893a019a06fc0e101be038c3af53838c2a185c2d7538186b218dc37d4ee38c6a196a699cee31dce0ef469940c983de03229bfc63d092946e618191b8951b17c414f4a8b951a10344fb860315151036300840ca6fb17cc2f786faa6f717a42f386faa3b3088438391d906cd4de62968620a6ef19e418746978cd6133434b53758442453e1968364985308648a74c259852309410a53738c6618c428a537186ce07bc3dd875702c52f7e11082db232a2f7a9b7c6d30d31438638890e10c62185432d51ed844247b2630cc610ded4db63148652a3db47b4067536b8c6e448a7d2c1371f49058e10e81628eb71d6c99553698dae17229b3c6bd03a9112e245804f0765019e31a849480cb112c264400180ce00040325365875a4bf49b1c53f0df54d86297838c9fd3115c2318fe8a6bf048408f835b016e08540c49154a6bb428413c535b84424cca026c04d075d4d662ce86f682df2ea40b7535784420d923c6c59d0b8e1e3413846f78e0a1bda9aad1ed019945c62a49170a6a7050c0b553519f8e116c7dc52318a4a48c42ca534f8bd61132524ca49064a0c4c4f14a49949227aa9a6c5490ca54d2e99b8fcea6934d244f4832d13f94d26192833314d54d0e2cd9332a24344840685323815647e2983c5070a1e16528b8d3070b9106d610c8337012a06d2896c5690b2904768b691710fd61e5208bc709225a0d82002c11d000a045a21ac37707a61f943958011086a1dca1bdc37b26854c2e991930aa68f2b0456584d1133d4c1e630864e80bb009c02e51c5843a4712933c705260d44ce16f9132a27f168c89f44e38cee138a865c64121952f2e33f8bcaa38f0cf48e34ccf89d6333a679c37319e54266119926686f30de484c4fd386f23f4a9a2c415171d4d0e29e8514a68316148258382a67f0e845da533d8eb60d7a99dc4d51017202c3e4533988c237d299bcfe908be3a2a51bc135026e28da881d10326554cd62ae855f1da14c969949324a667440c88753319a020efc6e9532788c60e2a683cd070772343a7ecc3bf07763f62881d103264d49c623184571b19418e02590629c933914729845d1c913d76938846908be3d72938cf4708c23cf268fd2711a36347c22e8d26a4e349c4234845f1b1949c66bf84611ae9000e00192708c23176c308532d895212840a284968837106c82a4ff3944a05ca6c0c811005236027efcfc31fe611747ef4dbd808a010c6de4faf805e11a47d748bb8bee22ea992d3311301291e996897d063e291a97ad32525e9441e384910722214cc618f8a4aa65f126c82d532d86560c4c4bb531f82d605c40a284a0a52f0b7c94b48eb91d64c7a73ad1d7089d23ae17388ea8def15242e441df8df21bdc0ef4e699cea1174734532b8e120d9a700c3bb1c014ca6195831312f542de86a90b721614c9e38485c686f30dec1bc83c8a64b087c10d88f2a6474c8c18b832f12f54c8e532831513454c86336817d2437486c34e531f92ea0b6c47b461b8a4a186a98ec20304160224512531b858e07a417b531991960cd44555317809609022e5c4d30b954c561d38496a62702ac05489bca6230cd45325269885e39ca90fc5b325e2187a8ecd26923b1471610f8217113542a625283c891934c4449548bb81fa114a44ac8bb112a2324172888a912b0b8417188949177284c45582e7110d22ce45990a9119122ce45982e305ba22a2459d1c514250e7e025839e9147228c90f82e705be22d2451c8c9112a0b6c45d489991460ca419788989147228c19388b287570eac0284cc1842e0424660531185ca27a28cbc31d12ed25be4b79196815f1774057530f8bd6420a986c3b9248d23ae47682dd11d54c2e4c08a4b064629fa984c0f302494c1e3838a7a816b02d40285305866a2a12981cf911eee0efc6b55301899e29da97fc01f0545423684689f0a5fb14f41d652f18a0e4bc297dc01b0026404c02852f9855a3c0297bcf371c860ac4779522b8c0a48ac4a352f59262085c4c052f385ce0b8c4844a2d85c628b27e9cfd30a7a0f22978c5090b71297e0bf817d14bd4bbe2908c88a5db0c9c19489a8a5d715246ca8fd59faa0eec7e352e98bda420a973c07900ee0852972c013002a0302971c04d076115c62b88252a5c30a2c8d552df81060852969c45f109d4b2e4798111121d4b1e1df8d0aa58b2584302897ea58319347f652bd80360ec295dc66b14b94ae62b88250a4f31ff43df4fa985ca49e2425c629026e212c3294b4782fa18140888b471f5206aa4b7c109021a25ba95ac61d1fe54aae019890aa53f0d241854cf9826a18ac67c529b8286410a2d9c5110a2616e21b1c21706c61eec3df87570ed216ca94bc1350c56477294ac2e1142542de0c982528ebf42dc3af522589a64892949c3c5092d4a360e786bea173159c2ca45b3a172057a2d7c5b30b5d194637f86010ca149e6086860523b9495e0188124a4a31b8c378849f0cc10dfe1bf85f70a2949360c68452a49306340ea523d8c021a6a91cc0c1042948b626f84c688d7181c088846a953742b42644a8d95362a3430289fc8723) (q (ReplayFast.packedGroup 6 0x288a662c6bb26f132e6701845d1c1932c6129824f0aea0c2a652d21d0cbd3276017838698ff148c28e8f6e98eb00b4626c51d0a6e3162400c02f08ca20041c34c03828a18d424e8492852b177415582948c130efc304804897c308ac9a94bc59ee22f146f146818d020c3a5d7c31d05163be48f291aa887701141bb903d0e3210ec9074bab808a14d41bb80250a3208c4036855f10261dcc3e987290862483a2bbc40f1759021e043857704a52e469be845296a7103c1d84b0b893e05c256bc45b08f1279e110832b012a448247ed10d01951846314934c8c1f04d491f91328a730c5488844b38e264ed2220c5090a261882001c0030ebe0a32176c9f50626279a001c4b317221104045800319a20e040ff82070c1e31340e982ed0346300c92a8bab19ae3ad415c896485db000c6688441011612cc3078c4d16522f8417685388c1f0d5c0ff820706aa0d049b383428a7312cc5c8844101160d5c0ff8207189a074c47e44b380064a8c6684441800633445e48b52869717ac310411988c62f62001c35706b2046466b80032446300a001c00302324b6466b400380062f8412e8b528007000c6268b6d04be2d4a001c35b06ae479c08c8cd70af60e045b6800324be1aec20140038232335c1ad835723ce2db400181ff040e0d540ea86bb0685000e64e811919ae1bbc1038baf098e33148ff8cb1095a115c0014119823211746588469172203cc2318cc5069648645a9434b823211a45c88463198a117465880f3177a097c62641198a420dc41ab835906b62c2c5f091e7193a15745b68b53005a2f0c03787c50f9e1f2c81f875510560f549438c751722046415882b91806313414f851323a104663f7855d120a08bc56b834b0476300c5d58cb10bb603942208611096633cc3bb860f023218a47d2868b0a72489a11dc175045e177407187770e3208ec5694c75920a08bc9298c030bba31d2585d25d180617742908c7f071600a45854c7f8abe14841b88905045e1f1463ac7770a6e332a639c4f322e5318e2f882a485eb05f417a4ae98bb603945744c41891a0ed260bc059025204ac0b390ee81a30f1c8ad40cb8196078c06846538e0a1eec3de884710664da4329476d86a204d43b64c078e0605fc268918697f70f1420e4be58cf241da5ebc5070a2218825e2c25d1db52e667cf825d1dc11e8618e87a096ff1c4c5754b5b844e0cfc8574b3f849e01fc96f4b178c6e198257ec2192295286e25c844c936b394422f8f4493633d7472449af9176476a4afc21f232923ee709864d1c2d21f6290851d0a463fea305cf3f1eae117c7254293a302074a148d27b047d0a3e93d927e851b241492e8bfb18ea2bf460b853700860afc120877d0f360a3414782910526038c2ee8b7f243a31fa147c28f182e49745fd82ab25b231fa146c28f120a31d429b925d17f6305c15f8afd008609043be879b051a4b6463f82ab15a50a3e4828c750a6e49745fd8c17057e2bf402182410efe23ec1178b3f2496490443e828d0e520dd4631824524522f5a146c90518ea14dc92e8bfb182e0afc57e80430482407440f877d105623ec146828f01c62dfc90e8c7f0c9a146c3058bdb0a9921f659f92412496241463a853724ba2fec60b82bf15fa010c120877f045e0d5c37383590dea21f439480e316fe487463f865b0c9a286a47ec2ad0346257a47dc9050dde0d5c373835906b60d5460b88fd24ba2fec15f89b10626310447d92a3243a0d0c946834091f72bf460b820d03fe0d641ad8b7f02d6056447d48fd982e2414106835703fe0d641ad8355135e26d415f82db17f623f4929816a9627087c11088908723168c1c842958a6e0afc2a8881f203a05d4120800b052913a66648c7309d23c8458944e989d204e46648c731732117c65c8ce689d32c4c6648c730726147409c802f070e1f146038371178a13a46528b1707da2f945ad8ad9846201b438c44e9978a332463983930a3a04e401783870f8a407460384b506e22b642748bc1045e47cc11f8719191205540ab80a900de01cc8bd4cb9a55232e2831c03b26c13906117906299932b845f58cc8973311a422e8e4117312f160218bc49e430efc1c94e41a55e32e271cc0d92335301e07280e3180e4b5465c4ced8e0616049b781168887176c22148439086390422e8e38908711a422f8f208f430b64145862b0cda1e844218cec8f431e843d5931aa77b02a48bd53b186b616d437d4195832a4ec2827c145209d2df66288c4308ca2df21bed3ad06fa131a65dc45719754eee0848a0687c74eb428a83e3098d4ee62f485eb17614ede0cb868306154ed6115836ea76732fc22f8c7a908b2114327519d89a646742e5539d89d613b46328c69168203ac222902527190df61be852527394ec60c88020a273065c89c53af89d62aaa5dbd0ff176e44ca9d6c67b0cfe14529d5c49915494ea601c838c8fe3148c3f843cd802a0f329d3c4ef15394e9601980a0a747118c66353a1834a1f849cfc80d09ad4e762b58514a73700b49c687db070d17362e686fa87af13bc27580750aca0f5a9ccc4ed14b60c8455f5387a71e4e1c8695397a40e32fa9cac4eb09c22a4a9c6c4ef09d64e329c9c46321a713ac9c947f188ba0e24869843d89d613b42ed843c89ab13ac27685db08b213543f8843c89ab13ac347845909a94e4627584ed08ba) (ReplayFast.packedGroup 6 0x4e14006844289631474017838a82db409c0178c90801f2b8485f816d0de6083c169800f0eba191c50382d712de04e20b6c4b1072612d40b6800f09e6306c28e84f5094a128c32283b7080113d60b68c1b17820e4c007815315f20efc8f944b182da084c1078201041231bc61284f5161d05b610784b10402189c0b68647042608245878b9502b23092323c00f1281189e31384b1041e08040b946278eba049a258cbeb0961003e007845b0271003e25892a9001e31ac6108b0909eb0e4c8f38bc0801f12c495484f507f2003c5a844f58c8e12c637286ed099613d435f83eb096113d63ae84f50c4e2aca27ac4f127aa13d426689a289eb13c49ea899c896312c465784f5255e2d2c233813896972e942328b4a995f116422b8b4b87ee320a27accc308c60fdc63544b18eba2d2c4ca86ed0dca132c3138ab30d860c442c8857b09e213d454e8aab155e12bc258859b195e44bc5374caf995e189c55986ed0dca132c361833b14ae16445578311234246ee13d89be995f0a0446a46278eba2654278862696971d744ca83ff16960694007475da5864fcc503875d25864fd46578139056e307a3aed3f70796132c104820115c2075437686e509e22aac25692c32376330c96e875d0d7e1a3c55951bb89e613c48dd844ca7ef132c104820115c2075496c93f2a587132c961513b8156166c89d53f595c2132c104820107da07529f9c4cb0412080457081d50272119c23283f91905430614183428787010c02283c28f6b21743da88590ff243028d7c62f235d17362e885cca7e3162c2c9935ea7df00bc1c24d959b2a483a248c52308c61a3c3938834891f123c0a48490a75b065c341929d0616021c9c1c7792271454e13786d322a51996332830ea0cb19dc8325363905a41848d6500f85060d225c5c4e1031a403a268c04f171506d626881b4a2c30254898507b832e4582807c22520f51f5e11190c303a51bde05e80208c732d6c143448f891e2ed431c82a08aab087402d900f0ded154e3eb917a89ef155427b8552993714f49b140198032326a1bec01906f90f8e00c83e2a6e700649d6419580320652149c0190525460600c9180a1c30064870535f80324dca98ec01926bd450600c9140a5f700649c14ff380323fca8f7c0192639455600c92fa8b5f00642d750cf803247ba84dc01922a941ae00c909aa0b300648675015803241aa0eec01903b9404e00c9058944b006480946d780322892327c0192029008600c80208a2b006428a45c18a92170436b864e90af148442b5321805a0e12913c207244d18463828610a45b02ec0284c418a7e310250dc5f31435410e33b922c8233148c08c41918282410a032c19100c92fae5188bea816f006405b404789d6011a66fc35119bd2d1e16c8b46a37f0c8c9904cf985b233e2475c35d11d5172e10b85ca87df0ef41f74c2d8bd630b22c2c5210b09060e0c191bea7db167499953eb859e0b3437081fb06dd45f6113917ca22308ac857504da0761292033c14500cd0bc61e39110858b0bc416182c520994fa69bb8340a6eb1c0c9ba53e7815647b29f2c59b22054f8e110932aa687082c13c50ef84424d0a23ac17d069e0864277866d0e0243bc42e88530fd607dc40b847516591b2e06c80a08d431c042c086988d3f1a84365869ea7c30eec2918029057e312c8bd53df86160c1c2ba8560a7bb195432b86faa7b72a644c584d115254f66232845f1eb14f5e3198540a2af1c0c8ab83609c8314ec72053d5899e134c56253d38436086446252b18e124ac29e8d3d11ac60ef47bd53d187760ee46b753cf843e1d6c49753cd8a460e229e5c24505163b229e4c3bd1e714f1e6a983b91ab94f161dd83bf1e9540e63179038a787107421553c19dc6128c32f53bf8dd61b0a775c3bf1dd54ed63898711050d44761a6817f22394dbe31b82d2a6d31d840d5536786722baa9b0c6370cb54b5611592d4a69b00a463e531b8cd2199c40950c1885e11e40f490c09f133de422e8f88a62f1ba4361484390863c6238fc71f00c54b7e10f932aa07310bc8d74d95a07249f26c1cd791b060ee46ca52d5867642ba946d1d30dbe2baa940c6e12245436e19190daa4f70ef47d1525f860e0c240fc86df06dd494e8af90aea49302ac8984c07865e301a845c2232116074a920c70323d948fe19d84b2a30b46149ab523981524692914c095230d489e10486fa997332e46fb52258c6e0b3a911c18b060d111627684eb088947de12f8eaaa3cf14040244c7d98fa018a8f2c6e90dbe19728cac4ad179945ee29d9316a2e7204439787a69d6b3ad47e28e8108be3f828a5c65b22431ba436041f3864207ca888c4e5080544360888607244910c609d843108f143be19191f6a0ef080c0fd81d69ff33f8c22f8e829fb73d9c1df8d5a8a1b3f6c7df845d1fd900662868019046d3e9e22d84571a353c961de8fa68d8f02fc3634e859d0a3c941588ff89e43088c8ea4ef984464922770c6570e2d392633b84529c071bec25e8b9089f313e41e94cf38e16128c3304085810a0f92673c5670ad21bea66bd2e724710d2e292834a99a3468c47a8111122127c638586609267137c096491f923e24cc16d82d713e1332e2f5845299931bc437186609937185430b8514962f326c7f74a238e262c5a499c91105aa24ca4ecc70f2501247e4ec891f05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x92c18086d70425450e0ca84c6854b144c15245738ae60852243c487094d44be1808340a1db0c0410950e3890e0542709c6a90d6608526e1c3bf1b8534466fe8d11077e384a863ca1d05b229a2743cdeb1d0e3792819d0331ad51236027848ca17f3cbc7c8864d1f293f5e11181d29dd700b462c4d858c9a3dfa6bec28d15f60efc62b4d399f1e119472c4d35a1c6046a653cfd7194e35f41dc8d849a6734cc69c8eeb1a6934e61dc83bb1a71305660a8f34a13b4d7c32d4f7382ce05a41094f21a7a23c847b94df79c124b1c6fb5091a662377a14ac64d0a360a5203cc079014141e62948c3291372c2c24f8ca49133226444d4e5d9cba37aa73cce790b2940de0ac8e7ea067056472c4c15982a3e6a80dc70b0d81405637486df0cb529ae80a8a6b12f94056196832b13193e0e7c1832d065626627c1ca73066e25fa44dd31911353c867c083bf1ac93afe11190349d0f0efc6814e79a6be0e4a468c6ad0df5227644e833711a139d637d851494d70cdc5354e69890a0eba62cc51d18b139763268dee9c071c4433c858d26be08542d490e099cf460410940d781e20082069c0d701a6084a66bc22503160752661d0130d7d32f616c8a20996b081c0ff81d4995f17c41504cab84b22fb264dc57307c912fe25f922699074dcc2634505845e110a256c9db0d9a4a92221c51f0aba0dd425685db102a14143ef87f3088531be0c9802098d73bec0718e4c98c7064c0c78020988b197431882a0891b12348c94c3f8676021c94e4c3983fa450a612c637093e27c2059c0b9016610aa610c22509e1083e269820e8d3f1804269869e983f02dc13c4c159cba3e0c6b88c150e721f3c0248f7d18363e4a60ac045077a305260dc3c720c5305e28d901a982b05640138062982312ac22a4c0f8a4643b2605c2b118892ffe234873320f24f325fcc01f025105262499091029204a25faca2b05be24ea5f5c635093a19725eacbd517d639e42318e6497d7115c22c8e6e97ab39a47434bc18cf20cec3614bbb8106084a5d2c22703160ce40e94b958a4a49bc22085e70bd217342ca4b918c6a126433044d193de0cec4f2400f801e13425bdc00f1935173600785cc96e7003c9ee4a8d801e2a325b2c00f19552d460078cd69697003c6734b3f801e380a59cc00f17212c3e0078f209613003c60b4b01801e2cfa570c00f18c521a600793b0904f003c73a4823801e2dca410c00f2639203e00792e68ebb003c9be46fb801e4dea379c00f26c91b9600793808cc7003c5dd464b801e198a2f8c00f0be113ce00791ce89e3003c8ea44e9801e475a25ac00f22dd101e00788688787003c4104393801e4052156c00f104d01660078058842b003c37d4213801e0852107c6ff247905be111816e8413003c26883b0840317b4819419f8a761dda09cc5230eb9003e570800f055a1b9437983930cb6192c65e8a12801f0e4c09c8ae10412003c2748b7b0402083c570816b0272082425a8213001e13a4954819f07ea31aa0cfc19f027205641e1802700c61cc480e927f057e1cd43a882ad001e13a427880e50226101c0cc851909ce1adc5a58c0e896b13cc1db9063094631ba203c0e502b2067c1e18027096a0ab400784e90dca080427880630e621cd439c901d0ea2209493f81130aa20b740cc84e70d760dbc498421382722b84104800f09d20fd458042098402083c0b5819f096a4aa4279802f0a3a08245848b0f08be128c25283b7080d08260178201041e05ac25a84f307860efc10484a50c8a427441187370f9a018c4278159101d0826109820f040208246128cb50a024b4a57cc5610a1242021cdc5db07352006288861e880f19148cc838887e3147460542ad90022be461f82ad182a0ae409c42ad900213c427982ad17ea4a946108af9187e176c1bb800f09d20e4c25a851b080e2d4409c908108c22ce45b28bd504622e5461c83f1183e1d7c2b28c1b0eee1f145ec4b9590022be461f84b509e213cc1568bf5254a30842ed8377001e13a41cd87c517862dee1fa8c1a96cb0bec11b8343002a09ec1274b51900213c427982ad17ea4a946108af9187e1d7c60d845d001e13a435e8c39080e0e4c25a85db06ee420459c8bc30f8a0e6c5ea82fb046e005400b9290880f2be44008c3f055a2fd4203800f09d21af461c8509072612d427884f3254a30842ed8377027214bc60d90270f8a0e6c5ea82fb206e2c8e00f8254880f2be437986e50cb60e4c40084f109e60ab45fa92a51842003c2748213041e080410481390a5214bc61c8c1b080e06640e88b3908e6054c2528c24880f12d440084f109e60ab45fa92a518422be461f85db06ee409c3e2839b080e2f5257cc801055a2d2c5fa4af18542005c84f42ad95e20ab409c4af190023054578839310020ac461f800f09d241f432284b510022be4304875f18352bc64008ae116f5222e00991a69113222416a888a90032f0409c82a9056e2b841c984f309e2200460892a50ebe431c6418af11645200609c82a905662002578c501109d20062968393100219145a584b50ebe2ffc3048af0969714b4379820f05a617b44b7c2a1002e08da400c00f09d241f430f85ed17f11d761588ebe8ddb40fc3f78b6482db409c3e2817501c617746228523204e05b43e582df2475191e16b8a208c4f069440044f5805e046c83c83848887) (ReplayFast.packedGroup 6 0x2ac87d54798b023dc2a3bd44524dd15c613a8570a8eb160450a5473866651cc5a145c58b021712a39c6d30d4151c619985810d4241cc2e2546f81f20c32a36c71515d551ae51d82a2862b2654537831514ad4cae995836724cf499c564431793ca0c5c50a54698f261d62739c3291565399e7338e7308ae39ea69ccd391eed51162899444a8cf41ac13c546586060d0aa31c7011565518635686a3263945861019160a8bf07240df8212a8bb071c0de8212a8b70d6451d91b4a7ef1bc49fb4fbd854616cc4114a3b81ea28ea1d2c3a520252f5602c81289187230c5ea84671f79516637a86e70cb5515e2928b4b0d46165264dc6a50cee326c2014b398bee476a25fc4bf167150b680585ed27eb03e407a942d053d33d6385865a970733d45c193f4927324e44fb8109131150c63879430a8ab1884a29c5b30df515ce2b78572a8a304240b0529585ce4a525c1ccf5170611947fb51598da64562a27c70b21394c761ac931c9c0f381c0d18e7aa89b42b475a416d88d205b2a25c6cd06893f8622b8fe0a88f06947bc46598e161962a22c50b0b294ffe37486eb0a814fd67e784671f8d46fe10b810b09a646fa9f7c0e3052145860fd81d282db0ac40b6510d86564582235c4d308d51ed626687b48437086c8864e498ce63922410c22310414bfe10693f497ff00bc5ff528d88ca4fba916c70527fd44960a3912497831c3c5e04c41828248b233dc04f1881019633d8064a33b0bec285850925fe09523cec58d0b0e1452023c79d008d11d60558474a30b08648c24291845e0a4288ec21723394436275911c95d30cd4886460f88c22ba2281c3510c1d10ee281843a99db0cb46764ad1843e2b4206fc35101bd2d1e18d8b46a4530ce49464c91865648a21c2c02f19220e127dfcfbf1f8a119c733432fa88a511c194832f12cd512651282d0a60b24ac084897ca5b74c144c24fbd88b64b6c7de544793de0cd44c05445934629fc1938a148bef17dc86889daa18f464c1694fe785ca29c24a2c2e305c2251249ec2e1127928b686382d514591e864878951124e1e844a946478c8e3f9c48782d512393f9e16d82e113ad289e49b8a2705ae27d248cd20305aa0b8448c4a3b81f2084a0c9c01f032628ea7dbcf331a9e0efc79448d79566295c18b8a6e872328044eb89ad0722283212bc8d71531020e041825691873f9c4618fb717a92ce62748b38a88718d44f8544199f21eea7e0cfc1042919669af86590d460852610c34918420d0aa18c67704294fa637586c48b1f4fa41a445898b12163ca18543fa3e250f62288d8ea8772dec9be54399ac63ca40ac8e54a86f080c0448a2492d750544b0832d12d550d62288eb48ba316342c385d126be427435185cc831f0c340c78caf061150ce3418a9aa8632e5484e542f85422efa30cc6fb0c310e9631e83a4a85b0d5c1094857808a215aa15cdc104b63742875c50721d550a666d8212a6831484231868f2681509e2ba82509d5301140218ea8a84b34c412e8d02a8473d146e9825d1d9d39061b98e409cd3003c73482129b87405477186f299fb097c12d8dc51b8633f2a10cf7d1ae20efc7cd4dc584be096c6e2541fa83e097c12c8ed8a83f3cd412e8ecca83b341c699825d194d506e697825d1abd50666838ca704be3c82a0bc1450c8503a60748236a57b0944127850f25791c3638686c0a82b0c941988333130d1e863d0891ca82708744504b33901e2ccaa08d19305a1336e0418cdaa81f0564234940d88ce35e2a05c1591b3211946bf540985ae28faa03c2df05ca275aa02c4890429500e0ff820d02d550060418254a7ff1bfc56553fd9d6a25024bac2e305aa25d29fdc98512c20b644b6465d8de21b8c32e53f78dd24fda876d0ed160119669af8658a7f32d2c2ca53d18aea4f429fbc57923254fd607a8cae9b1f1a0c6c753f38a6e14d474d4b918e262e429eec5930b16464a9e8c30304a14ec63ae90ac91af294451588d713f133461278251002a142411b4943a34633444a14df1a2ce06e46f84e0d9c12193470653818df6420a4b4c09512d14d863899360a6fb003c1d9537b803e03029b2c6fb0c3e141c32153318a0e459a582cb05046e004c00b92b707612c16283850b160a0ec2913c22503a91aae3559226a63b464c10a4e018936413a6f8c5070411341e6f88d07077e380298cc51121594b9e6c88fc3077e3fba96ec70b0dc937c66f88dfb077a3412247c779091d4b6e2328bd491872f542348fe6916f07f410292da81ff03fc010464793de191c498488f9186223c16d88b68ad315a433e85149f8331cc31e85149d6f243c16f89d6997b32f453e48ab91720b7446248a99f8a3cfc7898fc1052a3ada443c8ab110e0b6c45452d389523b8c25143a5874a15024eac9d500c52fd65fa8a9691af1e8454b48bf91b222b446b88b70f4222fa963c01922fd4b0e3268d94a06f049c11586629a1740dc6c849f393e6342a957ce891cda0efc69252a989461c2c77152a589061282948cdff0c9a37ea91ec45f08d2381291dc75d1b6713a48564dab9b5236cc22e8daaa44f1ad410a51d7a3ae11942338f46a3af3d042348f6aa3ab118c72651cf88d2119c7df51a796f60ec268ecd1d1cd6348c1dd8e709a3b469c1df83b91a39469e68d83bd1cc146661a083490d6632bc9bb51938c7e18ec28a516f86b6)) (q (ReplayFast.packedGroup 6 0x41fca4383af266a14c423e909f0a09301e2dd94ab266a16eca5494a32956051c0a992d920524d0486f8f431c8a354474c8f471dea14648eb80270a9e09148364a1d828e0ff40b890c324960a14210842700664aac1418437143a53241d7909f08fa230c7c14a1d850a4e9403e8283143a0d247904a1d850a108421384370116521c1d7847d21d6130c4618ab314de26546038aaa8a0b230c50e8e991e823cec79e85051e8d492e142814707fa05c495593a500fa109c94c82830b76492c9edc283084e273a8baca9914a2299c9899174a497528ca52944b27b530f6a63830d148d30ae146924b17a630d46158c3d0abe0eaaa60ca3f142627bc16e89d69e1722bc46282e311c1397e50989eb05ba274271ace5f056e0aac71a4e5f9cbe0aa47854209882e08225d3cba70d0622eaa4ec02f005234629e4d32d197b003c10982090172008251fccbd05aa0b8c51f4a2d8dae42d24e7ca2d139d2eee03f8bba939f284c4e782dd13d13ff67fe8c95802e32529e3d0e521d94f1604f809b0dad4ca6689825d1a754a6686584a0a42f059c901c80f2335469e07888229fb737946dc8deb1022340a444c889110d2fde9a1936e95c74f249e293c6943b3f6c92b83ab1ac20efc7b743ab88c61a3c1d541ff8946469c24b4147943a07fca608711244a4dbc31b81470cb653343a641ffa98207fca6745d1803a030451d41ffa982174414185cf143a4b6484f921d0026109c48c929903fe0d0c1ab920283ff195435d94d70c96081c0ff9216943b530450e86370e2252749124a1d8ba61744a60827f050628742e794d519ca185c90e82370026005400b8ce52016185438886450b76109c2108c9b12321b1494c84e509be19545b984a308a6192c106828d17ee125c99483b1120e14c45cd860915c5480ea6085cf24054a6694c8d77291718cca4554d5a9821744141827f143a1c44213842112325354a2c8dc328315356a6085d10b9e4874a6a92038e2216a250ec71121024b6428385091dc615842139483123224aea648f209233480c48c892b05ae2872a66c2ff0b9e1b92a4ec65b26de051c3a6908f28f717b49bc508f8b4e192a0c9c08706862efca178193003a527451d45d18ba25304322947b04fe0a0ca6085bb211e169ca6792d929ae31d2847d4c10e2216eca6d8c75299a0ab61a4834303161c442968655213e0ab400a8253211e1882a6dc71121024b64a668542a9b342b44d854d78d4e2dca2e8d4c10c8a16eca3d94d70b4e174467292d90c2e31d411b865516e600541c993d70746326aa6bc5cf29821914a3d8711084e16a49e0547ba8f60a322d4c6fb26f1169e2d385a9258d339680a870c97ef241457d8d7d18ae2fdc02184f70a6e0afc67254d5a9620d5c0ff820706aa4c2ca69c1d707fa074aa58c28d120a315c6be94b0a8f7241457a947b185d0e8e1d183a90945534614285bb12523162a67c7110cbe533621392d2a1d343a47b886931ed152661829498a99739543048e5aa99334cc12d8ca6a7bf01e49ef930aa98f16ec97954a7a94e52fe83f825f2121529e62c825f2955529646492f32956096ca5452f39e663ca46a783bf29494756a5094a6927b021c20148c9a97e41fa05ec14d0179161646492f3127a284a1d5c585106902f605e83aa9a23475c72291d51ca523ae04a88eb12da23b416f898494d33a1c67e8d109193232453454c1a9820a0ca5754c58a0e420262ccc591bbd530621394c5095252829e4cf4327923542a5fd4bf1e52096c76754bfa97e096ca608d4ea98b109c25494a6a9870ac477a5341a4ae4d047b78c4d1d49529e2dd94a6a9830efc79954bf9dae0efc6975437841650daa58c81115f531666808dd3005236dc29b8ddf18b2374a3cec8d10d462dec3ce54a39e823d9c6ad94a31d3d52bea5894bf295e24c2a5fc2e505c229f2a5ed029297719e41a054b983b6487400454b79bca3b7412e8f7ca96b432c25254b3806e4b22719c2af057238caa58ca1313de0b9c48754af85c6254249bc93705ca2a12a56cf9b1efa35c44088eb0a9533b5c76794a91d1952ae7b68f451d4652a692b8c4ca94f3d846ac8e9d29463cfaa52cf331a9e3ca474b94a380523132825d1d71c8526d610c88908b0b412c2c24923936a3d6a189c313126e0c8449154a19ec235641df8f3ea93f1d74226549d88260302a4dd05310b952662ba8684a92f329c683825f2605525651d82a0a92745bc1a054918d4e4d969b282148e2b08ac38a836e96db07fc1068172880f00c403d8b6d0dae101aa47c36b26bb4f4410a50a783fa429a028c3a700a13bb62db86c7017e4d7225fc4bf042538267048f9104b23bb21d6d0cb075a2eb429f82d290231474408548da512317662e877e8cf70b3c33d82cc9023140440854858b6e5212a45c63507655226167848d059931d66ac8f611e7e0efc74e8f611bb631d479f5487850a10dc21083b0a90b02fc13c548388420eb2494c8cf012a262a212c3c9084a0ed2189c32d062624a2a40c21516f6190aa3fc1fb215d51f68c982cea857108c06d820880bf00a402f541f8a3a14847b65257805200bc68b4e2b9c9e3d0c7b781391df9184e7288e2b04ba36921e6d41f28563782069d257079a03bc07680d32335183612f89f289f7184c27d860c836b160438081b48b8b1ef441985c4a8f714dc30450fb965a) (ReplayFast.packedGroup 6 0x2e5485a909d202a04fc289856d285d064e0c78147010a15841ab936b0326169ca6b833d0c9619e4866863107fa09fc15680850e22169c0a38561093e1274212936b050a4194210949f1b8612d459183919a3a0adc1c844b5925230f454442ad86ae05a48b38037177a188c2848b0901de43941874193810a1c440c781470ac2127c24e8357084a4dac3228153050a0a0c13f8349055a0664111818b0cb645fc80a86312876064c25a8403039e13840b5949f25fe24f43a9cd1d0ea62b5615b8b22927b16ec41fca891a3e388461e80250086018c39c882509ee173e9a590d91cee117473544b58446420401981cb01362b520c7c357010a063c25a85898b0e380a25ac18f010a0d5c3888588831f051c0428561031e169c67286550c95063e042814706ae1c449b5818f0316173c2d484b5202a0c2c97f86232169063e0428711028e0d5c9b5828504fe173c9d684e70b5240540c792ab12791d4e6838ca71a3a2c8c015851f0c1e2ccc00287510ea61f2c41f8bc324023c42599cd1f21b211a44308fa2964741a47ec8fab077a3f3a534c285011610dc21083af125645d446745758aea0c145918ae0884b174c2124505a6e61322212c0850e22051c9b5828304fe15842828425243a00dc8b3816902ce516432d90150a12142c5848623278e08141878bbf068215de0e790cc884b051c04285610a0a127444d827f05061c44a018425216a04fc2e793b10aee196c4d8848d15c62a222bbd4d7055910960a39403010a1584282889b0e22173c2128ae30aee535c455c4211b8515de14183490a0910960a3808511361094a684561994a05c2282c5bb084a4bcc0a3808511360a0c282921d19ca52fc9a445058b761094a5392f2884b10940428711028e0a142dd921d17d6516432d865f0c66127c0b481672906480c5998ae328da4bcc6729348884b051c2b08283006602143888425213e196c1a483fd2199109614292ab0b765292042c085254622aa042c505010a2d6c0a388ab023e04845348bdd04fe459c90e85070a162db45de90cd205206e4377867727a242ec21281670446109c9e444258446416c0b984251b5647bc2bb941c97bb22ac0a3850516da088c0428a69067a459c28581cf243a40a433b90bb0b7609fc6688c2b219a109c2108df1265a31d25b6c505010a22ac53494b90a0a13940424a69839a072c96c8008919313940ea4561a78a42d2042cedd2546051c2828edd18fa0edc1118283010a06e40e5834306ae09fc8b385070a1615849be85d50b9e232425090069193190c9ae941c8ac33b7404281470a0a047c09082830372459c284850704fe0d0c1ab81cb18fa0edc1118145197a4f1ca0e4085828e141476e8c7d076e15848b38507119212840a38edd0a0a31f42b091670a0e23240b3850904fe048408f822314d22db40dd818d230202f4042840294d30d5c6be8cd119fa32ac5344b6d876e40d465e90e5125523261db822316da421482d937d292d158646482830a0a051c76e861d0242047c63e83b7044607340db827f2102141c284850b0ac2316494c8167076e29c44958cbd240e0a346be8ce104b62f8c22b8bdc98b30edc1118b6d2606416c9be94c891930a0c0a385051dba31f41118ae32942059c4648c59039e06e41a1835709e2003c84d80810805316663e88c92122316483f48c998fa14140a38edd023e1c6c13f90810a1215844644edd9dba31f272fc8c314e329c472f82e305aa28d276ec1470a0a088c0b883b72806430c61c9035094131f62e9842718fa051c2828283139e4a648034c7d828e18740a9842715163dc47a38f6f1d4a358428c8029008631f26d5c223200e10944e748ab828e14141118171218622aa61ecc3d1b5529c672f8a1f05b229c261ed23d267237fa455cc39280640d421384a0884b4cbc5b683c9001e109244cc0b71ee514162e985048e1b0814108943a8a0b1c3421083b71156141414194c08f6b02549fd45059dba1c34a5087b50b9e2b8c2828283076e051c21083ad04fe3b7c61e84031132021c8618341160a4dda76fc35706813b76386907f0e1a14148488c598b76097c9794c3da54a1aaa603cc3d13f128761288087049e144c00f8a9a8e1b0a0c50e87b5028e164421389cf2196448c31d870d068244946038899094205c261eca9705c6299a603c4a1177a05c2386c6e90b22460c3864a1d8a0a0a142dd8a1d084e24a244cd21d180d1ed62e988988d2f1ed434b496b94d631647ed4899884e108444c48aba1960eb42508d76913330f476e82830a0a0a141a48edf1156226404a896a91573c841d69097115602544c082dd12e13b7e1978e869dbb1414142828314d624a41a48fda98b352b4a12825d1dbe3b744088e8e987b16ec2828a1d0506109c1a492f314d6097c83f4a1da1223162282c5d307fa1414141921d143a301ea5e8008943b051c2828285006201e48cd80770506109c8628349143a3dcc1ab8c07261652c2603c28d0dde30bc57a83bf187928762828147050a00c403c82830692173c2ea827f084e431464a8b6d23aa287469091230dd20c344114a1d8692273c018807926064c2c9ef84b50c4514161fe814702e2109c94c8a1d0a0a4f6c14292ab0506301ca648f2125b252f2603c427298a521a282c285028e4e9403e8421084e00cc9558171086e32542dd8c0715c6))) (q (q (ReplayFast.packedGroup 6 0x284a37cc129240a33f2286c50d0df12766380913a920f0ce48b5486386aa50c241fc703229d208e19d89d8858b0d3c1624047805e011a11dc2b10475204610c90f88d03503ca05444388b2110a1bec52506f916a60cb943288eb0d5481b42af87fe0aba15cc5a913290abe1fb83fb05720abc11590af288a0dbc36f86e10936107c1e283eb222e218c23a457584b23b5223ac22b215e51141b786df0dc209ec2bd852920f2459c2ca912307de076c86188c30d0222fc2ba8965140a478423a457597f20cc441f42b987f60abc24d83c507d620442c98b33169a0ae42a09013254608dc8618017098e113c4618a0685730a1c5999123169a31042ba8269254608dc2a090c3002e404c263844f118629c415c8ab913290ae66e18f6b05723932408cdab254630e22bad0bd201220822b8d48d1e510c6e2b88574855f0fdc18d89071ce614a41fd857b04f639741ff82af1e5e376c12c8ed2855f0edc11b9167002e208c4548811055e284c3268e08904710944118eb527fa383c1728a0b217d20467b28ff11b26204476149078a5208dc00b801322ce0fec18d890706f214448568eb514de281c4a28a029ce70fec5e492a303b539768ae8bc11865395e41584fa9c6b1b3433b91a90359168e2d1850b216526f62cd89bc9c1f26844e38acd15921c042ce88e116de30a255ccd8b0352069c6d24a599bc63cdc12c8eda9383270452c8ab917b62ad23f4cf390fd23a626d5cdab050d380e72e8dd090470d545a68bc10e1e208a505c965066e282a6fcc09512cd37c69a182d29b8735b47bc8ead291a3e5a526c57104291b2619283190666293218dd2a307ee0c6a1f7c2a128de0a7a1d2c52912dd0c6e6e183fb094a0c6c50983ff0d9211bc4b383c5121e0fbc19b8a150b260e921f7cd0d1b1650e472e8159293a025472b83ef1cb51b260ed8b5b013e41dc1138aeb288a075c3708187031a46042299314863709ec2948237210200540ed90cb23920c6c1d2c3550b162d3438783a4863714a411b8017288a165415086c906362fe26e1c4a507f6241e865841f1226241c6888a06920f244c2bd85292102076c48383311b15241e48383252096227a483c907130a4b147294dab8a5241e485c82789b17390c79881a51ba136161988d09864a260267ec0ed092d0a76078829c8beb40047a3429d8c4617d414e4ce59b0a3dea670c6c7050d32f62b690b722b915d62ba821481f30a8414f80f9214932ae13b828698fb20643118143161d31d63268c168b5716ac4f743478dc20d1a2b4c5690619140e05485028c97192c6c54c599ac2354422e8d5698573414684845d1a252fe671a92f696cf00dc3314a039eca3cbc15c8e4a92c3258417388e893ff28ec14e46f78dee284a386c1fd0e19168e953818d16cd12fe240847f097d0a46037829088eb27fc4f189ab1416282450189650b4611d2200c51d08012fae1ab829c832b065428245898dc2162429f87c297c70ee46a14bdda7060a7a1d7cd9308ba362218dc3af06364c42157c2af05720ac478242af9c760abc72c43a5874a3f022e3c7050b8d2ebe436866326f604aa495c75d12552db6a29861e96cf42cc953851119051cbe397927e94a708140fe81d293c3105c1e4498d93c2294c8cb898c94a70cd418d8a528def4bb496d40b981721bda5a6c6e3277d16ae50885ab13592cce3709316951b37e46d4845b1be929a620f85b8931f167408b4979868e124a032c065053907160e281bb042525ae68f85cf24fe388249ec01517f124ae85d84b9280a1e72494cb4d08ba2d9a2fac5f523a5227e4cb897f113e43bc4c748ab8346383a430c65325bd0e9637583a4907f25e418e89988f3b1d7485947539ada3de41df8f968e2349e47d2450d9fd21c420dfc1bf0a191c467dc84591f9d1be67fb8fc708ba3f8a379cf891f31192e9388d7508b235fa0dfc64b08c606fa325cfe11f89158611185608be739cc53745bba53a22ec18483070be643422d5c59d220516a64d184cd133916361f593c28b131ba43788fc0884b109445d456183b6428c40c4425a53a276a1e1c35327790ebe4d1831d12f50d1e37486f10dea3f02156d3f50541063e0c78ab2837f11647da419396f614520c7ca331552295c5d78aaa828f426c85a4085828e021438882ad0b4e063c870858d0b0e4f5c84e81930f39063e1418085055a169c388818f084a051c9b5864502a616ec2b0849d093e0d1ca2c865b202a33948668a8d0c620d041fe81bf039e06641118c39287636cc3a9883e868f021415685a7028e158424f849d0caa185c90e92d928062dcc1e183930cee1a949eb842108064b441d742ad8ba6051c042818f068e0ab48bf90c1243a4b643eb42ad831e430415644b58372430a156c0850e220ab40c7814728b2158424f827f19a216240428711028e4dac0c78561055a516454684b3093e1094322815326922a2454c84b513f238d430391671efe3e746b98f850052145c43044b5810a051c2b0849f0e2251644554347810a1c440a38561093e12740c78425068e12cc2d486eb0df216ac2d6917f25721bcc49592d9096916a60428147031e0d1c25987110ac2127c24e8425055a516413f8cd114d212d42c4c8ab125512d61a3896a855b02140a387110b52064e90e9402831f0d5c0428711028e4dac0c781930b12403c9b392a30a52) (ReplayFast.packedGroup 6 0x14a46cf825d04be316c58790e728512c7e146934d163d2c3e6b9934d1efd292612a8253016e2c3a483c1cf0372072c08f80010242054c0e191670ebe141c28b85090a16292404292091ee602dc05c828725e20dac483833f054634845cf932f093e42cc32182150d0a130c1f0909b007a316c63a825d19073f449a68d9e98eb344c9a68dfe98b73ba49a68d3a973f06e408f81210ebe000404292091ee62e2e05c842a94930004042920921ce3dca2c4ca490ba61ae435e8b8b165229242b68e13173e1b1c2c48bed802608da5cfc56d2392439400d858908392e2e2db8e5d08460a1a524c42118650a5e1588296809f1214027492989ca076a24ac3a909291bbe85084028dcf12a494984a48be33ac4a468f7c8b5735cc7bf83bf1f390c6e18d8cb08a7b000414285ab0837243c10f89ee87230e446d68e06872339646f481a51f1d054629e841a809f013c0a84229a0864c1c6414211890236ca106c5f1293208520ecc373008a44aa0c8cc5b24fd02d629b824080bf32842a840018322487406c820d0452000405a820703b208440c8811f02421bbc1ab86e706b21bd41ad835502a6030c3af91672546334432d828d0a161b0421483e9173e0224010803d00be35f4524892904b2097c5f6405f939e4d2402f420d816a1b9c37781910002073c108820d06aa4b346104191816a083486b40b581b22a6c1c8921d016a0e4421482291716064482d933107652e2e1c88281016a4a6c214865f22ce150c6bb89ce816b00041c88121023e03540b38f730312051c0c68b8b22ce4a8c284840321ee02d25c5d0cf03890e460b88c75093a00041148c392186489c1fd8423171613941fa8827187208a421490c31cd21274142827d0722195ca299378872309f41149353050a0e4454c8a950b0236044fc8a890b9e347c710860723ce3f426c0c9b1151131d62148229263d31be37186eb0d8130b6a008278800330b40008002985b00041148171214e2d9a60ac65f13e2188254dc42920c528765bd83b29407010c6a749af80de4e124b5c2b5054e3c62400c9af2075000606c800080bf017c307cf2d1e6e117479445b38a564ea2058cf4127b23932000c27d01620004264d1c90a522daa000c0d5016209f4214896b0452000490e8f84800302c413e80870852418c20180d512d612744008423045205ac8619403175a000429686550cae30b426484e7285a16ca264c4c90dd6280a2d9c6bb0d4a0c2c66840018852108c06a80b1050209f44b5849d2186021c83184031002405400084e709922874228929e84373c5c7e88fcd1d760a547a24001a02a08a40b58bad027e500c3228153050a030c385901b0b66086c0008ca716462b8c6838d1d10ae0adc015860f15363ee40b68f1e95372a6c0b683bf17c52a6e93d8d7480030004544439196460e44571496b84524c7c01b8167084625ac05a8a6b06ae3342535c16700b23dcc6378b0092d708a498f8037257a0d5c331487d9b760a546e6485790fa146428f8fce90871afca5d80089003432c9b584a08b6736cc2d993b0816310a405846838a0e2002058c0b104fa0a0406a8683243a0a144128525045205ac8619403263e05147cc8c2d0c8a195c32a945716964fe418683f700321adc2988d3315124c9476e898b1b4e3434a658609288d209635c94768d0702c490e80d5050209f4058868304524d4c0b59403285a05146168229218605ac0a281530186108c5d6875f283a29ac42b8c150a322a24a5b8da71b020974698468384520a1421188248ad71a0c2b5482586820d241ab86b128a62a6c9a990c3055a163a058c4290161000671089b11a3e173c00087310e724074412896b18ea0afc4214d339a663c8259ccb39207502c673c80b101aa08a47c2d45916cd39e605880d510da08a401b91670cc6406428386f51f0a4cb254dc34106ae00dc584456ba3e20fa426440b1845205ac0a2813f025e4c7ca0190c326a609f414080d5050a3f647cc8fdb22fe40549eb875f0a5239e4289856b153610742c5832f01613f6e11482850b1e466415684230b653f66114931f050203547ec822902d6051498f940321864d4c80a901b061a0cbc4ff8bf90ebe108c5d6941d13f13f6686193530b1e0d24156870b0a26142c84e4d339a6609646834fb5a60226027c6c347092d28ee51d8f8c9f5721f47d58fcf0a3e3f327d5c5190a363f4202fcd4f1e523cdc291805e94d7291c8588a6a92fb0c94198897c80bf017c7d1c02924853e8665e8c329f33108c5d640b19e4202c27c6d4950b662faa058ca67150e26ec4c58a9301622a627c4c2b724653e1621183b09f0727bc19589669ef309e4a4292fc8e4f148c39348579f363e047bd88571add3d9e13e80869ecb1ba436f9456854b3d9c72781a51bbd086e17d82a523a102c6058821a8cff47c485082550cfe130276ecedd1529194e2a486529e2341240004ee7834a137276fc6ef0d813b764c589bb14ce16748834ec396263b0c10e88c4936b085c4da4edb84e645ba761cb1312610f0e10e83c29d6b3dec773825b1f99123e5da848e995f275c89a8a0c97d72fac65741939696064a756c4571f19048e0dc8122935302544d44e7386e20dcc7d04e0f88b63cf2704c4ed09de2a7a6e1c01926be21a26d5c49f0c3903fe8c080fe941719b495d4a03842a15049b9496192c2)) (q (ReplayFast.packedGroup 6 0x370ca2741f38e0207ca263c59320263f02221c5670b710f9629285948743010c014852100920efc29b87c5189a32249a68609203a16fc10e929724fd0bb61dd9172839b3a2c1768e6f1a4e01240e68e2685db306c740420987d21b1a0e6c5011ca501963bc8bdd227201920e0c0452442483a0dbcff71c2a0694745414b840a07f40ea404da90a01347bc41478dd62ec45d140ed8632060a06bc14b059902ee53182df143101fe03f85f51ed501fe03f8f5908ba3d0203fd00108b23cf2018d1670a1202ec95581c113ea00c48738058806302ec95591670a12274c0e0807b13ea00c403f8ff28177459c5e4875f243a27d47fe81cd036e072c0e0800901da02ec141827b01ae059c2599229101e051c01e800f05da0e8455989c104120f943018a0687cb2c8c48342099d6a193410443a19ffa07044fa81b7039602ec06b80ed02ce203c0a3800f007a459c2859229103212cc0e68bc90ebe48741d0840d1646241c7e58f7f0d2a086a1d0c2ed1ffa072c05d80d7038227d40768167101e051c01e8aeb0dbe459c2858edd2452206401881b71ee602e40a98283243a2f240e680090a2e1d7c50a83ed0856131c1db849b2542192c9a6896b14150bb67fe81c113ea06dc0e580bb01ae03b40b3880f028e003c01e803115d61b7c8b3850b1dba3dcc05c8153050648745e481cd0012145c3af89dd15c60fb421584c709364a84559864b0a1a4d3479c8ecf1e763d1c7a08f3d0a6a08c42218f4481af03b47fe81cb017609ec0e08b7f15d61b8406b429d8f420526a03940881af27d4018893d17aa48bc25284a901820e8437c40bb81da3ff40db875f13ea00c4042828701763b7444c40bba43a1d7c5e491670a163ff40768085050e0524a4281cd039600240e081b7033214244fa8031240a035c00e800f0176307c8aa86eb22fe188c14e8bb112260bb41f289dd09b5035e0768031240a48743af8bc91ffa02140a481cd039600240e089f50116008406b8bd5236a488c05182ed0a86244c48f90151762183c44791f911b227ac4f684cd0de5236650588d9143e0b5c4a048d98de6181c756488f910e223c2c086071f3d183e51391f9110e0b8444b4543801227743078ab711b247e453944db9e623cb47948ef309b63caa0a4c1c1036e27d401880771ee62f52076d21d17923ff40e681cb001207040db91670a0e1d7c4fa80310136197c2a18ff31e4e4b244e99205245e2f5407681bf128a2bac13d86e11e6e2d440a489e107653cde1e48d770a8616149f582569e4f072c01892c924453c3e0668f03a292057a16ec40d05b9311637086e90de239e2505cf291e060aac7bf49f5a49e0fe404249dda1d23cdc798868f1e691e063c0927e85bb284c4ee82dd13e9277e1ab81f9040a062c5b3479b88ca1b2601792608b1312ac45d448f891e1142176c6c905da0c8419689de860f282c8ab40af815e05c40578ca4853b062c14e8306840f403462240af83160d5c7e28f7d1f8a108400082230316534c19c82871f8a101424f8f8f093a062c1ab82eb044609a42db80bf0d8e381c9b58f7309e24df49e2813f0a0e14448318fd71752162485682ad067a3c9c0578207156502be2e789b1187a388468f91e725121dfc3be872b0f363f349438fb31e1e398c7d682a9015d3f367dd8fd108c239b27e2c49f000210ac7dcc75f01093e661fa80849f1f062c1ab822300020f9c1f683e903aa047c0908f7301723e16042842a9efb047c0908db2840f000446a82071efa12745548aaf14660a0c5378703065a4d5c3dd87f9226e108454e4f7d893e2a22103c4cb0002235400082070d0e518c2c0899504320cdc04a916523763df2103c20700023df4389936714ae2f6c8dd4f7d91aa1604537935b04424562103c311065a0ccc25989ea8247080c10390ec81df03bc0914a0394063a5a32cccc90cb13c9ea6b8bd683e716742c081f29e331aec67a40d39d2a034a33fc67f07c93c5e00f80150496307a780d027056e395e72b87ca981f11a46074e9582d23a5276fc63719e93b76000811f19293a5600092169a9b3c9c7808d4d0ebe3c648f38e9484133dfc774825b17923f420e3c1c704125172147c043057e0a3a758cd931f8a0efc7f84e79842a2dcc8c681dc91fb23f49f14e339c664be47294945928239e44a28fe69cf3284c17389ea98fb17b463e92c89ceb00240e290051dbd2c4e413822309490d9e58983669cd31b848904e138d0614b473a4e079ef21b1a661c483287528162878509231a330a35fd2d90d7d278ea338286935741ac14348ad915a26ac5028a090306278a108c2110425202e405838a9b6702e47b94dada02a1afa6d3cacd234a26826c0d0ad037d30b6102818b18590e6e7258e811cfa197c919437786ee0e6a6bec17f21f934ee88482628b5b16b485c46538ca64f8a69ac51b194317740718d3498eb087c31482e724c9316ea48861c8aab02a42ce855490c30b9c4304b9f843a016c38382e726e247b258fc2cf0bda1452526d1b914992c3e50882e1129d29ae8088f5e94931b8c9f446d78dae292203fc1670242047c111807e920f142428b816902ce054c1c08b0f023e04844838c5b00ff292400d807f104229aa483d2a302a6145c9a68d9f07022c3c483825b1ae52c3e0a98517269a2c7c0b481670002480c63a81530a2e2c7c284816902ce) (q (ReplayFast.packedGroup 6 0xffc1fb83eb16d23204656938d207e1f140248cf08f9302544c8439987321f241e28cd88f930e643e48cad081e315c2778a868f93315c62d8c810a424e6c9c78b690fbe1f2464e80d90062073262dc3990782418a62bccf1076e2c841df8c568733325c1cc83b719e20ee462bd063190130d60168c4c87332c8427784ed008a0e643ea87df18ae30d45b44c5789de13b40228399207a1f143ea87df004a4a1c6568c4d07ce3202626c521070d30d69c78c34988b13bc276804507760e6261ac3ed195930be02d87b322920572164c2c91091236612888d913ea143c2898143282d075e0c5833903ad0b7616e8a70982708849aa4c0d963235da2e2c5c526e92ad61fc83c8941305fc40849dd92824eec4ca49d184fa26fa48dc24304c124364e8891b05aa24324e8c2e105b62742238ca0908e22ad22a0d1770a822772475d31d17d5228e47588a2981706946504c0982fa0bda263c1090b79000e00184c693bb000c4ee4bff800631125eac00317a91966001865881a7000c06941c78006071a5ddc00317752f9e0018e1297cb000c62d4bdd800639e2589c00316252f4e0018cc2949b000c526431b80060c6a50ec00314392db60018b6c9763000c9b24a3b800628ea5b3c00316cd0836001820c93ff000c4ff41938006064a25fc003097d1e76001879c9257000c49541c5800607125d7c003175d2e8e00191a69737000ca6b4b958006527a0ffc00303fd2dee001948096e7000c9d84b65800651aa468c00311a12d76001945e96a3000c9fc4b4d80063d9259fc00328b915ce0018572966f000ca294b2980063f0230cc0030c311aae00186aa9633000c9be4b0980064e02580c0031ee52bee0018ebe95eb000c5ca400f8006003a576c00316f5173600185cc95cf000c5b94ae180062d9256ec003167d282e0018b0893eb000c58049f180062b824bbc00318e5209e0018826901f000c407475d80061d7237dc0030df5198e001866292bf000c81a44f3800613ca274c00309d10e4e001839280b3000c02c421580060852109c00304252566001923a919b233404a89888423000c108492f87b21b1a15cc2b923c24f545554905808a4d32481c2a91a991be623286f8916747cc6db45d180063ef400f85d0914b02544bb481d914a02544ac47b3843a453233ac67519e903e607c90d48ceb000c30b870b000227c424f849d0f6608541c994d70cf219d49eb84b3050e01345b582548f6727c424f800125f610aa3d7c349015e0d0a060c003245e03045ea41bb8006047c09081bb1b651e6e13a8fa08f030a2481d475b8006088c6734299802e0a64a2447278006515237ac0e305521e6a01ac52f006915863f18561259116f639385bd0dea3952393c5bd20c639522decd190b7a396a37cc46303991bd61e38e588d1740f490646899a32396c1fb8e550b7b390c8f38e1c87cb1be41f245a592fa27a4195896286b7108c93a40ad815a3bc412c8e16819308640b287650ece1d5c3a380c902b9058e10e875b02c50d6629b878080bb19340e640038006418c02e435792be24ba1aac159034a0012146c37500de1eca001c05d078e000a0c8c51d2395017602e819106b20d540428af5241200042de8913051a4b64a2c428d86ae0d6437a83550682244c1a18f191969017614689050086021490480c306b6482400080c3120a30bc2de8b9b00ba169439c8c090f9e49548138cee8b7b0d641aa921d28b2244a2d2c905057e0d640ac82a9120515664898001116506460c88b290ab22bec5768259242915660c88b290ab22f4c609825913ea2cda2acc28d03222ca448291e718ae2f9c12c89f516b9017e02180290a3a14dc1df805e86b7147450541918b7a021490480c3051a24142d2925d06b62c642ac802900860efc0c8435b8a3a24141ab835b144e2b7457d921104b62bb22d2c51d120a169412f8a2715f516f66748c57010a482406c825f16b916964828b1923ce30d22acc90524e63032299c0e30225149e23e92448a070d44315852684db0efc03840ad84b6097c6e3403f8a3e17740138727181e3ebc34586890f8a00fc3e34071805e11a4393403f97fe04e410b8175052e05f460585dd01c608cc234802f06e202b417c855f0eee00fc426853319bd00fe01f80710e3102b63158351026a038c119802f06e21ebc3d887ad0f46211c0fb881d15ce43fc05685330b7a156413685a4880301243e787390f8a40741df853700864a2493f840123e6140c0304b4b877e3132046c08d00a60042455c8ab034e06946f548ab91563e5a55cc02b004e00bc682484d8eda213487f494d8806107c4a64ab79f7e473c2328fec8e4f1c9c9e64a739caa0964716419f86e6067a513c04314170efc64442c985921e4246cd2b911b127b65a185810e0242aa138c59d04e127862c08a6493bb14548098b4b0d89274e06c80308a871ae42a14123840a048a4b5c9f51d29247e28e930c899f133c6be4907817e381a203c001080d18f619d8be4892b18f424a48578af6215a177c3751ce507fe94581fe858b0bbc162404788d2011a46cc355291d2346214942a91331a8c64d488f89be38d237cc52528c10c6618c91268de728544b384d3140d1a5604a910a899309f4264464b87f60d045a6460f9572362c6ee81a31c9917d61a3935f094d150e59488d10bda09d465e45018e16) (ReplayFast.packedGroup 6 0xe642918297034e2d8c5ac84199016434a1e8cb61271d0e7e14b81a707320ff41f48b6316822d2428f938f0fba40fc3e987c5204e2c941cf838b00522b7a1cfc297034e2d8c1cc845d169e2d540798bbd16761a44590847d168a0e7c595439781e62ef214bc39907a2147c14b8397005a4e441c587db0f962034869841919320fa465b441987320f4414b8397005a147c1c587cb101a434c3e2903d0fb6106465184b9198d10661cc83d1052e0e5c20c93af09c24e9c4ca842108462c3220cc02d0a3e0e2c3e5880d21a61f1481e84190aae12e63f883e9191a31145884419805a147c1c587cb101a434c3ed84eb19462aac26f8ab2872f0e5c831841918ca0a5c9d783d9274d106614b839907a213bc94387e1101a434c1cb906318e213bc2758a9d1556108426f8aaf0b022aca14bc397073212e414b84192746418c6384419852e0f441cc84190b460fd463645a388d22e4c079825f177a313a20cc3f518da00b49c88cb2852f0e641e8808b0f3a222c58a8297083231a42ed846117020fa49ce8bfd04be03c45de8c42883313bc59083e908fa319462f92870fba1f4c2d14297872e222c58a841907320f4428f802d272211a459086ab160e0fa414b8b89170a4e6c1dd8ae4960f10646438b0709ca13ac21184df11ba02544ce4b0795320eec58346ab88fa120c20b8415090a2e340e2825f189200dc355847506912c8627584ed157e137c55d439f89de13b41cf4297873211a41cb888b162a0a5c20c80f3037600dc09542978832128c14b8481038a049a20cc4ef09d62a9c26f8aa0852f12a40f381f103ea035420c82970e162a644a98c2f11c52c563ce84b907320f4428f8c71005a4e4465b8b11164200b49cd838719461f143f8903d188a3232445c79d09720e641e883970116069c4458c71005a4e4458a8cb696430efc66e4b1598e2100c3f88c8d09d62c541ec8b3115252c563f88c8d09de2cc4543488b87320f4434884b9072e13bc27581ed03ce07c4367888b162a2a1c49f8aa109c2264408581af0eca1d8c3ab87b902ba016c469828106ca29b258ac39907a212e434886db0daa13ac2118421162a13844f68ac0962b2c0c586c581012a237a581c581133d222e445860109d6000424e8ac309c2425a445c4eb09da128c55d800109c24afa3cec39720c512e61cc839708c61164233879d0972418c634479d88c6418c63644b987a20e642658397011612e483181a718be1fc420144b98d1e13ac8318b8101e612e426c8807207a168a25cc037033204aa1e8c397034e0e6427784eb09da12e463d8cd311160fd4671845908ce32fc5d093a907ce142c6548ceb240e01bc1e8879d1925222e0d38cd3097231ec1cb888b19260f9c6548b0307ea338a581c06f034e0e6427784eb04aa0f445d087e100721fcc1c6843d0a164e5a445c1a719d612e463d888b07ce32a2445c1a709de13ac276806f07a21e763ee87d3241e2c6a12ac06f09de13ac9c482548973069c66983990a460e5c0d384b919261e7465f847d0fe232a43ed8c8108c62e848598ce3254e144425184bb02d22c623f8c47d081e38223cec1a70732148c22e87db087a32a43f983e90f96046467144b9834e33ac01683990a460e5c0d384eb0772316c9cd87f108c632a465f8ce3096e2a4a1cbc1a7073213b41cb879d078e0f1462f8fab18ee12e457f479d834e334c66683970732147c2768c6d0782322c58692c3184d0e5e1cb879c8b23315c62643978b220edc1cc8523273600b40d383971952324c62d846307d2338a1cbc523273600b462687c50f9640f44068397190a0fa49c98c8c8f3b164401683b7034e323c6758b15189a415c622475d883e2a722c8c3b70732148c9cd83c50b220e649d183e9193d16461cc8523273600b40d393cd0f96334c64f880d21a6155e1f48cc6834f0e640d383f70b22155a2f7c4bb0421164629183b70af613bc1f5842707f610a420f8b212736328c2318a9c8aaf31b40d3839909da0f1463b8c5f15fe146c25cd2c318310a5e3ae879d217611fc25c8214834f0fdc2c88b0307320fac2ab83ff1682069c5c083fb18e24e343f087dd0fe61f4c14b8c6908b210f22d1c5a311150a5e14b8c5f0bde222e1cb8c768bdf0a5c62f85a395fe0ef463b45919606155c1f583990a462cbc3ed939b08ba118c1fd8b69196e2cc46468297a40e11f414b85110bde0ecc2d18591111619d42504b3187762c42597c1a707fe4a8c5924b038aae0fdc1ff839907f631b429193a30fb62d522abc3eb07320ffc5a483f718ca069c5c4855707f6328a2abc1190f8a40f42ab8c85188a2c0a2abcc7308c604643e287ef087a32643438c9f052f481c23e8511290651120d3c3f707d60ffc1cc84eb034e0a5c632846919110a5e1cc83ff07d60fdc64d851b034e32046568c9b0a36069c6408c9684ab13ac9c541a789de13ac5a08b4908d20fec8138b590f8a1f2c0ba903f101a0f5c1e883cf09ae2cbc0348557034e095459d82eb05f60a5c5984c9b96be32d42758c9b18ca32261fd9027194632243e54cb588d232b623383fb18e1326e64b85230fb5325e27583fb271a4e846384c89834a4e7a640c4690fb531ce275811908c64cea3edd38d0fb62f6262dc3b9279a315e82b839696d3118c2348b9696431b6c27781e703ea1b3c469903115450e66590839919ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c4bd8421133e0c844f641f5825a137c2658101052e069c2fd86d509de07b40f386cf03ea06bc3b4885d0d362a9c211809511c507d609684df063e0cdc532412d825a13ac277841f154104b6275812d129613bc550810103ce07c40fa8a93084630bc46e412d89d613bc55084ed1576069c8ff85fb0db61b643678c03158604b424d8a93084245c4560412d89d613b455d81a723fe006414b9017201a327c6598c05271a40941cc401987d204040d384ef09d60ca41bd8aa1003228bc16d83a7086624fc20c8635245e049c1d88b8f031a2f5c096870b01e62b72219c3a706f6000421583d187160e0404243a785b60dec27784eb15420f841948297074e10a446983d121361f221e8c4ef06f60b6c1e28019145e24fc50082d7184d0b6e1bd84ef003228bc194810107160e0416d83df07910b6e1bd84ef003228bc1f5832907160e0421982db095200047c242db89de019c49f82db186e30741e88c3085b713bc16d8a6d05020a0c215443399a6322c1e88ccc883313bc55281a70bf6079c367929687bf069c2fd84ef03ce1b3c24d8499127e4a5c55240198652006481d437b834e0dec1ec91fe86f70f6420783e9065204041c584eb03ce07c40fa841f0846108454988dd15820dec24b8145185e252a1bdc4eb15262aac1c086351586152465d92ea865313ac2768e0907b22aea00cc3e9034e4034439837b09d613b400c832923e210f420c8a8e8653069c27791ff07b22a1a00cc37b034e4034439848f086617b485991ff083e11141f5814f21920a2408085fb0daa13bc0f681e70d9e4e9c500842907be234c24a8a23003229b4553832915d24d5c1cf87bb02421e7c49f82e1057512562778a01034e17ec36c81e70c3a2a9431e8a6d05c64992222c6d909de079c0f886cf0932126c552893f274e3ea4500443389d613b4222437b8866069c1c5838107d221cc2f6900d091e004c24a86370972188433c870b25ba15cc1bd83eb194d12e60d3852519d60efc58d4495876e470c341852516a6329a247c8730bda1f8c2b092c9067a02bc30e4433834e0fa4439900d09d613b42198445a3e210f420791db157510f627784eb154110ce0d3838b07d20a5c07891ff07b20f84219843d200609741008aef077e2fa221ec1a7201a17b485986412246049a219c1a7201a17b4859814f0bee0edc1098433024e05a41d6848e8867069c21980130bee40342f690b3029e084c8ff84ef2136070c8fa917d127e29b44698a0100b60b8457b443398fa1f8a20cc40f23b50f8e2f5843287a30a5c1c5802d077216421c5c38b07a20edc83143d198ee10f4632838b07a22bfc3be83b7077a317c2078bb924fe0af458283e318310f463f9843d18ca31b41e88c7107162bfc0d383bd18be1fc46348419243a2e0221ec29707a231c421e8c7b18da0e2c0d384ef250e1f843f9909f243a2bfc00b8b81077a106462f852718d110f663683d118e20a5c0d3852507d631949c687e10ba6203421e843f969a42e45739230887b069c27586870d7213640d48c428833116c21f43e3857e2ff21e8c3d107f631ea1e8c29707d231dc5dc851909de319494387df0aba0dd41178537102a175c0d3825f198a310a1c5c3e3083e0a5c1c5875f07c60f4420c8b81034e17ec36c84ef09d6079c0fa86cf1542063421e88d309c2076c77c81d5062224fc1138a6d26ae1efc3a480cf02b231b493b93aa887b0e2c3af84ef1702000449f8aff02b2306220ccb8109de107c4c881a7034606942778c7118861aec55383fb084e10a45868c7a87a30f441f1c4ed15220f8c3af838b1702262c544811113f10f8e9ca875f034e13bc27583e315262a1c9dc818d081e0ea41be840287c70e2c5d481a709de13ac5498a872772063477c81d503fa14b41ebc3e30b5e143c24a841d1f1a12a425e8ae687a3107c704439f89de262c20f8990873317940758444871748740d34297834e0a5c90e8b24852f2d7c1c58b5907322d141cf8b4108ca0a5a1cfc4ef15be0fdc1f3928516c62d243ea87df271d0e665aa838b16b2069c1e2839908b611945a78b410bd611f4843915a87332b7c5aa83c50732418c5a04399877e2a221c5c38b07ea2d021c5cb5f07f60fa45b18b49271e40fc3e2804915bd0a5e1dc8c5714f1069e1c581a7052e418c1e38b5487170fe40d3c29707320e7c34881a707162d04638846700622e021c5c1a70d220e7c14b839908c62da40188b58834f0f44348839f09aa00a425c8031073e13541e8802909721a440d3839909d610641c585a3207e1fbc21e83ed0aae409c6548ce30f960f5c4068bef09ae0664955438b89aa0f4401483990a461f141c54419834e0e645cb8419174113561cc81a718f60e7c638938718ca0a5c1f68b4087a32bfc1cf839907a2118c58843d18d561a441cf84d507a200c45cb43d1834e0e7c671802f07a21e7226ac1a70732135401787da89ab1aac34881a707321f4c0188b931742434c5bc84d5100e20243268b8d207e40b4905938f170a1fc45c447db88322c6a3e9c03117391a4634880d90d570a5c56f4691873e0a5c348829707321aac3e9846301b22d623e9c029073212e41e884190f3b0fb465144198a461062355c297034e03645b1469181b22d022d1c3bb188a415c60745578732148c1c587cb101a0f448698cb7194632343f88cc68973) (ReplayFast.packedGroup 6 0x4c9a068c5ed01a20f5c30b829f0c6e30521efc41525f90f5e2f6918281a3034414f85ed203e036c06a8213059610a40a7800119e6129a1c6cd791f4e35d2068c5ed0d72427c00b915f0402034435886a70a5a02144f18cab17b90aee3789122853f17b457841dd89062dea068c5ed03ba0a8c00b80d10d6217b40ee829f0d4e14ac15d86e50c3d0aee15d85ed03ba0a8c00b829f0a561ac40f9906b0b5e17441c6861f1446309411643d191ee23b417188e8857717b40ee82a3002e0f420eec2bb002e07741e8c52b084e0e320eec2fb0a561a9c1e881f503ba0f9c2bc43d18bda0cec29589aa85770cec29585ed057626ac2f682a105f614ac0fa83e727ed0aee2f682a10a561aec35886a720b21b94502931c83e714b40f941ff864a0aea0f9c09d2385077e1ff86b90d6e48740ed41d5800218e20a3c5e70a4a187c04ec617028e1a8c04e858726be173204ec70b028e1a8c04e816fa7e2085204ec1470d72185430b906b0c7202749518928828f185c30a816f0de2051c60a416fa5b2051c1dc86bb0d4e0cfc30b870b03ea1b9431a863322ce05bc3af909f0026005c922840310ce28746bb891914d62a220c6c01300363fcc917414787721a9c30a861715ce41ac96c83b90d4e2b9c32a85a70cea1aec30a8639044a0f0c0c692fb146206e4112840301aa08440a3418d87721a9c57385a70c7208940ea86150d76489c0c681df03e6195433a870b25f6427c009842903fd0f0e00a8b8687734b6490e892883ab081452986bb03a9006600c85028763006442643a78032100201fc019007d0e7e00c83c2858b00641624399803245e21c5c01920890df600c876c81bf006406f436d803247ea1a5c0190edd0d1600c877083ef00640fb432980321cb216dc0190db90b4600c8828852f006440d42558032205a0fac6b10d4e08520f9d1610d762ea20f8c22317761b5a0f6c223218607520f3c67916ad071e3858dac837b113c92c844c835f15dc73441a79f7e2adc37c8e7a834709747844193a21a07ac64841879532262c2698a88825b06f40e34019834e4b642758019025a267414b84ef1542108c04a88dc803304b414b84ef003206bc54e4019830e0fec1f480190716064c0f38b9d077e2b920c9c1a3030e137c1fd812d09de13b44cd8991073e26544d1819308422c0a0d7c4230bbd068e14b84ef0216068c49f8001035d068e14b81a3030e137c26586db0daa108c210809511c627b446f41e780320e2c14b8b89174214849cd418787a2061a0d7c09511a5061e096838b0702069c0c39113083e0f6421184030a4a2d3411491a9098208140d685eb0b5e10740d481e7091248c45a8871326160d140d741e78daa07b42768a5b2732236c55e89072342270a0d4c5250d5a162c5768514830f04b414b84ef13222a8c04a88d3000210a449f81e707d60f840c3858104ba2a9c9d381a900320e2c1c081a716fa042c3588b7117264a2c52641e789de0a5c0968991012a234c000893f03520e2c1c081a70bf61b540f686cf080606bc35c8aa7223a4e9a0d7c01907160e0414b8c470d122df412a8c508353006414b81a303522e5a0c3c019052e2e840d28ce2825b00640d3812d0842061c1fd81db035e2f2c59e41af834e061c00c83fb03b61ae4188857b025a10842fd86db0daa13ac3678ac1158a1a6442d88331685061e0968421083e0e2c1c084eb09da061c27084e5272a2aec5608ac5155606bc0f3858119d64ecc1dc847d1925079e2c08cd2835f00642c08ba0830f04b420f838b070213ac201840f07b22a4c6bb84eb025a0f642108ac1083e2a4c194840f0826104400c8ba9034e17ec36d86d90d9e06bc0c381e722e22b0a0f3c6350cae2b7424b41af89d604b421188dd083e2a4c00c86cf03aa2bec113894b14ee2f7c4008a38832700641c58381034e2e849d9844719a6149c64983b919d504b627784eb1542063400c812d07d207541138a6d1df224fc0ed831103e21b3c0c98ad11401064e2778a9d09d62a8400c8ef9127e0434500412d89d613bc550818d07160e040d384e309c20e642614019825a0064080838b0702069c2fd86d503da079c36782db0bd642cc0c982d1083e108c1be834b0806132c0f9831121ea41f4033841512561c4c0fa869b10ba217c3b487c1035e0d944c041f583da1b3c4d188e3230a29fa0f9c01907160e041a584030996069c09682db0bd642cc168841f06fa10840c9836d0d8e0e9c9db81f5134625ec4cf81f312b50e9e8068bb50c3a1274093436d825a0b6c00c838b0702069c2f590b305a2107c1be819306da4edc806812726d618721b6c12d05b600641c583810696100c25d82d1082e069c2f590b30916084c20a892b0996107c1be8421032607d44d1899f074e0db498543a78db61b544f6434b834e0b6c0c9834a86fb03cc2f584e1031a0dec201852507c60df4804900307520f5a168c193034e0b6c00c838b070213bc55382d107330d2c20142d189de2a7409686d503da079c36784e113222ba45004193834e0b6c2f590b3025a0064080838b070213bc33b904309be080c868840310e614941f186ad0b16223c1a3851505a22ca40c9937f0b5e28bc1ef8d33150d0dee57d812101710b6e00c812d07160e040d382db251e130420185e924dd0b6e096801922721b6c36a84ef0996137c27081f51322)) (q (ReplayFast.packedGroup 6 0x1243e5880d09b90926292843e8187340490e8525169a374c35c868d21722b9c84889f3116500fe061803f0ebe374a01fc0c31a0209240618de10a420dc46e0855f046200a41df803f0c2648745e290f10a6e010c513828b063a0bdc9448dc9048e17741618777233e1cc4073839f00c500fe12483bf0052030c6f0852106e2370411883cd007e2f1484f801721e2010c1358dc901c60c7494482470e3213fa18ec3bf00521484625428b98ba49fa135c0d125d2402c32282bd06b100fe0618249077e37046f083cd062211a460787c5007e372414590f0807f0ac401f42499bbe030e0618bc50ebe427c90e9423002e008c03090f1283e506c1248ed704ba3db2124c37100860efc27f901d24fe0af4805824904ba2b640718efe84930efc021822f06e23b647648a27189a038c04791008187030c3af942281870dc41c0802d04920c746af8ed91eda41fc118806d04d6184c563803705ee0af43bf90f10e6e010c2d3806301861ca2135c31d1db201b4118838120fe3db46af802d06e2303c3e287cf0f8e407439c902d21e25234021927f182e09ac38c902b018e037a18ec24904ba34bc76b80490f8a407417b806100921f1c81687c5203a0efc291802d06e243c41178a27008649fc60b80c7011e03142b042f7958e0af493f90f08493148c0168371049209746978ec90466177476b80490f8a43c429b8b4b0afa1dda124ceff0bba3b641188d5f0a4600b41c083711eda41fc878948d0a6e0924838428ba03a14dc93f8377057a1de46ec41758cda0a2c18e82f6828305d480e82bf15a6002c05a40878e2a08ac1b785e70282021a2f3cf49278a179a12bc03702e1021e04382572115179e043822b06de1c540a043dd87ba10aa0a0c22b02e6050413d8171205e417c84286e30002179c5d683b30a1e00c401b8ac71fe6111412891148bcf429c0b880011aee00e42158ff307bb0f7420e408780e6021c0b8902f243a2b1c7ca8f051f220a5475545cd8b3a02a4490914504dd021e1159111131a09ec2e6817304560dbc37186df0e2a0004101820b061a021c9e145cda0be08ac1b786df0dc2448c7a48203027e0c2c95b8b1884af08ac1b7902f0966444408f8aad1ffe095a2d6c5ed01a218822d3c72f109d0d161a2879304dd0e462c986ad0d72107c1f585a7072216bc20e81fd06dd0e461fb83ff0d72077c35b86150bce17ac2a1932d2222049c1c88d331315169e1f58ce0897b1a8c25e45a38766004c8c54427884e24e22c8c4a900e5161e50093e5142116169e989808aef3ca412c8ece8ac7187420681cc8aaf3acc8f38d7288770ad415981cc80e701cc6ac4129881e10aa061c15301ba0414094806080e73d8474e80c300e63d8c21d8557018601cc7b18bc91bb6308c26b83fb1ebd155e06180731ec60efc21dc3f71e7d030e7a880c307d63d8a061cf5101864172039c55d00e5030e7a880c31e7e01243e2901d2512097413480871da5030e1f38f5080e7155c1ba85190a6e010c117875f1e7e00a41df804925de18249a68b4b0f8a030c10e85bf203a02d4944813501521d2c21d8ddb073e00c403980610ac3037c38c443ba07e01bc943843b1659155e1ba85190a6e08bc3b987cd00921d7c79f443b8bae01141b9903d207e1c6421d920f270a03747ab846f182102c605893d91c1d14ae497842a8a0706e40e1821289fb468c09385bc89df1c1c3818ace81f703ec92644ed8ffa0a5a275cb4d0d5a1bec0d444e3937a4cca26ccaed0791135664a890b183d130680e817509fa46f217cc17d03ee1ec417c4383893a42b2030c06107060fd47224383870639441fd806087070e0c6d283fd00c10e0e2608d1680c3345c26c8e5100c236941c18e45098300b472784d5189a1f3c39c87c5203a14842608e1b018e2d2c021927f2512018c09a825d20ea51a40af44d99c9e0fac7238d170af601846d283831c8a39345bb84d51c36135e03780490f9e1cfc0d087c5207e407428e802d0a6e010c5a5877b24fe2dd4304934d0e0a031409a862b0b3a0e64667856307a9125e3cb82d08707125c831406187fe0fe47228e5100c2393c2fd8e1b0742345a030c3f91c8a393c26a8e510a4234441c187c50f9e407439c80611a2d13561df8d1680c3495c03044c18ef6386a25ec6ad042901860458e4f1c36010c944927f00c2018c10e80a9026a3c3a0ebc22703ad125e1e38e4a886717741588fae884f109c21988ee878750d44a24147826e454204fc1470b26162c04f809d289d051e272809f01af02740e3409f892e139406b809f013628940a383c322ee433406882cc8787027c04d9140828f4f748a040d7892e0f0c9ee84e5092e051c19e83c30de2433406880d7059a46d41058ba9239a1bbc13c40d7892e2d6c0a383c309ca433406880d70c823ee431f82870852161425383b30ebe35da1e1c49709ca12f416981fb078512f624b84e505a6450425cc0371751051e272814720120b4a0a3d177028e2cca24bcb5b122512560be824522a50d2e8c8834a891f2d0c199907317e1122622890cb0ef1111e2d885b522fe4b1c29285ac888b1b7c1b5830a887b0fec3614433821604444844427821604344b144218456463a104c209085510664fe858113f5104e5458a2913ee293c1458d4c880303947dd43e384464c7a1f0cee91dca118471643d78a46) (ReplayFast.packedGroup 6 0x68c6e541f1800200c40408121231602dc0b3822306de04e45638fff13ea0f343af8b5b035e18740df8a07081a28520dfc0ad1efe155c7ce4139844602dc940836e8103059c05b8339010202e609c82d2810304848c580b7067246c4000811f0242088c50580b902ce27d40dc81cb039e2d6c0d7861d0506054c21583b7265e459c3af85070a2e142428592f1215a190c1b582150d0a130c040909b007a00ac0df81f104361034324850c84372acc2c0847083e3086c9a68d9b1a5a0a546a541bf990606fc9a69328837f053412e8ee8837717945d541af816e0a0c08f8121044600042598ca5093e06fa05bc0b7037606bc65241bf9716282a0ddc0011f720a1a0d7c11f0242059c24f849d0866013420481f082e702b46f740b782e606ec0d781210446462c0df82dd1f72047c0908001050e1d7c05b84330792080c58041bf8c3a054c99790cb1516418c4e78f4f1f563d1c4828d6082e706ec0d7861d024204041118173028a4cbc82d848315160b4c8c589cf20c63dc46b08f6f1d4a0e847a34173837e0b740b9816700e505ce11183c502e506fe16e83c505ba401c53883c1010a0b74111818d1fa605cc8539007037606bc30e811f02a61c5c4ac92ff037e48640e783fb19723eac7ef88a9075e4d3402191f685bb06ec250900706f506ee0d7861d04460edc22590631f721c5c0dd84a1200e063485381731d6201cc9a2895905ba0aac53892ff1e26117478e41bb80020edc22580311f72418c090918b0446416c000842b0376115e207840288970edc08f81210002418c7dc8d770856059c25080b9017a1d6a1bdc9cf00e506be1bd81212316348489181f3035d0dee08f81210002112c22b84a11f72122c1bd842a891712848c080bd0855115e2258223031a05cc82d8073139e29c48318d77076603dc2728683037d112e22581670446047c09080011f72462c143921d016e282c73a444b84464cbc0c6875f22ce141c1bc443f955e2a749598a6e8867310441043d5962e01ca1d3cdbb1b7e36840b68db4873f34146898cff19f6193421943779b720a546e54373878e39fa1acc0e3057e13020a6cdff10fa37ea0a0c2ab028101460a680508637040455b419f845e067a149c6e90525096621d8e3281ef03dc12c419b802a066a14cc70909dd007e00f8298824707e409142f7966e1452147c22f051d000e2c5800283830dcc0e04197832e15aa161c35d26550a962348f0085271b845e9428b897e2562135c26b1d0639ac22b8e7684d74d442328ff884b3122c98c844a8477456499942318a320d620b1c05b248207bc0b140a780aa029c8f6422588ce11640d581e908f10686526831a833b12a4115931e8337007c03d8c1e831f4a544ab82e3122905be846929512220b8c4aa41399a4218ec40c411986ca443c933411791ee0b844c240c38df649ba04cc70b02dd01c60008127044a2f5200dc015003624f41494049a0c21eac24a4047826e4f3a01fc5dd00e100ae01f85d301862094061921d00c200fc2e98b4d07ee012402383eb0af6066c0c7860f0aee119408b8ecd046201b4501802b01ca038c7968ef30bd60fbc86584ac80570dc401587210e4a1c6439d87510f8a026408a805b2641045e0cd82591da2045c12c8bd102723b5a061c03f07ee011c0618577007e14a408c916700c1063e2ba8f308233030c52c8047007e066c02483eb0af60404813860f0f9e1d54399818f0232045a0cdcd2f04b2353a08cc0c314b2012401f83f7008e409c3e5880d23ae04647668ed50d263b9a08cc0430186296401f804707d6409c3e2903f005a0dc412c8ad91e5603945e685891e59045e74682591d2d030e01f83f70092011c1f5852922ce0184688802b018606940cd8091033a3d0476a8d5b1ea63dac2b290270f8a045c14482a5074e3a7a08bc52306e2018477d823b1d3d030e01f852922ce01841fb83eb0092011c2bd80c30232045c08d818f05623dbc7528c3b1ed6358409c8f54831f2fcc69e8ef71df63bf47488139877e135a08dd4c31e8d045e01f85d307ee01242949167018608dc00b80130d661aa4688857b0b1623ac2cb811724b60a8c86590c70a221f0c5d48ae30c96262413d8a68822f0c440f3833b132e045c4bf41198a521a1c8b38d11023225945d4833d0b16431c92d411980c200ac688811902363d0c7a38d351de9046e030802b18fe1b2400680e101c631ac69e8e911dfa06841d3411980c200ac688873d0e7e1d443e7811b01c631ac6a681191de9030e01f85290ba644b41fb804922ce344418883eb008e15ec0d980c3177e0a0413d836b16a2189409c8ba9174a0b3445680730ba60fdc29491671a2226fc1a98b5107d615ec0c78ee3090627045718ab30c063dbc7a38ea51ed6358426b8f54827326fc4c98999132e0d4c2ce866b0e020e62061c529046e005c00985d3225a4c1ca2290b907ee459c68882a30542432c3e18ae301861b9409c834913122f8485441398a52459c66b8ba5116e278a061c6e106d60b4c5d4834880eb14a45a6868d0d7242e4573404987f600fa023c03f07f600fc1fb804907d6011c9518060808f374c6ee8dd71b82378c81387c5207e46546ec80750aca0f5425587cb10561f3c59a909111763724023813880930fdc6e985d307f6377490e806108ca030c307807304921a1c6808dd31bbe))) (q (q (ReplayFast.packedGroup 6 0x84a205c0010502191a1edd3ed09c50f462f7845287733d9c01543a7810212a2092c125261233f425243958102027a00fc281003d072e4ef830a81a7072c06941418bba050441d43678df64de2148c37505210c9e35c8af4862b175438b429da14e2d9a11fc3db0839045e4b083d105ca045a0f8c1c317a9060609383ae82eb4b2c085810d12cd056e040858e820f0a740f840b18d5e187203ec07d2749029e058806080ab167438285c88023007443694d8800f001c04c80a6800f2acc00880a7140e001c52b801f11aa29bc02a936b14650156040822110822aa424e904e80232504503801f14de001c46b8ab311aa2abc02a8010814f2654557801f000e295c18a85df140e29bc29c87b70f561efc3b487bb0f4605f446a8221035604244a080a71566041c51982d525c2117455441078a72281c3df876902fa08840d5810926d62502057d2fb03e9029e0be8bcf02ea0a2486e8a3280ab1604877875c800f007c1438a07003e29bc19280af155e007c537870911aa01540a98a0705c20d9c3df87eb0f6e08841a6887f110219140038137014e10fc54e859b21de4c8c05593e7165a102c1ca851900de0094194927d103e40fc38c81812709029e02a801f14de281c17080af0c6e2abc384815306ce1ee43c280bf0b6e09e40539225060a0852053c243155e1c2c0538ab2800f01540038aa9020e126499f40af803e29bc02a8a0705c2001c0578325083e041e557801f14de1c2446a815306ce1efc3f58645087e2a7487793e7165a14646ca40af80aa28cc557801f14de1c240a98a0705c20d9c3dc87850f7e1da43dd87a30f6e18bc8d580af132a0424193899511aa088488685df21e502be1448a6f0e120d348e38ab3074e041c55580af1b1d041e33582550b362a74a4280af8486029e2c0826280ab2abc00f88d5128202bc4ca8a6f0e12279c4a0800711aa007c557805503d629bc11080af132a281c193910f0f7e1da424f80c5082606aa02aca6f155e250405789950e124432003c8d5000e26fc0548aaf003e29bc384910d132a281c05780111281001e5448aaf11aa007c5378709044221fc4408269140e0c9488787bb0f7e1fe43d1876900222504057936b132a177c51989e7221a0b54003805503d607bc05281ab0202041c0b8871d093a408c55491e9077208fa008c8d504420c9488787bd10661ee441e87bf0e921eec3ab8a890e1221fc44082e100b61ecc05388fd03de02942ef809302b602640818ab3002251cc2e28b430a3617fc2a285990ee9007e21984db1282035c46a84ef024e25043898aaf132a281c084806105ae28cc13d89bf0b3a02a400f907526de07ec1b7824514ae0cec8d28ab2803f281c09389951282042403082d7146609ec4df80a906a618dc55481370e261e540fb817d02fe295c555801f0fa24d849229139187e15bc5eb83d90b7113be26d8433024e25044ca8a070212018416b90cb1465137616b806089b72abc389827b26ce2d6c4df84db14ad10ce21980af14ae10cc5ad827b155e26fc26dcbdb156510ce4ca843304f626fc559923f155e235457e8a5688672abc13d89bf0b3a48e446a4335824e0cd2168c7bb0f821d5c3fc88470866447c02282d089af049c4a18060899f020485a42d18e060d349b68fa518ea18a428d92470a6a17f440f902d207a1ddc98d88030b3e0b42263c9db1185130e37d862089832e0c5918d1d08d2119c7928b23281a347225fc537032112569928679065d123e3438562866b0cd426340d7936a504a04cc09d202a035c8bf8098890702043eb40d789ca035a238c70b2295117624e9442877318b429d847a82e70204700400b801605ca1cec2e500e5002e0568b98800b00bc3aa811301ba002c002845f08d214cc39c8381073a0ee475880631b250ee622e80631a8e362429683b888bb14b422e83bf1a8e0ee46c4445d8a5a3c8c7ee83b9a8f617b492294430c3d0e7639c8755000a00bc29981130016117406e845f0a5a0e741db806308e251ec2f685ad100a0ee447444719a8a17ac92284990c3d0e7639c8755000a00bc29981130016117406e845f08e2120c922852708de122c0318d49073a350a245c48b17c63522245c3bb077e3c6a241cd4524d63c7a238c52d28f617b42d6861f17fe1d3484783b90e1619e44748bdd000216bc215445d88be11a401781011a9a117499b926b1b191176017838108a211bc23e8b2300c636746c3839d8a3a14d41ce903d0f8a3272174c08102e1090615482bf04821ea4174444b89a602548f54433843e1c449314413820205c2204c4a9034d0f063898ee2875f40cc79743a78be6281a1d0c30d27fe15a21cfc94500e50dee12b918a85bb183c26d425181e24734095c0810255086e1b4828683e33adc50941bf84b22fe20dcc52916a106be0e681591b3d068e1cf83a723ce05320a3c4cf0da2051a0c6c6a509cd04e60408b0a824302040f6411f8b36123a05bc7fd0e9211e40f781e10199022655a842a810302dc13d8081016e2d6c0d7861d023e048411180010062459c3af85070a12142c09c81cf03720ce40c68ff31032094480390a720b602246c08867181a104a09cc0b722ce141c3af8223010e4cbc1e4818d0f85020605b8167044602041b78139158e3ffc4fa875f000200c4090918b16b606bc30e83cd03e206fc15a82ab1d96) (ReplayFast.packedGroup 6 0x12e00285370062340c016851d07023594790838703221f14326901d1ae6012c8bd8d3f057a0a7a1ebc0051a5614dc1c082430062340c016851d0af6098c3c2882f090a0f5c6b28f21070e06443e285c7207a166c56d43d79a9e00140188d03005a0e040428d6b07f635b42948c330d0e0f141eb4485870202141fd8d6d0a5230cc34380051a5614dc6a780311a0600b477583b71e420f5e24284891ae60f5c231864d1cad12265a68543035112162948d4f2316459c00985bd268a0adc2758d7288e7160405a42a588d235ca018c473000a353c00080310b7a00cc1fe83f91ada358c152909f1ae50a9632682a488e72f246b842a58d1e0a9221cd2871acd02d67dc8a9480970afc02580b487cf0dc48378c3487a735ac1c0930302a614649a680431d550ef62458f151e1a0ef46a043ab813608b4407438b9a1e097c6cd435591fe0914492414f824e053a168c49d20bd00268e3833d03e6002210fc21f05a2498a146c4d323d507162e9858c833f4aa4254412986d64b4a08ad1c326de402a075c90d1282287c16b89ea80d33ed45374067a552197a017d2d922fd003604090bc800b3ccc7c881291ef6001407585bd005e00346f580691f2e119441a87cf0eaa019c1aa8d6e80cf01a47cb800502523dec07585bd005e119441a87cf0eaa148400688ab0dea3c1c0ed8deb056e3e7429685ed038a11cc08a8f8b01ba149c922861f00ce23c2034c00d1bd6001407585bd02523dec017800107d23e1c037819f106a1f143e7903f0eaa4e142558069038a168408a41c581d616f40ac8d6e80d3039407180691f15067e0068deb07d23e1c03780eb0b7a04a47bd802f06e20004234845f1f3a3e2c2f58eaf091207146b7822f1e0e056402182a901c61c943a88484801b04a47bd808b001a4b647ce40059f223e6c2e980eb0b7a04a47bd802f00020fec1f583ff1f2e3e1c6f588ab03b611940cf898b085610146b78f2102b20a343aa8005022a0adc06e80e51f3a149c7c5428d80de1f3c3f284f917b1067e1fd80eb0b7a3e5c0948f7b005e0edc1e2928d1ade3e043e781590bc103ae075812998363e42075d2a31f3604a47c38d6f1d5e010c1178001006237ac01280851f22067c1e2842b080a105c146840301423c1c0758f8b08fa4a9c25184bb1601067e7bd85210aba01bc1ba8d6f008608bc0128f811e4230d43e2903d207e1c640cf8723270a10e42eb846f21663e2a094cd6f25463e6c7578001006237ac1e583e71ef602142908f91071630d43e2903d02523e041768adb04ba0472094c3c502510e2e1f38001010a0edc0948f20825748742de40a181e200dc09594b2801b00046f580310b7a00bc234803318aa409c3e287cf0f9640fc3aa882b17920fb47cd8f870aba138c00683d3270a0ff47cb868f0756124425784fb0b361764382838a80d322ec783400d801a01a482880a089c70adc79944dba83e3272264ce311b5e09747444493a33a08da242c533057e025445c445d84562362229c1a714e110ce6889245014d10a68a1911b086d0116022871e88470c7494440b181620eee8c68be684a311a429183bb1f461e6201cc03904a1083e336820e868b0d4c1a2441b876614fc89140c1927a030220ccd831faa0efc79243db81020f8a1dcc4a500e50eb64b488b083db0e540f6809e86c7487409c81690cbd04e68318b0b06c600e483181390cc50d8e831849f214d04ce09881330e510cd61fe86cc860f05f40fb4285894201ca140cd21244a41320e2d0cb08a246d4856414f884e16f2074c6e70925036698289e880e30c947c14001885201c4140800108661c2c06c80e925a5047e09380db00c103a6214800101b2128c140843300e2027409380db00c2432c32340db82ea277206cc07100020a04219944300e6191c31b8cf281ab129c03940718502053c54d8001050a01c406a80d90c8e29ec2148423075a16046538a6681b30a0453f40d580e2036c1708a1501b6087c038832d01aa108c06c40db800201c41408647084610a403883ad029e2a6c000895301aa24ec2c08ca681ab00041428b0e80e303a403880d505020d24000898112620cd453f40d588460a04038832f00024bd414280d5133e268c06cc58107b50356140800100e24bd419780d50996108c1a480e901b2000414284fd129d0366000870907b616044a9810906c501c603880d59536053c06c83b9080501c620c80db01aa03a414084cb09c201c461084f1038a16f4000811f156604344a9411f8502000422e8607021a0c1c49840718996108c20c80e900020a140978071083611743038453129e047c49f445d85020a144e88aaf14de16044c74453821a018220dc28100020a1453f8ab31596254c08693ce80e3035401b8070883303a4140827d864a0ccc53f40e988520a1420d841905022a6c06c802b01aa4244571825f01d2080c6108fb681d32344283850f04fa03a220dc2810002106c14284230b0e27ba21fc24b1499102e6bf8d7b1f12346a0a7c4c9085215ec0008285087e0a0406a80db08a6108c57a94450cbe4054251814f055a2efc13e852922ce06fc205853c88a7162c2c98423087e036c06a80d9099210a400086590946053c205802a887f0a042148001086712a4a57807287b709f41ed4413878a121425140fb8902084c07d85131859053e1d6814f1672)) (q (ReplayFast.packedGroup 6 0x44442218b6d01b614c43228499003e4914135819114e636a2034c0c30bce1ae40ef868707ee16f406d849f0936444492294c105b900fe3af80c30ba614a495183eb007e511489683fb00d2126488b844d1186001a034c5d3007e0fec3af8529217244b483c80c307d6462c95182af177e06cc13d836906d614f40dc828b118618942e9857b137e2abc1a9859d28c62acc1cc866b155500fe3af92a30a522f24061918b002a008c1f5803f037e1af412c80170026162ca3e944f011a01a406c814912a20b6448e40d98186174c24d90c30452113c4618ab105b228ca034c5290b16513c35e83eb076e174c2bd8d1101b2054c86185df045212440158243035a098c5e087890afa01a43de82190585036635986bd0056336c87381ad149a2f04871822d0425023635986bd231600545e4808c807f1a1c06183c50ebe174c1fd858b28fa513c15786b3007e02360f681e7035a00aa01fc3b71426036417785d3075a023401f8061039a388c7358d231ce24f8471e403f81c63dbc77e803f1e85038e5c180e31d723f1c78a82bf034a2572071c0e31a9a35241288f1a81c705b407181b709e90236509805d0a8e02343268d4d01c603d41c386270f8a3b1c1ac8d9881eb102c7d98ebd00de0a3a046cd11011a3d047a38c0b1de902360468d61007e34f2046c4b10f9e03d411980e30c4e0e143648e9f011a1dea07ac4b10f9620347738efa81b3036407a81a31a02378c6e48dd30bba09b207acdfb1b9e377c0b68e1481b301746d740c382b6030c06c85d3050e012c32f80f50a520fdc20f83fb07fe0f2472e867b06f64a8c0d3894100560b9416b8a348183107c060415b8096056a06cc04b01b2056e3af92a307360fec18d8a0681b303d406c82cf059a1bc4105848d038903662e980f500964a8c1bd875f0cbe16445218cd501b2152455883fb081103661bd804b0cbe2fd403940d5a10a056a061c04b0cbe09ec1cf404b864e012c29285d301b2030c387858b215e07ec13d80d50a2217ac59b89790b460e4206ac52501ea012c061858b215e07eca0880d90cb20fdc35180870a2a06a49bf8d7717ea0352061c3f70186012c2e987132461030e07a804b0a4a174c619925f01b2021c57582f7076635dc20a80c2876726340a742f78ba610ac06cc04b07ee2bd420f827b0ba62d34292870f0b16136417b404b87ee2bd40ef80d9264a1ae435b804b243a0dec69c894081b3149457a80d90b16196435186b90d5a03d486a85430a2a1fb426c40d995ea1ae40ef80f50ba60fdc06c93250b4a43542448d7681b32bd40ef837b25ea487435c85d30af616f41d783b301b223bc2788a950e121a521d9c3f7260503d62e985292316005c1d985ed201603d4143906b07ca15b42c58df10c6e186a07ad18b002e0ecc80585ed144603d430e43b3a316005c00992a306f61d7c5e485d30bfa131c1d29307288a432c1bc83b3054642b4a268d77174a4ff42e389f2898f17f4951837b0ebe2f245ad856907f6131c4a0859f13e517f632f839fa5460dec3af83fb034e0e7a1d2c5d3288a0e922b4c3fb17810b2e2e98c33260e080c165856906d62d4207ac5930b16431c0fd80f524a517de1a08349053619e42c9858b27ba1acc43485148be7174c21545ef9c1a376a2f4cf5f25823faa2f3c5d30491141628284e68ba313bc4dd8a93030629422b1c5d30c2a1a8c0d48390884b158c2e882e105ae10922f2c5e9202917860b883630791017602e80608bbf3a7c7a091f31ab5176611083f08a8329242a045d587521b1a076c901129603b449343ab813a4632000c0010755071600081c4875b00041d64429800210a2060c00101811746000888880fb000403e40d78002035a003c001000d022600080888b93000478545c78002233210dc001043516b6000889c87bb00041ee4585800216122d3c001236d135600084d4872300041c8420980020822295c0010a55168600088a28b3f00042ef4599800220722c6c0010ba116260008ec28b0f00044da42af80020aba2bec001113d15de0008bae8aeb000464a456f8002425a21bc001086d15ae00093a48acb000495545638002221a2b0c001117d01e600080788abf00049e9455780024ed22a2c001238914fe00088948a7b0004972453b80022dba143c001050d08b6000822c8a7300044494535800221c2291c00110dd144e00088ae8a1f0004460450d800222f227ec001114d13ee000889689f3000447044f180022232277c001119d13a600088da89c7000446f44bb8002231a257c0011171124600088d48917000444844858002239a212c00111690fc600088a087af000447243d180022312183c00111c50a9600088ca853f000446e423f80e634444d884e907a106061a783068257143c1d9823e806300c46b18c1b1ad5012e0a98180806300c4681804b1a6209746b8852907d6359c14f8d690256459c2de412b8062340c00283f108be03943e286ed02550a7e0188d03009634c412e8d711a9e001428e92a30b7a0fec6b68d0d0dea109469f412b87f635b2025cd4f0062340c002851d07020dc46958085045e14dc1eb8d711ad6012c1e28439081e105414f8d67207e1f7c2ae87c5102a2f0c2eb8403025635a423e9207143612842de8ae7054904ae2ed845f025635ca21cc3c508570004215429f8062340c202840f0871) (q (ReplayFast.packedGroup 6 0x71c1c387c5207a40fc0fa846f08fa354c3918d2883eb113491b84ab135e35520e3c3b715c611f41428a1b07be2b9a0ddcd0104ba34ba0c9cc1b00e505d604a8769016e118422c886a829f025470541338c661982095c37d065202be93f81330efd00460b48576800f3ee40ba801502a2000c0e383f509961c2c32d86311dbe053c1db812b013a127404c8007015e0b54008948b15c502be1db80f9029e04ac0578a3c82eb05441db8015033d053e0a781530132005438591e50cba1b940b0c647023d053e02d83b70132151401d831101f202740a782e1267a51420a8c0150cbd053e095809d01f2042402d800300760c4400a81c709960254064412b813a03e44988a6f0222127453a809901ea000c01d8311002a1c2c421936b0996025451081650eca1d9c3fc8747207244d48b18a77071e26e413f852a81f3026407a809d000600ec18880150e16262c4c080f9093a4dac4ca899b12e20b541af87bb0ff240e4832899c81f30fc4479805b05c20d7c3dd875701b6058204ec099013a259c3858003002a026442184cb01e23e6450840f18a2627bc057c7090325027604c803b05060cec13d89ad12ce144c4f28afd1421020e00a81c6807f281c4eb8a0f2072283201dc0150e1611c480a843c802b185c11b80f1046602740098017007600dc00a86330c6a195492281711cce1f0c1bc8d77084d005638586610c2a185c01f81f520d602bc35380d10d7200cc01b803b0046005c00a8fb901e208cc04e870b0c8a100c82a857302a22194298804b248a09ac26291f12186020c21583b703220e3454681751cca39b47308e37037638b2025c499085500fe01980370076005c00a86150c2e012c32a80f9097a16bc01f40f981e200ec30a870b0d8a00540198617080622642078540809703c4119809d0e16012c36286791c9234e473384031132103c20f8d77148e12cc21340f19f7203c435d8233013a03e4095849f024e05d42de412b999203e435286170e160854319863507ea2fb41bc40f981e21a9435d8617013a1c2c21592fb15ce0fd410a86352606053c9af8171214e21b409540f181f2185430b80f120b216bc928842a81f303e41198251021a02740938259042e137404e86bb12e251fc9b7425984b2094404e80f90c2a185c078905920d616bc2cb833101ae26044ad9313133e0b84384826da382440c12e8c1284b3027407c833107e1094604e88f3042f0cc407c4147a15e41d40fc918881f3243c04e89670a26185430b80f120b2284430b861501e216bc10b823320d61aec50089ad063e02544f291630e8241843f387f70ffe41d45968243071e4a742dd80f9141e476c0a38a0c81e31a94573807309be1aec35280f10e16027425981270c2e085431a8ae70dca08cc30a934f04a2283c0ba92691419094615982a712de38ea078c6a515ce03c40b886a50e162b9c37282498c8e01ca078c09d024e1a94573870b0dca03c435d908506164c92119cfb9000d007e141801e84532cfc5ae84028437000ca5c420f8646083a103c099094107b62b4882283cf126c82f41df875611020eec08112d50026001800881af054c06b41c580060cfc3879046805300a427f40f181e2081a0dcc34f05f106de0ee821483670ac46504049863e01220d6c8a50a1906a68c98b1e82b7020451640d992b2169c5b940b381660f7203fc98b012a13ba03acdaf23ce3682001c15b0ba600fc03a807f0e1e000c1c8815b00ea01fc3878ee301b1000e1d484150005036603f80d901864a8c0ce407f87ee0fac0ad80750b16164c1a383fb007e030c2e9835b0d8e16dc86585d508fa13ac1c990130a2a17e403f8a710142230a03fc15b00ea00fc1ad83eb0d8e030c2c985d50b160d1c2db839308fa0fec2e984eb07ee036403f8ab109222a24557865314dd056e0ad80748347197c15c85e9156105b60b681cd00c20aac71b8e1923e634520b6c16d1a9a0aa408d8ea523e635820b6c2b1056e046c69e91f31d21056e01f816d02b6030a0b6c5930b16158ca27415b81b2128207ac55f01e904a63838ac881eb17642c240e3839a38dc14a8e1e80eb01d406cc41f007d01d606185d30492174c061807522fe00fc29492a3231641e42ca8013290a0a1c2ab83c1025607f461c812906dd01d601f80d92546521403a40d98ba641e203ac03f018606741ad406982d20da40e1822c807f01d401f85d30856462c00a85290186174c1e280d9050e472403480e3074207e410190af06de45a41d240e3a316005c06185d30e9a496c9b082ae81b3030c1e283fb2316005c00a92a31792174c13d80d90e9a496c15181ad0c760b4ca228df11752192a06cc27b2316005c951875f0a520364071856720d616d4223837f0bda0a6c72f40e381c609ec8c5801725462f24294827917d608140a585f70741038e37086e31be209e41d282050d66429206cc5290186174c2b680d920f101d68c58017002a14a45e4803f0186174c03a8287085600ac2b69079035a036613a83050a020bec47586ad055d02366e98dd51bbe34046db851d05d901d68c58015179209ec8e4802a80d3462c13d853d07f614a406185d300ea086c1b5858d14760bf45e082cb042500fe2f983b70186174c01f852507ee2d341ff83fb07d6179c1408bff03be1ab435c84bd0f36462c184921d002e008c034932504f6) (ReplayFast.packedGroup 6 0x4ec1cd406b8196243c4f782dd0006027450a87af0b020cb479a405580e2243c065827b0a2601c4487821d019e040403689ef00aa2e44506806b0f221d5c833406b8a2626b40548071121e087416e8101019e01b44f780551722283409b80af019a022c03540af843a3c0a02ac513135a02a4038890f043a0b7402a80cd0e8241844e9806ba0ea090c015405585ba284c3828513135a02a42ce835300e2243c10e8101015e01ac4258055141a20c4416883921961e8c83089d720ea18ac899837d04860b1412a828902ee19944f240af85ba284c382806d13de144c4d680a90f1a0b741c8858116b62852035c2dd0a8e01b44f78513135a02a42ce8353005a01c4487805300ae087406783b710f221ec00180370ebe0e440478b5b142a16045a18f45105a20e49028029025601ac7ad406d8a2626b405482dd0b3a00b4038890f00ae0874080887910f61c249f191c12562304c3db806d20c221249e78135015d01c6038808112ce058e13d82dd0a2626b42ce80a915fa46944f292d51429033e289802d13f2016c48780cf142601cc16e8549010207741c88dde80e3144c04089670432040416e89ef0e124f8c3df876900e20e44879910c819f0d8c06740db86222fc2067c0cf01020b7428989f901b627bc00393e30f761fe40b1849d10da2b8c20d838f195d058e28982dd13de4f8c3dc883d142a197c2fd8cec81b702044b382dd0a26027450a827b227a26b2067c49f210a033c84985e113de1c4c168822b09b2003c1bc40cf85ba144c9f187bf0fd6033c24f85e1071e2cb406d40cf86ba243c065c51305ba27bc0a980cf0c8e4f8c3dc883d0f761e8c38480a513ae04d414382690196083c0298057043a21ec1ab80e11426027450a82330b020cb411d846719d903868ef913310c214dc9f740cf8196144c0678513043a27bc1a682dd02c64f8c3df82872196283409b81f70e12029415e82690196083c029805702a621e443d800306ae038438e9023077208f404e94751d45058e06589ef05ba1c24289815302c644344b3809f142a160419690ef01b5058e28980cf8156036a065c9ef05ba1c24289821d02a627e45cf805b1426001c50a89e70b020cb441f896704761eec3df84cb0eae1d2406780cb03de022c0b1815d0c8e040431b8ba905a5083e4f782dd0a2608740a9802d295e083c3a387bd221e0c4401d93751429083e289821d1bce036e20f8a0080cb01944b3836d13ca19b41078a130e02275c1a880db0f620a5c604862f05822834168811e81b7144c032896706da2794265820f142608643b487fd21b60ecc06d82d114190db64b385130d9a132c5a1839120a620da107c58100ca275c31589670e020f744f2836d10a6083c50343dd92ce144c36684cb140e1a7c1c8949a80cb019427086cd13ca0f5e5ed831784f626b2032c6870a2601944f783170b024d6a18bc311276e0c5a1d9c9d7235e18bc1d94181843206021d9c42d22722794380836d105a2d0a01fca0d13ae18bc507803f0cd613b21d6c645081a4ad21d5d289008627521accd2122460344866421b86b2086a1d4c6450c390e964d6890105ae26ca0a4ca13029225421d0d3f30aa10b2e14d809505950e7e02e8e7c80130fb4004421b8d622f92004c00904360e8425a839e87430e84040822311910e86004839f813e00aa10dc4e504350026272800921410e6e01381130e9e48d2193cea31e8a0bb47a641a58a3e0692167c327012a23e42c082ce864f13ec2c08326873311cc54c4393928e16041c243919bf2144a1c0c269050d029604780a51825011e08682e1008d0d1e1a3838082533ee4094404b9f72012a1c6cfb908710e1e7dc8ee0870b3ee455743819f72135a044cfb9011104667dc811881673ee4059416f9f7205ba14ccfb9053108267dc820883ab3ee40ea437f9f72250a1bdcfb90e4d0dc67dc858c86b73ee49a343599f72487a161cfb905850d3e7dc922c868f3ee4521433f9f7216e2143cfb9050d0cd67dc842a864f3ee429c43239f722a8a18dcfb915790c2e7dc899e86133ee456043059f72253a17ecfb909c50be67dc84ba85ef3ee44c142ef9f722a0216ecfb914210b567dc8a7a859f3ee447a42cb9f720f5a15fcfb914c10ac67dc89c4855f3ee44b942a79f722212152cfb911050a8e7dc8ac885433ee44d3429b9f72269214acfb915050a3e7dc8aca850b3ee44e542839f722b3a13fc9a9090909ae51282cc84b314b4844861e802302040084251854a02544c342178b664f020faceef04ba3fea0e3c3f30a0906ee59f84368367056c36541a5834a1a3c0d9419387da0cd208ec349065e00c207ed2cf05f60e541a140f3a5c609e2042c5191e8500b601681931aa100b601680031abd00b61c08d291aba14dc1178d510a420dc401689d324ae0fb46aa855d010a20d43e287770bae4b646b085dd0bb634f46ab80fd07fa12b486582a0810b018423283fd1ab500b66a88d01010a00b4030921d1ac2316423180f31ab62ef412f8030810b35446ae8d291a0206ec1218537045e14845798bc30f8a1f1c81e901d207e40b40428d5315c61c8c56d891f24161e9c314859b0b7e45b408e879300de15749c282db0cde0f9a042cd511a022f0c04287c5207e34040398439080a103c9438d54805b34046a8802d0a4211a422f846500e635846ab8d5b0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0xe343bf8405081e1cac9438f7481e70134032875f00df000c6fb930304be4b9a026c00d00de4b6432f404ba90a012c026406f801a0fe403783fd050e00cc02d89d325b2128c23e88c3046503c60df803e80df0fb4078828680b706cc03d815680ab5214079400d80ca0154143819300b605140ab8335080a00c400283bf04d2000c00683fd07ea0fa46f294211d4e3dd4944806f20824a0a006c335001a159483184571e4105160c9806500aa05140cf81a3050e000c0a6827503ae19e419e824d05f6092c2b2803f0ebe033e69081f3036e033c87b41f39a3a2b8c15483bc836f100c35a8209094225dc0db41d780aa064c0cf81a3035b0f8c1a041a3850e02040b4803706823b6c0ab419f80aa0a1c0ab8193214e05c4203806520c60ba42b78df6828b418c02d8055050e09a40328003028a00c4a108005077e146475385372512407440f854d0b022b320a2c05506920f6c0c9405b8326015402d83db0ded016e0c9814500aa016a0a2c2e9099e051410341938b220154a574187865624d202dc05b007d05de1778581150905d615a803e82b700cc865804d00f6124c135405b864a0cc44c2405584f613e402d82a3138e16740548da700b6271c151856f1342086457e916314c61d0419d805480b70a8c5ad805b05462d6c040806d138e2b345ed8a6280b7271c03284f912a2016c10e91b31599019e0018d251d1204ec7124065952e019404c808680cb2a5c0018087002a0194033827b10463342033ca9700ca000c04380150ebe3eac67a86310e163b8c0a8803b050e44bc139806720ca2c04544844d1c42173c09d8d1e80cb01940a6c157050d0196043815b000600543af8fab0e163b8c01d8083202a3b7c411925b00ca00dc1cb812708ea007c0a9870d00fe30ac6de934d029a374a032c27b010e056c3af803b06d20054001882319ea18c40a8801f033e019461c813f070608fc7108c3d0b9e347c8f381ad0b3209141f0415b80060ff40414157a90a0cd209dc28704d214dc3ec4087866a021c1439485048602d454c87010732299c277832d1a764d5a043c157030e04ec1cc808682af04ec1cc827b153202d404389bb02ae2154057882d105e41843c2815b09ce4a7412190750b5a098a0adc399000601fc708408796fe000c831815b010e16447e18ec11b22058e8f38fee82b70e9c0ce4157816a2f6c528414780063b147fa8f691f92479c6cb413b86220e6413d8a99016a04ec4dd8855105e1e1403f826682770ce413d80b5153229445ed89ba8257091413280490f05044e3828601108a2fc2080c1f51c2903c6363833481b308cc25240cf87b20cd203bc07725b2033c8bf901506d60f0413d81d1044e0fe44e9801f118606f45e380d881cb2b5468e40df8b3a451c4f09030819f00cc067809b02b5033e03b803325b202bc4e983f9044e074406380cf16b6037c3d0803f05ae0b9451a8a450d02123a06fc27b07f2274c057808b00c200b46888385128215844df8157228e295a067c09b04d5031e92d9353296901de113803f13a602bc57586e10dbe00cc11b92d904f6142c0df8af916ca0fbc03b9140815f031c19c8437015e00cc63140af818e0ce405785750aca4b643899361202a45fc5f5830e815f031c05783390aea1c6a057c0cf045605ac0a28c3917c202bc063803f067215d419d8033046e142c03e82ad0b520fe40b581450aea1154273815311864c7c1db816c819f031c01982370a160ce42b5807700f20da45e4807d019e0fe4057833b042244e401f84a509ce0ae486588c3068e0ab455985811d09033e05780c706720cec3af83fd0326069c0d140cb86d2203a063c0c70316089c4e994d2818f15d42b2803324be01e418686e90dbe19f41b781fb0a9502be30e870f067619e400186c1015e02de0f991c6815f0cec85781f90aca4292038c333007d01b60eb83fd174901ae1ae828680cb08ac0b54063802a419201fc03f00c6032c4878065142a01ac1ca806d01325302036c22326a501ae03182dd00d6019450a803f0196243c001896701e2132c04e8359298101ae0328a15007e018c065890f05ba000c01d94c11a42448c734917703e6132c078896680cb00fc03180cb121e144c4f7822105ba1c2434385c5065a160441f933304761ee436984cb107a1a643268a130f5e00343794063862e01940318a1505ba144c2ce80a910aa2f6c8d2882d13ca259c8308aeb031641d436f918880cb0b740318a150b021c04289806513ca0ce44b383910432459418b406585ba018c1eb8a1480c70c5c2898b5b12ce08641c8835d05ba458c8a3874113ca134402ad0610cf2051a01fc2dd0a2601ac4d6859d015200fc4f78709044209b201fc03f00aa0b740018a07023e2d6c50a861d081a51e202ac06b135a0b7404e8713142a047c575833917b6279201fc2dd00d626b42ce835300aa000c61c90c317c208ac0b5895f027e018c259809d02720c4450a823308661c042c0803f00ca12dc4914063805a0154115816b025e01ac16e89ad0b3a144c5f089d71872430c4af8a0d0c5e0b240218153015201840138a1300da018c39a81630ea214cc08982c701ca037c3d280c7016d01b6630861080d709ec28982dd13de4f8c3df87490f761fe402a807300c200b4065890f00d6284c32989f909362834503862923b211840ba847908ee) (ReplayFast.packedGroup 6 0x136c17687c71d4240b41d040018002066c01984d5036600f41fc83ed13a612943278021009e1b7c21488bb25b21bf40458d1101e20c4459f836b014612448988a6e809f00f40198001033606cc252802108fe193c86584d513a60184016802707f2022c10a8ba725b234440788385009a0c4459f858101462acc5ad849123f229ba010c0330002066c01e81b3094a193c4e98061005a009c1fc8003014e03a41c2804d0dc21ba42c086bf1565000601a803d07f2000c4e98061005a009c37886e30dd609dc0278001014e0e14026858115664b64593400180660fb421489d3117600842b58575089e332c24d848101e2032c000402180660fb421488bb13a6000c04d8b130c9e014459f80210d8a03c42249082809f4b6432d404d806a00b41db826900063d147518f6d0a3a314c1c4404b8b020c14153831b05460a9410f82d4807b01cc13d89d302e24b6432f83f907fa069c4a24035809a00d400e827b000e012c01e804d25b2274c03986451aee056c1fe8452809b0074039827b007a0074026815709264b5c9678257013d013613d801d0096001c322803f0ebe0b8c6bb8df72912245c2ac82e90f6900f601e801d00964b64831806e807b0074039801d000e42fc00183d504be17bc4e9843b007d007602783f904f6012c01f801d01a6420496c804d0a0e408401e812d045a203c2b5403d807a0532027c03f02ae09d400e827b000e191419a805b25ae51941a48343062a085400e815704f6001c322804f03460f8a027c24d04ea3c5c0038645094e013c2fa8487017a11fc0e1823501fd016e0038645095209ec0ab801d20c609d402580070c8a000c0d181ad05f60c0c78b824d019d007600e8156809f09cc180843f090e084a025c27b0096001c3228c0700e5012e19a9485000e191413d8c07003a00fc00380b50e0a0c44322804b094e1624533893b21960d84a208a2a80970c441218007016a1c143228a6706c21ee43c2826107b601fa00ec0070c8a0074025827b180d012e0068269007a012c83181448097003401e848304f600be6c2803e803b09ec006815304d200b401f875f007a120c017897d003900be01680dd005d00f6019807b036500be00283bf20c63ca200ec0051d2e37444c580951e2100369098007a0c6019403e800713a600bc96c800d0cbe0a1c019805b22fe13540e8823309822ecc461400780fa00bc143800d00ca000c003865f1aee054490e817106920cd4a4280bf081e4b5c114922501ee0074323860a803b0034017807d000e0544143865f243a0cd4a4292d7244a05c40758072800f01f4143802f001a0194001804f009609d40038d1d194e341c55c83350166082477691b908320bec57383bd09820694591400780fa0a1c0258275001a001c00a865706cd001e001838d081e100c03e8287009609cc017800d000e1c2c1a487af08262d72003c03f000601f47d5838d081e1014143804b04ea09cc027802f001a019432d8ee32916123401e801d04520d2400380f916e612447108d1f0b9e044461e822f004a017c29b92af1cc60244732855d08690156183858105f9012e03e8287001a0194001804b2839013e03e802f050e0034032800322ce4874283917f009e0154a0e404fa2ce142401f921d0006467466d90e7244a2c0487a8083069213cc281804f022b2b8c59182ab077901f6017800d00ca000c389836900fa274c08a9167243a00dc13d917f0a12197c80a83c102465074059825282471c34505411580fa00bc1b4800d0e2604e410b407da0c601f2072c457066901f603e802f001a1c4c032800325b214b484f801701ca08043a6900b022a507417f8a2315da4082072c07d007e14b400680150e2601940f98335082a130a03ec00d005e1c4c32d86310782405432f836900ca09ec01f804d0526522c386848d0246407c0dd802b000601d40e692af0556368c12e8e2880eb0adc481404d81ca2b8a017d063001a0134389836f03f64dbc5bf807513a602bc2ba802f22fe27c4078402f80ca00340268b7f00ea159419a807d086e00cc4e9871306de07f40fc84b3007614b400f802f083a0504a458660828315d41d18527086e06540e382b9014e1d4c0a3825b01e638bc0ac8d3680eb0034026871306de07ec9b781f900ca01bc03a81410a5a195413d8b6b03410506032800d009a01bc38984b325a503ce182858112a5037600194be80eb0194006804d00de000ca0c871316fe12cc1e68335082a103c20180750a5a00fc09380ad0b560adc2de40ad80060ad4056407580ea40542bc909c80eb2b9c0c683a326e50136006806500060a1c02680f320c65064025828704d2051400180dd00ea41fc0a081751ff50506001819280eb067c12f90911bf605d470a921d028201d20cfc003071503761438269028a0374016819f04be06dc0ba8d12836f00b490e814119f5067e016800302ea367c0c9d21d255e0506159803e81bb0a1c13a8269028a000ca0c803b077e0e34202840f028237f47a28ebb1f6200940218537052203740ba8fd081bb0374001921d0a4e10049574141877e097c28c90911b7637cc11780430a6e4a241ba855d0efe407481188130e56207c2a68581079e12ac0a08dff243a195c32a8da902b209041068dcc82830ad40a085db1b9a22ec6fa414580065064018800528423a1c1df8ea72512)) (q (ReplayFast.packedGroup 6 0x26544d0806f003209ec4ad401986161c1443b83f101ae167405490cb12e20b7c09a862b07622edc42882390032319c7d480e705e6156c2f1857f213101be00d8077061612644d0870507e2265424d88f301ae11bc1db827b12b6107c4c8874b165a01ec037824304ba09148f18c0112f620c42a9807f108e0b7c3158651134501be00d807707e2126424d88f301ae0c2c4d0827b12b61c1420f899100f6024c047874b165a21d44ca846f20ea17343c881c10eae0414098806f02bd01ee1f8830b13b2458c8a389a30e8201ec4bd40778936126403b827b00d3240403e806880ff000c411833b04b101f6182848b012a161c4ec8afd22c6254c493874100f707b419d906120ea090c12c4079866200fa03bc49b0036047c037d0cb09361264a038148808f000c7d5801b050e09a403780770932011c22885cf046501de00d807702e6088c9a984cf024229c409f84e1089e173a03bc01b296a244a037c02d1e863a841768f4a808f006c44d8499244a011c5c180ea808f138411981bd0b9d0076023848a8037007403b827b0906007403b822700122dfc57586e100de074c00d80a1088a32c403c406f8006080c0c4818b05a6093c08383cc803b0ce400e827b19a1007613d801d007e01dc004800300de001c01582e5010e01ec18285492456040203dc0070c8a0f6a037c01d007e01dc03d81cf00de00ac0018075039a0aac6d18e2904ba38fa03cc28100f101be03d81cf0672496c5f090cb00de129203dc06f06720dac03b822700f601f41b8807f0de2104416984b9286d01fe5d180c680fb01ec03b8121044e0b341058ba9006e2f5203dc07700de0024090833900f3041c015406f876e1d7c00e833906d601dc113889b172245fc9b0801f24b601bc03c8037018101e60a5828b118501be01f90f509c22e542e78d1f1c4226c48f3807501c500761b5800904f614b400e841f06f5007600483a9000d0026004801d01320754254400996b60024001828700020bc2023c2fd050e00d41e8806f093208cc02384e880df0f44384815309f20b9c96f87bb0922129401f879f07a213e417381530b1204343028cf903fe1e042574047808e00fa034c41f127d019e07a8045050e00d402f806f00d2122c1e8849f09361c241b284f909d21eec3df86290ff21da403382250b9249da033c3d106ca1efc3b484f9230e05940bd810f00cd01a6037804501ea017c143803500f224c424f849b14fa29d4314807b00fa01fc03490530f1501fe53680cd102227643a281e902fe05f453f87f908f229dc525842d09be47c203ec0f5050e00d42658fb509a629fc20f867714da033487d8741071e1f9c6209119079644148a18037218501ee0f581ef015629b403487870f161fe43b484790362116c0d5407980de011407a805f050e00d4991870906ca1eec3df87b90ff21da43c28069127e127c24d8aa5153e18a489881eb03de324456b81aa80df011407a8287006a0c1417e82d5093e046409487b90f0a01a4924832280bf0e1402f8069092229bc9918a9c80d30a1c48d948480bf1e243de910f14dd01162cf8287006a017c02280950916127c2b7849b09d203d404a80970122019e3148287006a0edc17e83d10a6a148c88787bb0ff210c402085c90059010638f81d9008211ea022c05f050e00d41db83f1011e024c07a859f10ea2604185887711e6443c24f849b0f761efc2b7899b0ff21d243f586290862107c4c88de7008a2cb202fc05f02a6047a032c3c70805017e0a98287004600cc012803f0682017c16b82e10cf202544b692dd022d017e29f842517363b7a02dc273006e01a4a498ae0804b09a40028031004a1d7c028402580620004002805b004a00d41db82690a321d7c02f948d02760eac672921d2871017e3af8001000a00c402d825d006600ec01a8ea71d1e09cc02f815302b208b42d085bd28b6425202fc51900620edc9a68ea9078a3aaa02dc03504d2000c6f68db925120c746f283c71bd100ce000826900061d7c08e8349065e00140198ded1b72108c6f2403380660d241978005023a1d7c01f803504d201442c0825105c20b8c167889b04fd014600185f080670d241978005023a00fc00080350066014417c805b012a0bda02dc035076e09a40018ded1b72160c2a74051800a000401a83b704d20b84171830509ee226c40f82cb203a4a246dc4033852a0b84171830511360a0a011c05120d6016c0198035076e09a401f8237023a0d241979167004600142de804f02b20aa42f683ab1d25014601986e30de214b432d805080b700cc2d885b50de24b1c028c03f295e448c51f403384ea00ac000d2d904f601441fe8035007a0f1401984d50dd601e42b2800107f2274c1db826900063eac5938349061a4c2c00280310b7a3aa40138159269a0eac7534051806a00f41f6805b04f6014202dc5b7017e2fea028c3fd04d200d41db89d3000200fc96c804f2102145c1f6803d07f200cc045809b0366027c1a186cd00a20b94170805b02ee12640de88c301b1016e1728003035e0adc03340518b120c14245895313b224fa027c43b000a00c42de802702b20adc1d58eb280030ff44e98061006a00b4013803d07f20edc1e280010c8a00847a58e9b097e3ce2010c035005a0edc001827b00423d0c74c8f45010a04ea010c035005a0edc1348003283e) (ReplayFast.packedGroup 6 0x3a6a027c01900aa0a1c004805b04d20edc01f8065009e14b40ef8bd70352191a032c2870012191c8658281094a4b5ca3d863722fe37c2007c00f0769016e00c805501420a04323807700320a1c000805b006e01541348003005a01fc0329167240a24f4284802b083e19fa03fc1cf000a3a5c1fa857080ef016c031c019001209f401f405b806e006490e828700020154001805b00c600cc1e6827300aa00641168ae080c70154001803b1cd20f14092405ba55a00dc143834901de0d0402d937680ab0064143806300aa028401b816900fe01dc02f805b141608142c7407780aa0284031801900ed01fe02a80a100c60064022807786224c9424a81ca80ab006414380630046127c02a852d00ee01f618a861880ef006424f806300aa019c29690c300ee1abc03e91c3216101f600c8063050e008c61c82790002000c850806480ef0064031849f00aa0a1c01183ba80eb011402f4067850e008c1a486b10775017e1438001004a374202ac019050e018c07a80010936054c1db803f0ebe0154033804500be017461e84510071019e684803e80bb000c0168de31bbe36dc02e851f1bc10176143826902760eac013805c80c70064143800109060edc0a9849f0012020411193530c3a0a1c000803f0ebe5304016802b25ae010202ac33100cd0106030811b1c56009c00184db0f9e1ce4020926d1d490106030811b08d205b201cc03f00ea1d7c0e682ab1c7a386471b91e71a29007e001894d07990066020801b076e015401c86451136007c00c8063060e01dc5328095021602bc001811f007e049c16b8cfb1b4236bc1188db080c700ec04e80151dbe0cec08f8a1905ae249a021c33b0075006601c827b1136010400d80191392005476f83a5023d006602a80390c8a01f444d80410032006c03d8043023e02a4183809d002a3b7c16b84ae80730154020827b00c600e44e4830715fa0a3a01cc0190072129203dc48b15fa0c12021c245063e010c369859d037204dc18d4043848a05f418f826f068a1e3c0978a370f5a0b3414482f480730154031817d063e09ec00d803f0072271c29d807d0ade2ac4024811126d100e600c827b0e1e444403d803908ba00fc0a9805500c60c7c00183b720ca01fc3028111039a059c05c89d3007e000c5e282d90ebe010c04a84ae8087000c6df8e171a26215c021934d252101fe1c289bf0922060c555407b81a21a9c8c686831a422ec420f833e80c700e402a8041003229942878a63012a12948888a57007e1814088806301a24874690806105b22862031ca570e1e296c0019065039a297495389d3085e381201cc0af00aa010400c8003076e12940a992d5060e0a3c5668ab3012a00fc6d58605022236fc70b8de31a2607342bf82d90086059c520934d059a00e46ff40558082006400d89a300aa25ec19d91110076129202ac01b06160fc413d895b235a1e3c3d682450082268c387800300aa027403183191339015600d830b0082268c00c899b04f6256c1f891ad0f2616741a9870f0006268425287050c52444416d8671133a137c832841f06b2086a020c27b0032006c020830b07e2256c2c0807b00aa25ec19091ad048a27343c740558616226c47989950b02266c03f899d00aa181c01f407f8d0e000c25584cd085e139c7b48d971fca051c0ac92a706e501ee00d899506161604380827b12b60fc44cd89a10c0218a402b897b00aa1a5c4ce40578b3a0d4c380866d092e46b202ac30b04f6256c2c0870107e247f4416882f20c220f483a8243287e4a7426580da80830cdc343827b003201040f181e103ca086403e84fd09d20bf402a86ff0b3a18a424884d30d3e044c42c885310b6151c3fc906104aa1e24218847b04e209bc3348667048e099c04b8e40808301ec2c1804105fa025402b82a300320c6c31486ff003600fc301807f060a0dfc09b82e523b901fe01f83370d0e0edc0a98dab070a134c08881cd02ca274c3b28dbf1a261fd4021934d08d901ee02082fd04f60ac4054809500ae0a8c19b8687000604ac15f80af1bc200fc1728603060a36ac70b404180f6006403f84e90c52148c29a858100ae0cdc343801b00060edc0418091012e12942cf81530c021a7c42c87f90862010430e8d9e810701ec03f8581066e099c3c4885b0d3e124203fc07b012a27642c08095066e09ec00c82670b0206d404a83370f061e24830885b0d3e26fc5558a9d015204ac83a83d914ae090ca1e913880f71604380805704f6006c4e384f90ade459202bc33704f6006400d83b70c8a226c00f84d300ae1c042c0807f012a024404b807b09fa148c274810b026e46fc28780830b96486c3b286d10eae1fe423d843103b20572041c59d09d2148c2c08701066e000c0f5817f02f20a7c04187890f2620cc13182710b86090c29b8191287e4a7487a875f1cd9020e09b875910b61fec0ae869d03b21b4423d407f8b021c04269833704ce1e1c3c587890ff21da442d828d02ca06c45f8869d129211840f486d108f1015e269833700060c6c17e82a5054e0ac4182809508960d4c054810b019204dc3b087670696015c02980490f1205fc0bc817b057e09841848719015e090c40f943f253a13dc87a84c880fb08642c3849f09f101ee04a856f093e122a03bc953093e2b32037c3370d3e1dac22540198036126424d807711e6))) (q (q (ReplayFast.packedGroup 6 0x54143803d0ebe0f241c785ef0cbe086487d8aa48093107c020403b801600540208001012a00ec0248287033200f402f85ef13e605c40c340498332000c04a8041002a002c637803b050e0004024805f0bde0cac53e4049833638e2005c0150006208c0208001012a08640cc800b062200fc32f827b002200c40a9810922c61d0c3b181ab02ca132c8668b2710c6049c1cf8a5e80170054020800b00f200ec0009111217e2542005c0150e1e000c3608823008200041db8095033201240028153075e09ec4e992ad284e002c1bb83cc80930054001870f1cd200ec411804100020c7c1b781fb05a602ec03940158082000404a921d002a09ec01892d913e500563af8041000248740b88095050e00f44f98305002a08640cc83c9083e0e3c87d892d0656019c02f404584f60042021c095043202a48b180490e8101060218095043200d4008804122c61d0c3c280a90e820124003801d00060114188833b0d761d7c96c8261007e334401580e505ca0b64a0e83550042285a022c04325b2007402091110086487404a870f000e191400180450d8a0fd42548df713e624ea022c52d003a1c3c00186730d4a150483180e480870254020801d0e1e001c01a80030332208c0218e690d8242bca1381fb05a6011400583cd1c0619346e288fa808b274c2ba90df01e1010e0cc8095008200740018823006a0044054821922c61d04024870f06a60da4021856b20ca203c097832902fe2972021c01d000e19142f7800d03390106003834f006a004405480950432458c02187450e821d243fa8049106e01049ac828f008a065c1c2842d08d600fa022c28f066e02540cc835b14120c22021c035002202d41cc9164808302a406f82be8063009c01881d50456000414e81708063009c0088305006223cc03d80690086249a018c48b00060714272803f0c7a03b2013c0270062254418289530b02000400183ad128100c60088027060a167424580a90e260004330862512a61c042c08057124e4d9c61488f2804f226c0138001205e0ba4020829b055e00c40394041804e00040b8921d13a60bf415180950bdd009e01380af008201144d18307159a02540008171243a17ba022c041002216740008171243a011427c853b1b4d01162c0800100060f52020c08100d9009e008802703ce000c02080450a1e00042c0817105d2274c0a7897a808b2f6c020c307157e290453280a9027a46b4000879505d206044d14011800601ac4dc80110082011402589c9138e44444118901016e00bc4ad404580e2010403589b9002213f415880030b0202bc6f6809512b6006c7c94041937e01ac4dc801109fa0ac418883390676256c4e4803f012a134c088860702ca1dac5f84011808224041158011003f050c05c816a802300444db80411202007c27e89c716b6256c04a8219007e26cc5a389be803f191402240118082004400d82e91201004602089010022001c44d89c6802326dc00f89c909fa0ac44ad8219012a160400891288083013402089c8809b2d6c4ad8041009600bc4e3404b8c8a272400a80070032197a020c9b706420ac43368153008219140038b910032197c51189c30bf626cc35088590f4600fc1d292e0808313f41588581138e01044ad806f137d010600d8041138d011e42d883310b2211c2e040459136001a017c03f02120b940174041873a00fa018c2d9007d00be039800d00c100a60008072804f0004817402197c20034817401f8e0a1bfc142401189a626fa006c03f001a02040b481dd000200dc3af9167243a02845b390190a0e1424873801f0042055c0084021822a02d410280bf050e021c01592d5126602b42e8401f882e4b8a006c0010019007601a8286801300140288030800300641438009003e00cc016801d076e0004197802080030a1c01980010c8a009c1978044804f377c6db8de30a3604ea00fc01d0012006402a801f1dbe058200fc0090032007c1888021801200640228055003a4bd4143805b00020edc01f8021048609843c3878b0f121d5c3b487bd295e046402e8cc113010086a57802a803f00bc03a401d8032015400e8015094a432c004806700ea0a1c01180010ebe02c4992891320f6007a00ec00900320d2419780748013006414380010012013c00e852d070e188437d827500550076023834d00b600640278061005a01541438001003a1624004819904d2000c1db8021004e076c031803f0ebe0d0c1af8fab05d61efc1e2802b011a253496b808f018a12ac020811b02aa040c0fb81850051009e14384e1117603c40e4802b04e609d407d88268043009c80a917f0041009e023804f003200b402d8061004e0154143801d0b12002413483b905860a6486587bb0f460f1c7ae804d07262ac41c28a331102029402980e080430f1c1e28020808f006414380010096138402d804f00c200240018047093206f4032852d070e51ec31085e50df609d45df83cc80cb1d7c7ae8232808f1d7c00c82870002016c0278061005a002402a826900060edc30e83b908de0f1402387e927e6136ca4687c50d163a6a025c019009e00b402a82870002002402d826900060edc0ed875f068600ac1e28275129a092c8dc91f100420c54987843f1f5611fc193804b14fd008602d8019009e018401682870002000c1db864515ce00847d580470276) (ReplayFast.packedGroup 5 0x11401880150002002c0018009159a2d6c4d040098002001400180191446054452040038d0e00140018009001e000400c801c8013000c002800100321d7c15180010e2604cc5c8865f213e004c1bc4003800216040028019000601cc760875f1b22058c7e1400580020014003803f0016008c0048025045600ac5ad92d5003e01cc16c82ae8057002c17482a0804b00240028007003b007401f400980020014004822b0046002c003803f00e60b640128b5b25aa007c4b840258002268c5208081084100260008023000e00440048b5b153215544a94023800a001c01f86030046005c05a875f04ae427c7584023800a001c01f8017003b0e7418240178d0e005c04340098016004400488f2802f00fc00386030022152401186d128e10016000801b0022002c0048005002e268c96a830b0002002c00d80070022262c4bd936326b1005e000801b00160c2c000803f000e180c37f83330016006c00885811316011c01186d10d41005616b8072801f054c00a80008013002c003898b0aaa0c2a002c48b001623ca000c003005a0e04000801d001e421417481710ebe48740028e6922462b1c8589325004a00aa002c03f0ebe0004a0a8037000900061c0803f005a1d7c000801d001e01cc29f816f006a16041998008800300b406183810cbe0544849801d001e01cc2968237002e487496c875f006645849b78001201631e201ac035013e00ec08b4035831e24da000c001006a03cc30683ae806b00246858312802300d4008403380660042018c269006100960128010807309a422e40379eee0f4c7c9402b800a3cd41e98f28801f0004007815100e600ac04f853f0016045a015c03f02e20ba48b3850b005603f46908559001625d49fd402ba14e05c414380d504f20aec311400f80020d2414382e9001e197c84f801700564b5c91282488057332432f803d17ee402a007c03f0ebe0f241a482e9050e0c5400792d704ea09cc584802b006e07c2015c03900e5003e1a1834903160a1ca428041163a459c0e18507001e432c48b802a808352143af80731226432c33d92e9078500f60a89093177d00b6000801c804f09ec01840238e0a16748b8400b8082000404a82190092002c01e8011050e458c02180af0e821f9c044838f227e295200ac27b004d002e024800b008200041db80950006066400a8287004609a40198de11b6e00b46ef84230a32374c09d852f0c8a01f42f74015808200040058095033209ec013815313e6487432f85ef002a0da484a85a700b100560058041000202546f483371599002e0058287002a01040008095007a197c2f782a300920104000800b012a)) (q (ReplayFast.packedGroup 2 0x122c115911125aa00e400f8c3913fe12bc28793cb007d0056000801b0006001c01783f0802700040038003007e0b9416c848b04564b5400f84ae801300040038003007e0b9416c848b004212ba002c2e50011000e0018005007e00241728028801f0064039400b82a600260138000800700040028019007e) (q (ReplayFast.packedGroup 1 0x6403980070016000c01f848b05ae00040038019000613e451184ae800f000c17e8007001201ca003c001001a001c32280110006005c1838013002a) (ReplayFast.packedGroup 0 0x1000e000c0078007000a00fa001c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30999 : (runProg 6 (evenMask 217) (s30999,get4 s30999 0) p30999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1967 102),Z6428,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2977,(R Z7006 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5750,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2219,Z6567,Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z7166 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R Z4962 u48 48) u112 112),Z459,Z459⟩,⟨Z1481,(R Z5992 u68 68),Z1481,Z1481⟩,⟨(R u49 Z2520 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),(R Z7577 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5144 u48 48) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,Z6131,Z1712,Z1712⟩,⟨(R u22 Z2768 22),(R (R Z6851 u44 44) u68 68),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3506,(R Z7702 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3794,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z766 15),(R (R Z5604 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6472 u92 92),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7062 u83 83),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4764 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5828 u48 48) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6612 u44 44),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3203,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z496,Z4989,Z496,Z496⟩,⟨(R u22 Z1509 22),(R Z6027 u68 68),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2547 49),(R Z6744 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z7622,Z3321,Z3321⟩⟩,⟨⟨Z686,(R (R Z5188 u48 48) u112 112),Z686,Z686⟩,⟨Z1796,Z6163,Z1796,Z1796⟩,⟨(R u63 Z2821 63),(R Z6885 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3572,Z7733,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),(R (R Z5649 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,Z6494,Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R (R Z4845 u48 48) u112 112),Z349,Z349⟩,⟨Z1345,(R (R Z5863 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2342,Z6668,Z2342,Z2342⟩,⟨Z3225,(R (R Z7390 u44 44) u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6063,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6808 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3392,(R Z7648 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z5492 u106 106),Z708,Z708⟩,⟨(R u104 Z1845 104),(R Z6272 u83 83),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2880 u40 40),(R Z6934 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3619,(R (R Z7760 u44 44) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R Z5702 u48 48) u112 112),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2146,Z6536,Z2146,Z2146⟩,⟨(R (R Z3122 u92 92) u116 116),Z7128,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4899 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R Z5956 u68 68),Z1406,Z1406⟩,⟨(R u102 Z2383 102),Z6694,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z7443,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z5104 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1628 u24 24),(R Z6092 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2712 49),(R (R Z6828 u68 68) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3451,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R Z5522 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R Z6330 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2929 49),(R Z6980 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3666,(R Z7836 u44 44),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z5569 u90 90) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R Z6438 u116 116),Z1990,Z1990⟩,⟨Z2986,(R (R Z7028 u44 44) u116 116),Z2986,Z2986⟩⟩,⟨⟨Z244,Z4738,Z244,Z244⟩,⟨Z1235,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2229,Z6580,Z2229,Z2229⟩,⟨Z3182,(R Z7170 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z471,(R Z4969 u90 90),Z471,Z471⟩,⟨Z1495,(R Z6008 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R Z6725 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7586,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5150 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,Z6139,Z1736,Z1736⟩,⟨(R u102 Z2782 102),(R (R Z6869 u44 44) u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3531,Z7719,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R Z5610 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z6476 u44 44) u92 92),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3024 63),Z7069,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4813 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1291,Z1291⟩,⟨(R (R Z2294 u106 106) u112 112),Z6623,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3212,(R Z7344 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5001,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1513,(R Z6038 u83 83),Z1513,Z1513⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3325,(R Z7633 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z691,Z5192,Z691,Z691⟩,⟨Z1808,(R Z6236 u83 83),Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6891,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3581,Z7739,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1027 22),(R Z5656 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2125,Z6511,Z2125,Z2125⟩,⟨Z3082,(R Z7112 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R Z375 u40 40),Z4857,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1366,(R (R Z5869 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2347,(R Z6676 u44 44),Z2347,Z2347⟩,⟨Z3229,(R Z7411 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5043 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6071,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2664,(R (R Z6815 u68 68) u116 116),Z2664,Z2664⟩,⟨Z3397,(R (R Z7655 u44 44) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z713,(R (R Z5505 u48 48) u112 112),Z713,Z713⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6286 u83 83),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6959 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3635,Z7764,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1129,Z5715,Z1129,Z1129⟩,⟨Z2156,Z6547,Z2156,Z2156⟩,⟨(R u63 Z3126 63),Z7133,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4907 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1418 u20 20),(R (R Z5966 u68 68) u83 83),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2401,(R Z6702 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7452,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z604,(R Z5112 u90 90),Z604,Z604⟩,⟨(R u88 Z1646 88),Z6099,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2731 113),(R Z6833 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,(R Z7683 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z5532 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6339 u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6987 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3683,(R Z7841 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2006 104),Z6448,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2990,Z7032,Z2990,Z2990⟩⟩,⟨⟨(R u22 Z255 22),(R (R Z4747 u48 48) u112 112),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1256,(R (R Z5775 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2237,(R Z6592 u116 116),Z2237,Z2237⟩,⟨Z3195,(R (R Z7320 u83 83) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z478,(R Z4976 u90 90),Z478,Z478⟩,⟨Z1500,(R Z6015 u68 68),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6729 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7591,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5168 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,(R Z6150 u44 44),Z1770,Z1770⟩,⟨(R u102 Z2793 102),(R (R Z6876 u44 44) u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3539,(R (R Z7724 u44 44) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2087,(R (R Z6483 u92 92) u116 116),Z2087,Z2087⟩,⟨(R u127 Z3045 127),(R Z7079 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4823 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1298,Z1298⟩,⟨Z2304,(R Z6654 u44 44),Z2304,Z2304⟩,⟨Z3216,(R Z7351 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5008 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1517 22),Z6051,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2594,(R Z6782 u68 68),Z2594,Z2594⟩,⟨Z3351,(R Z7639 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z695,Z5432,Z695,Z695⟩,⟨Z1814,(R (R Z6248 u83 83) u92 92),Z1814,Z1814⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,Z7746,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3868,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5668 u48 48) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2133 u106 106),Z6519,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3094 u44 44),(R Z7116 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4867,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),Z5882,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2358,(R Z6682 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7426 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z562,(R (R Z5052 u48 48) u112 112),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u20 20),(R (R Z6819 u68 68) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3417,(R (R Z7662 u44 44) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z717,(R (R Z5514 u90 90) u106 106),Z717,Z717⟩,⟨(R Z1893 u38 38),(R Z6301 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2900 88),(R Z6971 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3642,Z7768,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4035 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),(R Z5736 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,Z6555,Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R Z7142 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4914 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R Z5980 u68 68),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6707 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7488,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z5123 u48 48) u112 112),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6111,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6837 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,(R Z7687 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),(R Z5539 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z6348,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),Z6992,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,(R (R Z7847 u44 44) u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R Z5594 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2013 104),(R Z6455 u92 92),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3012 u106 106),(R Z7055 u83 83),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4754 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1273,(R (R Z5785 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2276,Z6607,Z2276,Z2276⟩,⟨Z3199,(R (R Z7333 u83 83) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z483,Z4981,Z483,Z483⟩,⟨(R u22 Z1505 22),(R Z6022 u68 68),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2542 49),(R Z6737 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7596,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z5177 u106 106),Z671,Z671⟩,⟨Z1787,Z6156,Z1787,Z1787⟩,⟨(R u63 Z2808 63),(R Z6880 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3553,Z7729,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R Z5643 u48 48) u112 112),Z935,Z935⟩,⟨Z2096,(R Z6488 u92 92),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7101,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4834 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,(R Z5852 u106 106),Z1307,Z1307⟩,⟨Z2327,Z6660,Z2327,Z2327⟩,⟨Z3221,(R (R Z7359 u83 83) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z524 15),(R Z5014 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1529,(R Z6056 u92 92),Z1529,Z1529⟩,⟨(R u49 Z2607 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,(R Z7643 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R Z5460 u48 48) u112 112),Z703,Z703⟩,⟨Z1821,(R Z6255 u83 83),Z1821,Z1821⟩,⟨Z2855,(R Z6921 u83 83),Z2855,Z2855⟩,⟨Z3615,(R Z7756 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,⟨(R u22 Z1084 22),(R Z5691 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2142,(R Z6524 u116 116),Z2142,Z2142⟩,⟨(R Z3118 u116 116),(R Z7123 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4888 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1398,Z5938,Z1398,Z1398⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6687 u44 44),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3242 63),(R Z7432 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,Z5092,Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6087,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2701 49),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3436,(R Z7674 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z721,(R Z5518 u90 90),Z721,Z721⟩,⟨(R u102 Z1899 102),Z6312,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2914 49),(R Z6976 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3651,(R Z7795 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u83 83),Z5746,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2212 u44 44),(R Z6560 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4920,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5984 u68 68) u92 92),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6712,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5131 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6123 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R Z6844 u68 68),Z2750,Z2750⟩,⟨Z3498,Z7693,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6408,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2961,Z6997,Z2961,Z2961⟩,⟨Z3719,Z7851,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R Z5566 u90 90) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1975 102),(R Z6430 u44 44),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2978,(R Z7022 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4709 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5751,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2223,Z6568,Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R Z7167 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z462,(R Z4966 u90 90),Z462,Z462⟩,⟨Z1482,(R Z5999 u68 68),Z1482,Z1482⟩,⟨(R u49 Z2522 49),(R Z6720 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),Z7578,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5145,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),Z6132,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u22 Z2771 22),(R Z6852 u68 68),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3527,Z7703,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u79 Z785 79),Z5605,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6473 u44 44) u92 92),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7065 u83 83) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z300,Z4767,Z300,Z300⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5832 u48 48) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6615,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3208,(R (R Z7341 u83 83) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z506 u90 90),Z4991,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1510,(R Z6028 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,(R (R Z7624 u44 44) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z688,(R (R Z5189 u48 48) u112 112),Z688,Z688⟩,⟨Z1797,Z6164,Z1797,Z1797⟩,⟨(R u63 Z2826 63),Z6888,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,Z7735,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5650,Z1023,Z1023⟩,⟨Z2108,Z6495,Z2108,Z2108⟩,⟨Z3068,(R Z7107 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z353,(R Z4852 u106 106),Z353,Z353⟩,⟨Z1355,(R (R Z5864 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2343,Z6672,Z2343,Z2343⟩,⟨Z3226,(R (R Z7391 u44 44) u83 83),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z544 79),(R Z5039 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6064,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2652,(R Z6809 u68 68),Z2652,Z2652⟩,⟨Z3393,(R (R Z7649 u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z709,(R (R Z5495 u48 48) u112 112),Z709,Z709⟩,⟨Z1846,(R (R Z6276 u44 44) u83 83),Z1846,Z1846⟩,⟨(R Z2881 u24 24),Z6936,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3620,(R Z7761 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R Z5703 u48 48) u112 112),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2153,Z6538,Z2153,Z2153⟩,⟨(R (R Z3123 u92 92) u116 116),Z7129,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4900 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5958 u68 68),Z1407,Z1407⟩,⟨Z2384,Z6695,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7444,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5105 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,Z6095,Z1629,Z1629⟩,⟨(R u49 Z2717 49),(R Z6829 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3452,(R (R Z7680 u44 44) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5525 u90 90) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,Z6334,Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6981 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3668,(R Z7837 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R Z5571 u90 90) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),(R Z6440 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2987,(R Z7029 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z247,Z4740,Z247,Z247⟩,⟨Z1236,(R Z5772 u106 106),Z1236,Z1236⟩,⟨Z2230,(R Z6583 u44 44),Z2230,Z2230⟩,⟨Z3188,(R Z7171 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z472,(R Z4971 u90 90),Z472,Z472⟩,⟨Z1496,(R (R Z6010 u44 44) u68 68),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R (R Z6726 u44 44) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7587,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5153 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),Z6140,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6870 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3533,(R Z7720 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R (R Z5613 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6478 u92 92),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3025 63),(R Z7070 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4815 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1292,Z1292⟩,⟨Z2295,Z6624,Z2295,Z2295⟩,⟨Z3213,(R (R Z7348 u44 44) u83 83),Z3213,Z3213⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5002,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u22 Z1514 22),(R Z6039 u83 83),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2575 113),(R (R Z6768 u68 68) u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7635 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z692,(R (R Z5424 u90 90) u106 106),Z692,Z692⟩,⟨Z1809,(R Z6242 u83 83),Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6895,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3589,Z7740,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5659 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2128,Z6512,Z2128,Z2128⟩,⟨Z3084,(R (R Z7113 u44 44) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4858,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1383,(R (R Z5870 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2348,(R (R Z6678 u44 44) u116 116),Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7412,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5047 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,Z6072,Z1553,Z1553⟩,⟨Z2668,(R Z6816 u68 68),Z2668,Z2668⟩,⟨Z3399,(R (R Z7657 u92 92) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z714,Z5507,Z714,Z714⟩,⟨Z1871,(R Z6288 u83 83),Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),Z6960,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3637,Z7765,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,Z5716,Z1141,Z1141⟩,⟨(R Z2159 u44 44),Z6548,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7134 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4908,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z5968 u68 68) u83 83),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6703 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7458 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5114 u90 90),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u88 Z1647 88),Z6100,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2732 113),(R (R Z6834 u44 44) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,(R Z7684 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5535 u90 90) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6340 u116 116),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6989 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,(R (R Z7843 u44 44) u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2007 104),(R Z6450 u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2991,(R Z7034 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u22 Z259 22),Z4748,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1257,(R (R Z5779 u48 48) u112 112),Z1257,Z1257⟩,⟨Z2238,Z6595,Z2238,Z2238⟩,⟨Z3196,(R Z7321 u83 83),Z3196,Z3196⟩⟩,⟨⟨Z480,(R Z4977 u90 90),Z480,Z480⟩,⟨(R u22 Z1502 22),(R Z6016 u68 68),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2534 113),(R Z6730 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7592 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5173 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,(R Z6151 u44 44),Z1782,Z1782⟩,⟨(R u102 Z2796 102),(R (R Z6877 u44 44) u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3540,(R Z7725 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3829,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2089,(R (R Z6484 u92 92) u116 116),Z2089,Z2089⟩,⟨(R u127 Z3049 127),(R Z7095 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4825 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1300,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1300,Z1300⟩,⟨Z2312,(R Z6655 u44 44),Z2312,Z2312⟩,⟨Z3218,(R Z7352 u83 83),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z517 15),Z5009,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u22 Z1518 22),Z6052,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2595 49),(R Z6783 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R (R Z7640 u92 92) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z5439 u48 48) u112 112),Z696,Z696⟩,⟨Z1815,(R Z6250 u83 83),Z1815,Z1815⟩,⟨(R u127 Z2849 127),Z6900,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,Z7747,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨(R (R Z1072 u81 81) u86 86),Z5671,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2134 u106 106),Z6520,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3096 u44 44),(R Z7117 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4879 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5890 u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2367,(R Z6683 u44 44),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7429 u44 44) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z565,(R (R Z5053 u48 48) u112 112),Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6082 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2672 u20 20),(R (R Z6820 u68 68) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3418,(R Z7663 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z718,(R Z5515 u90 90),Z718,Z718⟩,⟨(R Z1894 u38 38),(R Z6302 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6972 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3644,(R (R Z7788 u44 44) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4093 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1158 88),(R Z5737 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,Z6556,Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z7158 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4917 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1466,(R (R Z5981 u68 68) u92 92),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6708 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7567 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z5124,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6838 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7688,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z738 15),(R Z5540 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1959 102),(R Z6401 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),Z6993,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,(R Z7848 u44 44),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z5596,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R Z6456 u92 92),Z2015,Z2015⟩,⟨(R Z3013 u90 90),(R (R Z7056 u83 83) u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z282 102),Z4757,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1274,Z5788,Z1274,Z1274⟩,⟨Z2277,Z6608,Z2277,Z2277⟩,⟨Z3200,(R (R Z7334 u83 83) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z484,(R Z4984 u106 106),Z484,Z484⟩,⟨Z1506,(R Z6023 u68 68),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R Z6738 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7602 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R Z5179 u48 48) u112 112),Z676,Z676⟩,⟨Z1788,(R Z6158 u116 116),Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R (R Z6881 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3559,(R Z7730 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3842,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z937,Z5646,Z937,Z937⟩,⟨Z2099,(R Z6489 u92 92),Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z7102 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4836,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1311,(R (R Z5853 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2328,(R Z6663 u116 116),Z2328,Z2328⟩,⟨Z3222,(R Z7360 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5017 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1530,Z6059,Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R Z6792 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7644 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z704,(R (R Z5469 u48 48) u112 112),Z704,Z704⟩,⟨Z1822,(R Z6256 u83 83),Z1822,Z1822⟩,⟨Z2859,(R Z6922 u83 83),Z2859,Z2859⟩,⟨Z3616,Z7757,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨(R u22 Z1085 22),(R (R Z5694 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2143,Z6528,Z2143,Z2143⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7125 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4890 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,(R Z5942 u116 116),Z1400,Z1400⟩,⟨(R Z2373 u38 38),(R Z6688 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3244 63),(R Z7433 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,(R (R Z5098 u48 48) u112 112),Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6088,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),(R (R Z6825 u68 68) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3437,(R Z7676 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z722,(R Z5519 u90 90),Z722,Z722⟩,⟨(R u102 Z1900 102),Z6316,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3661,(R Z7833 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5747 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2214 u44 44),Z6563,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7163 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4953,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z5986 u68 68),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6713 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z7574 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5134 u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6124 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R (R Z6845 u68 68) u116 116),Z2753,Z2753⟩,⟨Z3500,(R Z7694 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R Z5548 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6410,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2965,(R Z6998 u116 116),Z2965,Z2965⟩,⟨Z3721,(R Z7852 u116 116),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R Z5567 u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6431 u44 44),Z1977,Z1977⟩,⟨Z2981,Z7026,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4711 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5752,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2224,Z6571,Z2224,Z2224⟩,⟨Z3175,Z7168,Z3175,Z3175⟩⟩,⟨⟨Z463,(R Z4967 u90 90),Z463,Z463⟩,⟨Z1491,(R Z6000 u68 68),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6721 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7583 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z643,Z5146,Z643,Z643⟩,⟨(R Z1734 u38 38),Z6135,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6854 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3528,Z7704,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z5606,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2062 104),(R (R Z6474 u44 44) u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3018,(R Z7066 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),Z4803,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1287 u81 81),(R (R Z5833 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6616,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3209,(R (R Z7342 u83 83) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z507 u106 106),Z4992,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u22 Z1511 22),Z6031,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2572 113),(R Z6746 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,Z7628,Z3323,Z3323⟩⟩,⟨⟨Z689,Z5190,Z689,Z689⟩,⟨Z1799,Z6168,Z1799,Z1799⟩,⟨Z2829,(R Z6889 u92 92),Z2829,Z2829⟩,⟨Z3578,(R Z7736 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1025 22),Z5652,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2109,Z6496,Z2109,Z2109⟩,⟨Z3071,(R Z7108 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z354,(R (R Z4855 u48 48) u112 112),Z354,Z354⟩,⟨Z1356,(R (R Z5865 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2344,(R Z6674 u44 44),Z2344,Z2344⟩,⟨Z3227,(R Z7393 u83 83),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z545 79),(R Z5040 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1550 u86 86),Z6067,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2653,(R Z6812 u68 68),Z2653,Z2653⟩,⟨Z3394,(R Z7650 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z710,(R (R Z5503 u48 48) u112 112),Z710,Z710⟩,⟨(R u104 Z1849 104),(R Z6280 u83 83),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6943 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3632,(R Z7762 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3882,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5704 u48 48) u112 112),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2154,Z6539,Z2154,Z2154⟩,⟨Z3124,Z7131,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4901,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R Z5959 u68 68),Z1410,Z1410⟩,⟨(R u102 Z2394 102),Z6696,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),Z7447,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5108 u90 90) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u24 24),Z6096,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6830 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3454,(R (R Z7681 u44 44) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1923,Z6336,Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6982,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3670,Z7838,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2002 u40 40),Z6442,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2988,(R Z7030 u44 44),Z2988,Z2988⟩⟩,⟨⟨Z249,Z4741,Z249,Z249⟩,⟨Z1241,(R Z5773 u106 106),Z1241,Z1241⟩,⟨Z2235,Z6587,Z2235,Z2235⟩,⟨Z3191,(R (R Z7295 u83 83) u92 92),Z3191,Z3191⟩⟩,⟨⟨Z475,(R (R Z4972 u90 90) u106 106),Z475,Z475⟩,⟨Z1497,(R (R Z6011 u44 44) u68 68),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6727 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7588,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5156,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),Z6147,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2790,(R Z6873 u68 68),Z2790,Z2790⟩,⟨Z3536,Z7722,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u112 112),Z5615,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2083,(R Z6480 u92 92),Z2083,Z2083⟩,⟨(R u63 Z3035 63),Z7072,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4819 u90 90) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1294,(R Z5846 u106 106),Z1294,Z1294⟩,⟨Z2300,Z6627,Z2300,Z2300⟩,⟨Z3214,(R Z7349 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5004,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u22 Z1515 22),(R Z6040 u83 83),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6777 u68 68) u83 83),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3327,(R Z7637 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z693,(R (R (R Z5427 u48 48) u90 90) u112 112),Z693,Z693⟩,⟨Z1812,(R Z6244 u83 83),Z1812,Z1812⟩,⟨(R u127 Z2841 127),(R Z6896 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,Z5662,Z1064,Z1064⟩,⟨(R Z2130 u106 106),(R Z6514 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,(R Z7114 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4861 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5871 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2354,(R (R Z6679 u44 44) u116 116),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z7423 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5050,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6078,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6817 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3412,(R Z7658 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z5510 u90 90),Z715,Z715⟩,⟨Z1885,(R Z6290 u83 83),Z1885,Z1885⟩,⟨(R u88 Z2889 88),Z6961,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3639,(R Z7766 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1148,(R (R Z5728 u48 48) u112 112),Z1148,Z1148⟩,⟨(R Z2162 u44 44),(R Z6551 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3128 63),Z7135,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4910,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5970 u68 68),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6704 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7480 u44 44) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z613 u68 68),Z5116,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u88 Z1652 88),(R Z6106 u83 83),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2733 113),(R Z6835 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,(R (R Z7685 u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R Z5537 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6342,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2947 113),Z6990,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3688,(R Z7845 u44 44),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),(R Z6452 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2992,(R Z7035 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u22 Z261 22),Z4749,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1259,(R (R Z5783 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2240,Z6596,Z2240,Z2240⟩,⟨Z3197,(R Z7331 u83 83),Z3197,Z3197⟩⟩,⟨⟨Z481,(R Z4978 u90 90),Z481,Z481⟩,⟨Z1503,(R (R Z6019 u68 68) u116 116),Z1503,Z1503⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6735 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3299 127),(R Z7594 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z6152 u44 44),Z1783,Z1783⟩,⟨(R Z2801 u86 86),(R (R Z6878 u68 68) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3542,(R Z7726 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5636 u106 106),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2093,(R Z6486 u92 92),Z2093,Z2093⟩,⟨(R u127 Z3050 127),Z7096,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4827,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1301,(R Z5850 u106 106),Z1301,Z1301⟩,⟨Z2318,(R Z6656 u44 44),Z2318,Z2318⟩,⟨Z3219,(R Z7356 u83 83),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z518 15),Z5010,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1519,(R Z6053 u92 92),Z1519,Z1519⟩,⟨(R u49 Z2597 49),(R Z6784 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R Z7641 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z697,Z5443,Z697,Z697⟩,⟨Z1817,(R Z6252 u83 83),Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6919 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7754 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z148,Z3874,Z148,Z148⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5683 u48 48) u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2135,(R Z6521 u116 116),Z2135,Z2135⟩,⟨Z3100,Z7118,Z3100,Z3100⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1395,Z5930,Z1395,Z1395⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6684 u44 44),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),(R Z7430 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z567,Z5054,Z567,Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6083 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u20 20),(R (R Z6821 u68 68) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3420,(R Z7666 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z719,(R Z5516 u90 90),Z719,Z719⟩,⟨(R Z1896 u38 38),(R Z6304 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6973 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3645,(R Z7791 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4173 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R (R Z5739 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2209,(R Z6558 u116 116),Z2209,Z2209⟩,⟨(R u127 Z3152 127),Z7159,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4918,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R (R Z5982 u68 68) u92 92),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6710,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7568 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z5125,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6842 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z739 15),(R Z5541 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6404 u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2956 113),Z6995,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3710,(R Z7849 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z5598,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R Z6459 u92 92),Z2029,Z2029⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7057 u83 83),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4758,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2278,(R Z6610 u44 44),Z2278,Z2278⟩,⟨Z3201,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3201,Z3201⟩⟩,⟨⟨Z485,(R (R Z4987 u48 48) u112 112),Z485,Z485⟩,⟨Z1507,(R Z6024 u68 68),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z6739 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z7618 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z682,(R (R Z5183 u48 48) u112 112),Z682,Z682⟩,⟨Z1789,(R Z6159 u116 116),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R (R Z6882 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,(R Z7731 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5647 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2104,(R Z6490 u92 92),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7104 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4839,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5857 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2338,(R Z6664 u116 116),Z2338,Z2338⟩,⟨Z3223,(R Z7361 u83 83),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z531 15),Z5019,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z6060,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z7646 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z5484 u48 48) u112 112),Z705,Z705⟩,⟨Z1828,(R Z6260 u83 83),Z1828,Z1828⟩,⟨Z2860,(R Z6923 u83 83),Z2860,Z2860⟩,⟨Z3617,Z7758,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3878,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1086 22),(R (R Z5698 u48 48) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2144,Z6532,Z2144,Z2144⟩,⟨(R Z3120 u92 92),Z7126,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z406,(R (R Z4894 u48 48) u112 112),Z406,Z406⟩,⟨Z1401,(R Z5954 u68 68),Z1401,Z1401⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6691 u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3247 63),Z7434,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5102 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1606,(R Z6090 u116 116),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z7677 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z723,(R Z5520 u90 90),Z723,Z723⟩,⟨(R u102 Z1901 102),Z6326,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z6978 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3663,(R (R Z7834 u44 44) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4423,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5748 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2217,Z6564,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4954,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R Z5990 u68 68),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6716 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z7575 u92 92) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z5138,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u22 Z2757 22),(R Z6846 u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3503,Z7695,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z744 79),(R Z5550 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6411,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2966,Z6999,Z2966,Z2966⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,Z6436,Z1989,Z1989⟩,⟨Z2984,(R Z7027 u44 44),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),(R Z4737 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5764 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2225,Z6579,Z2225,Z2225⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨Z465,(R Z4968 u90 90),Z465,Z465⟩,⟨Z1494,(R Z6007 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z6722 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7585 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5147,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1735 u38 38),Z6136,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2781,(R Z6855 u68 68),Z2781,Z2781⟩,⟨Z3530,(R Z7709 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5607,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z6475 u44 44) u92 92),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7067 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4809 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R (R Z5834 u48 48) u112 112),Z1289,Z1289⟩,⟨(R Z2293 u112 112),(R Z6620 u116 116),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3210,(R Z7343 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4998 u48 48) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1512,Z6032,Z1512,Z1512⟩,⟨(R u113 Z2573 113),(R Z6747 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z7631 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z690,Z5191,Z690,Z690⟩,⟨Z1800,(R Z6234 u83 83),Z1800,Z1800⟩,⟨(R u127 Z2834 127),Z6890,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,Z7737,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1026 22),Z5653,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2122,Z6503,Z2122,Z2122⟩,⟨Z3073,(R Z7110 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z364,Z4856,Z364,Z364⟩,⟨Z1364,Z5868,Z1364,Z1364⟩,⟨Z2345,(R Z6675 u44 44),Z2345,Z2345⟩,⟨Z3228,(R Z7394 u83 83),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z550 79),(R Z5041 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6068,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2658,(R (R Z6813 u44 44) u68 68),Z2658,Z2658⟩,⟨Z3395,(R Z7651 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z711,(R (R Z5504 u48 48) u112 112),Z711,Z711⟩,⟨(R u104 Z1855 104),(R (R Z6284 u83 83) u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6945,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3633,(R Z7763 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3883,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R Z5713 u48 48) u112 112),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2155,Z6540,Z2155,Z2155⟩,⟨(R u63 Z3125 63),(R Z7132 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4903,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R Z5960 u68 68),Z1413,Z1413⟩,⟨(R (R Z2397 u106 106) u112 112),Z6700,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7450 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z595,(R (R (R Z5111 u48 48) u90 90) u112 112),Z595,Z595⟩,⟨(R Z1631 u24 24),Z6098,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6831 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,(R (R Z7682 u92 92) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z5531 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6338 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2940 113),Z6986,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3680,Z7839,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2004 104),Z6444,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2989,(R Z7031 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u22 Z250 22),(R Z4744 u106 106),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1254,Z5774,Z1254,Z1254⟩,⟨Z2236,(R Z6591 u116 116),Z2236,Z2236⟩,⟨Z3194,(R Z7296 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z477,(R (R (R Z4975 u48 48) u90 90) u112 112),Z477,Z477⟩,⟨Z1499,(R (R Z6012 u44 44) u68 68),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z7589,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5165 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R u102 Z2791 102),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3538,(R Z7723 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5628 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,(R (R Z6482 u92 92) u116 116),Z2084,Z2084⟩,⟨(R u63 Z3037 63),Z7078,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1295,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1295,Z1295⟩,⟨Z2303,Z6628,Z2303,Z2303⟩,⟨Z3215,(R (R Z7350 u83 83) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z512,(R Z5005 u106 106),Z512,Z512⟩,⟨Z1516,Z6043,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6781 u68 68) u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3328,(R (R Z7638 u44 44) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z694,Z5431,Z694,Z694⟩,⟨Z1813,(R (R Z6246 u83 83) u92 92),Z1813,Z1813⟩,⟨(R u127 Z2846 127),(R Z6898 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z7745 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5665 u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2131 u106 106),(R Z6515 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3092 u44 44),(R (R Z7115 u92 92) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4864 u48 48) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5872,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2355,(R (R Z6680 u44 44) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R Z7424 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5051 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),(R (R Z6818 u68 68) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3413,(R Z7659 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z716,(R Z5511 u90 90),Z716,Z716⟩,⟨(R Z1892 u38 38),(R Z6292 u83 83),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6968 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3641,(R Z7767 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4033 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z6552 u44 44),Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z7136,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4911,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R Z5971 u68 68),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6706 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7487 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z5120 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1655 u92 92),(R Z6108 u83 83),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2738 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,(R (R Z7686 u92 92) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1955 102),Z6343,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),Z6991,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3697,(R (R Z7846 u44 44) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z5588,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),(R Z6454 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,Z7036,Z3002,Z3002⟩⟩,⟨⟨(R u22 Z264 22),Z4750,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1260,(R (R Z5784 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2241,Z6599,Z2241,Z2241⟩,⟨Z3198,(R (R Z7332 u83 83) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z482,Z4980,Z482,Z482⟩,⟨Z1504,(R (R Z6020 u68 68) u116 116),Z1504,Z1504⟩,⟨Z2541,(R (R Z6736 u68 68) u92 92),Z2541,Z2541⟩,⟨(R Z3316 u112 112),Z7595,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5175 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z6155,Z1786,Z1786⟩,⟨Z2806,(R Z6879 u68 68),Z2806,Z2806⟩,⟨Z3543,(R Z7727 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3831,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5639 u48 48) u112 112),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2095,(R Z6487 u92 92),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z7097,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4831 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,(R Z5851 u106 106),Z1304,Z1304⟩,⟨Z2326,Z6659,Z2326,Z2326⟩,⟨Z3220,(R (R Z7357 u44 44) u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z519 15),Z5011,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1520 22),(R Z6054 u92 92),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2598 49),(R Z6789 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7642 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z5450 u48 48) u112 112),Z702,Z702⟩,⟨Z1818,(R Z6254 u83 83),Z1818,Z1818⟩,⟨(R u127 Z2852 127),(R (R Z6920 u83 83) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R Z1075 u81 81),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2141,(R Z6522 u116 116),Z2141,Z2141⟩,⟨Z3109,Z7119,Z3109,Z3109⟩⟩,⟨⟨(R u88 Z393 88),(R Z4887 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,(R Z5935 u44 44),Z1397,Z1397⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6686 u44 44),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),(R (R Z7431 u92 92) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z576,Z5056,Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R (R Z6823 u68 68) u92 92),Z2700,Z2700⟩,⟨Z3434,(R (R Z7673 u44 44) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z720,(R (R (R Z5517 u48 48) u90 90) u112 112),Z720,Z720⟩,⟨Z1897,Z6310,Z1897,Z1897⟩,⟨Z2912,(R Z6974 u92 92),Z2912,Z2912⟩,⟨Z3649,(R Z7794 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4175 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R (R Z5743 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2210 u44 44),(R Z6559 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7160 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4919,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R (R Z5983 u68 68) u92 92),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6711,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7570 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z5128,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6121 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6843 u44 44) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z7692 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5544 u90 90) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6406,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6996 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3716,(R Z7850 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z5601 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6464 u92 92),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7058 u83 83),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4761 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5824 u48 48) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2288,(R Z6611 u44 44),Z2288,Z2288⟩,⟨Z3202,(R (R Z7339 u83 83) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z486,Z4988,Z486,Z486⟩,⟨(R u22 Z1508 22),(R Z6026 u68 68),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2546 49),(R Z6742 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7620 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z684,(R (R Z5187 u48 48) u112 112),Z684,Z684⟩,⟨Z1791,(R Z6160 u116 116),Z1791,Z1791⟩,⟨(R u63 Z2820 63),(R Z6883 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3566,Z7732,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R (R Z5648 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,(R Z6492 u92 92),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7105,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4842 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5859 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2340,Z6667,Z2340,Z2340⟩,⟨Z3224,(R Z7387 u83 83),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5032 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1542,Z6062,Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R Z6807 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R (R Z7647 u44 44) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z707,(R (R (R Z5490 u48 48) u106 106) u112 112),Z707,Z707⟩,⟨Z1834,(R Z6264 u83 83),Z1834,Z1834⟩,⟨Z2870,(R Z6931 u83 83),Z2870,Z2870⟩,⟨Z3618,(R Z7759 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,⟨(R u22 Z1096 22),Z5700,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2145,Z6535,Z2145,Z2145⟩,⟨(R (R Z3121 u92 92) u116 116),Z7127,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4898 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5955 u68 68),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R Z6692 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),(R Z7441 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5103 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),(R Z6091 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z6827 u68 68) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3441,(R (R Z7678 u44 44) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u15 Z726 15),(R Z5521 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),Z6328,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2927 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3665,(R Z7835 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5749 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2218,Z6566,Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z7165 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,Z4956,Z455,Z455⟩,⟨Z1480,(R Z5991 u68 68),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6718 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7576 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5141 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u22 Z2766 22),(R Z6847 u68 68),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5559 u90 90) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6412,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2972,Z7000,Z2972,Z2972⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30999 ok30999)
