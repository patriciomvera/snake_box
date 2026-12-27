import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 7453331375972059414570) (lf 90117)) (node (lf 846764701413228684) (lf 9150485864056349065240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 581699) (lf 747678908379611156) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 891787499184635912) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 3342691) (lf 103360267681852) (lf 84122371432581)) (node (lf 3825524745) (lf 927840484519739436) (lf 3825524745) (lf 3825524745)) (node (lf 128106595131529) (lf 1004406082405629994) (lf 128106595131529) (lf 128106595131529)) (node (lf 1076488969238724782) (lf 909804095912099852) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745222795) (lf 117658683621420) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 7527172402059630149686) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396716465226540220488) (lf 1044957722250641476) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872528070710259515496) (lf 1044916484390387732) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159239) (lf 810727101253910544) (lf 12282159239) (lf 12282159239)) (node (lf 3825639449) (lf 136354475212912) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 7305577260705321746440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 945866977925742628) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1098971775352143914) (lf 1204363)) (node (lf 1269911) (lf 810733698323677212) (lf 1269911) (lf 1269911)) (node (lf 13490495621) (lf 122605479362580) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 6936642381429482881036) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3449251) (lf 1098986069003206724) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1117002666804314156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1004406082942500914) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 891794094777729044) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 819754099167117364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661720085) (lf 9298059835337991585850) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 945866978798223434) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 1098969576328445988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893333) (lf 9150503874056812068880) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1004393985495842824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788972978204) (lf 945830694041714696) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326211) (lf 6936741474914936373286) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 1044932977064804402) (lf 4630814725)) (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 122608834625572) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355080093896) (lf 1098955282677268492) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217707533) (lf 10939293740) (lf 134148203970640) (lf 42334217707533)) (node (lf 25841409253391) (lf 7379508373079091216430) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140421) (lf 122607895183416) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104664576181) (lf 6936741465019331723284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 1008926176720928840) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672326) (lf 115455097012306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 909824986230177828) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 783709901133545496) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 122604674056200) (lf 33539064504365) (lf 33539064504365)) (node (lf 843843) (lf 7305676339897124077576) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 8560118003799113007142) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 909828285973217336) (lf 10134560903)) (node (lf 1368103) (lf 1008919576698273820) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1004406082137194534) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554170441932) (lf 828739302619283468) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 702640716170477700) (lf 107212585173016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439150206995) (lf 1008916279773954100) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405532717199) (lf 945859282216828988) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986667575) (lf 828743701471100948) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 123159665205334) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669463) (lf 8043744299713359953998) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255833) (lf 6789032397843495747592) (lf 15101255833) (lf 15101255833)) (node (lf 1056863) (lf 909830483788398628) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 7379508360984463310872) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058205) (lf 1004410478438940684) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 3375401) (lf 945847186716491814) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 7453367404769078444074) (lf 155655)) (node (lf 778273) (lf 9150503878454858579992) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 1004400583371014164) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 9002920909869565952008) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 3441009) (lf 1098981670956793916) (lf 7379382255801213173892)) (node (lf 7046897701) (lf 98963563118636) (lf 7046897701) (lf 7046897701)) (node (lf 50033081294923) (lf 1004411579963850794) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323209296) (lf 1044912086343876620) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 15033983020) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 7896125297933001785398) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396716465226405969936) (lf 1004413780866187334) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13872528070710125199416) (lf 9003056024455457079316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1253401) (lf 1116971880478507024) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 122605479125012) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 666607517815701512) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050849) (lf 115454224498724) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3178821) (lf 828760193340211250) (lf 1597587)) (node (lf 1826967) (lf 7379481341585722294300) (lf 1826967) (lf 1826967)) (node (lf 8412634141899923931268) (lf 1099000914557960212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032807) (lf 9002677717688710758412) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476787339) (lf 3187075) (lf 1044943972181082182) (lf 11476787339)) (node (lf 1053944579064422562) (lf 123158993141804) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 122607492628530) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 81370034765844) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 963877534721294388) (lf 5570453523) (lf 5570453523)) (node (lf 93089501971846011145191444) (lf 1135030263882940474) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728661) (lf 1044946171204460618) (lf 1728661) (lf 1728661)) (node (lf 8389615707) (lf 882798990016725028) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349909) (lf 1008926172962832400) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399583387) (lf 1004406080123928584) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 6272640657369000624136) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 765703202292449318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 846777890384609336) (lf 10000375941)) (node (lf 303139) (lf 8043681221830785957916) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 14965932068) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 7231871351402665394188) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 123156242235408) (lf 1099005860212703324) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 900815590502498350) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 122607895281720) (lf 13758980293) (lf 13758980293)) (node (lf 139104933028021) (lf 9002776801278559600660) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931262867980292) (lf 1116994973108994106) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319124) (lf 1135030264822464584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577650899) (lf 1098993765584724050) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558109) (lf 1098976173398310948) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698127515) (lf 918817891967926296) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1098953083654496264) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8560054936911655288840) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 846767994779959334) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 1044936275599687736) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 123155772211228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 1004411579695415334) (lf 57729796874309) (lf 57729796874309)) (node (lf 138554170441932) (lf 9002839847275296391180) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 918820095555379332) (lf 878300893853155356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619602099) (lf 1008918478797242420) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998018190) (lf 1044957721713770556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 7305757411287486660628) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 15033983088) (lf 1677910023) (lf 1677910023)) (node (lf 135801968320663) (lf 9298140911126400680014) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040009) (lf 7453115184498247565320) (lf 2040009) (lf 2040009)) (node (lf 115457138689183988937637950) (lf 1098981670956531748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 810731503327019032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429913244) (lf 1004413776973873164) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 846751502105542664) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 9003056034351061729318) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8560181056392919564330) (lf 1138821)) (node (lf 778263) (lf 1008923974476415000) (lf 778263) (lf 778263)) (node (lf 11953940561512800755778) (lf 1004410478975811604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1098953083654373384) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609028) (lf 3539313) (lf 9002902928456405270596) (lf 900803498022609028)) (node (lf 1333122668064718884) (lf 100063074762796) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 99740291233317385855918146) (lf 945849386612178986) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 1044912086343974924) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728588) (lf 136352529055788) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987412517) (lf 1008923976489680950) (lf 64324987412517) (lf 64324987412517)) (node (lf 63227757748243) (lf 108858027245638) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775456441) (lf 846767993437601828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84626873552489231146975240) (lf 1008905282241593360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622839) (lf 122608834625599) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331803290) (lf 765686706262540296) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105569) (lf 115454895603748) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 846774591849726002) (lf 1409359877)) (node (lf 2214830097) (lf 7527082315773431414812) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 122607492284452) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161865) (lf 846753699786424332) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624500363) (lf 3416479) (lf 111056849076298) (lf 13624500363)) (node (lf 33538124898341) (lf 113257214492716) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478159274122) (lf 1004406083345154104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 6789149498030877360148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 107214464221236) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1008918480139419720) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007237) (lf 115455096930384) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 945849385739436068) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393365) (lf 6641530511643681980440) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 1004411577682149384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 7748380183268449107976) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7231925408891845099558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3211601) (lf 7305793459875714990136) (lf 1105927)) (node (lf 1368227) (lf 9298059818845317169180) (lf 1368227) (lf 1368227)) (node (lf 8486466157489772093634) (lf 14966030372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925291) (lf 7453250294686092181516) (lf 1925291) (lf 1925291))) (node (node (lf 81000834017453136398098436) (lf 107212584615960) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040452263) (lf 1117015864568119342) (lf 16040452263) (lf 16040452263)) (node (lf 112713499443340) (lf 1099000916973879352) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664461493) (lf 801722102901522452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312403) (lf 123158725681224) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 927853680941187148) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 134148203995228) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599029) (lf 909828284765110308) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 83570400264216) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 122604942032908) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 801715505831755784) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 9002857875967457067046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 1098979471933538360) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 9298275991627431346204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 945847187588923430) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 8560136003903971360780) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 981891931620196380) (lf 5301723147) (lf 5301723147)) (node (lf 133602945163411) (lf 1008923976355463220) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523155985) (lf 1004413780731969604) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781943) (lf 9002857866071852417044) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 1008889889078575120) (lf 5838659591) (lf 5838659591)) (node (lf 1107986675685179542) (lf 1117005965339525198) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101141145) (lf 8559919828922833928200) (lf 15101141145) (lf 15101141145)) (node (lf 2105567) (lf 1044942872669356068) (lf 2105567) (lf 2105567))) (node (node (lf 103914386186381) (lf 9150404799263056248856) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 1004418175020449804) (lf 1548473) (lf 1548473)) (node (lf 7852564549) (lf 9002857859474782650376) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 9002812842170206535722) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 93464663031850) (lf 1138823)) (node (lf 1319067) (lf 1117015863091724312) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 81370236452884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1098953083654471688) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3342709) (lf 9002920942854914785348) (lf 2885804043)) (node (lf 58827026571307) (lf 918844280247222316) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 1044928579018416170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 801722100888141844) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 878304193596047406) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524332597) (lf 1135030263614505014) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668770955282) (lf 1098987168514957382) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114409) (lf 91264834125860) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598984) (lf 1008916277358034960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116994424628740248) (lf 1004379691844468744) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718605853) (lf 882780298319003656) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 134148203970596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 8560172053591711318066) (lf 2483134469)) (node (lf 1319069) (lf 810733702350274588) (lf 1319069) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 122608163455012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 76971182948364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957888523) (lf 3383707) (lf 115454895603792) (lf 24740957888523)) (node (lf 1351112876580225060) (lf 15033303084) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 44535388921869) (lf 1004411580903374904) (lf 44535388921869) (lf 44535388921869)) (node (lf 13724936103172250566708) (lf 8560036929110215540756) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 14161240211) (lf 14161240211)) (node (lf 134702322573461) (lf 8043708267617806041160) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154513055892) (lf 127550328922192) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 828760191729549348) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 1008892088638734360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 122604673957896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 6567806576947399835656) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 7305739406784581795878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 8560172056890246201400) (lf 4764852231)) (node (lf 6778363941) (lf 1008918477186629660) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489704943750) (lf 134155384815652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 900827138058944536) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433745) (lf 7527172400960118521908) (lf 1433745) (lf 1433745)) (node (lf 100949364644900102929465358) (lf 1004411581171810364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 123159128072270) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 123158993436748) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040023) (lf 5460866824533992112136) (lf 2040023) (lf 2040023)) (node (lf 16980549821) (lf 1044936275599491108) (lf 16980549821) (lf 16980549821))) (node (node (lf 15944730714125) (lf 783709905562746904) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 1004400582834143244) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 9002893904764476096550) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 8560172059089269456956) (lf 4899086345)) (node (lf 8486322024707295297670) (lf 1116988373152940076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 1044957720237375526) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 882782498147827724) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 98966985670700) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1117015864970772532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1004418178778546244) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440393833) (lf 9002902902068126203924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282175639) (lf 7895909104260166680592) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136309) (lf 1135030265761988694) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 6272559592575707807752) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 108857825738788) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 7527172385566955733016) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105529) (lf 1044957718492545036) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 828755795293700138) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 846770193803214890) (lf 155653)) (node (lf 846763051944411276) (lf 7600977376260437671960) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 1004393986301149204) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 8560181037701221892104) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3285391) (lf 1044938474622943292) (lf 110510650499205)) (node (lf 7046897703) (lf 963869282075574316) (lf 7046897703) (lf 7046897703)) (node (lf 15638012041) (lf 882798991828877354) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 909804096717406220) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 119857706909740) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 7896107283534492270646) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396576851988690042896) (lf 1098986069003329604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872528070710259515448) (lf 1098959680724140052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 900799095143497744) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 138553498501232) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 7453151213295266594824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 111056849027108) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3178813) (lf 9003056036550084984874) (lf 1335435)) (node (lf 1269903) (lf 900805692213264412) (lf 1269903) (lf 1269903)) (node (lf 15369609413) (lf 1044916484390510612) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3473785) (lf 9002956971651933814852) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1135017065582231596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410282221707) (lf 1004410480989077554) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 909808493555646484) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 878301994975412276) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 1008918479199895610) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 1004418179181199434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 801734195516096548) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 8043708236831480463376) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648939) (lf 1004396184519131144) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846287601692) (lf 74772964999176) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3178765) (lf 7231889380094826070054) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 1098976173398556722) (lf 9463472261)) (node (lf 15100813457) (lf 9150422815860589019164) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 111057050353700) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080077512) (lf 6272640659568023879692) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 24740957888517) (lf 878287698908119056) (lf 1099005860212703312) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 7600869301964008489006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 945857083193573432) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 7453250299084138692628) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182728842672787832836) (lf 123157785894970) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777897163571348) (lf 9150566955237920948296) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248672278) (lf 122609640112210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 97861903990820) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 810731499300421656) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 1044909887320743944) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 7453250292487068925960) (lf 843811) (lf 843811)) (node (lf 3522841) (lf 9002839861568947552294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8560199078488010473528) (lf 11208302727)) (node (lf 3691372583) (lf 8043744272225569259548) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 882796792805621798) (lf 57729796874311) (lf 57729796874311)) (node (lf 16913350884) (lf 7748461250260765179916) (lf 16913350884) (lf 16913350884))) (node (node (lf 918813498284261508) (lf 1116982327987077144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878454323) (lf 900818889037381684) (lf 63225878454323) (lf 63225878454323)) (node (lf 1071978770998051014) (lf 1004418178241675324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 8560117993903508357140) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 123159933378650) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 1008923978100293710) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843401) (lf 6936606350433440595976) (lf 1843401) (lf 1843401)) (node (lf 1007735) (lf 103359462211620) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 7527082313574408159256) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091061) (lf 891789698409218060) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 9002839845076273135624) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 91265639776294) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 882798990822244394) (lf 286739)) (node (lf 221199) (lf 1008919576429838360) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1004403881905946644) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 945830694042075144) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3457393) (lf 9003056046445689634876) (lf 900799099506311300)) (node (lf 7046733833) (lf 927841584031383596) (lf 7046733833) (lf 7046733833)) (node (lf 58829979623499) (lf 1004413778987139114) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200673872) (lf 1098955282677628940) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1187857) (lf 10939662380) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1008918478931460150) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 108858027147334) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 765703198936973348) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 7379508356586416799760) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 122606687084582) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331868874) (lf 8559955857719852957704) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 6174670884) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8560118010396182773810) (lf 7158066364012550996100)) (node (lf 1826959) (lf 9150368772665060474908) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 122606686879780) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 747674506507878412) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624270987) (lf 3219847) (lf 1098987168514834502) (lf 13624270987)) (node (lf 1053937981793255562) (lf 112157702848556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 1044932977064927282) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 1044916484390027284) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 981891933230809140) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 9298276008120105762874) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443400389) (lf 1044957722653294666) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 891806189405683748) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 123154966904848) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393259) (lf 882780300131205128) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 6789149491433807593480) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 8560054953404329705510) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 846777891189915704) (lf 13221601413)) (node (lf 319523) (lf 1008916278163341340) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 115455096930340) (lf 127007083520135) (lf 127007083520135)) (node (lf 1958123) (lf 747674509326467084) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017446539126980612) (lf 123158389719056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 918829989012013102) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 1044936275599810616) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114405) (lf 6789203541226405904404) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931263069331460) (lf 963880284506996808) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098981675319574676) (lf 9298276015816687157320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16577650887) (lf 1099000918718709842) (lf 16577650887) (lf 16577650887)) (node (lf 68727329235005) (lf 846777889042399268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 927825091356885016) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1099000913752653832) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 9002776794681489833992) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 7748479278952925855782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 1098979471933440056) (lf 11208417415)) (node (lf 100617059360903) (lf 1117015863360159772) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1004413778718703654) (lf 44535120437257) (lf 44535120437257)) (node (lf 16913301708) (lf 7231970430594467725324) (lf 16913301708) (lf 16913301708))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 100617462112403) (lf 1008919578308886580) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092016033906830) (lf 891820484734795844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 7453331363877431509012) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 136354475827320) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 123159127654478) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1646745) (lf 630578719991365640) (lf 1646745) (lf 1646745)) (node (lf 2105595) (lf 891820483057057828) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 7379517368183718068248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 76972189941772) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 7748479262460251439112) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 7453286339975785627690) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 909820588586516522) (lf 1204357)) (node (lf 516111) (lf 1008926173499703320) (lf 516111) (lf 516111)) (node (lf 11953832472922519257092) (lf 1004411578487455764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 945830694713180168) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3178869) (lf 909834882237677636) (lf 1138699)) (node (lf 1333122668064702472) (lf 1116992771199516716) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 99739700883462732043010058) (lf 1004418177033715754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896979) (lf 1098955282677727244) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389081661512728584) (lf 138549404860460) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 1008926175512969270) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512453668972421186) (lf 122608834805830) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130745) (lf 882796790993436708) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 810727105280507920) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416622745) (lf 122609103093823) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 801715503818375176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 1044950569250865188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8560136024794692288562) (lf 2483101701)) (node (lf 2214797329) (lf 7896017197248293535772) (lf 2214797329) (lf 2214797329)) (node (lf 47834057990151) (lf 101159298072612) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032777) (lf 882782497342259212) (lf 8121032777) (lf 8121032777))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 1044946171204337738) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1117005965339246636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 882806688410271800) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250681444) (lf 6936723450620822208532) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 1135014320561684532) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 918844282663174216) (lf 134702591025331) (lf 134702591025331)) (node (lf 1613973) (lf 122609640030288) (lf 1613973) (lf 1613973)) (node (lf 16980599019) (lf 93464662720548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 6862891440528599253016) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109979) (lf 909801897895477256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 747672311108517896) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 9002812839971183280166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 7453367412465659838520) (lf 2617319431)) (node (lf 1400995) (lf 7600977378459460927516) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 127550328922148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 765688907835981836) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 810737553325326360) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 1116988373153480750) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 882808887433527356) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 8560090972305744085012) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 109964249923656) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 9150512914241415659596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 134155384815708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 101160438923300) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 1116976278525018136) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950124) (lf 1004393985764278284) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925351) (lf 8560090965708674318344) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 7453367402570055188518) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3277149) (lf 9003056044246666379320) (lf 1122313)) (node (lf 1035927981531652258) (lf 810743593928343596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147973) (lf 1004418176765280294) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 9002857861673805905932) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154239495) (lf 123158389817372) (lf 3154239495) (lf 3154239495)) (node (lf 133603213598867) (lf 1008926175378751540) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 107758515519556) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 882786896999645204) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 6641530507245635469328) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 1008926177660452950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711753881) (lf 9002641686692668473352) (lf 16711753881) (lf 16711753881)) (node (lf 2056439) (lf 1098986069003108388) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 1008908581313396760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548449) (lf 76972190040076) (lf 1548449) (lf 1548449)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 6936804527508742930474) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1044928579018293290) (lf 1204359)) (node (lf 1319063) (lf 1135030261601239064) (lf 1319063) (lf 1319063)) (node (lf 13758963909) (lf 122605479264276) (lf 13758963909) (lf 13758963909)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3252619) (lf 945863679390908484) (lf 2885902347)) (node (lf 32438747488267) (lf 927851479636181036) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416455883) (lf 1044957720505810986) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 828743699055018004) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 981891932828155950) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 1116992771199991862) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1099000917913403462) (lf 14698602707) (lf 14698602707)) (node (lf 136905641238713) (lf 945847186716147748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345582600) (lf 7600977371862391160848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 666607518017028104) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 891787497707962376) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 1099005860212703268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9002893911361545863218) (lf 4630618117)) (node (lf 15100813469) (lf 9297969746852769595420) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 107758515421220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 945832893064970252) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42333143932939) (lf 3441023) (lf 1044950569250865232) (lf 42333143932939)) (node (lf 1351112876580225036) (lf 136354475212844) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132458688581) (lf 909828286174543928) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028083) (lf 9002758786880050085908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 123158390030390) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 1008919579651063880) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 127558314950736) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 846774590507466788) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 702645112269930520) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 945830694914506760) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 6789167505832317108232) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 7453313359374526644262) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 891813886658396216) (lf 4764917767)) (node (lf 3557072901) (lf 918820093407363100) (lf 3557072901) (lf 3557072901)) (node (lf 1646665) (lf 1004396186532397094) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 6936804511016068513804) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 123155503144984) (lf 112709673787525) (lf 112709673787525)) (node (lf 1425552) (lf 7600959377255090946100) (lf 1425552) (lf 1425552)) (node (lf 100949364644900102929432590) (lf 909830485197799484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147495) (lf 7305739396888977145876) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 123159128334414) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669491) (lf 1117015866581385292) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761433) (lf 630578717038575624) (lf 1761433) (lf 1761433)) (node (lf 1153060609606975676) (lf 1098979471933243428) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237069845) (lf 9150368770466037219352) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665309) (lf 1004403881369075724) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 7305739390291907379208) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3162467) (lf 9002893916859104002108) (lf 4899151881)) (node (lf 3825524773) (lf 819754091852234796) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 1098969576328912934) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 882782498953134092) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 107214463729708) (lf 9731956871) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1135030263480287284) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 107758515617860) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528440295481) (lf 909808494763917332) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 1008892088101863440) (lf 14429659287) (lf 14429659287)) (node (lf 3825655833) (lf 123159932960858) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 6567707497755597504520) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023647) (lf 1044943972181000228) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 7896107267041817853976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750106329248) (lf 1098955282677751820) (lf 140750106329248) (lf 140750106329248)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 8560118005998136262698) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3227955) (lf 846770194608521258) (lf 286725)) (node (lf 846764701413179532) (lf 1008918476918194200) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 680003) (lf 765693306889125908) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9002902895471056437256) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3375473) (lf 1098981670956695612) (lf 110511187435657)) (node (lf 7046750217) (lf 981883680853491756) (lf 7046750217) (lf 7046750217)) (node (lf 1044945627757707400) (lf 1004410480452206634) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657386792662138960) (lf 8560199054298754662412) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11745222791) (lf 119859854393388) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 900819988549009462) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901283135817486237712) (lf 1099000917779185732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466164280) (lf 8560235087493820203028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 918813493921415184) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119897) (lf 1135043460572610680) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 666607517010395144) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 1044946171204288548) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6936804531906789441586) (lf 1597579)) (node (lf 1826971) (lf 981870486713892892) (lf 1826971) (lf 1826971)) (node (lf 13758931077) (lf 1044957719029415956) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 666609716033650700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3506553) (lf 1044942872669552708) (lf 11476770955)) (node (lf 129204361715851) (lf 927853678659469356) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314800843) (lf 1004411580500721714) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 81369229459476) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 837768497676632116) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 1008923976758116410) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728709) (lf 111057050501194) (lf 1728709) (lf 1728709)) (node (lf 16712016057) (lf 828755793682972708) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393367) (lf 1008919575892967440) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1004400582565707784) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1044909887320260616) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 1044932977064902706) (lf 10000343173)) (node (lf 1843361) (lf 7527172387765978988572) (lf 1843361) (lf 1843361)) (node (lf 113812943986823) (lf 122609103093796) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 6789149493632830849036) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 89619861700624) (lf 1044950569250947154) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 1008906383766503470) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140365) (lf 1004418177973239864) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104933028069) (lf 765693306687799316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931263069331474) (lf 123158390063162) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1098981675520925874) (lf 123158725001288) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104422856248573974) (lf 1044950569250971730) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 945853783786012708) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 819738698689380376) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 1044957718224109576) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 765686708812726280) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 7231970444888118886438) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 945857082321141816) (lf 13355786375)) (node (lf 6912598055) (lf 1008923974744850460) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 1004410480183771174) (lf 44535120453641) (lf 44535120453641)) (node (lf 15705342156) (lf 828739303424589836) (lf 15705342156) (lf 15705342156))) (node (node (lf 918820095555379338) (lf 89620667007004) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 9298059832039456702516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999912930287337614) (lf 122608163717180) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 9002839851673342902292) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 123159933640794) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 1008926177123582030) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040033) (lf 7231754255613330292744) (lf 2040033) (lf 2040033)) (node (lf 974943) (lf 103360267517988) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 7600869289869380583448) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1004411577950584844) (lf 16980091037) (lf 16980091037)) (node (lf 1597603) (lf 7231970428395444469768) (lf 1597603) (lf 1597603)) (node (lf 3457321) (lf 1044926379995037734) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 8560172049193664806954) (lf 77978150488493595035746308)) (node (lf 778267) (lf 927825093638864920) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 74772965359624) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 3482023) (lf 891820483728162884) (lf 900803497552822404)) (node (lf 7046897673) (lf 963870381587218476) (lf 7046897673) (lf 7046897673)) (node (lf 58829979639883) (lf 93464864358442) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 8560235083095773691916) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 13087146028) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 918834387058524214) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 122608834707526) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554745) (lf 801731996492808228) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143619751945) (lf 7527082309176361648144) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 122607895044152) (lf 136901614297269) (lf 136901614297269)) (node (lf 999919527894007962) (lf 9002677715489687502856) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018081) (lf 127550328799268) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3227973) (lf 9002839868166017318962) (lf 1089541)) (node (lf 999887088542466190) (lf 6862999529118679597084) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 47834058006599) (lf 93464864047140) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 765688905285795852) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3375485) (lf 9002956972751445442630) (lf 11476885643)) (node (lf 1053944578863022218) (lf 1117004865827602476) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 1044957721042681906) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056519836713138) (lf 1098959680723779604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 123157383241780) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 7600977402648716738632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14161584277) (lf 1098989367538212938) (lf 14161584277) (lf 14161584277)) (node (lf 8255266907) (lf 909820588183601188) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715094446217) (lf 1117015862554853392) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 1004410478170505224) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 6936723444023752441864) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 6789203551122010554406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 8560136028093227171896) (lf 13221666949)) (node (lf 352291) (lf 900805694897848348) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 122609640030244) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 8560036924712169029644) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017453136398098442) (lf 734172511369134104) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 9150503890549486485550) (lf 16040452267) (lf 16040452267)) (node (lf 13758980237) (lf 1044957721445335096) (lf 13758980237) (lf 13758980237)) (node (lf 16712114357) (lf 6936777493816350752788) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 981894683016511560) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520925844) (lf 8043708269816829296716) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430036119) (lf 127550328922204) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619388) (lf 882806686598234148) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 963853888912719896) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 1004384090159480844) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 6789203534629336137736) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 846767995585265702) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8560235107285029503032) (lf 13355901063)) (node (lf 127005875364007) (lf 1135030261869674524) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 91265841102886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 846753701128798220) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 927840486801653812) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 1004411581708681284) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 846758099175309332) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 5756068777307456864272) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 1117015866715603022) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2039961) (lf 7748263089678137262088) (lf 2039961) (lf 2039961)) (node (lf 2105591) (lf 909834881834975268) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 1008906382290108440) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 122604942393356) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 846751502910849032) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 7748434245155675324458) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 8560199070791429079082) (lf 1335429)) (node (lf 778255) (lf 9150566928849641881624) (lf 778255) (lf 778255)) (node (lf 97926681079912863791333380) (lf 909808494965243924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8560235080896750436360) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3277173) (lf 909834883042984004) (lf 2885787659)) (node (lf 1400875) (lf 900822184887795756) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 93464864456746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332435) (lf 9003056020057410568204) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956877) (lf 878300895061114926) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 123157517041718) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470404365078690807826) (lf 1044943972181205062) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018101) (lf 891803990382395428) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598996) (lf 7527172381168909221904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 127558314950719) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 828737101985251336) (lf 68725718605901) (lf 68725718605901)) (node (lf 3187075) (lf 1098993765584617508) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 9002857882564526833714) (lf 4630585349)) (node (lf 10805813401) (lf 8043591149838238384156) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883271) (lf 122607894986788) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904835915977) (lf 891789696731217932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3539325) (lf 9002956974950468698186) (lf 1155085)) (node (lf 33538124898317) (lf 123159664312364) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 1004410481391730744) (lf 44535388921925) (lf 44535388921925)) (node (lf 13724918087124272316468) (lf 7231871355800711905300) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 9150503904843137646664) (lf 103915996995733) (lf 103915996995733)) (node (lf 2007189) (lf 6376095824) (lf 2007189) (lf 2007189)) (node (lf 16980599003) (lf 1044928579017981988) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 7526974227183351070744) (lf 12416458905) (lf 12416458905)) (node (lf 846779546229620890) (lf 1004413776705437704) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589668512) (lf 8560036922513145774088) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293461) (lf 6936804525309719674918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 882806687403638840) (lf 4764803079)) (node (lf 1466531) (lf 7896125283639350624284) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 127558314950692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 765688908641288204) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 819744752580083736) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7379517383576880857140) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 1004410481660166204) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547829) (lf 9002812830075578630164) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 123158993854540) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 1008923977966075980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843415) (lf 1099005860212703327) (lf 1843415) (lf 1843415)) (node (lf 17249050869) (lf 945857082320945188) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 6641611576436974796824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107381) (lf 765688908842614796) (lf 12685107381) (lf 12685107381)) (node (lf 1990887) (lf 9002812823478508863496) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 882796791798988838) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677860873) (lf 3293533) (lf 7305793462074738245692) (lf 1677860873)) (node (lf 1035923583015338118) (lf 123156979630124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 91265841201190) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 7305793435686459179020) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 89620667564060) (lf 5301723143) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 9298140896832749518900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 122608700489796) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150697582724241866934) (lf 8560172037099036901396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 7379400270195359711248) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 9150566962934502342742) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 666607514057605128) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056431) (lf 108857020432420) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 837753101091291160) (lf 103914654638229) (lf 103914654638229)) (node (lf 2105533) (lf 122604942491660) (lf 2105533) (lf 2105533)) (node (lf 6778560549) (lf 882780299124572168) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 7231952432688632627242) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 8560235099588448108586) (lf 1335431)) (node (lf 1319055) (lf 1116976278525575192) (lf 1319055) (lf 1319055)) (node (lf 112713432342661) (lf 945837291984273428) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 666609713080860684) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033385995) (lf 3375481) (lf 107758314192964) (lf 5033385995)) (node (lf 58827831894059) (lf 123158724673580) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 1099000916034355242) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 846758097832935444) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 123156980588590) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 7527172404258653405242) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 111057050402890) (lf 14430134419) (lf 14430134419)) (node (lf 16712114361) (lf 91265639432228) (lf 16712114361) (lf 16712114361))) (node (node (lf 84122774184073) (lf 1008918476381323280) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 1004384089891045384) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287716428) (lf 909801896485879816) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3293443) (lf 6567806593440074252326) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 9002902918560800620594) (lf 2483200005)) (node (lf 10805780625) (lf 7379517370382741323804) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821732469624815622) (lf 122608700391460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 76971988254732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740957921293) (lf 3506559) (lf 1098993765584617552) (lf 24740957921293)) (node (lf 1351112876580175884) (lf 138553498501164) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 42336231399437) (lf 1004413779926663224) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 6567806583544469602324) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 100066497790006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 8043744296414825070664) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426781003847) (lf 134148203995216) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 882803388063301668) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 9150287705672744402968) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 1004418174752014344) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 6936741458422261956616) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 828753596270444582) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 6778429477) (lf 9150503880653881835548) (lf 6778429477) (lf 6778429477)) (node (lf 44535120453701) (lf 1004400584578973734) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980467917) (lf 7231952416195958210572) (lf 16980467917) (lf 16980467917))) (node (node (lf 112710479126669) (lf 123155503407128) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 7896107282434980642868) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 1004413780195098684) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 7453313349478921994260) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 981902379597906006) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1135030265090900044) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255881) (lf 6124949611188743929864) (lf 15101255881) (lf 15101255881)) (node (lf 1056887) (lf 882808885621522468) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 6715425574329711493144) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 1004406080392364044) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 828737103596027912) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 909818389563260966) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 891816085681651772) (lf 84122371432583)) (node (lf 2617548809) (lf 900818886352863276) (lf 2617548809) (lf 2617548809)) (node (lf 15638012101) (lf 1099000915765919782) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 100066497314860) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1135006070466281524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 122608700588100) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926621122665) (lf 9002920916466635718676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 702640714223419408) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 1117015867520909402) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 6789068426640514777096) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958111) (lf 1098987168514752548) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 1008916277894905880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 1099000914021089292) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269)) (node (lf 3440943) (lf 9002839863767970807850) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 8560136020396645777450) (lf 90119)) (node (lf 270359) (lf 918817894384107544) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 1004396185324437524) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 909801896888844296) (lf 7986815079) (lf 7986815079))) (node (node (lf 684626317392527492) (lf 3408241) (lf 1044938474623041596) (lf 684626317392527492)) (node (lf 3825508361) (lf 123157382332460) (lf 3825508361) (lf 3825508361)) (node (lf 1663051) (lf 891806191083634730) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723024) (lf 76971988615180) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892706439) (lf 15033720876) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 7600977392753112088630) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540187664) (lf 909835982755938374) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13872528070710259417144) (lf 1044916484390486036) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 123154966347792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 1135043453861691504) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 7748299118475156291592) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050873) (lf 1098989367538040868) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7453313365971596410930) (lf 1335443)) (node (lf 1237135) (lf 123155771654172) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 1098959680724262932) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3539321) (lf 9003056050843736145988) (lf 13624254603)) (node (lf 837765199679471754) (lf 963882476215304236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509461643) (lf 1004418177570586674) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 945837291111481364) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 900818886352986164) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 1117015865373425722) (lf 64324987297813) (lf 64324987297813)) (node (lf 2007251) (lf 122609103241290) (lf 2007251) (lf 2007251)) (node (lf 9445854497302812360888) (lf 846770192460890148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 1008923973939544080) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001394393267) (lf 1004403881100640264) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1098953083654012936) (lf 778331) (lf 778331)) (node (lf 3260685) (lf 7748398214159633039398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 9003056040948131495986) (lf 13221568645)) (node (lf 1335331) (lf 7896107269240841109532) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 6375997476) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 6936723446222775697420) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 878300893047848976) (lf 9003056058540317540434) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 7527172397661583638574) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 101161445851192) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980582645) (lf 8560054943508725055508) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836929063844724740) (lf 102265521045562) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1117015866312949832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 1044957723190165586) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084829) (lf 1044932977064558628) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 900803493190008856) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1098953083654234120) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 765686709618032648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7305757421183091310630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 101161244426296) (lf 11208351879)) (node (lf 6912532487) (lf 1008926173768138780) (lf 6912532487) (lf 6912532487)) (node (lf 57729259986953) (lf 891803992060379174) (lf 57729259986953) (lf 57729259986953)) (node (lf 16913350860) (lf 8560117989505461846028) (lf 16913350860) (lf 16913350860))) (node (node (lf 918820095354028164) (lf 810737553593761820) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 7600977391653600460852) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998050958) (lf 1044938474623066172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 7231970434992514236436) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 15033720944) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 981897975981359182) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843353) (lf 7305541231908302716936) (lf 1843353) (lf 1843353)) (node (lf 909407) (lf 1044938474622779428) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1008905282778464280) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 909804096918732812) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 7305757404690416893960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522857) (lf 1044926379995136038) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 9002893906963499352106) (lf 1106053)) (node (lf 188431) (lf 9150512885654113337368) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 882786897200971796) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1044909887320621064) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803498022609030) (lf 3506545) (lf 8560181070686570725444) (lf 900803498022609030)) (node (lf 1333096278577676296) (lf 123157516566572) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 58829174300683) (lf 122606955659306) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852679251) (lf 9002956940865608237068) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 136350381572140) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 1008919578443104310) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618214931) (lf 1004418178912763974) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130793) (lf 828753594659684388) (lf 16712130793) (lf 16712130793))) (node (node (lf 31337759285257) (lf 7600869285471334072336) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 122608700391487) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868826) (lf 747672307484622856) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105593) (lf 134148203872292) (lf 2105593) (lf 2105593)))) (node (node (node (lf 872488965) (lf 3260741) (lf 7231970451485188653106) (lf 872488965)) (node (lf 2214830105) (lf 7379508363183486566428) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 122606955348004) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098345) (lf 828739301008506892) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624369291) (lf 3391869) (lf 9003056051943247773766) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 123159127375916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 1099000916571226162) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 6567788569145960087572) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 123158390014004) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447603) (lf 7896125307828606435400) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443400341) (lf 1099000918181838922) (lf 16443400341) (lf 16443400341)) (node (lf 8255135803) (lf 93463857414180) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876937) (lf 1135030261064368144) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 891787499385962504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 747672310303211528) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 6936777503711955402790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3178833) (lf 9002857885863061717048) (lf 882786900221427845)) (node (lf 417827) (lf 9150485866255372320796) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 6376095780) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925323) (lf 7231889365801174908940) (lf 1925323) (lf 1925323))) (node (node (lf 81000834017453136196747268) (lf 89620398571544) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 1008923975952810030) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 1098979471933562936) (lf 13758931085) (lf 13758931085)) (node (lf 16980549861) (lf 7305712375291212873748) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 123158725419080) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 1008919579919499340) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 127558314950748) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227422780) (lf 891813885987192868) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627467) (lf 123155503218712) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 76972189581324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8560136018197622521894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 1044936275599786040) (lf 13356032135)) (node (lf 127005338427527) (lf 1116978477548830748) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 122606687223846) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211023) (lf 846753701934104588) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 981870486713819164) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 9298086853637220974644) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434573) (lf 909834883244310596) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 8560136008302017871892) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 684626311150501904) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685277846) (lf 1135030265225117774) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711950537) (lf 630578720796672008) (lf 16711950537) (lf 16711950537)) (node (lf 2105583) (lf 107757508788260) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 819738702581776408) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 945832893937762316) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 8560136001704948105224) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 801734198334734378) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 9002920928561263624234) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 123155503775768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 1004413777510744084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 1044909887320719368) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3309941) (lf 8560199085085080240196) (lf 5033271307)) (node (lf 32438747504683) (lf 123157785034796) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 122606955757610) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255332403) (lf 765693303332306964) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956873) (lf 878301994572759086) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 1117015865104990262) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512451469747699730) (lf 1044957722384859206) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283577) (lf 909818389160312868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428896601853558792) (lf 8043681215233716191248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 630578720997998600) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 846751500763168776) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 127550328897572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 882803388868755506) (lf 1409392645)) (node (lf 10805813393) (lf 1008905283046899740) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 103358321360932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 909804095509135372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740152582155) (lf 3359103) (lf 9003056054142271029322) (lf 24740152582155)) (node (lf 33538124849165) (lf 123159932780588) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140427) (lf 891813887665029176) (lf 51132727140427) (lf 51132727140427)) (node (lf 13724936101522781798452) (lf 747678907372978196) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460787) (lf 7896134315027861192776) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443285653) (lf 14966030416) (lf 16443285653) (lf 16443285653)) (node (lf 16980598971) (lf 1098971775351734308) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 8043483061248158040088) (lf 12416393353) (lf 12416393353)) (node (lf 1126003273486450858) (lf 74773166686216) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 9002758780282980319240) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7231952430489609371686) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 882806688208945208) (lf 2617368583)) (node (lf 3557138469) (lf 8043699236229295472668) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 134148203995172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 8560054939110678544396) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093899) (lf 837759151089598488) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 837768494254080052) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 891816086688284732) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298276040563618513076) (lf 6936804515414115024916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516071190661) (lf 981897981551394894) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 1008926176989364300) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761481) (lf 1099005867393450088) (lf 1761481) (lf 1761481)) (node (lf 17249050813) (lf 101161244229668) (lf 17249050813) (lf 17249050813))) (node (node (lf 1286173) (lf 1008901984243531800) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1004396184787566604) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 6936804508817045258248) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 882808886426894396) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 95665028186156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012103) (lf 122606687322150) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 123157382823988) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434513) (lf 945863680263340100) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 7526974222785304559632) (lf 10268893319) (lf 10268893319)) (node (lf 3825655861) (lf 123159664525398) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 945864778902454308) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 9150422813661565763608) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515681) (lf 1044912086343999500) (lf 1515681) (lf 1515681)) (node (lf 1908965) (lf 882780299929878536) (lf 1908965) (lf 1908965)) (node (lf 3522861) (lf 7453313361573549899818) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 9002956957358282653738) (lf 1597575)) (node (lf 1826977) (lf 9298275989428408090648) (lf 1826977) (lf 1826977)) (node (lf 15369576645) (lf 1004418175557320724) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 6789068428839538032652) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3424633) (lf 1044942872669454404) (lf 5033517067)) (node (lf 90067113590792198824411146) (lf 109958679560236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455051) (lf 1004403883919212594) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 882786895388770324) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 123158389964846) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864341) (lf 1008916280176607290) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309248211) (lf 122609103142986) (lf 16309248211) (lf 16309248211)) (node (lf 17249018089) (lf 1044926379994693668) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462613) (lf 918813496337596432) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 122604673597448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567303803656044572) (lf 74772159692808) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3318163) (lf 6789167522324991524902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 9002920932959310135346) (lf 4630683653)) (node (lf 1319065) (lf 9150404801462079504412) (lf 1319065) (lf 1319065)) (node (lf 98531217821735768159698950) (lf 108858027065380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 1044912086343516172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42333143965709) (lf 3539327) (lf 127550328897616) (lf 42333143965709)) (node (lf 1433647) (lf 136347495825452) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 101161445752888) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549875) (lf 6789167512429386874900) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 1008923977697640520) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 134155384815696) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 891810587452260388) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 9297861658262689251352) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 74773166784520) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 7231889363602151653384) (lf 942183) (lf 942183)) (node (lf 3473689) (lf 828753597075750950) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 909828285167910968) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 8043708243428550230044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 1004403883113906214) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980418765) (lf 7453313345080875483148) (lf 16980418765) (lf 16980418765))) (node (node (lf 112710479093893) (lf 123158389784600) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284441139) (lf 8043681235024925491252) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 103360469008444) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 828743700665794580) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 123159664943190) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 1117004865827897420) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 6272523563778688778248) (lf 16711950551) (lf 16711950551)) (node (lf 1056879) (lf 891816085010481188) (lf 1056879) (lf 1056879))) (node (node (lf 51129505521685) (lf 6862999526919656341528) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021021) (lf 882782499154460684) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 828737104401334280) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8560199068592405823526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 8560181066288524214332) (lf 110510650499207)) (node (lf 7046750245) (lf 918833285130780716) (lf 7046750245) (lf 7046750245)) (node (lf 13490495625) (lf 1004403883382341674) (lf 13490495625) (lf 13490495625)) (node (lf 16040714415) (lf 8560181039900245147660) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 102265520603180) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 1008908583326662710) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 1044942872669577284) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306077753) (lf 81370035126292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 9150287701274697891856) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 1135030266030424154) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 6936642379230459625480) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058960071049438) (lf 111056043720740) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 846764701413228692) (lf 900803495874592792) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 122605478903828) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 891787498379329544) (lf 1876165) (lf 1876165)) (node (lf 3457327) (lf 7231970447087142141994) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p33686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x321cfc3eb073d0e861f583a08b03169c2c045418b5215022a1c5a90a8515162d4854489b716ac26d50cf89f2433a249c4030925125e20184968923100c2484519880a14628ddc253237d46e62d791baa1e716bc879518984a24622872c39321c944f6311913ca2d719248b55139881644e289dc40b2275450e3559142a25b102c896510d87fe4432899c40b226544862009120a203101c88044eb8b6613aa153c253054d0aae12982aa8553094c1544429880e10a22c5c5af0b1512c620584b08957102c25544a9881612a286cc25521b113962d984e489c716cc27144e98b6613a213bc25104ed09ce128827284f3094413c42ad84a60ab217ac25505e90be612a82f88a471034291427184a209c222bc40908ad154e2d8855285fb095417e42f784aa0bda17dc25505f50abe12982ae88b3102422c445588121152228c40908a1114e2048452895b102c25644af881612ba2c9c5af0b25163e2d7858e8b1b16bc2c645918b5e1642868c40b21a116d62d685b4a32b10248dc517584a645d22f2c5e52329081612a8204a3a701148c58164a3a30494172915102911ef645087bc84eb188c13a47cd8f9a085a8e7c03f082d47368b08416a397175436b47e391421f8a433c87910cd20464508810a393470c35a51c78d6a471620b91c39062225a8e0c125232d46fe16580a905551f8689b87e0a37b1ed444b51bb83a243ca16ac77f05aa08b28dcc06f0c4611628dbc2550e6e1cc417e51b5820a0404015441787fe105a8d9c5d7003e44d28d8c17906dd46be39a875aa35b074407c822ca35717dc31f47c9904e1f228d4c23d0371469e39b83b6a34b186431f51a382f20daa44fc8a1113d46866f78d7103c2362a8ced19d234207940f38d58a34336240f08d6ea33f186431d519d9afe358c0f18deca337018c0228086a3330b24154519787fe00fc0a39161082d46562eb801f04ed464e10c822103711fbe41287eea323087c11481b8a31f005c00f8086a31b461c8c4518b8036021a8c4c06304ed461e310861d0efd0b9612782e4a30b1cdc1dc51838f160fea8c0c045035e02328bfc37102f20604046517da122426426a90a0a2f7094430c8272a1cb08fc1f183fa8ff343943fc51798e6e0eea8bbc1c7040145d632d80b1055945b68b682a2853f093404a829ea2e719f433c85e68547093404a82a2a2e3265452280bd153145be23685ed082d425626284c3097242528b6c7e90f4520162018649100a45ae126809f054520c643b8830a207049c01e83272212440c0a347b590ee1ed28b4c5f310ae22a44499167870e1ad28b2c5fd0eb21b5a8b1c3ff098e078c886912322c320cc3dbc8250f6d457e2e985d50e85437e31190dea2bb17dc30c80e8a2b71dd43b9826d06e6456611382d6a2af1e4412283faa2ab1e442da51538fd21f528a8c8030f61453e07487870efd453620485b30b621162388c7110e421dfa8a5c2d7015604242565149813e0a82401c8a91005451e11e914581fe04828a1c13b0a450d4e1f68352a28300d420a513f881201a4084845884eb094403782d104e944f61ab90dea277029c255513983920714255513791721fe23e2c8b10f89449e36f91269093439442440e98e661cc42f340e581ca0044074513584a209d2899c0a70959437e12890dea26317e438d863aa25f19c413182c689cf16cc08484e6a25b029c257512b8bee44a63278664a24f0fb41318671058e083c1aa51258d8e1d6a102c6ab02760be2101c20304320812891c313024a0522890c61100ba10f288fc829082d447643188b90f71446e3ca882888230ffc20851198086046c071511783ae052288ac24906460ac412f441987fe1062889c0e103da07cc116511183ee0464070510f8de606141b7483d907a22a441441a7834e0674116510d8be200fc20c510b824e0522884c5f3064e097a883c4050d1e049c28c51058292440e3ec87b391061eca880c04b085143fe0b686dd21fb066438390fb8f8221e445250f98906023a87bc3ed02d61b7c1aa90f58e0e203c45c889ca1e71cd42c74091814a0382047c091001e023a878c70f0e3e1dfa39fc73f076d43be05282c9055543b60b2802102560474070412b825a04ac11644e78cfe139a86ac5b30cfe13aa19cc25506724352875c5b309cd20ee43b883aa1d30b2416d50e78ed21a2445b90e59172221241bc893106b22a441e47958f2a20d2002c00500060c3441b47e991521fa242ec797107d05ee0bd822c8f371e6c42e48458c1210ea41bc39d0d220b9a3cbc797106d201624a87ed0f3f1e7c42247eb836205923efc8a90fbd19ae402889b0fd505fe0bf81830055199e33585cb0ccd438e0c0817d005505d60bb81750055438639a81c90b1d437e0378276a1bb16bc24d84e68427084c105872b07421d3c86dc819117222b286cc331025e0be286bc0bd021d435609786a105f1434e10d82210401414e8299057097a4182829c4bf098e414a868c1c5039212ba838c21d04460802812d07106463d5a180c301204a434c7b4830320690c06868831906020c547a450d3860e0c7479d5025a04a4346868830d06463ce2868cf5b061240b2812cf4b204a0c4482750cf89e62d3a866c4fb09da2692865c4f909de2cea209c3ff082500be86590cd005e00cc70e50cda19635d401c8d58a19700c401b803d1ab5) (ReplayFast.packedGroup 6 0x1f543ed87930f6a02ec0a452d3a19a2cec2788998a5a3188c0378278a59f193c89652cd8e8a1ada21bc609086d4b2e2a392c980ca115a963c09f0c92125a962c47d0c814b0e0f08148a58304ec35582fca57f193c33052bd89024aee0238428a57317ec23e9100a56f1f5c06552b5899e10a28b3c691024a4ad4172880710061ed44499167028d4ad61bd837d2567051c8de86b4a563025406747d78f4a1f5a957c4670c124ab602a843ca557185c22b52a98d3204a428b52a791061ad2952c25f0d6a220c3ec52a38d221ad243ec06304e10fae1f5872b10f94a865a28b3b09ee266290ec6a924394a7e76f906b064e3d4a94ec6bf0d9e45ca94dc6dd02da151294cc0dd252f08dc100529583a61d042c7529381f203ec0155291838a070c947c08100fa00aa946c6f106e54a2e20d8538a5131b840b98354a50f0f4414b9214a50b05b436e8542a22721ec88948b5879222d2941d0e300560bac1b752818a4e154a93fc37f02d61b7c1aa51d58c5e475293ec1850aa504d609c8135045949ee0b081faa4f30e4c0dc5277838e08b292fc1c707754836906925f005548de1558677246d49d65c089ad09ee2db2939c67f021213a2938c1c523d3040c8f4526f85fe4974180526d814a49ae32882aaa44b0f7c9125267a4ce26b2934c1c72309499e5c084fd16b5480692a81d324020eea932c22323760eea320c6410b92190a931c14d02b200aa3dec04301c106463e587bd03214986535859b16b5497e0e1815103f9497609782f4a4b7205c3b452598a4614e2109c2970425495e28d87730b1d495625181d10b21494e00d8164a49f126c92751dba3b607a2907c231017a0442425d20f109549460e6822ca49f1dac3b7924d8b22492e11190ea8f931f240f548b5837a1cac45a81eaa493014c3059148a48f0124070524584461642921c0cb24831eac419523f840641c41008121008a01fc915523d808a452c015523b8882138a91cd14b010d48de32d90eaa46b111427247898f1216d2900c2ab054e196c900523381d61e8245bc243116d48c67078d9f04fe36ba917c4cd09cd2be657c91bf8f2246fa916d209082d484e0de9212a25f19c489787f90d0d48ae0e181c50055484e1e49212a45307241005227845a0d8c16b5225838e45e2911c1c302a207fa910c567011d487e375877ea43b1a943bf42c58cea0b1290dc23922ed48663c987d504bd485e3ba83baa42b06f4909c72b0741484632882a882f716c40bd487f90fe483e432854484771e2411d51ef839247ba906c0df02be07f2905c78923b948263ee8832a40f089c0dc5205a1c60dc2901c7410b25136633784d885e71cec0e582f3077948060e98590a3ff1f143e648b58e9e1f263e488b4a3fb05e41b851fb8c3247e60319134a3ef06dc04751f5839216428f9c62308ad47c611181208b0706fc2cc87290b0547be24d8590a3db162c33d86770a3e179a8f5c23502aa07f28f4c49f01651d7e24d84e68417221489b881904160b12109c72b0e9e084c456913705891a2e0e987410b211a16345875f0d09479e27382da89b303bc26c51e58bf218fa8f1c0a701cd478639a8590a3bf1e4c41451dd848616d28edc7c50f7508ee11d85b48417082c1d051d9a296022a8ebc72b0e9d47563378688a37f09142da51ad8cea0b1a8ccc61923111ebe30b863e8227044c3d78688a31b1e6c417516f897a3dba8b4c0dd03f9458e394874ea2bb20c43e847ef8fde1f4a8aac4590909452e02f8061045945263ce87d0a28317dc31d411182221a1c3d7c7af1121449e02180e1224b006404351238be2471a88fc5f7233d445609d86ab05f522ce45987bd0331444e2f8911ea1db012487651118092444a884c2512319440e18e9168a1ef102c8a550ef86fa449a86bc37f21ed22fe11890d6917b16bc8d648bb806a45ba402c09f100922e61289198916f16b48aa48b184a24572457c249220522ae1ff9140915300fc8b148a18c924522422c4011089226e01e9108911b17cc88a48798086444243bc03f224521363c39124904f094c87742c587de0b12150c24d054112662018498886f100421b443d880210f21aac3ed06a909a61258268858f0fbc163449588061252161c3ef0585097e124825e85cf093c173441587fe105228bc4050a2d10e620084388877100421d443f880210fa289c4050a25145620285148b07169c2c144d98b5613623e7c8270f9d20864138820902f209c40b4801904e20023fbc8270fed1f9e41387e68f87209c3e147af904e1eba10bc879042d1f1e43c87c6904b21e442647ad90f21eb23e0c8790f810036412800c8fbb20943ee47ab904a1eaa404c82510111e7643b879c90eb21dc43a47a990ee1ea242fc87710bd222e446888a8fff22343ff47f3911a1fca3f2c88d0fc921964508864912b22c4457480d916220323f8c8b10fe121f645c887c8f4322e43d048639172218a40cc8b91031203e45c880e9107220c44a4873910621ca438c89b10e1214e44d88529083226c42047a591361e92428c8ab10a121ee454887a8f2722a43c948579152215a3b4c8bf0ed1220645e876890ff22ec3b4487d916e1da22e3c87d0b8d21ee43d85c68fa722042e347d190fe171a10bc7d1042d1f3e3e982168f971f3c10b47a18f96085a006c7a100191e763ce800c8f331e6400647938f26)) (q (ReplayFast.packedGroup 6 0x35e46748c25064231526e3c0110961362e6bb87770ee2362c6dcc6d30eb5362e17f8745065e1d6419d8cad1aae309462a81250d2217cc01e81471af746f435b4d778eee1dc46bb8d7b0eb60f8c6bb8d57199a16b442f89e69af71dc43bd8d770e4e355c2d68d7b1436279c3588a189af7353c2d685af1af636226c1c3e103fd35de6a785ad0b5e35dc6bc8d830da636264dc8a130b32286a6c1cd771af235ee10f822507c205840ff4d798b5a279a6bbcccd18aa0c6c5f2c53518491f4e2d685b10fa62842596c3e50eb522ce34b8d2a858b03dc16248af903e14e242fc31d18a91fbe23c84348fdb010462a47d39a7616b42d885b316c62ddc279856b167d171e098852288632fe43e98bdd0b8e17b43f68bdb08620bfc5e8804104fe0a2c5e98b9900c61fbc5e6833f06622ff45ec8691082e20bc44186b70e962fd23f7cbdd17a201043f7833306ae2ff413882c9082e2f5c41987dd11191fbe5ee8bd100820bfc5ec8125082e2fd441981e50f6e0522218c43117320a2c5e8443197a201045e8827f17a61fb45ed81b70fa62f742e385ed0b6216bc2188bcd06421fbc37b871d17fa471c347869117e22f6440fc40d22851fbe5ee8777044a0e6420b88330fba4c14158835717ae0ee432888b888631fb45ed81b70fa6103c3bb877117a209fc5e9806323360b6429a91350eb6172421847d38fa61fb61448bd08fa70fc45ed472997ca46545e946978b5e16cc34ac64f0951171e2d885b308b611b422f8b9917ca10d603284528863199c331864f09a110be3a081d30775109e34b872b05cd0a8e03791f284cf0f748c24169824a1a44189814722a20b9a079c21923e102ee1cd82ac817302e421284270cc902e60798421084e011c026802d0026191432780b90252049c6bd8d751b0602ec3ea8835178e362205dc5f30bb6174c05d82ff063a0be46be83571aee09fc31e8d8a817303cc32785db0c8a1a3c2108047009a00b4009800f080a02e46ba8d83049217cc04b81690faa02ec17f864306460c7417d82f91afe35f41cd83a306ae35e46bb82b305461fbc3f682670f3905a62e98645080a215c43d87930a2e14ec21a885e8177097c15986511af102e6079864f0ba619143478421008e003c05c8d9d012e207c42d88411b3e12e49958494817303cc2f980b90626093c322868f005a101405d889b115e1f543ed87d91006215c43d87b511060b9428b910b0d6e1ad41bf816903ba1e0430490fe817703cc05c83130566193c023802d0ca2370c99e8dc6817302e46e585f3064e011c34a864f0ba6191434784250842109c016800f080a218444c87d30a2e1ad429d86f708ae05a43048435086210bc05d889b056618fc3288dc8817702ec596867709c505a6210800f0ba614ec22b83270c9e011c0168dfd267a380205cc02d1b9617cc8828327008e1a54322868f080a1edc3ee910b028e226c0ee81e3056602e400681691b72171c441879b0d6e1ad428c87290f020e1c459874e9b73174c023800f04ce38246ef86511b724c3c6d44e19859244d2704c68f0842011c00791030a2e14ec21a84571c01372e023864f0c8a1a3c6ce881f10b621046d18bc7812e12fc978481f808e14642bc8da28d2b092412686511b21190e3218311062635d2321cd7b064e364a079c0471c3238246d38249009a36340938bc717921094213802d002a004c008800f080e1014285864f095e15dc32187e910ae146498085150b8a16ec3468dd5220a179c6f89327264a372c04a82a305421e4c1cd80f3266a05c417d8e1b05fe4c343ed87b5029207740ec8217103e1a52321c011008e369c0268d8d024e1084213802d0026003c3ea9337061e0c846ea8df1264a190a99bc7b1266e052270cc047009a363401693391c324cf604b812703c612fc2bc81490f6220d442b84972677171428c46958d2a1a641cf5339808e4ce425c8e10a673003c009802d008e109c210804d1b1a369c008830f1baa0c846f893250c86025c3ed87a9019e4cde0f18e188c870c6c6f183211be20c3c6ea82ff17964c343218e1aa66b186430b8db700ba3812321c63d0c86175430982fb074e1c42992c2b31b96194499253338c2e1152882c2b722094cc63d987a6a65f176c156532da216146442b87b0a657134c26a84551b35360694a84b090bf115c6c0443d90be201a004c517001210f2994c323056e097a993c651252a0ab2992c3a305594c8e19281e122154c8639a858aa63f1944334531d8ca2199298dc2c924d54c362f7825f061e0c6c13f8dd51bc636dc1ab930d0baa09da882c32103c2441412f53198c9e12b298bc5d322694c5632d84ae836b06d40d2822ca6270f7c17d53118c12119c02a843aa61f0d5c13b530d85fe0c6c17c83571bc54c2e43093098f6e051a983c6f324f94c16020825ea607046c23c8088a60304a434c8518a5ff17f426692bea5fb0b9c40487d280af092c04c805700194bee2bc8518a5f3004c01080e2a5ef006407152f58026008407352f38dfe1ad2967c4cd259d4bc62bc8496a5df027c32484d50929217642e8494a5db176c15747ef8c921fbc8b552eb8ba619a2974c1e502914b9e2e485d30cc94b9609782fca5c743ec0ca52e18c9e44ca96fc6ff15f14b762ed86d6a5b7025406552d98cb602c415752d78c92125252bc57914ad4b563cd88388177) (ReplayFast.packedGroup 6 0x4c948818c9b08f2015c5e2818d00a61f3c04d800c94c702646a785271a8e16bc5314a5f8b5e297c04c8d4f0a4e351c2d685b10b5e15e45b94d57861e3152531c57914bf4b3c69548b390d6340425984bb116521ae298809890430174308843a8b471a3c6bd910a813334ec04c84b30b462fe425c88b28b47026425985af0b6644ec69584b71a9d026604c8d010b46353c2928d47099e16bc2d9913b1a5615e42d785ad16ad168e04c8d010b46217c68b8bf90b62087c11285af0b6611fc29285331a9e351c61281fd03c62084695857914be298c2168a48904311fc2d785b3099212a42e592ba8fdb16bc2d984d50af2297a2d1c0991a022f146a78bf9045616b410f82250a6630940fe81e31a760484086897a8b03106c4cd40998fda02622bdc4850ae902662c08099027e142c20785388133355c2c0868f1c1217c420c882f110620cc3d5809910421ada04cc86b184a355c2c0868f1c1217c420c882f10e620a442b83ff001606245ca85ad0b6216942d785b305fe0e143588d4f0af215ec69593250d2e326c2d181d7045e026428b8b79024619746e38164813309340b686dd0a1e06543dc88630f42151404c80590f2521ae6ab85810d1e38242f88419105e220c41987ab0d6620866a785af0b6615e42cc8d2b264a1a5c266864f0962326c5fc809323e2033a2c0ce091aae17c420c882f110620a4401883300162e542d885a50b5e351c2069143195a4cdc213c6910f6e17c41ff831310ee049435b86b5045e06fc21382e705ca16642c083c902d621ac436881110421f3c93f8057242938266ab85f1083220bc44188330f6e20a440183ff00162e542d885af1c12351c2069143195a093c3488d4f0a5230941898877024a1ad411781db05ca459e2d685b10b4a16bc2d98b7316ca05cc94280f50f9721943e54e099a9e002c6ab85f1083220bc441868f1052215c28c8127184a048c9808cad10e60624704804522ce0bfc0b281d70b3d459e2d685af22cd46f61c390fe9c1317c420c882910ae1a3c28c8127184a4c04656882f110616b42d78e0922cf1adc3a58ce9066a2bca704cbc50be2106441488570d1e14640938123105e21cc2d685af1c121ac48b3856916f9459e17f8c25001606242d685b10b5e16cc2cf8b4103ae11840b28d17001e114a704c8730b3935de37b857491df01948a6485f8b6216cc704400b8016217c2988d0090bf002c8de8d2b0a6a30946a7803f0976217c20c85f518a9217e00585271a8e46f46958d4f0af214d4612803f024e35dc2b688291066215c3db8519028e050c34682ff03ca4594674400b8016353a3e9c5c925d5002e0058bf91aee23bc3e98d010bfe15ac88047d391de46f46958d770b5a103c25d87d302b62ba442f8d5691df355c0058bf91aee12cc2678d010be21f4c62a8041083220bc44188ef10bf217c8b348ef80162fe46bb815b02b205548de8d2b0b5a16bc4778cad22a2351c2bc8af291df1ddc11282dd0d221adc3a2874b19d20fa41de80a524d60b6404847d39a02355c2d885af184a14e401f910d081a450c4198cad0f6e049418981468017002c3e985271a8d1f4e29885351a9e46f469585791aee02d411291eb1a0200ec04b84030fa616c42d785b3184a078c093856b11de297c0a18a490f6210b43c98d1700a2114a704c06508ea114a5a1c10d09aa268a005c00b1a9d2b7e25e84188f4f049c18f81468017355c8de8d2b012e12fc7048b4315be30940f180cf0f4e1ea43d987db0286002c99a4adf9c122b7a8b3c1b11999382601b803b1c1230925a1cd5722ce2b7e2998adf0a52351a56fcd571a0217c4700882910ae20d48de8d2b097e025c6bb87d30b5e1a3c2bc84930a324c040918cad02b606c42b5856d199a4ce468b842d16860e0c56f5339845216c43bd85b3232a11441b885d505f1459e8de8d2b0b6216bc61293391a02101c62a85f3056e0c9c674933d1a8e450c656916707e2333299cc1e3237a34ac25f88a9221a32b441991510f6e351c0938142a66b226c62a532b8832482498251bda37a351c99a932b266f14a461253358b6216bc2d984ab095200842ed8522a65747cc5fc85b10b5e102c8de8d47228632b42d9864f099212c46808d4f004222a4291869f1aad4c9e9848832a3e716bc96751bd8b5e46f49678bf8a37b35dc8de91f318494c962d785b3261b02c432d84b0a5e31a8417d51f38b5e16cc34b864f099212cc69d84b11a02024c058803b1936362c20988330f5647c4065810d035e2f128f8c2b318a9362e34b84c91a02362c69d51bd824e00dc34b84c9096634ec6808d4f03c6050c3d9882f0826362e22d845d2206345a6bcc01901c103d607880f50f2535de2d68d8b143647c48de8d4f0b5a16bc6c58d891aee087c11291f319d207fc1e6833f1af147ce6a785ad0b5e362c6c4821f044a47cc0fe8535237947ce6a785ad0b5e362c6c48d77237a0cf462a85fd1af207e4612830f195a1a8438e86d6a37b35dc1f891bca3e316b44e751bda37a35e46ab8ce9064631528ded1bd184a353c2d685af1b1605846c451bd9a9e16b42d78d8b1b12087c112813f03fe0f846ab8d79064e31528a8c5b10b5e207a881c5b10b5e16cc22884530ba600642584d8b9aee0fc46c54e098a663402700c4c70831362e6c587770ee237f629a875a9b970dcc1cc4d8b9b16))) (q (q (ReplayFast.packedGroup 6 0x1a5c2598039001617bc60688330b7a2fe2606c5af001216cc32784b10042006404980110d2e12cc01c800b0f561f7406780cb0d260a2c0eb810b05120bfc61283f103ae30340b281ad1782079c5d44c0d9842079c6064c2598162e9c0b2856b01152fe62d780090b66193c25880210126004434b84c9001602d410f8225182233f45fc87a90fb61a4c145828905fe2eb465a81ad02ca0fc41004bf9896600e406781e719aa0fc41448cb4978b16b42d98b9389ee2aba5c7c5ad15712e2615b83230d252d0e0978164944b04a4173499789aa2082440c4192482033a435c85f18811f0e2f685bc8e5b06b404346fd807630f237cc6510559191e1a88c648b7b10542bec46d08be11a468687ef177105be305860900b730ac8ca8c40801b06dc2ba4009801616c42d9800d0012308460b816f00b6304c8ca87ef18060a145ce405b9852308460885eb007638044148835097e025c02d849309aa306a02dc72d0bd600ec700882f110620a43ca8403171216c42d285af0af215f460f840d2286302412786910b7a1be437e887b0c8e123444088670f8615042a1845f00b610ea3e1c5ad0b6216cc5b1472d8b6216cc30586091806465460945bd8d221ad41888bfe82df002c2928c1f0af202d4115821f0b5e306c2de86731826217c5ce812108de05ba339c5af0b66118c26a8b388b7b306c05a822b043e16bc2d9847108fe304c5ce812116850026299800882df04344cb400990d60034005852902de0ffc2f6803b098e00242de8d231a5e1a3c20c88290ce621ec1248c448ce716c42d9860b0c1231ac8ca8d088b7b131c01d800b0bda14a404b86730a7e16f2339c4c700762f1c41e84188b7b002c2f68529177a1fbc20c8d0f105220d424a84d51a650026435800d02de131c0058529016a16b42d980091a4616f45de87ef1a1e13445128d328b7b14a429fc28b189900260058bc5001214f65da828b188900260068bc51a5e2e4c435816f098e00ec00585ed083220a442b8795016a01cc0d78b8f0e5a1fbc684845f17f219cc004853d0a7e13442d685a5166228142b48b5b0dfe1bf40cb87c30ed100262e285bd001110ce28784330f252fe62d685b309a22d3a3f7c5b10b661fba5c7c4c7171d2f9613f8c7c978b0034435816f098e15e45c7c0b50b5a16bc2688b568e931354624416f8a5202d400585ad0b6233c46828cf9097e15e40b786f70dfe32d40d885750e921d1e3a38c3c90ff16c42d9860b0c1231948ca8cec8e9333c42d785b308f233b42688cf509aa2d323a3c00b05162eb20b7cd050a5233e400585eb171e16945e28ca3187a09240b78649190a09fc145828918ca2eb465a806306ae0b24138460587e232d20b7c5790d1e17ac2018bc710861e7c441879b0fa21acc28985190c0a181c30487470e9205bc43f4bc58d1e026442b88930d6a0c4461e4b9585663212531c0630119297e2d885b318fa465468d45c78b6216bc2e348b3825e0bea435c00b0a6621ac2b48d2719fa12f405a84d11a6e16b42348b3090d70034693800b1aa614cc67e84bd016a16b42d885b310d61bfc66481b10aea22cc23c84d11a6e344c512c4d5169d22ce459800a90d7002c43588b397820a2c628486b9a4e16b42d885b3035e15d423c84d11a6e344c26a8b5290d331dc8ca8d1290131d6467240f58ca2198a006c0b50016087c11285351842305c0fe84bf012e03d440488690a5630442f6803b1c0220a441987ab019e079c0068c0c90d3308460f85790b5a16bc55b4809812e12fc17f880910ae2ffc2f780390d261f6c3d48831019e10640f38c11181a14ac19b8c1f01323022404c2ff0faa2ffc349c5ef0072097a07ac535182e002c07a8693067a2ffc1448c0a8d27308405a821f044a07f407a875907d20e6c2938c1f0d2630241d187cf980e0acc5ff46938af204a434c930110c220241738bff06060fc460540f5981a0adc5ff40998af24c02006c75910ae20d41f48527183e15e45e393010c9230241d18c0680170264435800d17f2002c62a82b7056633a464d8759264a17f4268931e801703d4349800b001a087c11285af03fa2892349c535013103d604c8be5001a2fe40f18d4e813b17d4982400b8016353a02bc0132315002e4358d01001a2fe401d8057001612f420988330f6e02642d885af0af2351c20691430a5e32b4612812503c6355c0a4409b8c9e12c2005cd2b1a9e00345fc93251936015c4358d01007622cc20988330f56026c61288b3001a2fe49928c9b012a21ac680803b0132002c0c485af0b66193c8f884b1019e004401081d703ce05941a08ce8813722cc0068bf910d6340401d81e323e24ac202bc0990a4e351c6a785791b1634aa006c86b1a02026400581890b5a16c429a8c25001a116c2ba871d199a063c5e2809b00ca015a04dc5b1001a116c4358d010b66114c02bcd1708ba34ea006cd3b10d6340404c8535184a00fc6a788b3082620a442b88350a4e351c093800d23e634ac2bc84d50a321714248400d94c616cc2d88d17232a31e4125882f10e620a442b88351066002c52f816d10d6340404c8535184a00fc6a788b30a4e351c09383ff172a169428c85c50d261514434800d1a56124424b80f5013a1f3c117859e801b16cc2d8919518f2092c0058a5f02da21ac68080990a6a309401f85271a8e049c1ff8b950b4a) (ReplayFast.packedGroup 6 0x16e2d885b300b505be0b7828b0ef905be3f785bf02de17542e985c90c4e31042f7862919b216f439480430fd516f62de872d0f951fae2e485d30c5233646348c4100c617543b8821f1a2e1cb43e587290236021c0db83fa8f9700f4882472d8b6216bc09181270a463202314c7590cc5170609f8d168b7f05bc2eb8a5f0b7e1fbc2e045bf8b6216bc34786911902450c2df45c1988209246348a5f0bd605bc2ea85d301e2189c31485c1001233a439485c7181a3204684840510f619244138c888b8331042e08c6900c6297c620862910060c9c86c82710bd605bc2e980f10592322439685c319d90f9e1f380e48e5b00f412485af0b660ffc43d86491a123034254872909660acc20c9209113518a663485eb1052224c314803d064e0a2439685c319da105c315c6330d6918a631380090e5233a463482891a021cb20b7c8ef188205bc2df862b0b830a24396416f91de31a403182290ef60b740b7836f04ed02ee401824f10f60b9c32280ba82df23bc634918923f205bc62042a18086046c045416f82de00f418785ef057e31a42e0872905923224159809504be1f543f488030542171486c45c1808631a40318cac82df31a4313800919d2340439440f18c4e180c305860901e217043be88ef0c5233a40b787eb0b7e0c443e547eb8c06182c30485c10efa18ac3f547cb8a6a297a315c8ef1c1118a630586090b821df4078860318d205bc187831b0b7e371c396460780360be22dfc5b10b66324a078c6090c16180c41d80f110fe16fc63485c30b821df22e1c1b708fe011c53145c1851605ba2dfc5b10b6611c422845b783ca1d2c2d140f18c5600fc304860b10760dd45c886070b6e16fc2e085c30c0616c42d285b30c52297c2be8417105220cc42b87b7194a46548a687ef00a21df440a8c5d22a20ccc64081270a32145c8cb81490f2606fc0b68545031a2f5c07887ca994b18ac01f85b710761824305862914be15f420b882910060dd430385bf0c0631a486c91890efa205465286a106660be400d8276902b00fc20b882910ae200c092919705ca062c1aa88150a4e219c64085450a2d43661a78357194a049417246298c5600fc3144b918b6216cc5c89195171518a62db85bf0c5118ae304860b0b6e16fc3138ce902de14d40208a5f0c5318ac31491c69c1331a46e3c063261d362e01e8146992732948ca8c5c990316c42d98c73232a343a5f2c6271a2d2f5e2d685b315d52bd6021808c9077182c30487eb8e5a0a240b7477d8b6216cc5d8919517411cb62d885b31972465462f47298b6216cc39444318012002c2d885b30862182c3048729001610c430586090c0620ec6748331025e012439687eb06621ddc11283bb24ba0d5c3be472d8016182c30486030e5a1df6634914d00ca1232218c00b107633a468b843117ca002c1ab90d90baa46241458bca886333a421881b106ae43642ed85d5066249740978777043e089413b800f02ca0f5c1dd882704011cb61ab90d90bb6209a218cce9036210c2246c27f05162e82218c83b19d20cc43be915119d204bc218800b0bde345c004872d15ea1232218cce9001210c257ac12f22a21ddc3b882250b5e0124967816503f20eec3ad82fb0d1a176c2e68669099e2f5c671840515e92f5e2d6832305622a1a57ac5ef0492337466a86490082444a246c2490eee1dc42d78bd719260124347816503f2325c3ad8c8106461d2c967848d19151cb6674812f043e0894328926d05520aac1d180110e591df641d8ce9066204bc8a88d1700121df43bb822b0ee216bc16b93251b162f4c6398c6b009205940fc8c770eb631842bc83230e962bd26c5c83b16ff09fc0054431886214cc5f04aef8d6e01048e2448d880616bc2d986b715ea2bbc449848d10f520ee67491511a2e002400587770ee216b42d78bd118b231349678c4502de20ec32880a5055a0e8c61c8c510eb615e43a58b7e82df16c42d9816e907716bc9678c45185e192412685eb22a23134347840500920cc409787d11076362c3f5c1f90fd5362e2d792cf188a01241988777044a0eec92e835718560a145cf81ad0236021c0328c41132e31226abc0a50555353e32888269a8f16c42d984349a77046c0434d2b88622f8268bc53519d1343608d81af233534060d6811b233533a6004800b179a2ffc144827f0516302c6018b9d199b018c0218cad823606dc0434c9b8bfe012c95a4c558e8a199a606c5af0b66029c2584bc58b5e16cc265913a8dfb04a434c92fc8013002499285bd0d2e13245ff86fd185e312462a85af0b66193c25880190126004434b84c90966002c61e87c310661eac5e292db01920ad40eb84690bda16bc2d9864f096200840088b9f187206bc6068165186a0bfc19a83411862316434886ff238d2f160858b9f035e021a5c7cbc5171d315634b84c90966002c62a87ab10661f0c61e4c5598aa04346244c8f856a079c0674c558d2e16bc2d9864f0962024c259800b25b6032415a81d7187230341468c34984b1a3c35a4c07804205925fcc8330f564b6a396c20102c916f601c800b0bde002499285af0b661a5c32784b3099212c4008809300322fe415982b7180e321464785bd10661eac62a81d70192042c0868ba30e5a309262ac00b264a32046068c25851231fa606c5af0b66193c258802100220cec3f54bf98012)) (q (ReplayFast.packedGroup 6 0x3dd2987c3a905594c1609782f8a5f704ac0b252f383f2059401080e0a5d704d429140d18dbe1c1a066c0d100020332961c47b00ca4cca95ec09301954ad644f8888a563029407152a18032022293ec13305f149e60328454a4a304945e2523f80320aaa37ec4050df948562f592f2991f025464752018e824802846c61321191ef608d87bc8c5317f43144adf80762b7a5c7c5ed171d47ce01b93229c0300ec70051f1847e49e28f5c5f523d532063798c8091770ffc45d489b8492226a872c78b21c943862d790e098f305bc63c51eb808210528f1c46308d23daa8e7c04b0996478a635c5f518d5471e11b923ea32f019423c9180a31717e438c84832349459e30986150efd386630c8e18a2a717ec95e51438bf64402889c6df06a5441628d9102a11f423c95051038392163a86cc5d70b9e18e2866c06d08a542a6110821b03f9423e84784f509fe2daa847c9a509e626aa846c64b0bee179a767c61b08a93826034822c9be743344ce84f5169d32b665689ab09f22672656c4ff09f62d62653c23701f608b2652cdf3194a32b42338ca6994b37cc6528df508c637e26f9cdf3195a38246534df3994a37ca704ccad08de42326ffcf8d08ca3dea653cca7213d32b62358cac9b8f117c2348f749aef35dc22f845d218535de8578469215534ee69d830f064e410a69dcf0306223b4268bcd1706220c3c77c4d179d9e0c9c81e4ced99da411c1938ed299db0c441878f08995b11b423090a8994f11bc232908e994b3294707845f1bfd3296234845d1c05328690e82fa992716cc07f822c99130944204862301d13206293927c98ff12ec2bc80990b4221c442d4c6f8cee179a635c0412655316e05282ac981b08f445e928f17cb16bc9284bd7846e03748a24bd384720fea5e3c1750371168e01e83270b452f1634882e497230c9c1898c30971f117c8e74b8b824e4bea5a6c415115601045cf460586660be22dec127024a329a2bdc6a10dad146628c8be50af614c45a686048af714645a6852700b6087c112813f0b7a15ec61e8c4d178a31146248c5103fe21fc3f6457b827e1464293816f00b6087c112828b0af62e2c5d68ba9178a2ed45dc8bc103fe07943f64b8b8a62333465a45bd8b7a17bc01e85270a6233e466a8be1024e44125a6c2890b7b14c461e453fa2c2052228cc5bd051214fc28c805b08be17b43138bd1001200dc093841710661edc477814307020522450c1270d320c148cb837b05c916f645083f10b7923be5e881e318a116f631388a10a6a33a401f805b08be17b420b88330f6e14fc0938519081e05bc2de88ef0fd605245a68bdd03c633925a6d1051a5523be093803f17a230e43f592c2914330d4313851917b6002401b805b08be17b420b88330f5620a43f4853f024e05bc1459105174e32c40318627001200dc114877b0bfa1d644508669198223bc63f82c9117209c41d1836e91df12cc1598b8f25b5228612485d30c9e194489a8cbd18fe0afc15988a08e9317f432886288a7f146402d845f0bda149c3138bf1001200dc20b88330fba1d2429f8cc4913b218c44e453f8c4e00242f68527189a0fc46718321056e4c1228cc5270a3214fc3a4c289189914fe28c816f0a4e14fc2bdccc5199a2ef228cc6271a2e00fc02d845f0bda105c4148857106a049c2bd8c510b5e4b3c6228579097614642e28749092115ee477803f00b6117c2f6841710661edc093840f02de15ec5a6919703121ca22bdc289051605bc02d842b0c4e15ec5d34b4d861e0c8414485fd02de010c0318b4d1962327c394811b0eb21a8404585730dad2d36145816f00b610ac313857a94bf176c33148ef8c4e345c17f805b08be17b4207816f0856189c0939197031223bc394848491df16b42d886cd0ae91ca602187288b7b0ccc2de487f98a2079461c47eb8fd630c41908ca08fd70c3c1858c388b7b1ddc11286a106ae0be417b83f1003616f22bdcccd0a6a33a40938b9f0af606246c583210efb0fc45d4457b999a1c742d685b10af51ca60318d3a83b70b24153416f8c4e05bc674800917a630ac2948c730bde092402d840101e21df463e868f03b614cc632845f0e52105c414885710f631dc3228c0d18d610c404c8c5c83b7076c615477d8c4e05bc68b41db8512317a0b7cc770fd631940ed8c7302de1df434b8c6a8efb16b42d7857909762d5a0b7c05b0fd6319422f87290bda105c4148857106a076c639877d096621fc63585790a3217140b7849090ff076c63987eb18ca1ca402d845f0bda105c414883510ae20cc3d584cd09661df45e981e3107631ac9928c5b25620acc615483b8af24cec5e347eb83b631cc2988c77027e016c63784630fd631ac40ac4c90d2d1fae2d785b309aa15e425b8b3925162d320edc1db0a4a31920edc7eb08b6016c20085ed0e52105c417888310661edc41488030b6216bc206914318ba093c285877d171616942938c7718fa0c4c34881da8fd7016c2928c650bda1ca422f852518ca16c42d7840d228631743be85ad0a4e31f41898691232e471c0c48d768efb16c42d78127024a31cc40f8c5c8e5b008400980e08e53010461545bf8492226c8a988a08b7b09c416483ba82df1354637405b82de016a2dbc3250b6d077e9928777044a16bc2d983bb0c9e0bec01084b083b721dc8e3919705ca076c0ef842722cd) (q (ReplayFast.packedGroup 6 0x3f0c13f8f5aa867131c2608e60a8633efc837827f1ead50be009801b011950b600a801d01193b3e0328ecea8573d9ca14ce710566401a9dbd17509a1433e1f193b689db433c2768b58a84f1174234907e89db433c2768b6aa84b186c26e9278a847018c9f854218b3a21c44164e8189763a02a0fc0af0b0e0752801c2b320053ad68e281e11d694dd63179374a83b38e425a8e36a83738ac15a8f0aa81f0adc1588e4304fe395a727d40f05620adc7274ef59f8a3d7413f90789d6b3a7c75a827f1de94ffe7b78fd504fe427a8e2ce491c6609fc73e46b98be200fc8e286b881cf029c26680e6a34346748d081e7051650028d0c83d234250340f08eab04fa3ae26d9cdb327fe0a2c13e8fe6a83318741394b1182d605b45885417847a0482a0ad3a726f5504e6b3845f1ae142be2368461215d50462ac8450a5af027c96b540f9e520ad47194e43856e0ac47214d5f8562357a8dcd1b9263136ce6d98da304fe385aa06ce3f04fa3932a05c24107c6460aa01d4031ab6502615a8d90a80f17fc9bd540580ba4522a01cd5d056636a26aecd5d04fe35c2a00ce3f050a38aa9ffcf97050a3c729fec175235148b604e85f5008248b29fdc5f11f354fe67c282851e2d482604e920923d54fde1a68357069536d69fa8dab1b4a363c1418d949b5736ac144827b1b6936ae6d58de0a7eb4fd41468281050e3c7a9fad3f31e1e0a147ac53f3851609f47e053f18c3a44d29f7c61d05a244d26dcc3e31b7136ae13f8daaa7db00d489153eb8d1e448a9f4c6910d6d125e4148835092d4f9e7b88f13050a36626d4cdc904fe36a26d6c68f0d6d20f641e8def1b2e09fc6d6483d907a3d9c1428f10907b09f41458fce892b20f424a53e58c264f4e2fb863ca6db4f4c5984dafa6da4f946d78d9ea7cb0a041438f18a6db3ef47a9827d1bb944b633b912d275948c69b692309b5f09ec6d753e3a0aa37742369068a7c318cc3188b5ea7bf4f7c142828b1e154f7e79a827d1f554db69b6828505163c629b6cf8d04fa3f92806d00d1b7e37242348dc4a01b4db4237900ca7bb4f746f78de508d237a29eed3dd08de11b483b53dda0f211ac84153db82b6464a1eec3dd07754dde9bb8574a7b34de4234846320a14f5e40e87ff05894f5600a802301cd4f4e8658b44a7a30a5c16153cf88c239fa806c46b20194f361aa881305854f2e0b0834ca56b4ad434146c98d921c9a9e4c49b09c94f1e06a80db21c54e368d3938d23094f1610d82270241150636e8540a78718b434153c18a3a15d25c0cb8116da13cc5a353bf98d6427a9dec5fd0af54d3e30d934ea77705841015213827e065286dd0db2425204e3ff881289e313c45b553b986423c0a9dbc7750ede36e298fc64b0cc142ae98f831d214242ac2308e10a7330ba49cc83b8887f017421f53b580860222038c44f00e128963488a24a76727f42798a0aa08b3c1c7cb830f20894e2e204938aa763410c1848f8ea75f3d8c81883112109475e8eb8ceca717102c9c593ad81fe13929d5c0fb00e14ea630d8450a74f17249d34b0382da05ac58153a78b961a029c5c5d727154e9632984aca747028c050822ca74304dc1d282f4885b01a422a420f8dba10b41078544a73f1954155539d815a08b29cdc1ed01cd4e66110836ea72f003c00c80e6a3af1abc38250dba1b6475a9cac65505514e4e3ba876f0eb54d8e309863ca2ff47e48bf4d779aee4d8a9c8c5d50bb61a029c7c36f06da060489a538d839e0aaa9c5c5dd0d011bf612786fca713147c24d858aa70f01240b253858c96198a9c1c0dd04054e0620d937aa6ff094412a836ca6fb184c31d537b8c961992637c67b18dd234646788d10bcd244648789110bcd242648389090bcd1c267bd84611ee11c16384875d0e091b8605482aa89b703dc0b9842d0dc2136a9b9d3730ae94de6834905b08be41529bbc5250aa535de6bb90a708c642429bac22f21fd4dce28d9306a5c74b8c3815371817e288a9b7c2e9221d4db680d846d20154da60c28372a67f09143c44ea187221c9a676cced1d424da47cd4d3b9a763e3c75283131e85066e0cd933ea6d73c242348ef69d173a2437f8e8aa6d30c4c1938f46a51311747b8525b87b20f8c17d484b87da1b8492d928889b7212c26d53679b8e3e3288ed11d03314d9609f8538a6c735dc8504dc79b8e3dba9b0c16d26b54d7e1748266a6bb05ac889535b885a1b742a24ea199da3aaa68bcd171d41476e11791db032920464088354841f083c26d535988da119c7b553579b3e3dbc2368f8ca6ab010420c53538256061a9a8c3af04594d3e2208680a69b13cc5574bc78ba2173c5e3443f8c2210fa87dc19921f61c0a576c18506e113d64c984f515d943d687a9288a6730b7c8185163a0aa3774230905a8f9304dc99c4643837e1f248b142078e4a19020cdc6431b1a0c3c6ea41978336081c0cb534b864e31aa9a4d34100de19fc76753478e4e15d29a2c06b04ed4d0e3208397011d4cce1898e969d433df475083131e7d224605193328fef1fdc448534180de44d2995c06b26554cfe3218da6a63f367c98f8f6e9c0b381470d845f1bf54cf60e981c907d14cee036854d08ad4ce61d282faa66f004400c808c9af3003c6bc53359f1e0c1c7a1533383e20382979c04925e54cae1ae8276a647028c0f880e6a5430044950531f88c2) (ReplayFast.packedGroup 6 0x335a59bc5e902322cf45c48b3717ee01046658bef099a2f225fbcc4b17f646342084bc98b4e01048f59477199620bc0858d4110e6167c0eb80e49713169c6218d2523d60a244178cbb10e616743a583f119b52cf62f48119016a00ec665841510661f7459e8b370a8e13444164b3d98962e241448ce107e2330a59bc5a70b52151c416888709362cbe59e856316e5221e2d585a9166e158c5b1482d8b522cbc2b18b54841b16ac2d39480821f18e408785f7023217a43b385ab0b4e083410487611786353426088ab105a20a4419882f1056042c08688350fba21cc4288bf70b3a167c2808c530d061d2c0eb888f110e03943e387f1099a07a4694889b0926027c15d410f8c72046408748bf905210423d6c2bf05b5043e6298bc928ee51942fb8c5323d620a441987dd0f6e20d4039810f184617a40208ccb0a523512087c7670b56169c10482150ec2226c341888f0f5a043c45f82b3016e0adc43b8c990926339c65583a322ea34a25e4c4c11791314e2fb8c529997105c8c68bfa979317dc6a6482d8b56140c3d3c82d082104662e885cf0bd217242d385a50b52116c2fb8ccf08d611a422e8bc31a2a49e499d80652592151c6a2868f0a261e6c41787a71a0603fc6658419221a00b401d8c2317ee04645e44ccb898235323d3c5a90d1e169c28988610f6e06240d781b71846332c01f87a69a074ed40448bf7005a130c20c4ccf88b617dc67f846319d611bc5d585c92592151c67b85e918761a3c2d385a90a26215c449862b18f7465c607462b864e18aa613c4910c92320a5fdc68f0b4e16a428941a780c6386208cc0a32746069c08c93b48487090c0444bc98056046409546398c722f24a398d02979318e42598bc925722fea5e4cbc90bfe18e4259910117f72fec2628d509793355463d8c270a4a35245e492ae98af17fc23f92ba97934b5428a46398c7251b45e446398c72333c1438c568e67028405390ea8c7334b46818c7b184e51ec6aa8639109e21543ca873328fe2fea399d2af193518e6a368bc91a5a340c31c85ab0b4e16a4281810b021a2fec2ff84cf193651bc33386650ac61ccc5ab910516a951ee6968d03258b1c949625471836e023221bc5ab0b5210daa36cd2d1a06011c63d8c2708fe51ea696c6391a5a47ac62b4d2d9a5a18e42d585a910521e54a388d5508ee120ca3654718b5616a462b828b179211e4a384d2d9a5a520c2fb8d54a90718e42d58c7b184e00fc69685e9082a20ac42885030216315c1448ccf051647dc5e44d2d98f6309c31c803f0b56169c6a88413105220bc415883510e621442cf859d0a06075c0f1874502162fec07284cd0cc634b43228490a903025c2494d19a31a145231ccc7b184e116c31c8d03007e11ac234845d1792355468c86172592151c6a485150f3620bc20c85f518ad18e622d8c7b184e52045e4846f08ca355468c861728f6003c22b85fb0ab218e2a40c45b18f6309c023947aa8ff169c4398d5128fb078c2cf45158b4e16a40938514a8f716ac2d385ff193610a45fd84c91aa234b40f180970b3e124c437c83510dd51c621b8d18a8df133c07252af8b5211fc2388bc9255e3462a36cbc91a32015421c4c7ba8da16ac2d48c570bea51c45e4946f18f6346402a84390f2a20a4a3988aaa8f307e407354778b5651d263dd47318ae51c45e4827d18f601bc204825128de16ac2d391eb105220ac41a885710a2140c0868bfb009251dc0158093014e124c69654778b4e16a409181310a2a3522a38d47128e6011462b85ab23d620a4415879510a2140c08581af010e16ac2d4805100ca10e468c5475a3d620b4281547389823542a32c5ab28c951c622e91971a3151be235946d8a66340aa35c69905c951a627b8aeaa5a74b4c5985395a72a4b6487554678dd21dfa8dec23300ea46f298ac0b126294dc60379466a6b31b9c39352a581824dc2384d2a526b21c22a33c62308a94a966d28d9908be366a28ec40d0a3a46d2353c5f325491a8e35386a2a8cb47ac416850090a727e403a89948a131424416c8531059518e34e869b0efd07ae11883d1017a07aa9c4c739271151860a8815f2369517e0a7815d236946b607b91ac8dc71b9437185e6a8bb194462d545b8f1e0e54a2b54598dba1c1aa2bc3e117a5515631a94548d931e2c1ca86c8a8ab18dc0745333888249ca791d3331e451a8e351877e857b095c15e50b788a24ea456dc61f0efd263e8b3863890cb094416b44f589ea21944c584f3131d219627f84f715b513d627a8ae28ff345d416b406980d2114a343d0b7219215e486342c78ce21a1c3fc82c6841f19bc3c2862d0d1222244478865041d20960bc81b8841f209410754538bba173c331544da89a138aa28c62d0e0d513e2e485d30cc5513622b806921d5512e032808aa89308c41e880bd0c8512a632b84a8a1af18cc86b54478c9a198a0a5c6c70e4d051628c800a8007052c0018144a88b185c23d863c8e2317dc2e9864d0e2218ea9eccb7b170616645345379a6f24f6482c845d20b9168e2f985a287bb1cdc1ee535d86fe4d728fac73523e92bb63798aeca683188c9a0526987be49a2219c40108654bf612792fca25f0fbc89754438da60d329a4c61d269151063178633168950fe8348fbd04fe3d4aa1ece611ff20acc7a9543b9fca50e613d8f8ca86f0a0c1448f1ca86b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c1918dac909f213c000912890a34e5c079484f909e126c42885a90b5646fc5b148518aaa2144427849b0b5615645b648518aae213c2aa8119093616ac59d855b0f4e282a427c84f0aaa214244dcd1508ba33fa443c5f11c0121462d38851109e04642ad85571426169c5be8b410f4f01ec3d3485581fe13a2428c559109f169c2d491bf16e51e9e1c387a6908f116c238847908ee2f0c67f8d45006a21062f88cca9073169456d482b8c2e13a23d3c765041208443b090fc8a271de426e85528a0711ac5e144918b4e15542ab8b5709f22d02121c2c9268104663d381190c72169c2d48243099a140c248845b08c611bc6758bab0812010c032882b19ee151c28984350bb2186c87580ff0142022401585670a422dca415c46f1756118c5dd8cea8923046425987a70486140c26680010c72124467d8cef0b4e221c6418499165e210a248c4cd19de12cc2d585a70c8a19442488c8310861e6c5fd8cf70a52303c4238c3a8a07133425986390bd6169c2348411105220bc3ca885710e6140c5fd882b1a4a341c690859d0e8a513c2898bb30516310a415c4690b5618e42f58411105e21cc41488350002169c24884990c8a221c3318c950e8a1672121c1190f4e090c268450388c610da121c119096618e42f580010b4e193c2818469082220a4417879510e610dc121889b1a21090e31c84690bd612cc208882910ae2fec4158851107221041218d40907312cc23486390bd6104441788730c9e00042d3889a8a0718e408c87a70c9e12cc00085a717be33ec41c8ceb117e2eac281884f10aa215c4398bfb0b3e2e2467b48398b4e118c21b8839165f21cc44d48bf99f612cc2d3824319ee2fec42d88710b3e078c63d424380ca11e42d385a50b52151c28984350baa126c26f8b730a4604d42b380130485226e2ce87450cc51e9e08c84b3099e13243d3484197e6140c5df47a78f4e18e2281c5ab0a051e9e2d385330a4a1e9c42d8bfb17de35046908c1d041a078c42188730b3d1e9e2d585a70b5221043d38be7092612640498bd524d61be4273868b16ca15545b047a790e221042d3820d1a4a51f460a450388de140a08ccbe30f4e0462430c64d0c9e162a41fc64f0bcd1e9e00086390f4e20fc0238bbf0516313a41fc42908e2149468888611a811e9e31c80010b56169c2d487a7085211c423f85630a4a155c5b18b5516e649cc2629295164a226c5fd88590f2e10dc41f828b187d226e2d48acf17de49b4648882d852e2ad23d3c63900961e9c5fd882d098a14945f7482d905a10842aa8b308f4f011c025800110b21e5c21b87a7107f2e5c2388bae8f4f216442885ab05162f3c2628503821a140a08ccbe3023200043d384c1096a44a469247a7800218e42d585a9165e199c3d38503021619949bd86450c9e226c072883f017a45c4529923b14a9226e2d3823b23ea2d5a41fc5eb0b56169c5f384910fab20d445f47a78bd61e9a289c479259504665f181190a262f7c61d8001263a320c1598b2f098a33ea289c0010ac6144c33244998b56169c04f86490931144e2d585a70c8a193c3288cef1906027c24c883f0f2e214421b8ceb0a2603940858503096e33ea289c51323ea199a289c5ab0b4e16a45b9844116c9141e2ae8458823330ec2898be3187618e42838cf70a52303c44d87d50f2a10dc67592cb0c46046244dc289113632cc13f81b7011e4cdc631811b26362f7c1598c828a0f18e42838c0f232e33ac430c43710721e6c5fd45078d1e17ac2d58127007a0c9c5fd886110b2215c3db88511126051c35a81890c5e023c085850697c711a4231800108b611bc5cb8ceb175618e45dd8cf72596188c631827f18752eee032845b0d1e2fec42b88931776465c6078bc928e232ca5e4c31f24292eee5fd885711261a3c2f58045181e18ac61d4b978852440495d8b9701722eea000c5ff00012eee2928bba967b214441f4b3980ca11d40464b37808e11d4a254b2f8b522a9c54c855d1551046613f8c628003000408c85f719fd04660008cfb0c72046425984c5096e2f7c67780a718764464289c28b1755140602494788233046467d85cb0b56169c2d4850119ee1a3c289885910b61e5c428884110e210dc281859d0b3e33ac3a28667165e2f7c2668887184e33ba597c10d03c631ec5d54501823233ec59b8b3d02322ce421b8ceb0a8e14045974b3982322ce45ef85a7107221cc2cf8b8983c614a46074b3d8b4e20b42a38ceb086e20e44398c550b392ce626692cf0a3620b259bc11919de2cdc5ef84d1041a20b441f85470f2e10dc6754b3799de046461d85cb0a52303c44388471905221e2d585a71aae316c273868b16ca158c59c4847807a16ac2d3809f0926211c3ee8289111a32cc1f88cd28bd31334087c0a701c5000631c8001021d140624d88868003000426184c1189e2fcc144828b198e09fc5df8ccd18e9000608c85cb0bd216ac2d38411105220ac3ca883510a210dc2808b37090e083424984910002024c04f85c5167a2e245f18c87104e09fc6334b898bd2332c2e58b8917de3244413827f18e12e262e585290a8e2cbc34582ad180a0c9c3179122965f169c2d48b2e967b16ac2f4841110521e5421b85cb0b4e16a461f8bf7185a151c15682ab0d16139c5b04b378232169c59b8c3f1a2247ac144882f196e21cc2ce874b07e2) (ReplayFast.packedGroup 6 0x325c15882b319ca2fd464b85af259e349c324809f1a6e354c2d885b303b631dc8ca8d1309aa0e8c021811b00c6022c22d847308fe33f2239c4b5092a47aa1d1cd370b5e4b3c69384d50be62f0423283a319fa12d424a8b4c8747326c145847d0015076e13d83f1199102ee6a985a50be64c9469386cb0eca164c19380bb17ea025c32883a319fa2b7c414882f1006220c0ed86b711721d1435e43a38ca20c9c01e8593264a349c20185a5049208a42d8877b0b6611cc63b919511720b2498d8d130746076c00c880704e21e741b780550b862f02239c27f04fa09ec0058bc11992120410341db87360e8c1738ca88177354c3b283270b261b2c9928d27080616942f980a50c5618446548703100602ec173860308e60e6c0ed8c768e07029419387b10f1a1c0c4138c768f1b0c9c3d88611014a08a43bd85d30b961c0c63b82c923f209cc5e0836f0516002c392847d23491c0e01e859304fa2f0488b87bc8c230294193803d264a349c20185a50be609248a883a31a860ab415386450ba60b2463b847310f61ec488581d704fa1c0a239c5b10b6603c4308800b1a2611cc228462b814a1d9409f8cfd0c5632a48a885388c571d946a985930b4a0c9c01e85f30df20e6c1738807100620c4449910d082e1adc35a84b308b618ac3a286f70fa646ac00547658d9630843288765001617dc332878d264a1ebe29984d08f1b194405281f9104e1ef463b827d17811d96610862700122fd40fc80a505161c0e3de8bc08d971ddc3b88ce50eb60adc5fa80a50ca24c6c35ecc7716fe1a9e2fb86628d3b0ac44044593824e04942c9466180160a24145827f19922f040a2816f1aa6169430083270d4e18cc91685c319f9180661080091a022fd22d2c6910d1e164e65491511a85140e2ff92be89c31b2c35e85e6855f19f43bf4001a37e0002108c61708a1000615785ab0b522d8c2ab8000839b07440e640018b26211c2d485ab055e2d8c00086af0eca0824108876116764dc4270855b0ab2282c5b687af0a0601cc87d837506fe2bb45874593855e16ac2d48b630ab60abc2d58593167616a45b180010d5e1d9410482110ec2282c2d28b6d0a6232045978b25161d169615785ab0b5215645b14593855e16ac2d484fb8aae2d8a270c5310001129639c883f0b210de628d858c855f1384157924f00020abc270876f0ed6149c1bc84a50921138615787910b4e13ec27085a916e6156c1c38a1289c3169c2d4859316e6138427d85a51146222c2c987670b4e1d849e18b7a8b4b000435787650ec21c0a2c9c791055d13ee15784fb0b4e16a45b9878d16e913ee2aa82af0002169c38a8b7c89231d54330437989c6164c87542af907246fc00085a70b4a0abc4b1849106f2113426e9463107d0de62d391bf055e20e400086af0eca0824108876119022c4c27d86c30d7a155c2ad8af316fa2d0450983790a622cbc87d44fba37e20e415785a70c0212444b18965000231bc274822701fe26a434e8b4109f62d5c24e85e70dde4a0234ec5571071180600085a70c0217e442784e18aae2d02248d1bf0b4e0abc4b189651072000442384910c72138c34f8c6e892346fc15785a7107200043578765041208443b084411682138436186bd0ab62bcc5be8a13070a4b8c87d814100e601dc53389a917ae12445bd44e1a37e0abc42385a712c6259463782af237e169c41c8441168243ac07f89a909fe2dea157c83909c2146c15744e1907246fc24d869d0446138492b89548d3b126c25288390002226c4af869d0e6a2b3c2e88668959f20fc000495f9072169428d858f0442144c3bf854b09d120e68df80010b4e16a45b9896112be2b3c5bc86bf0e6a1b3c637924d094a179c5bb883909d12dde2d491bf00022b3c5bc85a716e61cd411185270b1d2b3e8df85a912be25842d38b7300022ddc5cb8acf2712126c2fe8c6f24962eaa567d1bf0b522ddc3a28b5509fa269c07f8acf237e16a43a285a716e6000425286618bfa19825cbc5a70b522dcc33d8b9709362d5427c84fd167e269c2218854972f169c2d48b73172e00025d7c39117a52eae39c85e7094a16425cbc527055d2e260e9874107712d861cb823f07f52cbe235846519d5140e597850319fd255607f82270b4a1dfc5b08409089a110400089550bfa1ce25b0c5530b0a138a4aac955129e13ec4644b2f88d211bc5d54b2586fe43ea567d0eb108e4c7a44dc67b089a13a2427c89b08d2118c675483f881617f441f48478bfa00020e6c1cd00551286250858a8b27088c26f8592905b110c33d84e88f4f193c257463989c613943bc82270aa5147e27184e50eea4912157c58b0b1a1dd4925411983a6480a000d1bf0232169c0008557055e2d042ad855914261e9c5be42afa37e00042ab81190b560abc59d855b0ab2282c3d38b6c855f213c00082af21d6138c11185470b190abe42780010eea146c2c54001a37e213c08c80010c7216ac2d385a912c22dcc5b1895f055e20b43ba8c6f0a3e211c2c9822309c920b62d491bf055e257c2d58b630b4e2dcc4b0884f0232000431c90eb09c6088c22188470a3e164432685e6855f16a48df884f0b562d8c2738acf0b4e2dcc08c8001165e43ac2718103020e115c2e986170d162c94157882d19312cbe2d4895f0b562d8c2d38b7312c21dd48f647398e721cf42f348bf8be6)) (q (ReplayFast.packedGroup 6 0x408265bc40b081a3cc479685791e6532ce1f88ef0992b0fc441e49318812103436e86df126125762d485a712b924de07780ed192924662f28919071224dc131927e99570e1c0ca4ca9a4b6460a34cc4070812046c652466b8d3219aa64cc3ef0bca247a64bc66f0ce232564ad8c3b123d32461c99156990f0adc9164c839eb63ff41598e6898f70fbc2f2891498ef08943bf4c758dd20db2335c129073a0b9c335916a95bf20d44148ade98c7071c1da4acf849200e404b9218922f15e496344978af200d4209809f0c92125a1f6c3ed07de245a109c3c70425179616c85e494cf2b3c53341138f0a03bc27b866f0c5e044a629c35f04ed310ea00828b281924c649d930712c1180610c83fa8bcb30ec621945318aa18042b283970722463c2f28c528c03514c62a86011262159c0db856b18ed24c6300918f18ea46fc63b490d880e1024486893118c6254a63bc407081232944a84c75a31e31c6300840708121212633c96b0f0a25a2631c2570e11314e2b4872518a5315611c83e52305314e84792309887009400b80e10816101c2688c4298a3358c6af8d5a989f1e1431791bc9897102c20693209887173c2ee8664987f058429c4c3b8cfe1024205810909d530b6110821b03fd309e08490d498470e44374836f06da08a40c093ef0efd30860e1814f03fd307611c8d82937f29c41c389be982b080c0ea4c0fa0d63e3c18a9084980b17f43324bf797ee0c8c5334bf797ee3ab41868e9897ef0c2c1928f4897eb4cf41d6915e97e70dc45f7c61f0de64b225f3c753289d2f8e1c791a282971e1c0a54bdf815e12c25eac61f0dce4b225e7c5850a712f0e325864d0efd0d8e1b193509783172c96e44a78206129a5dfc6bb0d8a179a5ddc101015e08b25d9c6e70de60e625d7c2ab054e19641dc4bab8c3e1b9c22c4b97898600ec20a4b7783f24e1a5bac03b24852d8e26692e096c33aac1858f46894f129c8754b4d9c7e078c755453f824a14fa59dc16d223a4a6a597c1792689260e8e6800292df260c03c807b12dd260e4c18075138d2c963799368904b08fc4124b13a54a260a32dc0b10cb60aaa3dac7b500052b3e1888323064e3b32533ca67061e0c8481a4a679de20c2476a49638dba5142321c5990c85257e3c78b6092ab0a9c0819394917317542e6863e90d30514a3148658b62487a427c38904ed211e90e82fc90731a3c09392b2904f0b3c89a45518aa2116240ac3a505f920262f993288ff708dc0ff45bb824e1f2c19085bb26591fc61649317104d1d8e3f887fa873f1d8c1cf47f7a89e45023ebc2b90fee1a0a3e1c27304e2174c91f47a58f1e2eba3cec2a701524e723ccc78104c6435a3c6c381070e2be23b2c12928d51c0e381916f1efd1c0e25c84c31ed91b2e3bc942306e11af683c907708c641d234ed353045919d68298e5d1cc212d472f4661898600ec20a80c9a4820322315c09b09a1097e2f693fa818f00e412f87d7018d18462e985cb0c75180e26a84728c03175c2e7863a8b4b17642e8863a8b27094c43242eb85d60daa2c0d22b03f5136e38c91e4892b19d426d43a38822470c90a405380a631420edc24d012a1e4a05dc24b2809014e05d81db19fa014c23e8c9a817702ec0058661051609fc144803d178231dc3008cc883b7014c0ed83a31a6d076e0ed8bc10c0617d402080bb115620cc330827d050e1f7463b8cc9013a18648988d5306460fc467243a38b5e16cc25984b52276349a0edc0410176198402985af03b64b3c69341db8b4a34dc2d992c30d7a344a029c0bb17ea00e40298bc10cc2120c5fa80390176198424a8cfd00a62f042d992c31a2617d467e8bf50b5e16cc69b85a509860e8c20b88330136076c3d592bc892b16cc0298bc117ea00e405d86612586344c40a8d370747349c2d685b309aa2aba0edc5ad0b66042c847405397ea014c6a983a31a4e076c40a8cfc83b74c9464b80950be600e405d860303b61254295d24311550e8e0298d530be62fd401c80bb0b6216cc04b866104fa31dc8ca86191a260e8c67e8603097a18421d1c07317ea08ac10f85b30bf6076c31e8d37024212e426a858080a70e8c2d885b300a6015443443a397ea0e8c24a8d27097234da24ac4b30d2d0e8e5fa84951a4e4c9464b80950c5633f42958d43080a0e8a24acbf50806025c3158cfd07470e8c2c98494874700e405d82490f321e941d1462b807202ec2fa86030c2322ac41987ab0747032c0edc10d1a6d02ee12480bb074633f41ff80410bea18443658bc10d3a349c0ed870317ea18ac0048097097a164c45591df00a2014c0a28e1918ed1c0e0ed926d0d962f04164827d18ed076e34e8d270c220e8c67e85b10b66325c158809f0c92339469b847309aa344c8ca81db18ed1a7605d9325192e0acc34e92ff17e91b2e36587ef1a251b2e30883a319fa010405d86cb0016051402e8765192e0acc34e8bf525fe1c0a3b2c0bb0d96051402e800b0c220e8c67e8041264a1c0e6938d37096a13543e1911b10891b2e30883a319fa16bc3158bf51a6e4b3c69386bd896a13548f588290f2a20d44108c770c32018c89a92d70592325a315c0bb05660adc64b8ce50ca21d6435346118746169467e460388b616c42d9846d08c2002c1088d128b4b16cc69b857d08ba11ac0058d1325862f0224ac53718410e8e29880bb8176) (ReplayFast.packedGroup 6 0xf0499c48cb803a17442ef8251002a36bc043823f2306198a464c89d118620341f888ca901b46fc46491bf0c02203427b8958919746fc48382550e820f8c3ac88cb04ae3d0c7c783071ea5232e8df892c918f3d0c7a983051d49230e8df8966913b0b64300459384aa094c1da83b704461dd42c9481b988635746ad48178ba2177c332480d821219fc2c947a184a21e84723827f1ce11e86128825305663e8413f90068ed3400c73647418ba2177c331439f8b4a18bc7b34353873e0d4a397c2550d33056c1a44601a37e24722f2cfd11ed209f46f8407b83a601ea2f0c49b2499177633c82d68baf0e24a2b420b852e19c410586828b9f1dcc3b683d50c020ee22ddd1b7069515fe33f93a4881b516444e929a88171c2c38a877e8813446c20a44079692292c2cc8b4087fb0f7c0ff43ed8dca1892195c047011507ae1428f1a81d739b484081e31dd901ee12a82530e820ef2014c1e10b7500960128de508ce41e2012c46108be37ba00fc5f1082d005e075856d237e237c8df80eb0ad2254403d80eb0aca005c27f83fd1195005e0c4845b003e005c014802501d6101c2048073194a1c940f5846120a9046613b923080530234014407b8bae009407585cf080e102408c89530c7a01ec1cb937880f7046400f8017011a01ec2e785d70c7a03ac1ca890c823303ac2b7896880530094075840708123294392802880f72384012801f0b9e101c2eb80170812254c046863d00f604646ec40299bb200a46ed41eb804a101c204905108d6416a08ccddb08be3782014c45d1bb900962f2802508b60dd400f85cf0bae005c8d9863d005202346da40298ada03aa012c02501d604642b688d8804b00941ba80eb0bc200a42eb81eb05f60cac37485e5271d07ae08c81eb07da0dd400f85cf0bae09dc31e8db483d704640f583750b9e175c31e80eb0dd2175c2f2878f04820fec3938337271d0ff6204840b09e64eb44ad43ed8312007c00b811901190e862688664865b13547c241eb8bca0b6a08cc56901d500961ba85e501d61e3c012915707f6086c1bd91b3127603b63748370804b0dd4075878f04ce0f54012838111d100961ba83d506560e04117840d08160464204930712ba03ac37483d5004a1e3c2f285d7126624ac48a8c7b11f624a42cc81bf02da03b446391b3271e0dc41d382292716519a076c0ed23fe07aa195c37b0702248a133c3d717a50096075878f0bca00942ee873707b20fec10c82ab0775092611f838f0f160f641fd42458ee61d6a0c9ce43283503ae07591bf12d503ae0c980eb28a6159c2aa8563065a252a0c9c0eb28a61024206893112c24c1c2ad893b11be0dfc6338969192e064c47982450f8222943178706848b156c46f822f08121034983893b02d6101c0cc80730aae0cac4a841939276312c4b285a7193224c42f08029101a24bc17c9269128a1cbc16f8769102e4d72075d45301d6159c4b48c9718ce064c46582451932312c4b286dd0b52102c206856b12a2436431690b3217615fc87342458ace25a427f856b12a1064e075856b0ace254412280eb0ad608f4a298c4b0bc200a42e780250bba175c2f290e521b2159c48482ab032624bc4798965123e0f2c17d8945037e1cbc14b83a11036227c1c182490a6a32da124c63323ad0916075856b28a6159c4a890d902aa0f9434c82028327178401485dd07b24e348c1838f05f103ae07588df01d60ff4a2940eb920a514c6258407081a05b412486d3032623c411780eb0f7214e409f8caa81d7514c6258905032623c4117824902da16a4407886301d609144ab8c3b12360fbc3d081bb037a25049af826712720b741bf9112848b05b4625935b129a158c4b241c190ae224c6d640eba8a6312c0c980eb12ca312c204840b0ac625349b084e512ad064ea298249120a09141f688c30da605b4203840d03821ee49b2819283830f8c3c585e511861b4c0b685a90a76312c014801f004a101c206880f038223cc64c88cb037e24dc3d043ed848a09244829453187e09043c488f312d2319c9ba42458492241429d945300e631fc3dc8c711186203c369816d0b5214ec6258029003e0094203840d0bca1e2c1f18cc3038316b412291570a721d6c1c4873707da075448c869d038248ca63fc07328a60924369816d120a101c2068c7f11860f8c66191570a720dd49094cc380ea232a63fc53b18e3514c638920b0ae930fe1ba940a849309248df892e920b0924a29880d047624ba406c407081a1b4c61f450d86ea3152124c24928a6237c1fec56311b20cb600f8407002e10249058089065743646524249a8a609241f2832b04061794196432b84921794195832d8b9e177433280dd05b50caea2982ff049214d42f2878b07ca1d6c39b85e100520bec3b98c5521a646cc6e54249a8a6331c124822f198509261c2816d05fe005c01481650bca00942ee82ab0b9e1d142f084070bae10340ca87b90f761f04431880d114a4a1494d853918961abc382824906564cfc484432b84ae101c205832b065a3a8c74f83cb18fd092630483fd080e102c7798efb1d523b1422f85ed049201043248417105221ec28682571209331e0a08cc3a37e23ca461c22f0466230a65dce971d7a0c447644c6387ae318a65bc40b081a32dc6618cc70af232ea663d01f06223fb2661d01706223faa65dcfef0622))) (q (q (ReplayFast.packedGroup 6 0x243c00e825b04a2242c2d2862f07e23f0212ec3d504b5007600e859304c6091e013825b04aa094447e892d12162c94123825d07c22404467890f0b4a239411783870f0a18bc9fa90fe84cb37fc6d2425d84aa09441c68c74833711a45cb40bb87fe2e5c01d91de80473b8c13f8e9a803b00742c98263004e095412888fd11f224b48d18c75119e1e342c9826311fa238c47f825104aa31d448791a3119e2c9448088c104ca094c48585a50c5e1e147fd902b1cce3d64206829d012a02ea00ec59304c6009c12d88fd0ae60fc412d802711f2094412a85e3003a17440118015234631d4467838b010e231407092f300ea097436b819a8ae7009c12d825104aa164c13188fd004600544968c7507160f84070438b8ba209442ec811b0c7636d2123c25504a20e2c8d140279262096c1f88593057e0b6c123856d048e15cc0d181af010a045c08d823d04b6178c2e885d90c7e459448c891f045a096c01385d10046177c331866507ca0f643a981d50d7213242c385388d7321b42684573848e174412885d91b6a18f42b9863a848f234c496825104aa174412385d90c7631d437b863d08b6096c01385df002a1a9c314874507ca0f640b288d508fa1ae246ac59304a6248446a893504ae0e0437ec2971e491ae62c9825504a2098c37e8fad1d623f0c46b8fb7061e1ae2469c8d3048d24a6092869125f9238e2c982bf04aa09442ec82531251235e2c9825104a63c3c785829711ad234e12d85df07c61a9a37ec37b06ee234a123c25b07e2091a300d3df1b523642123c59304aa0074123825104a600546da80870236023448c845b08fe180447182ff12563ce47928f0f1c5e3d647a68299052e09941ff85ed172e1bf44148f5510f6149c3488c829257096c2c9892b052e24bc1ea88d7926a0dec46b492f8b260afc12a82510bb2094c63a836b271e08843b983bd12920e1c46b492b84a2094c49548e384a236d400a801d010e1804046847f08b6046c12a892f18ea24cc3c688e30706234a499c91904b6164c2f18255048e09441298f391e4a3c3c7178f591e9a0a64132916507fe17b46418b970d224572497c2511b6a005400e808d010e046c48c85690b26094449788d5127e1e347ac862f127924be1318f0f0f1a24ba498c25b07c61d02497c37d11c524b61f8825a92573c2c1418f3492530dac9c782210ee60ef2492c58f0c55248e01d8412923f094461a8c79123b0a0c005491984a2094c48c8289123709ec72682b31f5524661288253121a24561598f9f122309fc7fd490d9c8a09fc7334909877e2fda483c78f184524163c2896291f737cc969429b853636aa2a8c61f0aa1205609b8814901300e4404425f8bea097a412c38f10490bae0be82ea8a07132428144a78cee129a47bc001183123d60008cf291e700045db48f1800234e2476c0011a6923ae0008c6c91cf000465f48df8002323246cc001188d23360008bea9197000468e484b800234c23d6c0011a791e860008d0a89db005c15f85932369109e2d38426878713b49b6439fa25a2152171c5a910950b868f18dc685370a1c9f9425d87ca096e1cf88cd0b260944129825b11be0a5c1318fa084b71e843a083c318aa0dd43c5839f119a164c12a82510f5a2c943d288d90bae16944658297053a0a6c4608901121e233c47c87850c5e3f3c7b39033081a099405dc25d04b60b8c17080ba91971eb446688ca8f5b0e7c46685930ba209442ec825311fa0a5c7d08f2704fe095c47647a1873e23342c9825104a6242c14b8fa11196239a1cfc7ad07861d0440b80dd04aa094c8d388cd0ba217641cf87a111fd23363d683c3119a094446f82530326164c13188eb07861d0446f825504a6469c49a83c127762482475c7410f160f0c10190d304aa09441b987731bf9237e1e187410476241a466c0dd102d203607f90ea878746fc48383c304aa094c3a091a70b260a5c4a147a184ae1e844758924873f09541298741234e251c1288f110b26098c49a88df073e25221e1c8cd04aa094c3a091a70b260afc12882db121609043389183101a0f0c7d088cb04c623f2406c3750e82164c872880d0712233c48788f111f9233612a82530e82469c4a1825304a223341e28fa10b26098c1298f2704a23e842e885d904ae232c13f88ed9242401c475c80d0c7523363d6825504a61d048d3859311ea19c447683c321ca2034a058389119a23dc1ba88eb11e3098c0b586df279923b62c9825104a63e8413188cb11d522360008cde90db14942c54005800a2232400c80110d9237e12a825111bd232e2e882510bb2094c7d08f2704fe09ec80388cb1fe523a610d83fa91cf098c49e48e1847248a246fc39118e9236612a825117c51eb63d6859291970e4431d48c9847e460a461c251113b32546da480d84aa0e5444e43c3901a0f0c47f83cb11d90f0e1e083c311c9203647c8925078a239a300c60104a22034a1f489d8d9a0d12406c251287518061288627287e0a0c1448f188b2746fc30085d9113a230c40688c90b26232c46c85a522620e544af839111be24b412a82571ec63d0c1868f8e91bf007400a808704aa231447f88f911fa233c16f80751ba1236612a801d04a2094c00a9231010e06b41c98397071e236431790831f1a410480d8f01061e0ac447c48d98bc609542e885df0bb224fc4888af91292) (ReplayFast.packedGroup 6 0x1a840ef8c448c4f295c2b5895b05ba14d438d862708b61abc1ba8adb146625a4190896a946705b425991eb10661edc020821f044a07fc2d885af15f21c144b4896b114a079443389b1146a28cc0a4850f25092b6e0b6841b15b5295e4ad82dd0a4e14d40b6841b08b60bfc199833d12ca295c56dcc6504fa2eb252bc16d096647ac02088330f6e25a44b585bd25d125ae630827d175125a6601827d173925960b6841b08b612cc5ff8c3d189a21fc093803f0292458420949638b5a16bc20342dd85ba1ddc3b8872507e245043ad944e8a570434295495b890606dc4ad49518b5e16c44a6881f12a2307a4adc5ad0b621c942ba49578906081a108c5b10b6611dc108457d8be60c449f444318d1e1a444ab8c4c85bb002c63c827f18f2256c00588e918b2258461e896319d20b740fc8c390e9633a42e3800b02da12cc2be8411086220bc6188883061a1ada16ec00b18f2256c4b0896319d2092c47480f112ca31644b387770ee20efc3ad82dc8b8f1a3434785c718990b760248c3d07fe31644b48c4d03620b74618833116850b763478c390eee16b411282dd061a0ee46d68b2911260e7443d8c2f0c8a316a4b4cc390eee16b411291510b8e30c41dc85db1652316c1ce8c2e92cf1d2c4b2c3f11871258e61e8c5902da12cc09f853912a645444198c310f6e21dc1f8887e92c305b420d8c9a92b7002c0b6821f044a256c20d8b7f17a200240f1813f03fa1234435800b0b5a31244aec4631495256e005827f12b3316461e8bd1001204fc454853912af454461849538bda00fc20c4947a21a00fc993494398be0a1c615448d84c212341428b9e91df23bc5ff47cf903e33123dfc5f123924d5234bcc450af23132344c56b193514f608d804325ee022a123c019011505b629e816d0b5a2d642b68b5b037e18bc00541bf8ada06562b5864082db16c429e85ad16aa28140b687cf03ae250c5ac866f1552254c34b813f0eee247c4a38381032a1e145ad86c7109a0f644858b23116606fc6688c9f062230d20dfc3cb07222c2c12b8246832b16b45028381079608bc2d885ad16aa05b42d78b57037e2d642d9819523b61efc3e080091116229431394590d122d6c2b483c28f9f1f3c33386970eee1dc41f28dfc8f9f14f42d68a588d2f089410f869703fa254c3e7853d0b5a16bc2d98b5714b207940f18bdd0d2a1d645f48bfd0af22fc48a88bd906260f8c57449538a7a16b42d78b5d16ae166452c47cf8d2e2f34674853d0b5a2aa42fb86650ca21f3a4a3c53d0b5a2ba234bc7770ee2199c34b875b07ca251a4a8cd4b064e31324a6c94918522ffc1888c0892932e44657830f18b1251e48586970b6216bc97a85230a724ae434b92f50b5e16c448585230a72326c2b4853d0b5a002c5ad862f16b1242e2ed85cd0cc91a5e33385af0b62087c11285fd0eb219940ff85d30bb64bd49cb8523229a087c11281ff0b5e16cc89d853d0d2e242c6098cd91a1e079452b490b9286135448549438a7a16b42d98b4e9217306c10f822503fe14f42d685af16ae29642bc81e519c51a5e112821f03fe14f42d68c1719ba079452c453d92861a5c4a4853d08fa250c29e86972286242c68f4943896e12fc25d8947097612dc67a847d0a7b1a5c29e84b7097633d434b853d128612fc25b8bed1772252e23f8c9a9287002c34b853d096e250a29ec53d129333c42608d1e8a7b14f468f8c9b121713145f4453d929219142ed86511916093468f84c517d214f423a8d090236242a29ec53d001525262ff8664928f33d464d8bec928b24cc57d494385163122485c401001603c402585b10b5e4be407185230126348c298853308fe34bc6748bb50bd61a3c01881271215250600792f691d317ac2f78c588327064c7d08e4705663c422e7c3890b9e4e641b7876b11d124fe32e865f0dc524f61ca940a9277010c91c4939807e12ec2094937825e2dda41cc31f031e20e249ac5f515dd0cbe17e82f9065e10ba2cacae90b2a2bca499ca370b322bca498c51b08ad24be1938eca925b0a5c9eb928692270724489492b80da3822490c5992891247e3c58db89233234c0fe43fd838e0ff2489c23722d1243e13091870c320512485c0552291240e7b483131e7524063c282c691ff041c01548fda682139c9b848f981464e6a472c7790ede1c9a471c0d50241235e30d8ada802f005c5df44e1802e1382252c01709491ce600b8738839b005c0e64581802e160246ac01728c1234e00b922a91a3005ca2a46e3802e1b8a467c01728bd231600b92049183005c9fe48b1802e4f1a436c01718dd206600b8c0c9017005c8e346d7802e423235cc0172539179e00b928e8bc7005c94845a5802e4a4a2b9c0172505105e00b9262871b005c906438b802e45ca1a9c01724790ca600b88b085c7005c8a740e9802e03a214ec01721c505d600b817482ff005c0bf402b802e00aa12ec0170bcd091e0de82df0652202c407881906a5009e01d8417098e032200ec247004e178c2e885df0bb200741bd837d11a215b4487407b8936203200ec027003a01ec12e88ff048e164c12d83e31226242c14e872b0ce21e0c1718559120101ee123802711f20ddc00e825b04aa094412983f11f5a0b7c47f807b18c60f6448188e5122616647df4247804e095412888fd048e23e449691a318ea233c1c0829d804e)) (q (ReplayFast.packedGroup 6 0x1acc3a286730ad215b42468963126e075c5ed825700ea03320b4c0270dee19ca091c0f10a6a009c66885f10a523314347848f02da12cc0918ba708c200d44559123105e1bdc4418dad0e8a1fda091c535004e33442948cc50d1e05b425985ad0b62120c0d785750dee1efc61a40f1891e009c28c853922a205a40788483049e25240918cd1193e17c4313845d1981048e127803f0452009c3bd915106de4664241816d0966048c6578c7d06a2109c20c85f518b1109e09285b10b5e20a441988030f6e0b940a3868d031250bc29141238452009c3bd915106de4664241840102da12cc2d885af0be244344178883084e317402e850b0246148c2ea868d0b9a1ad437b863e8a1705b4259842718ba092c88688330f6e20a401f87930292024c0eb81e30f7a2f62213d10d1052200c09285bc849f08a4013877b22a20dbc8cc848302da12cc6058c291812300c2f8830706a2093c9aa8bfe849f1a442d885af105220bc4018883178a1ad409186f71172148a078c1690452009c28c853922a2123c0b684b30b62087c2d781b90af6093c6058c29173a30242f8869108c20c1c20c9123105220bc40188830d6e1d141be8bc5024603c4291424fa2a2142c013816d096616b42d785b3049e2e345d38cd1193e11842f8910d11520c4c8e08829106620bc5ed8803110613346608427197a170626a8b64849f4544127831f060a32ba127d15102da12cc2d685b10b5e093c09181250a462e94657868d08c2063c2f8910d130620bc0eb8883259a3622127c16d096617042e188030b7a2f2c02a824e8b8705b425987b11052051c886818f179517060b684b3174a32bc0c78946849f200c200816d096616bc2d9824f0f26024c04d85c10b7b1a442de92508b832f2c6978461031e4c9c49c45bd8be244344a3882f06fe4a9a0b4c229004e1dec28c853922a20dbc24784010b5e16cc65a8c111a0a328c18f824f024a17042de8bad00aa063c0b4814707361ec43c98093013633c404b809f17c2517464245bd804e32d48cc8c6504f630f228cc5190b7a1706608803d187916f601f804117fd15ee2bd803f006a2e722bdcc1100622eb228cc519187a14640138cb50e3216b42d8857b0aea46448c5827b18c915ee24182871759146638c8527091e009c0b684b30a3215ec2e085f526aa20a441988030f6e16f422d84830b8e170c0938d8b0c8a2e9c339c27d223e317a322c5f5050e1e3445083371749170e6628287177916f638c85f90a4e009c11485ad0b621dec2ba91a5117206241b885c31b16048c2de833705f1170638c852702da12cc2d685b1189a2ffc09386450aea06240a387b3105e104c22e85c08c8b009c61a816d0966116c2418413173e20cc0c793088af7146438c85f9004e0bfc3228c3517fe0c142bd8c308c8b0bfc38c85f9004e191418d830f0af6327a322c2ff0e3217e40138c0b060630242bdc7590af5171e60582871739170e605827b180517060b684b3083217d462445198ee2087c01383fa891f08446208027042232e411485b10ef616bc13d828718d22ec4241918b2332018c1b79181115d12362d6896302aa27f216ec04502c9077e2e68a5e81e3176c35340c78c3218f202dc33106ae0e62013c1df004e016c2b4816d083616c42d99195223e1212013c05b0ad605b420d81df04c2256c0a280270a7204fc8cd8009023634aa013c1df04c2256c0a2805b00c615ac0b6841b08b6142c2948ccd19d2002c0b685af0b6613443158d2b264a004404981e3010e042c474895912a2009c5ca80c680b7077c0b685af0b66016c2e18063036e4cdc57a862a80b7077c130848d0016016c16e816d01e214cc2928ce9091e119c267822b0b5a087c11285b303fa04848478d3f1a662fb40f18518891f077c130805b043e08945e58bbd091e07f45cc81e30a32118c5dc451982da16bc4b187451492168c2648696891f05b42658bb5177215e433940f183be0984246800b00b60b7428c85c10bda03c45e5848f027e189c29c91511749123e0ef82dd091a002c130805b0a3217040788bcb02da12cc2f68411105e220c6748529173e2ef445f877c81e305b4259848d001617b4208882f1106077c16e85ad0b6203c467481b10aea1bdc1458c590b8e259c35940f1801604fc29c915101e20a2c61840f18016077c130805b02da12cc2f6841110521e54988803500aa100407885b10b5e16cc12781250f26024c313848f10f61a34291801b0c8a026c6974645813e025c64e87f117f9123e04985af0b66191424784b11a5d189e0b684b3082220bc44188330f6e0c4c34888770d6e075c3a289628b8312343a3451988ce117c5d6448d83be1c9430c91aa85bb09843bb8771121e136c0a241df8b5a16c416e81df091a1c74006448d8a3230ac0ef82dd0e3a1904246800a8a330b7428c800b0e36077c320453f83c626da28cc2dd04fe14620efc3f103be31e400585b10b5e1704674827f091a14fc3f5881f0fde189a29fc16d0836116c4b291510a7d17060ef85c105b914fe0b684b3187a30c443f85ed082200fc29f4969807e260a0efc3f103bd189e0b6841b08b612cc2d785b318562ffc61e8c4d18823124125803f07fe049c02e841310521e543c989970126026c62241df94ae11dc16e85270a6a087c11281ff0c4e2ffc6268c41189221fc4b287eb0fda) (q (ReplayFast.packedGroup 6 0x24a3345198012329a285c00922cd124e004921c891f002493b4135801204d21a9c00906a512360049226886300248a542d580120b52213c00922210e8e004918685c70024884422d80120b8a095c009025508ae00490ec845300243bf4225801208b210fc0090d464baa108c4e7246d05be004892b08a905b600482510ea21d5432e918704b9051e01c80371d35051695b869282871a3c49a41238bee1c94308866481e3173431d40538be21232013c0210559002e00792528013014c09185350246084407881430312002c0b684b30b5a16c447485330a5215d422d81450012009c61e8c4d18b21a3c1d14027801203c4144800a8013048c078800b027e00240a18189004e30d45ed827f051605bc3948ba6828b03c4091813f0012050c0c4802705fe051461a8bdb19a20c441918c9f126e32c20a2c3810285048e0a18189028a048c8a880f10ef6009c3b88727028e0d243c6414581e2051c00582830289051e078800b004e051c0a2827f1869051e0b684b301e233a40058027028e32d44a9882f110620cc3db85ed028606242d685af024633448a88c9f10ee0c4c34881d70d6e0d24499414782860624078802702da1dc42d685b10ef610c20a1c0f102860514005827f0455050e078800b04560a24078800b045608a40138ba702862f6c0a38ce904fe34340b741c1866a24da0a3c16d096603c4005822b0bde009c0e08cb526aa20cc3db8041027e051c29c9151193d050e0b684b301e2002c11585ef004e070465a935510661edc0a18008838303c4013816d043e089420d81c110be14cc674848f19722584213448f81e2002c144822a838303c43bd80270ee21c9c115822900162e9c5e5831d0dfe2be40e0815b232110c620d8531268d109e5ed81fd03c63304078800b0b5a25720a1c0270b6216bc0f180370286051c09387cf193d08ae11580f10016009c61a8c3d0a6231644b0843117a200240f18bc9063e1ed444b422b81e2002c114822b173e351c620845f091e109c0a2448f804e30d4078800b0ee216b43bd872718b21bfc5a34147804e04940a3830506263342246c313238108ae078840f04522e7c213814504562562213c027186a03c448e422b81e2002c0b7856b0e5108a6078800b051a03c40058027051630d2108c0f1004e1dc43bd85350e4d07062d685b10ae9048e078802702da1dc42d685b10ef61c9c945857481e3009c0b6822b045216b410f82250b5e16cc078841b0a66048c0dc81c1099e13240fe8121091a0844247908f1a3e2fb42bc853e8423123411280f10a66087c0b684cf03fa13240e0812304222ec45da8b99084e2ee2246c48d0381123e11280f10a66087c0b684cf03fa13240e08211004e063c65c8cbd17b63304213c1e30fd9070607885330a4a307c0138cc502462ef40c7821f045206e40b6822b044a133c0fe8bf1024234cc0f1810d12d9048e07885250382048c62641c182da03c420d84250846070429280270246331413d8c728383018c8d2856d0119048e09180f102da13240e08c450246070462480f110d608940788533043e05b426781fd11de1fb20e0c16d01e2132426785330a62084401384b30382302c6098c29179a306c60b831d0be613542bc80971b5a20dc24941c1844a03c4299821f02da133c0fe84c90a6208440e081e30b46346c69787ed1a7d07065fe8be90d1e17cc19381c11715048e091896101e1048e091856d084d12360788533042205b42d685af0b66304c2648c17183615e42e0442781e205b420d8640837f20d442b883a824705b4078841b044a14cc10f81fd0a62109401382290ef650bc5318371024606fc127c349069a0f5417e41bf81e214cc29885ad0b5e24cc17c894c824705b407884230836175431e40f1804e16b42d880f10a6a14a40918cb519f2341434781bf090606bc02285750dee123461e85f3063a1ad44498803084e2d0c247874b19aa07e4127448f81e206fc0d78045091a009c091852919f232d429a8d05187a0c7434785ad0b62120c2ba86f70be61ad44498803084e2d0c0eb889710ea05b425985af0b6616842bc8cf1266e026a246c5ad01e206fc0d785b1090615d437b8535024634142948cf90d1e123c013816d0eee1dc42d785b305fe30f42f986b51126226440187dd084e0cd43ad8cd50e9620245f084cd19ea33c42bc84d516d1109e65a82290ef60dbc65191990c8e1d920dfc123004e32d45d682871879048e0df812282d315b43204123884e05a4091848d0ad2009c5cf8281223e250a246c42702d2048c0788535091e05b425985ad0b6215d437b8c5908622e7c2f88461006a22ac891882f0702220c24687450d65109e0788483035e43e499b816d0b5e16cc08d862a82d305b4259812301e214d413d828702d20c7463584270a1606bc08d90f88a1714d40b4816d096614a45de8ba10d1e18643df86f72281109e1278ba117320acc5d18e1905920064935424f81e205b42d785b3090606bc99b862a82d32f2c63e848300c64602091c0f10a6a009c0b684b319a217c409182ff02d22e9c0d78045186a0c449aa8323193e20cc6588b430f5624dc0eb8bdb04ae43e408580cc82d3009c61a816d0966123c23080f10a6a009c66885f1115620bc44188330f56048c01380f10a52331429a8cd1117e32c41888c9f05fe1a3c0b684b302d2) (ReplayFast.packedGroup 6 0x3d8c2628f6498c305842c047038e0631847194c79896a3a1263ad3c5235114666ef906f05163d5a1c6c0dd046e4f1407981210a320e325dec0f317792f46079914517a131ce26284b7098239da4a8c43112a131c66218d6898df22c49e24c3b98762b1a636c03f1c392ce60238b3898d347742ba46258dde1892633cfb71e9a09fc82c4c6585060a247894c6384f63fa2630c7032839317ea19906709863992486c90d1c5d31767fa8e5d05663d3262cc5ff2575314e9f18c4d989a11bc2359058989b37642348de09897174c22c417b855602b40bd93368a132e5c2618508989314c424248a9a7f23672282c4b90a09007e454801e988f11bc6cd4c4588c611946d24b3d88c6359a41cc0311071141626a8505167a4b5a620cf61187a3d7a61fc4b5187b192404f84d510ba265a61dc263160130e626a809708e530d615381870b8d30c67468f930566407249cc009127208922d6c95b26b216b2617c5af09260d2a4a9c7530c9a19a244ac953112a0c747814c2b8c9e43aa614c6ed06dd308e37691b0983f02b49874c1b86764bca60cc6ed06e52e862d78ba0855b02b415648b991721fda60bc5f717d130562fb8664917322e48a04c138a1644c2608c7850e0d1e063c08b82981b036c06a88c0981717dc8d5944f0eae1d4c2de48f9809223e21c6c0f9071930260a9802a9807289421e92a896af2d5c2e34bffa0aa1bfc8504bfd9dbe4194730905f037e419a5fbd37709a12fc625a8e8297db1d645f5c5fd17d3191c3314bcd8cb22f325f1d2c10a712f86323874285c30b849b392891ef52f7637f8f368d47010c44886a297b717f45e0866297b3197c32e86ec830f00640c34bd1801211625e6c3ab05512f2e24f90ea979302f451c47778f1e1dda5e2c41b09092f0e0048456977f076c13846078c0e11525dec23703f92eee376822897733d6c79c83131d352eb65d6941308da4f3a5dbc00908a52ed61d18276976308a41d186ed04ed2eb673a8e7d08ce35925d4c35f04512e9e7a98f4f09aa3d425d2c13d00552e8e326873b04b9219643286ef04b92e862d88538973f005c4724b9d8d3a44fa5ccc69d08a92e566ee906908ce416a376c6f10dda09725c8c739171b07342c84b8b8a9646525bfc5570de92dde32b82288e2f1e145a2470d8e1a1c5c1144aef95de399a5b4c65104b92d9620d8666830f00840c34b5d875202b437c4b5787520892594c7530eae08a2391c7130e4608a257ad0cf27092bbe73084691cb91af635e94272106117c83e4adb9af60522533cff51ff611a47fc4a5f8cd21cc412e4a33993613344068a3294af1b8c3934975818a03044ba494d834206ac1124025804a253483a4a499d16398251ad0eb14674dc465249c78eb61dcc31280e8936f02bc98c40e1814603824c7c6f50c8d260e3108c5292d7251c331496789260d94323825c92cb09dc469829d0449258e2ac82a292c3088c4aec21d03fd256e3b9876b0e4d25669ab89591b3211bc7b8495988d211ac6d24953912a3a92390c5f70e42467a4a8c1870449253683f846d1bcd252682783271dad1fbe3f79084928f1b8c11649438eaa16ba49dc04b099e038a49cc54d08a5123e9959135091e4e5a49bd3910dad24d60d181b3044924ce18f8f68881310244cb492b8b66038a48ece3f0dfe390248bc12f0055243e08e81150449240e8b692da91df088c113813c91d327144e089c7139612544e648d7839a163a45cc7530a1522ae37190cf0459228639c858a912f04cc0c3489586360c7c7c7487f874a07523e6c6df0f991fbe1938eec8903124c17c40cf8fde033c08f84310a66120243dc4f3170521de2798a6090eb2b8457584f315ed12c62c484b0890317ec240936310ea185431e4875890217ec43a86410c7a1e1c2e986a690eb033c08d87ef045221d432388770d4d12c632b84b090ef006c00c87530e6e305243ac2290e6a1cf435340cf890205a40474003812e078c01b80cf2662000a435c73503a906fe09381e3006e06fc3d8814890bf4454345881e908f1694015852301aa128e0e684a3016520ee41d831b06063b4241dcedf061e40a241bce2f1eae078c74d47f1894616323f7c481008e05a404647ed839e072c01547eb815e12ba3e7c519272d1f36131837d21e91efe2d281208f7b0874903474f82f2089235bc67127a1173e6f8810d210913b653389031d390ba617483d50b9d128628d84a0880317d49aa42e789da0b5a0edc06b00ce089202cc2232272434433b84e8803f117426185f100761a442008125221a014c189801f105220bc117912303b2200c441925105ce1adc0b5872b0f021d3c86d889503b601643e6452b806a130c295405f80c201fc02f84268f6f047c11247b5875e08923cec4ef155d007e43b9161003d1e4e25d89168eff011434b477d8e6e0f643ad477b815a08923bbc6e91d411c1631783870e091dc611c81c707ae07ea255c4ad0956195c2c74747844a234c34b47118bee0ca4a234009801224aa35ac00924711a8e004893a8d3b002446b440b8012102a34bc00925f519ce0048bba8c8f00245e1436380120d8a322c0090d39189e00490f0836b00240da45c780121e722e1c009108d0abe00482ae8b83002465045bd8012263a2d9c009274516c600486a28b5f0024a3145ad801242da2bdc00923b115e600487108a7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1a766c631157d3b2e1d18cdc9d6b4dc475a4ec582660be2738ce7120512f0e30b8bc29b3b36746b042a5854a0b5a6cece67051638ba1bbc38306ee2a4a6c8cd9d187a36423fcc67f184e04243fc4b9d973a17726abcd5713a60df44e24ebd8dda0dc275acaed08a2433430f83709d474c749bd82d69d4319fc08482d699d70b243e182e9055233ac1534ce599ca419a3e1c2c90f853a7e8db891e9d1708a434e86f49d0f00640ea81da9d0b49cc16d4e838d1e4fb2500c6d30ccd27fe4ff862f14013a0611182d69cff04cc17e4e7b875e075273cc0750466044a20ec41d01b6013a67dccfb232930260b18c089bbb41a46ee828b1ea539de1919048845704541154e758c223052738d06b06223d4a736c64f1cbf21b44064e558b3226a2724c61927a5388e7118377070227aa723c78d14020e0c4f049c38f1a274c1c189c29c87185c31e4e33826e0eea711cad506f6278270ccd1d0d4d25264a48f4a9c1304cc17d4dff84821e3c1fd4ce7a306199a4f8c78d070627c262fcce718be41526fec4fd132137ce75a8ef4997721b42714aa199762a8418783271fe1379e8ba84e69aef35dc19182e09bbf42946358f969baf34fc0a088769ba346dc3ad4d4b9a963212620cf2718823c426e5d031061e3bb26b4c32327711fbe3f78f629a6b010c39482e689e313f42784c7397e231cc6b48d349b8f403c84c8fd9187a42426ded01b05623e326dccb83135e13dc5b74dada17e3f8c13f8f8a95d713bc5754dab8bee18d44b54d8384fe421a6a5c0211a960892484c90906460c2481d49099ee60c3479e44ed921213b263cc4c318f133e667c8d830e0536a64718f669b07360c9ff4d998c5e10326c5c7550ea22eea6c1d1c504fe12e484b4d7ba62a139a6b4c4c71d010aee06282ba9acf110c24e825c9ac7139c8ca48b98c2217dc45c87570cc50276190809c83e307dc0f882249abf17248e549dd93ba2be26aec2fb272217026abc38706f62a4a6aacd050ccd354e39b850a95433c8c79b49dd870e277254fcaa10c5e2a7a6a8cee31eb20c3c8154d4d8bfa191c3a886629a970dcc0e792f0826704dc09982249a932be4319862f15c5342e9f08d0a9a8f194c25749f186ee27c26a2c7870e4d350ea22927299a31e2c6684b77a72216ba329c65316ed3506898878b0ea2142a69fd3b3142d34f6a1188549a7321b442a4d378ca6195c3914d359cf212fc8494d3395ee51a44c844e189c22392698c30d06463d0a690d09f1a4242ca5bacb75172d34be29f8bb4845b08b4594825a93930e044e44d2d8cb2195438649dd86fa2772695c6e90c8d346e0208d1a9a531e1c52b4d279a3a3052692c7870eb5348e8408e8703c23bfa690c4bd1d11347e1d792ed05f91bc637891f89a3b174c2e5863c98db00ec6364d1b807200f47114b4f933a2d3c27b8b589a2b345496c46ad8ef21dd4356886c9a2b2e2498640f18baa03c243bca4b10ee29a2689c6310c6629ba361c6c31a2320fc2684d0fa52a18aa686c86d09d1342e59a862f166516162c284d09a1317fc26492ba9a0f296c3178a5c9a0b17f43aa86470cc9340e8af83a29a03118c61e4cff8c5e268266fcbd9219e2ca261fcaab0c5e2ab2471c8e306420c2476948e3a0660c3c777452b88d614aa02fc01900bd05b632f816c8b03096c2c047f188ba30fa3c0c76d19bd1cee07c88e2841f13cc10742ef8e760bba39ec7850f01128639e84a08c0b1a8430241d183a21fc23bec78b0ef9136627b84d899331aa464c455180da1542567c01d04b9100e2018ace99fb1e148ea4029807a00a22bcc64b0af1202e12d880a8ae74dfc2b94cfb89ce4d0267ccfd51fa612e47244cf786420c8c7724cf580224492679c42f103d33c67b68f131ed63dbc61e8f28912b225494f4cef869220541a642478022091a21ed301087a1d92614cc2904a20daa639cbf121623a1c25e909c97e331cc5f84ceb8ba6006489a4ce98aea4f0498348c5a6fe2312673cc5f19ce131472e42ef85de0eda673cc5f20ad339673284b920c133065f1834a97e3330484a8bf099c7383484e846d217d2196432822899c33f247b1827d1bd1337e12887730dda0b8a66ec1db2269336e06980d9005533662ba8529260d2f860e48be099af007400b47999576273c5478abd153a1e6453a4cd5951e098c53a4cd383da03ca668c7350451053e0a7815d00552f8663b81c717c1333e11b80dd024133366668ccf1ece0a1c6f74ccf85120a346cb4ccda09a3d2c1458dd6997b32f47a58f1105063d9a65eccbd051209ec7e74ccb9afe3acc13e8e9c999314cc29893f68397072c2f348138e9e1f248d14145807205121aac26306aa204c8d64cc7874609ca662cb2526824c1a661c1f1121d330684e90951cf522c608e890f11622efa59ec2b7167a39fc74484651ae12cf61458b3d1ad532fe2338d9e997b3ed413f904c997302343f68934996f096c1008203008a234a0e6c1cd0b1932d67b28ded0516421a658c2b31b7932be71e82b51e6532ae15b82b11ca9329e11080b30539032601d80c91245328e01080af12a1328645482b127be370a64fc83d1887500c9ef82b5188532769ee89590562403264cc3b3026e0bf264bce5b1e960acc7f94c8da00a39bc1598f649917156c21a4c85853a00ac112813706e531fe13f942898fb155c4a84c7b9c62) (ReplayFast.packedGroup 6 0xfdc33f81091b2533de32892110dc23b149c6413785f20bdc09b91788ed333dc7298768a00702f453f4973818225ca798d26504490b4e16986e08fd71fac79887a69f7f3efc82480492562199c9c981f325ce4be462a892b20060b6a824cfbf25f2242c33382390f1646bc824893b038a07fa824c5390aae148a2d1cedf20d63d4c2d19064a06f261c27e8ab89f7f080c0aa866718aa0e6411c82db0406242c00e907121a609147df820106e60714136826b02be2592818ccab191939de16b8ea322ea17fc33a4e53856e0ac47294cf79c723cbc15a8f6292933c6c61e8f76926740c428c431b9eca0c74844431792920c6c18b89331d390c5e18c83171d5925264a48cf71eb60c9474d4dfd8eda37f2607ce77181e0c6418e8f62a06337642638d9c9cbb39742638dd896fb29ac2cb8b7ca05340a4590851887bb0f7417e50259642467280ed19f1b5d39de6078e771ea5406637f8f66a00b40948254e6997460eea731c4ef11290c6e18d8315063a3bc25ffcbff213d39767178e691cba050c7314fe38d962eea6d8c047017238546d0827f1b613ebe3179004850b0a1441e4e6f9f5e3d7a6f6ce6f021a37b27f0d13f232a0b5a788cf1114d539ce221867b09c5173e2e78e729fbb43ac272867b08ad04ee355813b1d6d37ee6fd8ae09fa713bc3f74f73a1be48c2195c06306552d3e2739341169d3ade47f8e4b90da43aa0dfd0bb1e0242fc74481bf216538967ee8eb71c963f8c0df8fe0806f389401b803d1c71389675280391c49000e25f8002995b42fc706828b1f152986656901c81d7298407545bfa1623e2c80c90c10b7e3bfa0fac1f503de10c25d0cba10a45097e7e9825f1ee617ac7b84f2996f234ca65bc239196d386e47f84e898073e4c6018f469bf72bdc27f89909b974c342684bcb805623fc5e543ed8c364b22116c3ed045936662f787ca944b0e745124bb799262eda578cdfb08d211ac70d4a6983e63ca2532c6dd200929860f281e71c492576274805912b926b66e5832106123b424d3c075022525e64dc897b14d239e4530497195e225e44f3496d935a1cf44d389ab1b3225c2119ca6b0e7a25b44dc823312f2299259dc529252925f67888b8492f301d459d496d92f225b46cc897ca03b40745a284fd133140be7a38f67061a3e6a814cdf7245a368a805c24519a13fa61988b889ac7358c2424fd18cfe2eea6bac035007e35d25a7c4e509c6041c9f844ef89de2d3a055c0ab26313c361ac835b1b270ecc63b82248647364c1914db7864a3aaa191c3231c3609f47f44d9386460a2c13f8db6850b402c7e8830d1b263c341428f469bf737ec23790a686170c2c75250218aae465250bc5750a52113c2a944f192e2282c27b8a1689df13c44d284ef13552dce5bc849b16e52de66dc86b124e92dce6c48b7916e61ac45354b738b322df45b9902113512de65c289af16f2408639e91bc9e7b3cf411448ff820623fa80fc06709d140766568b309efb1fbc4598d3096b33df47af4b558266170a4cec99d16b228145aa8c4f16b522be457834a848b1db4122501783c23aaa34ad1b90d294036226862487630ec41918708a01720f47e88da69f631fbc191832126d534c669893ae9c8717dc7214f3d87461a0267ccdcf1f6209f479e4c71a46233e426184b518e13f567b78fd504fa37d2802c785256a3042801d32b05cd36fe13e8dbe9ff3437c13a8bba9cfb425c25c8e7c9feb142c8a04ff395ae07940f38e1c9fdf03a43ad4fed9eba40bc188907a9fd71aa492f43b3844a0ecc7044fd9853a0dca7e9c25f0be617bc8534d039a0644d27e8c3090646375414590469f9346846d94de9851637a2342c62f0d093f1e2ca8afa8b1b07242c6457f8afe31ca7e1cf731bf609f47ec4fbf840645dc4594c9984e62efc64c83a2827304e4a0f4da79b4e3e6c1428f209b27369c1868d92985f4e446174fb58d72362a7d7d07f04fe3f1a7becf791c6a323c7954cf39e4220847be466ba01640dc849866b213533061a5853919e63302757ceaf11c63ebc7da4eaf91c60c847574faf861e09fc7d74fb59d6609fc74e4fab91c63aaa757c30904fe3aba698cd3127613e86534897b09ee29826fec7730ef221923f5c64f0fd519ce93990df1d4115fe32790f70ce615fa6b4c69d04b92bf66fe8ae895af3d9474e81e31c611fbe6b487ee947328e457e83c915ad37f66fe8af69ad335a47c783251d493e166ad8f6d851a38fa32bc657226538160f9892a9acb39f41468d6490d709cc1d1873704e609c45df83a30032006c4354b21850e0a347cb4467878a0f4459043b19c0a42bc8488467214d009e32c83b1004e170a3bdc987017e289a054c0a90ef50dde1bb8af906fa29ea7b5c1a11ec316cc9234f4b825e17024bac97522e120e637f85eb10712c4e2a58e8a92eb25d45894a9594460f2454a4071830601c279dc55917424962038c10700e1329e1b6836b0dda089c3278ca69e6f089c6534f3181560892504c0c1018a25fc1c3896c93c71e344f183831411225e44b87b49e5305440f6800900553c8e2948527069a0812789c23112e12cae1e28b2a93e30f441e38a4293bb27c44ee4f118b322df277dcf4f1e4a3d4c7878c3d1ea1376682c8dd905163d32367c6bf0d9e0972779cef3063a0c1c6c94ef39baa0c0c6d34ed5868a4b941a64ed38036)) (q (ReplayFast.packedGroup 6 0x15ac0134599957a2adc2cc8a2692db48443be80f4909f19fc197c32f179516ee7ff82b31cd5135e4be8a6a888f4e9c46a43719746497a013c563004d0bb617686ed06e20e2c8ac432f888a386a119cab91726261a0c8cb7f17d1016e3c589c6804f046420d82db0466016c08c801d12da009c32f878b0efa4e4c122875b19a203a44bc872d224e51740c8899109090646223862305ce0124457402792e216ec00e811900b60b6c4b682331f420004259845b289e077c3fb8db904be0f44427807319ea015c23c91270c56269c1ba838907ee462477a8e6f082220a43ca802706962e2409f83530df2155c0dd819318fe208461b84d709e208bc5888190804f0fe4013832e934f0d348cd8cbc909f121441e8ccd00de213a4c8d19f05ae0b9c10e804923060d2c1c491b692f3134431591750022008467a82e7223e29b22ddc2db0466016c08c801d12da25c44bc85bb0fee28241ba89a7099a449c6da85571ac516ee08c805b0466007416d896d12e2197c3c5875b0efa4e4c39a80e913221cb4893945d1676467c80e82e7071201242dd4b3ba46229b63118484941308cc00e811900b60b6c4b6897112f21fdc4d391271ee60e246ee49a78ed213440758991167645d24c8cdcb0ed125e64bc8a6a92e3007408c805b05b625b41198abb144e273c11789871572269c557496da4e6111499984e70ebe127c60488ae928b40c46578c8c827704ec31c48d5a7264e12459c91d03ce079470f477b9ad60a2c74446b5a812365a2e7d11b172d0f3e32e825c8467016c08c93bb02c2155c119405b8ac60f3c02d872d270e449c6bc8119099a133c2ab928b133a513c3fb8bc523ce11621e7c6b50732046402d80d7003a037c14e85570466109c46a82da846708e426781ff2516070c504899d03bd016e3bd86b50732046400e8557083613444a2805b0cbe4e4c3be878b0eb63d2c8ba88b280b7474c005811909a20dd4a2787f7178a10ac22c849b00b62be44c88a37046225c202dd1d3178a10ac268837500b608cc4b683cf1bda173c5b9897d1cee18bc5c143cf94da0f3c55e405ba3a634c402d9230928b0464945841b09a2193c4a28c8f1a660b6c1fc83f70936042433f821e928b0e64276881f222a0d645e7858707ee3cc2459c0e922b60b6a3bdc2390232007420d820302be23847418e5d0c56111474246b582321dec35a8d790e5a449c9c384cd099e155c945899d289e1fdc5e28db5169e116235acc550fee08e408c877b0aae1ad45d0928a8d6b035c06f801d03da29a435a8bc48ef7455c08c801d0aae106c788877b09a222cc32f9393048a1df43c5918322ea08a416d821d05ae348c339826d01d122ce08c841b09a22be4a2787f703be2f7400591d3090a116424d8a87128a33346da8519048622ca5eec41b09a24a2c6478d33146e126c291894500ae409428c48b397ba1e346c48caa8ef7455c08c84b3062e0c048e9812f168600b47b487f703be22cc59d84851af636d41c182430ef640127b4d3930efa1e2c2e04f118232106c101907121a6486c11c8c5517a6054472e944f0fee077c16d876d0ede0bec37c836f05ae462486f84849d07234c1004e778d623c42536c3cb079a29b2603c011180d39760e282009cb7057c0a8802a9c671cb49c34d7b94d62aec4be83cb0636412a6b2c64f0d4d356e17c8e3305ed348e6998769150d282611c8a08991f28dc075c0eb1a452e8662a823903be28260ff81c30392148a4ced39320161e2c5d049678ca246ea48eced72096078c72d477b84be33346ec8d9d0832079c4198a6d0f561d2c6478ffc8d2b04bc9828feb05e904664b3866721ca158c08c42cb8efa1be208cc2cb0a6639d44b38667003a058c0b081530aae03949c9877d201604646398aa914124b9c3b48ceb24221be46bd801919ea455208cc9670cce0b2c9c9900b0efa058407285570a5214cc73a82ff25ce1d1422d87a70d2a45d400c8cf502321da416d92670ce60e244ce891d18be40c45ee411985fe39dc3bd83890231282627788ff21d5247672e8a0918a20a1c7b6477b81ca40a44ce8e5d0ef635949168e3b123a356c7418e4097bb24745ee82b520323da25eecbdd1e69364e328938d24211ed6a078c7e85974b9c333801d059617fc074854f8f161d6a165c9670696364c973890b0cce3efc3c58389004f0b6c1fb82cd0596009c5aa86f50a9e1ed27dfc9671b260e247df4f739ee612127dfc5571981009e01382289af735ec7504e77a06e2aa26c9c34d12cf364c33388c90362259a6c9c9671cea3efc73b866723a6002c00e92e70f16364c2ab939322aa402c16d83f702121a5c00887a709cd39de7df896723a6002c3338e7525ce242c8c1821b048a1df4459836f04ee36d2729c7eb030e1e9a4b3c56b0ac6199c4b38399230608744ee82db1ca62bf43c58fbf01ca4b9c4858a870aae1bd43b487c3059a08a439b8e7715d1259e333878b25ce00744b38d938bfe3fba4b3c9671ca63efc1fb82db15fa199c3c580e51216364c543876905920b341658b252016087c29c4d9395fa0d641ad8a870ed20b341658d9292cf0b6c333878b25ce00748c1821d20923f4c2ff937b12ce3a8a824d183043609141b74fd38cce460c10d82db1fa60b2412283709fa708643339179222a14e2729c6670f16242c276831707320d6c1ac8fd305b6) (ReplayFast.packedGroup 6 0x6c42b685670ad6000c11e8641053608948c181d314fa28bc57283d11999074e51a831503a6101a184c08504b601f411e8309181a339a184c309034a01f42b685670ad6156c042823d05b2243c1fc859b1a922be45608ad515ba1c5c3e6459b8b361cbc64c84ec8b37190446386050b362bcc34483cb0395231e320859b1b661a241e581e503963eaa344ca471452293c5268a3d0e2e18bc3e6459b8c8220f2184c1a50ada15ac001807d0ace021411e85b30c82045416c890f194a437c184923110ea48dc64e8a8686134f744ac8fb106420c2430286891da1021603e811b01090eb6574859b15f50216042814d02b2056c1f8807d000608f42b585670ada14a40d085b30c82231c16c83f5121e039c0ea83d9075a101c6638db281cf039c53d48c78c820a6e652895921be0a6a344c6891ba611a46e7468988de11ac81c408580fa046c1f8856d0ad6302c8c9823d05b22efc6da407d8d12021412d807d044e03e407d8417022e46a21bbcd9301e901f6a0b808504b606bc344800300fa0d3436980818cce513c361407da82e02042b5808504b601f465c81a3035e15b42b3855b0d1208f41bb83fb23060b643b6944f22fd0dde32083fb23060b643b78bdb289e171c18b92c91a9213a443a837688cf231c2338a51078e2902463ca9515450d1e5f1834691873b149c88480907720ec46340859186021408b893491871a2463a856b0ada190404283bf02b205344a688c30b49148618f92de810b159c0798689010a0884872944f0cce1d0400186c30a41206613d8fd68d330a0c14486ff1e41072e54f86331d99021634482d901e602141118221000608f40e5869925ce47e4541881710312a0e69382210fd631cc2b68d0b06162d6c2cb83831552095c7ac4377a0d23e34744901b05660dda0e5c74103951a661ec875909a204e40d785388a43056c2ad80030d32148429c4a7b8b161d4c99e4689836e1a22471c8e316c236a20e5c1cb07d10aa615382a90032312a539c2a305ae3a849d44919a28a0f0a344c3930d111cbe139886b1abd181611186048e131dcc3b58d4c8c0b04cc30246898ad615b43209147034a159c2ad8003047a505c11180fb01fa2edc1f88ca5071e09c441e9231092b21d443b83cb153906fe5408a8314f6125453940258e122eb415b80248007000c0df80d301ba03640aa8b2b047a15ac880811b178d06fe11e8b2b000606fc040807d02aa007448c41bf82aa42a463f40038d12046c3448085000631620c4c59123c2511a001c5250a661a240d1856d0ab6159c2118085019e020403e8b2b0a6208f40c48117044a06fc17f834d0e5e0d2465c8819026600ac58780af1fba2bd46468cdf289e0b6489a8c8f10ee2e04a20830b19562d3413d891b1fbe3ae40018e4c995724340f18ee286170c2ca184c8f97fa36b471285e7287132361a4834d19de2d543ab81de837f045c04280cf00fa13247ee8c8d1a9221d40df4c8d822e068c11e8225010a020403e8895062e21dc5c0801d070632e441b83e904ae0b641fa865d0ea62a743198fe327423542344c689047a2cac9e28c7f8a6606e2595cc7f023631fc0408b2b00fa08f40aa83f10b0131fe3448b2b15ef05545de4aeb95d22bac57b4b2b83622caa2cbc59715d12c3e0568e7a89e72c542798b0e965706dc2b3856b047a081c1c782d907e2326c8a280f3177e48c441e8fc910ed2bce1918db71b4d2a9e33392e71fdd0bbe177825c946f260c75143dd8cce242c98e83dc935b17fc98e479d95521e7455c48bd954e2ab454c8aab041e2a922f3d44109ad148612a881f047a148445e85e686173e5c13d8fe6839f26b47a1830b1ec5072e0e781ca8b2f28dc2cb8af2957b08bc7894a71817a2632178c2f104b927c64f88b2b14e12a5e670827d18810f265138abd07922a5a5d1c5ed082124264848fec97434b9c37a8d04973b4b9c485937b0dea2ca22bfc0e5009238121b0c6471ad106462b4819083df07bc0b24191973a06dc5d18399173a33d41fb819118fe46fc16d85fd0eb2007423c8ba124e6341498e911909de0d841af857f0ed22aa25d1c1910da631fa5cecc7f174631fc0c887550ea2007424282db0d3a12143aa87510bfa1afc2ab86cf107e1b8467d8b9c832331fc5ed83f9032131fe1f8897098f33e0c78e8f330fe23de20f5c1eb1b4130de3da8192933b267429c498f8712263a5eece4f1eb916162c28522979f19345898646879f1a741e74ba587962b5a51dc65d0d9d28b66d9881b107a0a140f38a2d14420f1c51d4ba39a821fda5d0c3f9032217f41cc8bdb0cba3ed20c8c3890da617f4a2781df03212ade55b8d208dc7191c79e42af802e1b8c1574b9391a62e925c1d2611709166e2cd8a3696ff35fc777828b1d392dce7e68d831ec92da61418f8c96771e143c18a7096230a2456b4ab798f239f2536cddd11de383c1448d9e91df0a341438f8c86372c8470b82891b450c6616b88ef05cd0c56802831b06320c547cc444388863432535c56912e11f3e3e78940946b49bc18b4a33815a347a504c1072469271e06b9270934f0f5c90d46558cf64032152c10105490b4e32a82d2896302bc258491784aa245a370c25316d105ee370817a92cb09444b2401f8002007a4c8c45b146925f622d8a3292f3185ca0848b184a222c2494c313125112962fe84a492e3))) (q (q (ReplayFast.packedGroup 6 0x15d416c83911a6e4b64543869517be24245eb80651a622a746bb942680170c34001815f00160234001815f1686059409682410d2e03f407f8d15076a04c4603800b00b20fe4264809b0c9e249487986a70ee63534a27913514590c8e299862a861b1ebc02cc15f0482000c02c830d0d2e46fc299802518e62aa2186c1170006057c07d80f9122e03f402c830d048246fc48c8a23150e2aa4698853718e5016612d815f00b2088c07c80ff064501660af825b061a0164120812080b309040018117285e4cdc046869706a6019402c43238b4a04c4255430d8006057c405816502620b645a18a4d180e090434b80ff0016096c1fc8117061a14dc20f430d8646048c242402587e2057c120825b1d060b642e388e1134e080472e815107f200948df8a50804b14cc29a8003073249742b485650e4a1c4c1d8830d04ae30dc0319341004a2b82186c4b304be0144268809b01e6134c031806503260b845708909205e104430588290f2a33cc21d8f5f061a3cfa1d8cd4725ce09cc0c983b10f6a01941708703187529460018391101615d20a8c16114a2046c1f8825b02be0544527c8d3252d05460a88a5107f20b64120843100c2071c2ac8a4e94a3057c1f8825b02a2090452880d30f7d29460af83f104b605442d2824102fe334c1124a4f80060e642aa86f30a52155c50b8d5d198929362ac8cc50731288e3b485c7180e49aa409c7250731196620d815f04b6169409880ff01f2088c120862b21e628f4a2781170aae2f443e644ad8482000c0a985330b4a1efc268895100fe02bc604441f883e2a9a191c459032b187c30d92e7032a513a0afc3f1008a012416c8011001e057c9a08323095a11dc1d8459b8af225aa256c2d926820fc425688131c86327a256c3f9048245145cc432385b2057c1fc80150022003c191865b05564e7c32c82290bb6172c2e980031cbe11645d5859a8647011402482d902be4d041fc83f1009a00b408584ad0a960c8c22d844108ee1574918881b107a18043ce84b325b61eac3d488330fb6191c9a782291a9a097c5cb93e710123f0a191c4ad0aaa057c1f8804505b24d04103883d009a2a74191895893f709048a24323808a058c29a8323150d12b6022804902be003c12084ad228a114a256c04500920b640af934107e200540098011001e09048a280f3278a2f442e485d50ad230240018399095a0bec8bc83088b371bcc4fd4553905220cc3ca87ab22422d620afc049008a4f14022804904824514526820702bd0ec69358c9e82bf29341f8804500920b640268011001e000c2a98a4f0aea058c0af8535072209c440d883d1b66166c0f38a870762288a527c3f923b9154e526855507e2011402482d90022003c0018a4f072a0e44389871d04e2154c41e82050b360a145434a4f82c633641cc4a4d808a01342428a47808a0124079804d00221c9430885290246249431587350d4d27ee604839888f727ec23d8e42948315a473a49fb8906347460a8003019e046c4fd84830c824cdc52093e50c4e1cd43154a418906386251ec5790d4d28d6057862a94530fc462a49fb890627ea510cd1b18d927ee08b93e509d127ae024800301ba05924ceccb31dc91fae27184e9044e1faa4a6c25d1aa6316a19dc33b1fd109e6968901f04f1231e009801b0115230e6e8834a8173384c05c8d6e8d6b0d7c13944b198a21ad415b8cb085df0d741af822509620bba2a6c54d0ae908ae001822a9183096c72d48138cb20aaa2e3d0d322ee171a27cc4f915391f3629984848e9f17ec214473f9cda1992397c0031bad1b5636a8f5c8e2f029491b444988923302378cea51e020a2c6c2465381ba07ea184d44f01ea0c22224c4490ca51b567e2827d1bc90cb61968f7a83f708dc0fd44f989f22aa20fdc0f303f5141e28384548d4b1d5c3a9865d10c913e627c8ab8829b0d640a64689964a06140a6c14d044906fe0df8a7c8ca705fc9d546058006273a0b9cb0313f605cc4f545e38eae199a2e8c36b0de246c2156c2ad05ad166e9358c428a331a7422b44ad964a4a3422c41d3815e074c63b44959a26293c3178a4c882f2d541a443dda6f209ec17043af9bce19ca1d2c7510eaa3a2a18dd30b220d0c56266939321d50c2612d8e6885df194c79e429b815e12b2124c647038508f618d851883a7162425741c38eae1d4c59482d11e7906d64af81ca834b096c0748d24832b334431541798ed203ac3f78a2082b30b445d4414d815a0ebc9978e08810b37f42a9407d8266230a001c003022e01f449a801d0bc5000e03e808501a603640aa8003003a2302001c07d02aa021408a8003034a07c40da81c30ada03742ad838f0cce242c5d0899c810b2bdc03ec07d02360212073d0831bd23d8a042c56d032a02140bc80e70bbe174412a825b07e230a2073c085047a074c0a681590b4a05e403e85b3082e056c00185670ad60e3c14d806f194a039c1fd876f1c36333424a8a6c81cf01f4001808502f208f42d981d3082e056c0a681590b4a1d3c14d806f194a14d4294838f0ad6159c0738e8704920e94203836f0ef2386c28c8a6d16423bcc43a429b871e468c8fe876d0d4a204c1fd41d3904a021603e811b0109068639f82ee810b021412d807d0342056c0e98c0d23264bd41a1834d0daa0f720e9c3930343021412d830902b205342d285350342) (ReplayFast.packedGroup 6 0xf6416c800303ba0e0c4ea89e913be19c43c2862f052e082c35b91370e99082e1ba826104f62bb47c68f350cb62554154832d13c907761df8003143a276c57c89f704ae0a5c0ee826105063e3479a865b12aa283c19686890551077614b825712490766109800305b20dd403f8083041628744ed89d3143e0aec4fb81d913ba0f548ab8a1883b3000c08f8117003a287416c89db0236274c50f82bb13ee1fb411281670ce20fbc3c1837508f60ba457c829d04ae0f3446c82eb07ae26f434b8667052a0a0c34187d71c7e3aac44782c103ba076410b4295858a0a5415c876305850b168f480b30946283c2438a15235a20042c142bb8f060f1c4b5420b8006084c10585631435082e001821306ea0aec8ab89cf00060dd415d915706fa084c4f682bb04160f441e38003023e0e0c00e82130236045c03f8083058a1fb417482251362397414e42c580060074109811b05b2047c03f808308f60b1463089b284170aec00e821305b20dd408f811700fe020c23d82eb058a242410542eb87f61dac3f683bb07720d8c65e42bb8706000c10982bb07aa158c4f342bb877e084c16c847b058a0f8410585630c09082e1be8003003a046c16c8375023e045c03f8083041627644dd89f513de0a5c943892d05d6207450687f30d960aec503420b800618bc105856313e5082e23d88f100060b64105856313ad0b161c18003138627544f489df0c5e23c4105c7850ce20f1c39583eb0df6082a109c3870f1a0dd4a0582130ac62e12109c08300fe045c08f811b06ea0b64456896d281600741bd82c50426158c55d421386f600741178375042646fc58b421384260e6c17587fe84271e0c0eb89bf042622d40628acc937f46fc5c147ff87361b2c3ff892d237e2b423ffd1bf16d90b161cd8abf15a62e1c58d83c5250e0a5c175881d0fe61ffc15d82c516be1b2c5b8496d8f1a0dec45b89be8d97255436542eb80420bac0be8be50ae61db468146cb80562f2c24f8f370d9522b608f811b0f1a0dec00e807f010625b44568a3e92db25b43c6801d05d2242452149bf962e0ba4593496d8236047c03f8083003a1e344b688ad026125b61ba878d2816007416c811b023e22b44b642138ce2084a4b6c39b000629bc51589f1137e2cec4b5c2970e56082c1448283124b0ae43b186b69213020c03f811b023e22b646983e124f51d36442868287d71cac3c283eb110a22b434186ff0e9921268fc9183289d061e0c380a889b31dcc3b683a30d69122624484d9109233f22ebc3e50f1608e40b086d30bae308446149079c060a1c82e48e18bfa08042054279854649cc13c42018c9a297a04ecf2d013a4024483901508fa241c80a88e11f4a02741009008920f027480488e11f4a24243a3c063008e11fc045409d91c23e9404e8dc30e8e25ac80a47479212027680989071ca217d44928b9710661f744708fa504a2000c031811f022e25b47fb83f120020b6415b809d04e23b0c1ae838902be1d1a4b6c47b05124052492c46b08d2370c23d9014920f249480a89071b8623847d2896b91820a1c7fb4925920e24261458dc2920f23847d280030e512386470827d1b85238623d827f20292306128861911820b441d448c18c3245ec1c891408f5317f4a2393850e1a2f6a2e8c06508ea02222cdc5ff099219920cecf49033a3ecc13d902d04fa1ea46ea43ab80c60a821d4c5f70b3645020cec3a9208e18640ce82d122821c4431343a99e920ea448341ab835623821d4cf490f520a24816419d833a09444848dd523f221f42e485d3071e308a0cec19d118224246ea887d07521ddc4e187a920590ea64928e591e920adc159896b206a3fc41d483ab07e60fd4765419d9446289c4b689091baa06742e8887c944f24246ea838910f9288e1a583f1069125b64848dd500c647e48cd82710b92174c1c4940b0cc525ae7a482b324223fc2484c8c11212411a4aec22b1c65249646090471e92245c394890692331ba46a2491780060b6a484c28b1e91241e1458dd491c3000c7b548c18c3209cc8a08711120d21e612882db05a225aa045c08b000602323d4c1b710f21ea404748798f521f6e23f81908f53042c23d9047208621e422d808300fe045c08d811f07e23d2472c82d907f2096c81a85ef056e00e444886930fb61ea44188b97207617fc1bb8ff125b612cc553489184b6000c17f84ed149e1a5a43cc87918b2132481f84b30bfe011c821847b208e000c59c8a6305b225b481e8fb31a023fc243cd04308f6411c001810b207617b4234811b266e0fc47a48e5905b249ac81a8041056e130c5cb8bf91fe11ede08b87b68353010c448824710f215ea0cfcc1b03f206a40cf8f609047219428c47af8fd2208a2c0c237010601fc2c047139dba409c1878f508d2b2574899465994e6309a318c631151108062fd80c6838b08040e288c08c171de468293928b8f3ad498345378e6a1e2c59644ab87ee0892185d431286e0c2a21dc3d503a9107e1598ffa882320f440d8c9f1b66079c09843b599ee05360a68d928763000c0af8696861b2df45ad415d82ba013a156c223038e0ab215ecf0d1d89054605e82bc826346fc51340598d22049456d40258c9e3012005c05902be0904001800b1016196434b400b80b222dc12d815f0482000c186800b1d0608044d388e102a214d42998025040e)) (q (ReplayFast.packedGroup 6 0x226440187dd000a36fc7d140998332077401a841310521e54401883510ae0264797809d1e56265c785409981323d047c38a251f01026696b828f1e863e2404c8f8a851f31e426a87931eed07766c78d9b1b22367a0ccd20923d60ac4414809d0f2a215c0cc827d1b8a265c6e041999f3a3e9c04c8fa8830f33842f28c410daa050c6f58a971f95059e001839900fd053600f841b0bee11dc2b48ff526fa1cd442a862b04821cea059c0b3019317642b49140816719742fb801f071a31bc3768ebd06e615a420d85f7000645049be8ff50c2e215439a8557103e14e41988a471685024e19485691fe9020e81093411fa2437a040c2d909b101fe12083fa803f000c00f83f10236061c0cc8581057a158c040847f07f20b6408f811700fe020c23d845b08f215a41cc814d0ed2059c02e86bf0166149c049802515d62fc412b82c48127096c3a888d7128a064c3a2810b096618ac0498c3717ba288420985531fe6104c417887310521e5412580c90b4238d471d84331041059e001811f003e045c15e818707e20b642b48399029a155c23c81990ac6020412d83f900fe020c0b3865f17b2235466881d9843e4a2a0b3c3f102361da41fc811f022e242c0b3889115d64e4c2744187857a000c00f8563010211fc1f8825b07f2046c16c81d9023e045c03f808308f601cc1c483950da6175c8678271201611e42ab84e90572061c1a5819318121ed465181dd128a1c0c18682df051d0af62ab811b003e513c0ef83f104b6199c23f84d1107e0b6432d807f023e045c04180cb0a7206641c484ac8573000c09982bd12a2433c3f681df1cfd020600f808103320cfc001838901060fc412d807f023e045c095802b08fe046c2b181dd0cce2aa4305891f18e6402c2548e5308821faa0eec4d10aae328a0ccc01f07e202be08d800a8103007c1f883f9010202bc0ef87310eb502be04083630236007c1f883f9023e045c03f8083015e158c0b38891150d059e12d813305f609a43f69216819704d442340af8102000c00f83f104b6047c08b807f01060e241a581331cfe1fb463e40818236007c1f8847f04b602bc04086d3015f01fc00f800305b2046c1fc805d07e21604098847f04b6047c08b80830f521d448df80eb015e00ac09a88d7019602cc315879c816717f400f83f104b6045c05981dd0049032e34d86bb190a0e62059c47f003e0fc412d811b09a2242c72f40af8236007c1f88581026203ac8df85fd08fe02cc05784d10cca129c3ce40b38126046c00f83f10b0204c48df808300fe045c08f836305720b641fc805d0d5e11fc0ec847b00e6042c22d82250166059c01284b30c0a08bc6f98a210e3a06643e088a5082620cc3d580cb06fa05047578e1c86fb2a243828af88573096c199813325e20ae43d443638006047c00f82d924d602a41f8847f022e01fc041836306b2155c0c3436382360b6432d83f11b26134433342df8f0a18bc16f428f95962d445868263051e1f848d642df85261f9445180d10e0e1b74584855d16150b165d28a58857b04cc2e187ed12a10a56075813084d3124c15e418784b630d40c387ed112e2eba126c003167205161f593ac80bb260c8fc8d4d0745007e00f81d908f6017423c905c825300e415992da80bb007c0ec805d08f23d3a02ec27f003e0a540ec84791f71007e14a81d9003e3c3c23d8fbd02363914215824d023e045c03f80830216116c00e812900ba3eec25c84d504d251d47db41299f5a3ef47878fc11c8a10ac0858f9f012a0acc05d85ff07d6329c9d68fbb097213540a28a8b05be201205dcf0f1f3e0acc04a8fc10bde0df42618fb6803f0a540ec811b08f6243412681d908f6007c815827f1e71007e215829503b2046c08f811700fe020c23d845b003e0174134842b0cea02c4a1f80bb23d6319a05dc8290f2a265c13f906281633d4c7a6803b0589017632882530162196c8ba802b24e604d46c0401f80ba092c14a81d908f6116c1dc83bf078e02541e6943f187a0d8c13f8c331ea2193c3148f5b0bd60fac63380bb003e04a474d85291ea90fae327859a86c70a540ec847b0216116c7ac836308fe41621e6c1d90006093408d811f022e01fc04184b325ce199c3a9875718be16d42ff86650bbe193c5148ce51722247c34b84c51076165a1e3c1d91e4a11ec48843b983b211ec1dc89111e490ee614a847b197a025414a81d908f6042c22d82b5073a50fc23f8c67098600ec5ba85b912050df65ba8c66849b11e412642c59eb23d3c7878f510bda1022126c11b08fe0934041825500fe045c08f8133005602c4268890b1952199a134c5ff08364c72126c29503b201fc041845b058a11fc23d8c670006045c08f847b023650fc085813304aa00ac486809307fe00ec1b18efb1eb23c947a78f0f015e17b4126860900ba2e5c05d8829106620c43ca87df0f564484065853b056a254464b834f04d20a643e8868d0a22496c7aa88470ccd0d8e01d91eb10661eac48a80ca85d709fc7cf42c58966047c08b890b0cce04cc65442bb85b20fd46ae4295852a047c16c884885731fb48bc429584a2045c16c91f90b9217542218294855309dc2ea8e7e852b18842e981c3289d084e3c788e50eee105a105cb19151e2c5456282bb15fd07766b38d0c83b315a40018375023e045c23d821303b2502c8c189c313ba) (q (ReplayFast.packedGroup 6 0x90400f843500061cbc08b877f0aea045c16c801f08f60f1c1f88e9b1db60f342318ee2879b095c54e43c78f1e0bfc1208dff072201f438e84ec815b21ec5b7403da3764c6c3e180ad06ba12aa019c033007a36121dccee708d23bba1d0c8191ee10df61be8f8d0bda3dba1bec5ef0bea427a1a2c67b21d6087411184e3101a39cc2bd8b3700860d121b9c98b017a28ba1a2c5d30b920e82176cf5908c63d3a162c043023617a2140c3e3030f061c3fb41a7834e3bdc781828105da0b12140cead1b1a0a041438ee48607199c48592f926260392140cd8d05020a2c7844281918209f475d41a7860611f41b98ee50606069c6c685fb05020d121b9c20706050d160638eba86070c0c6c682ed06e6000c1818d8d1e060fac77e8f09068a118c59c8ef886e70c0c6c68ead1e1209fc1958eba86073c241458eac858b0df475682c5096647ac41987ab0606042c08d8e2902523b241a28efd05b2196a181c2c5034e3c241be8ead060638a414491bf133a0adc54e43039d5a0df425991eb105220d43ca8043099a3bf4181944b1df10b161be82c514c2199c11d837312ea38a2162c1a71e120df4756811b1c52130c54c82b71de20fc4162437d88d611a46c681a71e110dce530823b01c90d1624383451d763ab40d3827f1e110d1677e82ed1d5a018c5a7808b11fa00440218ef9263638a426a8ec905662a6a181c4d5132e4b5c75d8ec9048e4c6a176c2ed08fe3bda176c01f034e3c24756840f03220b161448ee481c3018c4138729165e08fc11288d301c1069e75681a708f617dc6a182da834f033c77b85f500823c0c9618ef908ba0b1477e84b509aa10544148795106a265c96b8ebb034e3b22162c0cf08f6193c1628ebb05a609ec77242d388f606449a142c58bee186443c911e845b010c08741d1860606720e0cf4d1eb211a47a941ab969a3e5a0cfd0231d2a0acc7cd414b912a2ff20a1c6c71e75038e98680a509a1029e111821d03f902468228dde80d30a8c750806914e501268df80e3248e06ac29a80e50a66029c11683bf06524a840cf801d0a52070402480910e5a05943a2814b05fe12cc0e8908f058a19041698b472882430c84f8f8d028642ea169c3bf193a2564635866a858b0cc42e38e9e845b0074294853501c6491c07281ab033e0704024872d02ca052c8df81d10aae4a8411641c18cbe028418a81c1058908b684783e301ce447c67041d181c6067c0a580490e5a06ac0b285350aea0f8c013419fa37e052c3fb814b0092038c39681ab02ca0bfc294924701ca07442598d7901220384299822d0aae4a840cf83bf05a632b420393d909ae256464e862d277d0b4e1df801d211e2f2c3ba83bb08ce32741e4419f81c6491c0d5822d0aae4a840728533014e052c024872d02ca14a40e880a101c214d40cf908f0c72153411283f705a6070466642d387e60d120cfccad080e4f740cf8a6c845b052c07180e500921cb40d5801d0aea08b442782da845b513c6bc8459224e1f320a5c0e301ca14cc92380a7035614a40e880a11af215a42b2855925423f74229908f029638640f9cca5080e32b20a5c0e30ad206ac024872d02ca0e54072801d127e197c0a580c701c603940d580490e5a05941ca865f0cba024429a83e3003a0d1442691b705da0b6a071c5350a52007402481ed03f207cc0aa922301c6035c1a98a691cb6076c8df82d32726091432e865f0652386c1b1908f0aea08b43928dae86c705fc04242d3a37e07cc0f6801d01c6035c72d81db009229a40fc922306a605540b085350a6617a40ef83291c3232941b1837305a613921b9d08f15c234c4607839126090d8e2998ca50a6a15d466c807105f2423c6988ae0865315a401340e381c60b7e11d866681c70124071815505be4a844a0857f044e4ac40b081f303f207b429a85330cce48949c98733127223ec48592e71efa0ca4322855923563294570432982aa14a498387a5061b46fc2ba42df82aa15a40fc8535004d0b4e00e821d044e02840838e5b1ec10b163568732857b2f4c3b782e705b50ae601d8880851f04940f2803f807e05248b0841883df1acc34686d68333138c16984e4830f1c7c3878c1682cf0a0c1448f14829b3194633413d84422d5a096c12d03dd03263c5807e8167007c2ab80050eae1d4c04180b3019217fc9c040b3803e020c9e285570ad22ca40598251029a17fc210841b0a6614945ce8365027a0fcc3df414d8166007c0028485023b0b649a040b387e202ca064c4850d3a09045e840999bc60c446e6408381060fc404c40838106106c04c890b0bfe19942ef873f08424c8c002801f0ad2155c48592e71b6a1d5c12486f506d2243a041c09907e2001400f8db50aae001400f84850132020c48585690eae1d4c8ca8cfb0a024b3c26e853916523a2c2c383690482324a041c0990eae1d4c002801f0cba197c24280b304a2020a059c005003e36d204cc11d2306024e3c5801f023a04549c9825b000a1d6c39a80930836197c06a80db01ba155c24280e9043e112c945802b02a60ec2049d2cf101a096c00f92e7154e17fc242855708b2087c0078019272e29a429c40058f16290404985f70e8a007c22d84b30836197405980c9029a133423b85570ad23fd439887530e6e1cd44a6816705fe22bc76a85290662061c04c8cf11faa371c67c857d1126) (ReplayFast.packedGroup 6 0x118c2378dda802f0b6400b41bd800a19020d6c6270e4636d20a8c627223d050ea2e93b6802f005c333865b24da03d42ff84d081c722cc48e8e6503c23b8200bc0170efa484200bc017003e1d242fe80030ca2094c98e91bb01ea1b1c3a8875502861b8434e8d0d01c60b344328c6881c70aac92a853101c5050e4a186a1059a364a00bc65104a6050c35387510eaa142c00b914082870b6432881430e9217f407a86c70eaa1d44001825306ee0aac350833300421b3c17c869d1902312463441438e9217f407a875500fd04fe31a88aa8187242c333819502a2349c061808f118e23244af8393071e06b46858ad905f2238a061cd270cce065409f80c3028608ec4ba881a828706540618d2714c248c2061c667153206540a8813f05b60b2425881430186214c6488ad8832b09040a88a990cce242c97380c905b2048c0ca8ad9018649ac07c83b48187054406183cb078229149128b1c832b2ccc16c8ac70ce203241ba800313f224f41c48b351a162c0461d82730dbe05ac78f8fcf05624f320a8c151032a2a620a8c667132a1d641f283d907c629140728975163a06f41188ad915320efc0a882570fea39043e383f103d20c7c71741958cce0f8c56c83d9000627e412b8381163a0fc416c8ac724221bf2061d2e70cce030c09f824101920b6408d8123107a337435a827311f234141c4835709da2b6209fc66701ca08ec59840c38186050c8ab8123027e50aa0a1ca610ed104fe685895f011e214c25840c3a5ce199c06482d9024650ac6858051072209cc0c9409d8bfe0fac72f408d827e2f7423482ec80a330ec1c88d0a800f014402e80ff08f6007c001810b266e023491b804501862f7417685ed08d2001c7938e31012a2b5c330400780ba03fc001801f266e48dc02880c317ba11ec176846909a6042c04685ed008a50bc1098e2d1d2e07843308007012e065404e94250936251465b8407092a1e2c0a1421389662f7423d82ed08d201742698003003e023401685ed082a20a441a8045285e090415a92d71c3a38dc24d8945196e079420384950cbe460c3c5871d11aa050a09fc13f1c9e0ac415b84691cad04fea1584690b75030e23d80c3268230da061c05d01fe11ec2749423186d0146259805d01fe134c23d8051003201940319237186e084c5ee80c3032a0ad47af813f1ecd06567958f35027f21142f685ce818738fc71a82e11089017623d801f00060f0c25980c30a7604fc0bd811b07e24cdc16c822f153a49ac02e806500c6064c61b8bdd032a0a9c15a8e3f1c6a4484170c79510522e8a153c4b31ece38c42f6803b0aa62e5a0cac4b31c5a3cd401d85ed05c2105202ec00302f60b6400f9337078604fc08d83f1045e2a7493580c30a7612cc23d808d032a00b402e8bdd054e47e417084150bda0bb671f8f35056a50aa170c1930966154a15dc64b0d010a9e02e800302f6007c0468045027e046c1f8933705b20f0c1178a9d032a0fe408b811f018611eca27820310ee0a9c31290cf10ea1cbc1e58e9c854f21f417784d080bb000c0bd801f011a011416c933702360fc41178a9d24d60fe423d8c3704ae017443e93f710e908be00f811b000605ec16c933707e204fc23d81c124d6084c032819484270b8435e8e4f056211a422e9010832b065422a41c1a69a2ae20d5c78f1bfe2fb4393417b8186156409f80c3003e0f0c001817b030a1bcc75a9373003e000c08d87b7146a2fda0bdc01f170204fc06183c30966000c69f847b0216046c08f933705b221f40d584f306fe4de457781c100ca11542e9817b14ce04a4633820b8f5620cc20041ab953a0e1c486926b0176065c3178b0504c62b220cbc41f1eb104fe00f80c3008e000c09f801f018604b40018b390ab24dda096c0c30de61bbc0969189003e1b9c1e18423008e11ec0018241285e50b40458bb305b2046c1f88dfd086219749dd85310a6621dc5c0834b14661e6461b9441035504b600f80c30dce2e040018d3f070e007c06186ef24f21b9c5c086eb0de61de43b683c30846011c23d8003021609041fd82d90236045ca179337285a022c5318dfd02fe10c448684a116ae20540b98875025a193c3528bc119da1c4c68b8aa10c6618bc282417387c210ea09fc183011902b60568b488187030c00f80031a7e04fc1c08874827f007c00180c308f615d41ba940b05b2000c69f8dff07aa04fc1bd820a827f1b343bb40ed8e5e21d2061c11b003e0a9c43a80030576084c022813f003e0a9c43a82d9048210d40018d3f08f601cc08b8197285e4cdca16808b14c61ee43dd835300c2218c3e285750a6614d40dd81610dee1e3c6ff80ed26f21c9c43b83bf027a05cc59f8a9d0db208bc0f48c671906150c06193ea8427007c1538875048211ec00182ed022e15d43668dff07aa084a176c01f054e21d400182bb872a15d2153c01f07860f1c06e8323027e0a9c1f88202854f0f1c00f83c301ba0c8c09f87711226000c99b942f05fe0b6421a84b308f631541538a9d26f20bb41018327061e0aec298819c854f0a9c23d944f013647e412b82ed1df50c8e001801f078e4cdc1e182d901ba10d423d83cd06461dc47718e9b1db6387c15384631d7e0acc54e43238006007ca169337285e0374120835303920c8a1e6c01f078e0f0c06e82ff07e2002c1e3801f07860fc49c143c785fe))))) (q (q (q (ReplayFast.packedGroup 6 0x5c1f883f905b20904a2787a9057609a4276807d23ba03460038a8680fb005c2ff8be923ba080c096817880b704d402d807d0012005c1f883f90482048407d944f0646477406840fb826a016c1f8816501f6482c07c800903f601f404980e701da2dfa0b2c1352416002402d807d002e0fc416c934101a103ee0b281350cba482c1208009024203ec079805b01f201f400b83f104b60b6404980d104262efc9f78357167a094c2768a8682cb482c03e8a9d002e0fc400480f322f2482c07c81fb00fa060c5254135a5ce0904004813502420c8c1f881230cce01f400b920b01a104d633380f7a41603da07cc07d00120fe407c8123026a477407b4135a5ce090409080ab064610b42998c71194a030a07cc00907e20fe409a407d80120fc41fc807d01f204d604983c681f301f41208009003e048407d80f3002e0fc416c92e70246337491881350a0e1f3203ec563003e00241f8824101e6005c16c807d01f204d697381230f3a337464f40f980120fc402d82d9003e07ec09a813101f20b8209ac017003e327c07cd3411789024e02d809281ef017403e40938712002400b83f107f20b6412091dd012601f402e80f3177e034203ec009002e0fc43b4807c81a308c464f81c12461024e00f880b01e62efc208405b80120fc412d82d9048211ec2bc86a7126e0ea4090861501f23344962862a80130fc412d83f905b20904001811502ca035406e80db23ba00241d8805b0af21a9c49b83a91a82091413486191fb213b406883990c6a21d202dc16501ba0454120800907620fe48ee80db099e035408d801707e2096c1ba82d9000606f4049805b01ee121409a844704d213b441e816b0ee63f642b4839882d71d6c11481ad076e1b6457c8a391f5e19bc3388ac2826b2ddc3d487090bfa0f3a07bc87710ea2a741e5883c80b74774267811b022a4d0426c88b1090a1b8c11088750e1209942764009822a03441c483f902ca477406d84cf01ba035408d8115002e0fc412d82d904820024198833302663264461802b147a024c41e805b10ee2a741e88b4880b7096c224400987120e541fc816523ba133c06e811b002e0fc416c8009069630bc38485fd1826331c1db8af5012620f407b8a9d026a119a004c389072a0fe40b291dd099e03742598b630236045400b83f105b2090419f812b088e002451e81df289e097c139889d1b661804049805b0aae1f3407b8529131e10ac0b587430aee0f243008ca105624b1c3ea93e682d70cfc17f837500060e6c19d84d71b1216649ec873d056218bc6d3840d1805016e02d920108cd024e64e81c080b7166464e8406801303541f8825b01b600ac1c4839501ba005c1fc82d90482197c43591a70126402c32081d50012016a0b2c3f107f2199c0b281bd140247740b541bd822a03420b2c11501a2005c1f8866704820fe408a82d9282a09a48d3816502462d8c08d816b15d61e746aa825709b222a441e8db3078212dc591416b81260f0a0b2d20b0ccd03de1148b130909034608d83f104b60fe416c82410006034491885790d4e048c49b83a91a82035406d80f7072a06f207bd2310c2a09a47ec881281a32d8c08d83f107f20b64120934109b21b8c32387750e221c2407380d112164b9c333848f0cca09cc3c482a70bfe0e244c8848515c1034616c83f909b21b8c38487110eea4d0408d824101ba133c4be848501a20e241e640d1848205941d88cad0de20794517407d86ea0b6403e83950712098c0b580d114ea2abc66a8abb01ee2402068c2d906ea0e541c4826301a205ae5588a77157e2a440b586df06a90346068826380060f4c4e940d186ea03445598a7904c62a4a068c3750f0a1a143178889113e0344a2c8555151901f603e81bfa37e2ae203ed1bf00f905961f8840880fb000c0b281bf07320fc41ba82d9150e29d45578abb0ce203dc3c286851f5e0b1c44486dd04c2227c55a8705164a1abc03e41bf86ea0b641c881bf14ea2abc66a8a8f01ee46b4163816b07fd06fe1c883f105b215bc2af871d037e1026698807d80fa1fba0b2c37505b2000c4e789d1139619bc0b289d30ade0e442af88e882cb3ebc36e8555139901f61f8825b07f20b641208003025e057c2d28165078e0ed403e426382d6098c07b91ad225e0ffe3fe875d10210f4e00189d1139627044e28cfd110a44dc40790ee879b09cc435944e878f002c03f43c58bfe0fac29288a0800f001c3b443b581a607b414e890e876745ac3d783d286ff000c634413d844604f21bbc1090cb10dce02385d08647019c413431588f6023a177c47b21f10a9633c82a485c33f2441e42cd8a621b0a09dc25502750aae1288ff8854f0bfc7be42658d520eca129c5fd1b1502a605482aa832b0dcc53e4135a37e326c3008db507e220f415893e7022a0654918878b003a36cc26080c30cba197c06d80d5099a328412981350efa0c5443b8183878a2c7a09ad23100061e2c6da83f70c021d4409a81830d3a335c12e869b0d821a840eecfd90731060e26081dd092e252209ac69f026a097401585230d3a060c9d542538e6a4c842c8875b171a1a7c1108d69275506569188db507e220f4300823b0462037464d84f9032a0ac49f384c11b6508c66da83f1107a310c54e422f8f0a1e0c5a5421384ca084c6228c46842732fc7ba41e983d241742328de083d3) (ReplayFast.packedGroup 6 0x16c0d3830f0339016e188892e80a3050401c4007801a059c02d840f0006007c05d811b022e005ca17805108d211741559197035a01ec050807f0f220fd4003854d17e6355a03fc00300fe0dfc5f68aed13ba093ca0581de81431db42a5837e80f7007c5ea81aa80a3003420780bb003e000c0288e47015e388a028c117023e00340b3805b003a0144055807b044a007c08b800d02ce502c1f0944f267602848df805c815f1ba40d540a1a7920c2c45b840680f7000c00f9337285e007411080a117e6502c0b981df289e33bc93c85fd10da01ea050c003003e4cdca1781170142059a055c003003e4cdca17919706a6028645b8173279205ea028c11b001a103c05d80510076005c08b810b00b6034400e8cbd0142097c20a88330f560c2c0f380cd056e064c14182ec8143005c2fe8af505ae0b1ca2782cc80b7103c068800d00b6007c05d8205018611a422e82ab003e000c05792e713c64b2437381aa80b700340c1845b08f2059c05880a110521e540e98fc120ba20844cb84d320c626dc055805b26310286006818308b6028413180d11245074e00681670162060c23c845b0142098c06881d324e615ac67a82b5263209ec7ef8fdb09aa266c5018aa5070e0e0405e8b5315ce516c52941d3801a059c058818308f2116c05080d104fe33d493582b5123627240e942b59e3e3dec41084d326320cb213fc56b0305074e48d920882cf0814a1f40b185b603440c1845b001a0284131803b0bda1054414883508f2103c939856b19ea4c64058816705120a0c78b84d525ae280c785837b07021be458382e915cd02c698c80b104fe3ee47dd84d525ae266c5528f9f017a0adc12b86f914a632f41ed8ae68307003406882b5287e060c23480c28307003415a943f048e023c0508263007603447e082dd030620a43ca81d320ba20844cb84d32632418a16ec00d056a023c123840f26f2074e2ad81af081e10d496483ed0ba6187c1a284af09be24d40e98587092214e215ac08f0366103c068800d040a030c234845d0556156c21a92c90b920d145308789257d0aae1ee8fda81a300342598c57029a028413180d109860812131c051121905360a68c668143046c050414d829a0e82102c20504f60a247f2420596d23c62028c05104f60a2472640d1a87e130c48640afa816199a050d1190142028c02dc93519e9014671f82831c5500360db8263001a0e240db83f907e2255c00f811b05b2002407f933710fa48dc028800d05b2007c0db8009266e0fe41f880ff246e0e2443e839505fe02bc00e895706fe016c259811b003e47749c180070262072c6f98c6b1c7e405c7b3405b803e4cdc59c804710aa4eb40bf85250a2500360db83f10556002402d800d167214c421188d510a9003602d82ab036e0fc4057938307f2477425982d9003e002499b80ff246e05ac08d801d12ae001c068800d09da14e488a8205085e1df41c8859903960ad47cb400d92ae1c74268800d0c9e1ea432a86ce80b706dc15582d9003e002499b83f907e203fc91b816b0236255c028cc59237e0b4c5548193186e016c02882ec85a731cc01287a7235e199a15acb731bbe0c8478342ab836e098a11ac2d1284502be0db83f1046a02bc131c7db011d08d60229197036e0e5411a808f0116002442a80610ef246fc50b4235803e1f6a118c04514c6007c8cd421399120aaa0f4c1e91729040e0818e5a841729fc5448a851302122454041fb89ee2aaa019c047006506d66b38e4a8333005c072410fa4e6196c0cc40e18996043a01cc0e1007212cc1098d7f18b23b9c0da82c503f506d601c84b3042635fc62c81b51dcd038610980e11afd06d671084c31dd900e61098d7f0072038674e80e11dde0a241058ed68073084c6bf8e9d0462388401c80e11dde17bc13f8eb300c6022c008804726363b9c11a8ec1082a0acc41987ab0252042c0da808e841711fc105423587723bb2118ceed042635fc1628eeb0236010c0708eef1d3a17bc11884cf1dce0ee40208415105220d411a82631d824b5c26a944b1dd1098e74e80e11dde353c13f8eb2846b038411884cf1dde3a7410582891dad08c61098d7f0236446407280a303fe08d467a42139d3a03841458eee81c33bb4118825b04c6388474e821308f6010c1698ed704f63acc30c80e084c7098c109c23104263b5c15a8d7e858f032416d42b5850e3a72131c2310bee11ec74e82d3288a0b6c76b927322ae08cc13d82b304ae3acc7608ceb1a6508c623e80cf0bfe031c6654213840e082e0c8801f1afe3a7413e8eb316fe1c843888a3d1a821d6a0fdceeb096a3bb209ec2c9179a0fcc1fa813d1d9506f61c38fae833717b40cd40bb800602ea0d6c2d71d423b3a05dc11b003e11ec0858c67287e243401d84c3035a17b42348183106620bc3d58883002e02ec13f8f25012a4b6c33082b503ae32f40de862f106e50bc16e833506820bfc79c92a31eb506f60858508835b11ec08d890d0216005c7ac943f18ce130c01d8ffb032e082c96d4183a3d610542f68f588047008c758416ba68234f20b2d08f083613ba09ac8ff09c904b68df908e81f7049c18d40f98d22474207bc1e503c23a4a049ccff133d023600f808680fb0fdc8a280088067019423a808a806300cc75280311b3d016e04687688013016c07b813500b6024c08b80f90012)) (q (ReplayFast.packedGroup 6 0x9cc5df8bf5198d08168df81648383070454e41c58c4601bc4b2417d998605f466d4171846e488c12d8cdb038a080a096c7d311c101e60b88a5b040a29540968977189e26d403c8a58825b04b42b18a58825b296c0968171040a295436e86f71a0e30444528867000626d494d842b148a083c52988550cda3eba096c12d052615ac4da4293870e05c2096c12d02e108162aa8a5882e329742b28a5880f315c403c412d870e26d403cc12d148a296c31686f702e2291452d862d000625dc1c98a3100f2296410288a70fce0a4c12b8130840b24142aa8a5482e3000c4bb8a4514b613fc3209068825b0e0c51890e50ccd044ea1a907281df0a0c79040ab8cbe197405540b78cf219f415f859309c101ce19e87590f5100ee37b810b007645043fb86410c2a184c0cc8b29004d00ee039803b0c5e03bc03c80b681df042c0478e0f09fe02de8df89fc80e7042c01d808f0c5e01d41c38de107e20fe41fb8def1b4a383c27f84fd018601cc15882b71b9235c44b380a5099a084409640738b6a060a01dc10b0f0a18bc01d8075237a39e41c382db0ac601cc6f0847924e613ea039c6f707e206442988026807701cc05b803a80e7158c039810b05b618bc07784e707d606440b884cd00e629b4086811282e3281427e8a6c8227399c1438e3e81df042c50584f10cde18bc4778a650aae284205bc10b0ac6273c16d845b0c5e1e1423f8479001a49cc50584f101de19bc84f906906fa08149078383046225a4780403b8216158c2ab8a110dba237446d89cf05b6116c3178113114a228c433888b0d0a13f42788a0509ce49cc3af841b099a10ac5098df91ae215042a2803b082602dc287817123bd044e4e7862f0f0a1bdc08587070e020e0c35789e7004e0f8c1f083bf0cce286c4dc8abd017a190c0898a130ebe282a13fc76f0ef2191c60a427b809214e212ac72712b61ba466342218086512a10fc97b1caa26ba10bc5f1083104de3fc82da8153000c1fb82d901520d6c3c586a104aa17f43a8800910da08a2054c3330eb21a8493e8137073234b405442158e6e03cc1dd420986ca0b520ffc5f90a1618f20eec3a32269074e1b2862104ee006c2e1419383a61d443aa82090eb2064c10182370bfa08a457a800b07f5074e16d87510eaa0824114875904b61ae20c9c7510eaa082411485fd26f60374267852703a607fc0c941d38d42074c16d41938ea21d5410482290bfa4dec06f80d7042a1d6412d86c704760774360819303a6085a0eec7510eaa082411485fd26f6037c06b80dd042a1d6412d86c705b608e41fd82d103b9085e114864705761a741b18574842b1d443aa820904521d6412d86b9122d082610487590a6a080a104c53504124b3c3bc87590eaa085411b880d00120fea10ac2150bfa1d644b08755128208e41fd8a3705b508563ac896104121a6c3bc825b0bfa1d5432e8bd902da037406f8dfd042a08e41fe8e7f18b60c6416d42158472087a104c69b0ef21d6412d91f521c220fc327861f0a5e080c266869483ff064462a41d3857e164c1c541998ea21d547fa40018002085a0c9c6c10da221b20c1c987153a13fc55c417b83b609da08fc26909d9000608f817b08ee000430b84da823f082408f800111e2074c47b81830429047e0c988f3023e1e840cc804300ca06dc981419391ce23c414488d88307346445d417b8f42047e000821503fe23d408f85150441047e42c879702f6064c0c18001023e23c48c585351801047e08f81d3173505ee42c8797023e23cc0bd88590f2e060c00088eb231623c2132c5fd0eaa0f3a0ccc1990443074c47b41998002066410ac52710950666104851510b621c420788cd0b4e0664a3e88ec81830304098420d856e0c843494209800214c447a41ff8a6200020e9c535000105ee22f817b171d060e2d585a9087d00060ff818300021eb446688cb11ea17c40e941ff830600043d688cd119623b42d384bf03fe08320c1c0010f5a23340c183eb11e9060e10a88f111da08243a5888d0306236210ac64f0d4e1d1447682098b4e221c263942083ff210c3cd887317f6167c42581e30a5a23da0e9c4bd15be08320ccc8cd11da131c47a417ba23610da088c4c703ce0ae2000c7ad02f6044400080830332133489592cf035a16a447a920b11e22364020811b11e611b44208b3f0a36212a0ccc17b022200040d688cb033223d20d6c083193506660bd88df0932210c43981110e8a23b42d384bb0b39044633384b3099a133c46f88cb035a23d2000c17b016a169c0cc811103a61d1400080e50966237c47688cb093221bc2ce41d38cce12cc46f88cb035b126441a882908022362088c0b50222000433384cf11e90446a3788f4800300043b385a7041208543b0823b23ea2dec08889a883334b3c26686670a6e03920c9c45f086d060e1f8828911cd05ee05a801702f6060c05286512376084416284cd11e6305446c828b11e1060e00087670b56082410a8761134a04445b5417ba4da005c05a80010ece16ac2d38209042a1d840c184cd09ce05ec4d1811116cd060e16f819882f71a2ca2e411f8b5616a402a84610871045e3b9826506dd001e003814c819b199c6aa8d44817703240c340b1838e0f5c0ff40af803e1072055cb9f128d02865dd848080b317cc02c407f9c82078c7cc407b9f22078c753405b9772) (q (ReplayFast.packedGroup 6 0x84a088c751028d037630c847d27a5028e00e8395071209041fc800900fa15d42a690df00e2324c05185470a96302429c86d317d5030606085330321030633381110e82037426680d5045630245048008817f02fc060411f80f225cc098410d8cce1ba46aa8918821734ec1a48af8813302646ca40f9a6023d52070c6270b7901fe0a781fc8097005402591bf00fd02e61f5940709c501fe74284ee809700a4025847f08fa044412081211b6a4b9c191404ba37e00540a283c2806b3aa42908f98805f034c14e81f0805302e4014802f0a6630b2017c07f0172012c11c892a80530fc4014847f0a7900a60178c9b0a6200d405c81f9005222540eb92b90a4a158c07b83e11f8e165428685a2806b14c464d8569021625c2014c531005214cc18b834d006a326c2b18afc80d70bd47f582f8806b00a400a8c9b005e0e7c29885330ac600d2014c04b017200a411392b9002a46fc070811b1b6a01ac07c40e181c213940b240f984a20b640be827081ef3bfc83390b91c1a42fc41c90c08173039403fc531021501ee11483a70b8100c617f811f062d00be00a80310a4a440c2c68775005e195a018c04b27aa4e5c8e78525039900be42a80e08053330c0fb892a802b11c464d84710bfe10a400780150052254c2f185190a96242c1b0402980f611c42ff8429002214cc62b802f03de149429880b9006201fc01485f3117e16dc44c87dd101235641458e268053069c07b8127064205243d987d901f200a410685770f4e1a1a07ccd7305163a5203fc53108e214cc0f78c5700f6149405c8031040617fc214800f007201fc845828b1be101fe0f78471064e333441e898321be4d241518cc90aaa0eb466885968063080c03f803115ae31ec03c407f834e01fc7208079098a3e3a018c02f01f23aac70e85eb03ce01e4262803081f316dc0f285eb00f238fc2628f8c8173080c20285ff0852004401780b901f238f47b28ea91f323e5c8f981e1024e1a3c2f587b100f2215c88385170aee14ec3d382a31f063c7404b848b040903e665a80f9034e432474981271b3103e62f980f9024e1f2c1458e9081f30a2c783407b8a4a01ec23885311f22315c2ff8429017207bc14590c480f7315c0f7852500f638ec746828b1ad901ee62b81ef0a4a01ec26290bb1f120a2c705407b88e217fc214801118ae07bc29985250a6201ec7c98f05218e38540f1832700f2080c85d8bbd021a26144c68c3107b61be203dc2210a6214942998c57005e0a2c1468f951d4e01ec0f58f5521be44f41a78f45062603e2110c4710bfe10a40088c5703de14cc29285311b0e078c03c820312a6440c3d388fd1b6100c60188ea50b6e3d8a102c24b249107be23885fb0c2e1d3c31f800f0ab24aaa0e8c7090eaa16bc13241ad863a07420cdc3651d8904a6333944f03be3442088c01f00f9042e0d6866681c3012c07040b58a4a1ab2052d36309c5027e1a8843c812b133c33381ad07cd008e0118ede808321749884035862e0d345754023812a0ad477180231db211f474d85fb018e042a011c0231d3635f405a80231afa3a6c01a8e1f008209f475f81111d6100d674d80231afa103c04f80351dae0ac475f80a52636042e13e8eb0816b0a2c771409f9d36103c0118d7d08d6027c904828b04fa3b8c7588619228200d438c8316813f13047704095804635f2020c0950bea0acc2954023813e008c020809f1d6217dc8a994451db24c748958edb1d7e3b743f88ede8083027c7588e9b0966008c2fb847b019e511476c82db1db617d40208edf24e6117420a88290f2a265c76e82c50c9e1a9c8df8c5504663e8412b80e307c634ca04fc2b9016a027c259810a813f0ae4771809f08b6316476c84691dbd027e76f8e9b02223afc04f8e1f056604a454c8c5903de3b62094ce9b02223afc04f8e1f056602d415c8ee30bde018c00f8c571db208b40cd920910520c5c02d87e905560a7a04fc1111d7e018c74d82c505421ca476f8edd08b6088404f86491db61354239894b1db102d611a82b91dc6044475f80631d360aec14980b51c3e0b1415087291dbe2d3c76e845b0442027c3248edb09aa11cc1028ed8816b1c242fe8ee304c2094405a82b303960b544348bb51776193c76e8129187e12fc770412982da2d940948ed885ab116c3aa83f516ca2f6c76b8ed905fe321a149c01f02360a4a15dc70900c61e3c69742b9a33247ec88f871105a21e3c29f42ab8eae1d4c5da81dd06ca0b4459442178e12198c0a3c755045104a620784d082173a6c03181111d7e042c70f84cf058a0a843948ed91dbe3b7422d8221013e19243018eda8223005c874410b828e069c74d8ee30bde04443d188290252085c0858ed908fe0caa088cee11d360acc04a806304a21fa441a82ab1db2044476b829f0cbe19743ab875317620b440ee42ab899200cc76f8edd25de3b6a14fc2b3012a31ac15c82ff00b6075c1f4839b074e0fd414f82bf03b908b625984c3096a387c1168edc844311e474d82431d7e3b7c9a0800300d208842b08e1f0566060a149ce1f0566072a0f7c4b509863b741628e1e806b0a4c76c8035096644ac76e84bb1dc100d615581a71db217d401a8415105e220c00e827d030e3ac43a28753223e054437b81ee85270a4c76c42b585163a6a155c7190c2218a2149c46b1dbd02c611c80b0841f) (ReplayFast.packedGroup 6 0x2fe05f8989018a25fa0c6c0bf018a26020c5d1bf140905fe1e1885514c103ae07582030ed204c20bcc20302f102760bf8667003a242c04e8110810302046aa417f8cce0fac16d84e7021a05fc1f891bf09de36bc067816682ff17fc16d866707d6139c0868ea3043a1994152893b135a460c2bc817f193e48c44c281fb154905fe2ff866705b60fac273810d1d460874006918282bf0c5c1a6895f15f104cea2780f50341036e36282ae818706b473840a38f0e24fc1144091868a115a046c56502b1017642a805c80e3455c0a2403f8e161c545f440398dd22312015c0230bda00c479c8837005500c615982ea8057049401f4001a37e00c4320800300a205f400480ff07e2096c16c8001005600e40058399246215d427c807101aa3022015c0010062000c0e5864100a205f400480ff07e2096c16c8241011a0e2400592310aea13e4038838d0966035406d802b02fe04cc5f2834b0a621b4c2cc8090811b000c0e5817d01fe096c1cc8a8711c60d5c1ac835b246220f42ba84f915e601c406d8d4a8063159400480ff05b20e44005839500a2000c0be83f907e2000412082070e3a00c409589eb09f248c2018ca87006213b4762939303bd0146006807c8003000c00082d90012196c07f871704224cdc03e4001801a000403e93e50119000603e82d9001203fc000800b09a60fe41f8800300a248c43008c9b056232749f3808d02be4eb465084b525ae030c41a8bd710524774051839912ba1c746ba825f0829057e12092cf099a10bc333890b004a39fc8df90cf050a2b82046c00907f20fc440692cf099a199c01291ae80a30b6400480ff00023254005d341283213a2000c00901fe0b641f8800307120e44320800b00fa326c64e8039000235240468495079601444ff408d8ca6034c3fd81c90cce1e9c305880c80730e241f8825b0482057c1da83b08003190400088e306ae20f40da8eab064a3e6c05493bc80031904001837515f22b044f0892715c619c43c286831112223c44287e3113e44dca2c8add030a243c0dd800104b2023441e8039200e0d5c14c82971f5e1c1481986db125100061f78da51e6a3aac148818b031a0b04000408d8562372413e82c280170e44320838900120b641f8811b001602346a481cda8560bb415882b71cad023608d808d28560bb40dac2b106423b1a046c16b0236080c24a83cb0119002e1c4800a82fb046c047416d862e0d346fd415980ba423a0a8cc8b06e502360068cbc81170234045414f828e460c10e88c922ae1e2c00e814505b619fc2b480270bfa1d444a1814f04a621941d29272829f19443278b4f0bb9051e8c1821d11921e2c00e85f7028e053c08682db1d4619740a8863511a20abc0d241518332009a0a7c147230608742fb801d05b619fc875912b0c9e49cc6d580f10369051e8c1821d028e4f9472184e8828f455c84785f7018e232418a8dae828b044408681450cbe13bc0b34145828a04348c18111003a087416d8ea30cba23243c581470d721e2c4649183043a0b6c751865d028e007410d8ebd04320b5c4a181d1178a015c67a86f9230a0ce4a2182f8828f007452b8026828b043408888c9011e36d2088c10d001246fc088847b00ba059a088c00902921d4c16c810d0f1600746da8ff5126e189a086c78b04a2043416c80090482052462a8753049221ac1d181dd1d962f648fc8850821b09443c582db05a20514031810d0cba197c5d8811101d104360a2806305b60ae416782d105921e2c9739189028e315408680e5029e1d641f18b2907e60da43798225136e054462c808f011631cc2b380451a1601e445e84ef1cc629c4744415181ca16d42b584ef00c608c40438e63008e2a1c63989e32879053e62a80e522ae232427782310ed20a520a3c78b07e205641c8838f0ea2053a0a2c2db05921e2c0be81450b96193432e864702a20fc409181591306051c86f800f00362504214856309de14cc6248203118605e20a8c17d028a197432682db05a205440b6417d82220b6a0a2c145182a19942ff814702db46fc2778a6c828f06440a3414585b60b44128878b0cbe05b4109894704ba03a431d8bb1028a0fc43ad41458f160b6c16885b102da4cfc1678c550efa1d6c1f98ed326420fac242814514d905b62d7816c8293002406441118c3a18843c583a319a204442e981c30c320b64973814902fa091c1d5832b0c5505f64b887db12b5053e013808e8293187431085d30386044416c91bf029229ac84741498c42174c0e1861d02220b6430c8a6d07ee29ac973826f059e0b24136861d0c4246fc847878b07461cdc08885d3038618649b882a91a62039c0a48ca5029e039c8df8a9d168e51046de414f8d922b820a4cd310e8a133c26487690292072c364863114f9052680d90b320820e741d9414785b64f4c9b8878b07e20b2416881470b961934327865d0c8e05644c19189001e25042148148828f0b443c583f1003a051c32f80e904ba08a44a18244828f0b4416483f726560c8c11293d326e20fc4332829b0bfa17fc0a3877306be260c8c48941029332940618703156e0a2c25887230395051e48582d105924f4c191937107ee1e2c1f8878919a21df40a282a7028e462413b8ca50032250416980c2828f0e441c78389011e2be46a480e71b7a082a0a2d08f14c213a432e865f0f16)))) (q (q (ReplayFast.packedGroup 6 0x15e40c38035016902ee05580d10e3602ec3d440d1815615e435385f7017618d40d240bb84b602d62fb914101e2185c69c8148815702ec05581868067007c04180328167096c7f740ab803e02ac019c0f3006502ae3ac8082807300e41ef87870ea61a742ac845705b6006437c8068807300743c387530d3a02cc2ac80390546159405a80ab018b29840b340b588ae189c26e827f1af2134201cc7870ab20a8c3a9869d08ae00640078039003a02cc2ff84290156028c05a93a107e62f0a059c0b30f0e25e42d640b381663b3c93c861f165203142aa8434816702cc9b88db4818b02cc0a240c384f61342059c6172355027e00189dc8137000c1f189dc811f3e1414482871ae1023608f80c50319022e73880c32669016e045864f010e1a9c03d4045808a016a045c4e3010e15a43ba876f000e3fd4242404582520c740224087883602e203dc0070909018e36b862680c30cdc5f1405f8052121202ec04902c207e40f68155253205c43e78181073215a40004057a156458a029c78701b5010e3b681d2807b194401e40358c6e04fa019c759016500c62ed8bce8057096c1b84007801a010c01a82ef0056023c16c80070eee0c34576816b23f20434a274007806a00ac04782d905de010c43e8007035623945ea8855011a059a003c0350056023c16c887d05de00c4003824d0bfe04449c24031806200d4015808f285e05f402180531a1209342928033022246fc02e81df0296093c4ee4053806a00ac04782d910fa0bbc0034031806a00ac04782d910fa0bbc2998006805715a402180350056007c013402b8062018c01a801f00ae33d4177804308fe11e41f986a3005608d498d805f0aae158c3bb83f508b60b6c939810d00c208a41b2834900a501860ef86670b0a14e2029cf29112a042c5ff8a87287a1e3408986ff00a6410202fc3f505c62f9c8c4402b80c6007c23c803505de15a42b1802b07aa0f6416d92731e52059a015c5630ad200d400f80570056017c1f986a319ea11e417786f9026e059c1318fa1046613c493a80bd070e26ac317819680bf0fd41f2945704ce170417d85cd27090116183831f1d3100ae0188043006a0fcc00f86a300c633d423f847905de15a42b180450056098a022c3490df2043c1ec804516f22252022cd3302cd00ae1a4804513ba016c543943d18ba130c015404586d60db4113877905ae0b6a018c063006a007c02b8cf5003a0bbc021847f04be116c0228231010e017c030807b07e607d41a9852923a62d740b9856905fe0cd42bb836b01a20534131830b1c0220a44178857110600c46ab809f0d320a241418c251e3500c60459209006204b2045c0f91e7101ee01a801f00860ca2031c03500c60bbc021823101dd018e01a801f00ae33d4177804308fe097c23c845b01de018c39482352636022c16d9273059e04340ef8667289e46243bb802707ea0fcc08b855700f60d241f083d506ca12340ea8139045101ee04d819d033601ea04dc34f096600b40d3812502be08941b482290b0a026c08d88070eca0b9485e90a3215a42d47ca8e8f0b8a30e20afd33d0c5504e62c484d0823720c43cf8415213245f496b900e8137026c94a81fd07d1045e18b83f305fe04a424987c905f201ec1b38224806b15ac01a41139d4a0a2478040ef8226068414480ee806b159c01a40e380463d641939072806b038c05b8139034606cc0d780030086046c01a40b798164f9470c870f165100d616d81a9118e0fd408b83d707b200d43bb80b712b612041718e81077900d601a815e827319448dd8c1f126900d633388950306056412b875f03923d5c01a8f96822f0b6c12386f90272057c44a815924e6042433f83af17de045c114415f9bf62be46a48a491f1a406c1598a8682730b6c3bb895b075e0b8c84781668253069c0ce830500b5046e00182db01c6091c1fa81af008643941a4828107c20f5437c811b118e17fc023832b270a0b9a08dc003118e077c17e866705b606a40d181b3035e010c268855b0a7204e42c28523041206d40b340e3835e000c0219157062e0d340af895f11921fdc4b886671a9212cc123816d1f1a430c780816706560eac98d8bff0ed24d2a021c0430ace010c071811b0a6250b40be81288237482c91040e38ac6010e29881b701c617f40dd8741270a03d4094811b008615ac02b8d3505b5010e08d80430542231c0d482bd1af106ee29881b70eaa1d440dd848303fd06de0db81cd003e06420e6c001011d06ee3ac80e303760b1c0e6808f002e3a840ac8166839b007c0a741bb8eb2232204fc91b1e8e30c404f8f1e81c7038c2b580e3000606ec1d581cc8393087c20384ff27b1038e0eb875901c607220ebc729039b09442988128825b416473381972411038e3948235003e33d498d82310a6206448c5820303ba078403c80e303160e1c09681cd03ca2c42096c251155a075c09641e5928a07340f281e7051238720f0c729046a14c42fe84d10c9e1e0410b41dd8e5208d400f8cf50a6217f42598c730c9e12bc334878119a1075e3ac814e83931d44031875503ba0b640ddc759011e47dc464402b8056065a0dac01d211e126c28f81b50b92108c26881bb0eea47bc2c58d79126106ee24d90dd289a088c1bc41b5a71221b42f0944f0e7106b6435820e8343318c7cd418da0062632062c18d023d) (ReplayFast.packedGroup 6 0x14601282871cc10036744877b0512003473040298bfe013499f8097211e29842648073009a4cfc04b908f14c2132432e8425004a00742ff85311a52149499080510052013499f8097211e29842648025169e36d2028c5250bfe14cc64d801d004a32ec09a84e5021e0bcc10e80510102019a04bc04d267e106c0b28015017102463ba876f0ef200946da82d10dc501368df85310bfe140c0ef8667006e0134a278663270a009420d842502ca51340b6813b0a960fd4323404d803a01340978eb702c900d60488085032e0a2c7928ba71ea200d47a740919ac236ec1598d94806f14cc047809d004a029c2988349012e17fc32e803715f2016600e8d28806f009405285310692025c37b8d49013a13240128037241602940538c9b0a620d2404b85ff00b200947338a49012221d202cc09d0992009401b920b002e029405385310692025c2ff840f00aa21d45438091032d00de04e80a5014e326c3a280250a620d2404b85ff003a02a4047933f0cba37ec694803715f229240ca80ab0c5a3e3485f90c320823c040f180588157264c5e481be815302740128c54814f027405280a7016e00940a340a7813a029464d847b13f60442052c5310836004204fc0251b69027628180250a620d2404b85ff081e1d040ef8b65013a397c8df887500a902765b280250a620d2404b840f237e37ec02a40978a6200942998044812300949d684e7101a4d043bc8af511ca0db404f4001800215941e1803102b2253c847838d10ed00062b2856d00021c74366853510ea34fc0a08381004500062b28159211e0b643c7800104aa36d2005d2730015007e01285f7003d023e298801081130014012814e80cb14cc016405d94da014c02e405580aa00b40128daf01ba29b202ecf8f1c220a1c8354055805a0094067874702cd00b601290551ede00b401290551ede01741438df4808f00144b8402d8512427a014c06508fe011c04481510ab60242008c04b0022315c04e80290bfe38346b584bf2252381a008c01100aa14cc012804b0a4a3e347c78f891ea620e4752401180aa14cc04e8029004a11f4292874f009600440168f8f1f123d4c71c8ea51f1622540c784bf01f63dfc2bb87a680ab315c2ff802500aa11f4025801e80ab14cc012828700460a2c62b8015005217fc6da8085120e038c83980550be6149483681270f96333409e9129032e100c8314085811e3672040c8c70af6091c0ea407d8ad238640128dff028d01b624e84ea80d749d46998fa109e205041c2802280cf089c3de80850ae9014e38c8199030d01460838103014d010620d804a807b423c9178a60806b025c3248040804b46fc03680a5006a00941f58b4f07e2043401e86670182133c0754035800e019c052803505b60b3c1f883f7007a01f4036806b00a63274028838906ba0d5c2d9842701010146036807d014a00f401a83f100a602a4033806b06fa0b6c16882cf07ee0fe4339810d0cce513c0ef84b3265609dc0bd85b3084e35e45f080510086073c07380ab1ede3e2c7a1828f1d4902ae158828b1b8902a67c6901b0562420a040c1cf15c1014e052803505b60b4416783f107ee0fe403e8053072e0e4c0d881cb150e09a44714053814a00d416d82d1059e0fc41fb83f900fa01b44b78e0f03960e540298269015501ae052803505b60b4416783f107ee00f403e806d0ed2039c040812b036225bc70780a9039604c41ca839100a601ac055cd31150d02a66b581e71c19019e01a82db057e0fc4052803d00da007464d83eb0ed22d3c086944f0a660f14298820300cd0296003807d00da48c2041c00724610206101829480fb1c94091807d0c8101b60368025009601b403ec41b004901b601a908f23ce00d40c1908f040e0204266864f093647dc03685c90b9a197c16d83f907e20fdc08492732676089404181c900fa2512041c67f134e0ab45f0835f075d01b626484cd0c9e00d4331806d006a1e2c3be814307e21d6c64f8c891d09020601a8a6080fb00f46d940538e121c3201cc03927a64f943728b29028d00e63c382db0072194432e86470c9e1b9c1bb810d237e031201cc01d05b61e1c0298727000e09141f180391d0a04346da40538ea2014a033c5990b7d002e1388067001501ce72180a480db007474284dd03a10176177848302d1014611c80b100ba45da01ac005000100ce007801904d62312018c007194900960028190803f29b40638dae80133b5417b4005800a007c012841b090a155c004824100622f440048005003e009420d84850aae133467d8db48063187ca27861b16520322012c033006a001400f84850bfa002400b87090cce4b9c48588171aaa0094332937b08161d540c987591cbe15445c5854b00620dac22c86d300364e5c10a82fa806b14c4019c667001200cc0644009803e00d4004808300f900260288667099a00d406080af083614e42ab874103be005c1208115001228240654035806a1d6412d87510eaa01b41d18a3b010101b601a875904b617f400f806d1216009472f814880db1c743ac825b015217f4001865d0da60e646378c18806b17f4002801f016a096c3d48333067e198ca27866703be04cc32786531cbe312416685570a4e035422c8861003601b40ea890e800b02ac01a8073000902d619e87a8800b02ac2bc80050d4d00d605d825b0156)) (q (ReplayFast.packedGroup 6 0x2400280410026003406c80050082000403d400d8ea6010400680030cba197c012847708f21a7404880171b6a01f41648fe080270094180400d8eaa1d5c3c38046801300140208089000a000c32e865f0082000400987570ea6002406c807a8013001402084770d3a11e456780910925001601280370012004c00f87570ea6003422d8005112a14cc00383f300ae1a7475a93a102dd001600f80370012001432e800d010a1d4c3ab80970072197422d849300fa028c0408e8b01c200c2006c009003e0f9400f803700120084002865d010a1d4c3ab800d014a028401cc779038600e2006c021001a018c07340058006034411d8004804300dc0048013003e009444a812f010a1d4c3ab808b0cba02843bc81c30041022e8df8002810b002400f80370cbe021400180d1047600342b180a8810b17fc2fb85cd0b9200dc012845b00623ad4303401f803e17dc02e401f8cc6193c333801f0a6601242684021800e36ba00fc009006e0fd45f486630c9e007c2a4885e803f00dc0048013012e14e2009c759011500260128085181e002400186670476007c0024009810a00242b480468013002401085ff0bee077ca278025010a303c01b801305f2006c22a8031014e2b82009c0210bfe17dc0128085181e3ad4009402183be021401b8663288e03d46ad808d004214cc64d8178811b011c3c78d2a8043077c01b944701ea356c0128085181e3ad470c80138062455c5704009804a021401b865f048a0234398802f0e6e002417d8013004223141368016811b02142a7408b8e1217f49c2840b27790216029805d804a001c5364037a37e009400380370d5e017201bc0370073001c01c403780c600949b8808b006e2b84724803080c7018c2b185570ad2000c8ca841b223e01ea041c07500f34f6426b803b01b501d6012823c80c700e42418082807300946d74011804a08748c14005811a0032001c00712164b9c00185f70192018c73a40038072199c07680390ad2199c01c80bb07ca00e405d80110cce02dc05e8079004a005c3be83e3010a001404683831b6a24cc02182c9013215ac0c5800300ea024c0cb408580f2009404240bd804a03346aa8b29017502de012827f002e0b446da407981de199a01cc0b70cce009401c864114d9001605f8079155a02f400240ef804a315400f40ed8eb2022206cc56b0ad222e4013406d8cc64e146154029804a13a401485fd11c9012e35d875101b2038a014cacf009601b2001c18b00ea000a000c00100510136000804c81d7000427a401d803a2e4a035c00100d500f6000803c8073000401c40e980020722031c01d00c5039e000819481cb00040da40c38002030a051c01d014502fe00080be80ff007403f408d80020232071c0011d090376000814681b7000410f40a1803a028206cc01d04c90356000818281a700741e240938002024a024c001009103460008302819f000415e40cb803a208a064c01d0401031600e8e5a8183007419740278002009a05dc001023102e60008dfa816f000453040b5803a23fa057c00109e102ae0008b78815300044ba40a580021cb204ec01d1acd026e00e86ce812b00046bc408f800234ca040c01d177501f600e886480e70004119406f803a1292033c01d0a39017e00e88ce8097007443640418002423a01ac00124e900be00e80e8804700740ba401f8002039200bc00105b500560008986801700044cc400580022682001c985000300940008005016e01f43204001800e36d400082370006088c07e8cdd18aa513a001c2510006000411b8007199e048406c80d3005e071402f80148007000411b88b7000e000c011800b002e333c0528120802f088c07e8bbe802b08dc45b801f000e333c0bf876f07f5000e00390df1b6900060118001002a01cc00b800505b24d0400182730136513a001c241116e000c2ba800719d24dcc0c29307221e1bcc11e93770d5600c46548406802f00540398023002e090416c83f5035a1b3412a40178dd2005403983f517da1dda00ac3bf0046001c45b801f04820b641fd93410ede215402080a88003001c6da8017000a001c45b801f0002019c04783eb09662d3c47e8035038100061288005002a007c0558001015e215200ac0150047001c6da4015800a047400380231bb2000c45b8575002a03fc42a889b24e6002c3bc876f27e24dcc9c78ce904820fec00c887f03b5005600188b70aea14ec00a80ad000e007c8658d3f170218bc6f0905d1eb247ac4148795255a183c30681bc8047000c45b8575002a02b400f85330a4a14c4011804b260e002c0e08b81013a18bc05480950101012e00f804b099223f200ac007116e007c001845b189a07a42ba854d002a152c21284231b6a007486f806f0c4609d447e937106de2f2c24e82f0816309dc3798572815f19dc33d84e0815b46fc5a240ab8ad2258a054c01f038221dc05483d1019202b2054c0071999029e01291568083010424240a5803e001c02f83c2813b03b400fc025003d025e2078054803f001c00f40819cce005c0cb401f800a007c5364073800e00946664067800a326a028c161069a0d241ed8060801b014471c800d0e4a39841438d6b0ada0bba006c00d1c7101460288e3900ce38e423b84790ef5014671c80730102120c0288d6a81030154207807a80e738e4033c6410019) (q (ReplayFast.packedGroup 5 0x7c02480030836004400184d11aca01ea00dc01f02c6054c012800d004e00240248003083611e423b84d100361374060402787c24f2a011c04114d90026003800d0062004400f815302c6056c29985750f1e386400482a3013d002600380110012000c012872700461b9405a8028803f00340088009003e207c29c840f009a0152006c0110012000c01280530bfa1b3429a853101ea00ac003857527b61ef48f88c1d02ee00cc013800d08a6008a019c007002200249678fdd289e1144011402b800e17f40089385289e15ac07a85310a6a1b340188003004a005c01a803707c208e45e993bb0032258401583430eda035c16b8965006639fa01bc011001201e201ac05300e900c600881de804f055c0274023808207ca00cc0df02b90046008800f0eb2006401180030eae197c32e877d0286005c93982131d41008e23880868033003c00c8109002d00660078019004319fc00b401980221d4c3ab8759001e000c32f865d09d2032c00c8017059601a2008c00f0042000c008865f0cba00940258059034a4e4c4154021804a008446485748043000c00780110cba011c416809a801f0014012800e8013000c012801700121d7c002800f87c603740384009802e000c004875f00090026004866310c2003c1fa8be9270a0f5407a80170c9e062411182d7008614a4293801e8013000c004841b002e1d7c2fb80268037009403d91951b69002600180e50011003e012800f17124a541748f22801f513c012800f000e034c9e981df004215d49ed8022801f005c001875f083600c4345841b002e1d7ca278007030e005c01284d100f6050c6b18459001e006c067809480633594013c07b000e465404f402380de056c4128346804300943c783fb043201bc3bb895b01a60d1c294858e803f00941a4801380260004002866700b6110400f8047002e0fcc1fa81090ebe19fc0ec401f8ad20002009c0010ad20014000866700b614a42388479088a11dc5ed856b0186127c24d80c50105003611f9193037247a401140018002002670c805c800346fc0048007000a0094a278e1900021e3c3bb88e526b209e46da400181aa386400080ad1692001c05c8005004a2d1c358801724e600f46da862f0486067a000c0010172001c00480251c32314c578831d12b100262fe803f17b500160028009237e0102004c00d0012199c0028001004a158c2b5856900d62f6c0138049180e14a468783e8801b00340048667000a000401285630aae15ac2b48073015602bc01a8bdb004e0e141eb814319062d8c0fc80c310be0112006c0050ac6023a004c0050012023c2b180ea801346fc002804101da) (ReplayFast.packedGroup 4 0x237e003c00080051c310006007800500060004072805c8003001c0068005004a00440008013009a14cc292853101ed00060048559000a02b41178001000a2d245a08a4b1242002a009c007002600542358ce2802b004c852846f08da00b2009c0071bee001c00984691c19004e0038e16802300242ad8559000e000400280e91b12179c20380db00ee383a006c0090ab200242ad81bf157600ec00a4001800a00040048025001a0f6c0e3936f061217fc2fe8050801b005c006800f8aae0022006c003000a003c00682cf05a2001ca2780010012009400880130bee006400d84e9089e271c058401b800e00940114013800e001401280c700da008a008c40f099e013403283e10405003e07a85ff028500360008025001a1dbca2b400d80120094576800100060b5c111821d020a040402f807f12c2133c06f805f02020414113806700c20072002c0010da6009400083e323060874001878b0cbe0024059889b001d000600180090002001432e85570cbe0034226802f089e1e2c01080ca801b038c0024001800a0004220805a80130024008800103be000c002801300b6027407a9385289e0032009c009002217f4009400d802e139c7f040098036003401280270012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33686 : (runProg 6 (evenMask 217) (s33686,get4 s33686 0) p33686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z7436,(R u1 Z4 1)⟩,⟨(R Z721 u110 110),Z5019,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6107,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6852 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z178,Z3774,(R (R Z7714 u104 104) u110 110),Z178⟩,⟨(R u20 Z978 20),(R Z5332 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1860,Z6308,Z1860,Z1860⟩,⟨(R Z2855 u120 120),(R Z7009 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4290 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,Z5608,Z1289,Z1289⟩,⟨(R Z2051 u48 48),Z6560,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3092 u44 44),(R Z7155 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4785 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1408 20),(R (R Z5869 u48 48) u120 120),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R Z7266 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7485 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z5074 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1753 106),(R Z6156 u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2635 113),Z6890,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7753 u104 104),(R u65 Z221 65)⟩,⟨Z1046,(R Z5380 u86 86),Z1046,Z1046⟩,⟨Z1905,Z6408,Z1905,Z1905⟩,⟨(R u113 Z2947 113),(R Z7044 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4370,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1305,Z5671,Z1305,Z1305⟩,⟨(R u106 Z2116 106),Z6607,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3115,(R Z7187 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u108 Z595 108),Z4874,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1471,Z5968,Z1471,Z1471⟩,⟨(R Z2373 u42 42),(R Z6758 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3327,Z7296,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7615 u104 104),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5128,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1796,(R Z6200 u82 82),Z1796,Z1796⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6916 u82 82),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z263,(R Z3911 u86 86),(R (R Z7829 u104 104) u110 110),Z263⟩,⟨Z1141,Z5421,Z1141,Z1141⟩,⟨Z1935,(R Z6468 u104 104),Z1935,Z1935⟩,⟨Z2998,Z7071,Z2998,Z2998⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨Z1333,(R Z5779 u48 48),Z1333,Z1333⟩,⟨(R Z2210 u44 44),(R Z6659 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7219 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4937 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1505,(R Z6016 u110 110),Z1505,Z1505⟩,⟨(R u49 Z2516 49),Z6784,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,Z7340,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z7663 u110 110),(R u65 Z116 65)⟩,⟨Z917,(R Z5168 u48 48),Z917,Z917⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R (R u118 Z2800 118) u120 120),(R Z6975 u104 104),(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4112 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1241,(R Z5547 u48 48),Z1241,Z1241⟩,⟨Z2019,Z6511,Z2019,Z2019⟩,⟨(R u63 Z3037 63),(R Z7114 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4680 u48 48),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1377,Z5823,Z1377,Z1377⟩,⟨(R u108 Z2275 108),Z6719,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3235 63),(R Z7240 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,Z4969,Z688,Z688⟩,⟨(R u96 Z1538 96),Z6064,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2537 113),Z6826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3508,(R Z7377 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7445,(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z5027,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6862,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z189,Z3828,(R Z7729 u110 110),Z189⟩,⟨(R u20 Z985 20),(R (R Z5337 u86 86) u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1873,Z6316,Z1873,Z1873⟩,⟨(R Z2884 u24 24),(R Z7019 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4300 u48 48) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,Z5619,Z1293,Z1293⟩,⟨(R Z2056 u48 48),Z6572,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3097 u44 44),Z7171,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z565,(R Z4797 u86 86),Z565,Z565⟩,⟨(R u96 Z1421 96),Z5882,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2341,(R Z6744 u110 110),Z2341,Z2341⟩,⟨(R u127 Z3293 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7571 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z5092,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1761,Z6168,Z1761,Z1761⟩,⟨(R u20 Z2656 20),Z6900,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7779 u104 104),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R (R Z5386 u48 48) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,(R Z6436 u110 110),Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4400,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1309,(R Z5704 u48 48),Z1309,Z1309⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6619,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3127 63),(R Z7192 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z603,(R Z4894 u48 48),Z603,Z603⟩,⟨Z1481,Z5988,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6764,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R Z7303 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z7636 u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5152,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,(R (R Z6208 u82 82) u104 104),Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6922,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z269,(R Z4034 u48 48),(R Z7850 u110 110),Z269⟩,⟨(R u88 Z1156 88),(R Z5470 u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1956 118),(R Z6480 u110 110),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3004,Z7081,Z3004,Z3004⟩⟩,⟨⟨(R Z484 u42 42),Z4506,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1338 u82 82),(R Z5785 u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2218 108),Z6671,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3189,(R Z7226 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z648 79),(R Z4943 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z6027,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6790,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z7346 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7670 u104 104),(R u65 Z127 65)⟩,⟨Z943,(R (R Z5187 u48 48) u120 120),Z943,Z943⟩,⟨Z1830,Z6260,Z1830,Z1830⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6981,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z4136,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1262,(R Z5555 u48 48),Z1262,Z1262⟩,⟨(R Z2028 u104 104),Z6524,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),Z7119,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4712 u48 48) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1387,Z5831,Z1387,Z1387⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6723,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3247 63),(R Z7247 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4976 u120 120),Z692,Z692⟩,⟨(R Z1551 u86 86),Z6072,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,(R Z6832 u104 104),Z2541,Z2541⟩,⟨Z3517,Z7396,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7458,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R Z5043 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1733 u42 42),Z6132,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2610 49),(R Z6868 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3832,Z7740,(R Z193 u84 84)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z5349 u86 86) u120 120),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1892,Z6327,Z1892,Z1892⟩,⟨(R u49 Z2921 49),(R Z7031 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4308 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1297,(R Z5639 u48 48),Z1297,Z1297⟩,⟨Z2099,(R Z6587 u110 110),Z2099,Z2099⟩,⟨Z3106,(R Z7177 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z586,(R Z4822 u48 48),Z586,Z586⟩,⟨(R u96 Z1427 96),Z5918,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2345 u110 110),(R Z6749 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7279 u82 82) u110 110),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7581 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z5106,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R Z6184 u82 82),Z1782,Z1782⟩,⟨(R u20 Z2666 20),(R Z6906 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R Z7799 u104 104) u110 110),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5394 u86 86) u120 120),Z1081,Z1081⟩,⟨Z1923,Z6452,Z1923,Z1923⟩,⟨Z2978,Z7056,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R Z4412 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,(R Z5757 u48 48),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6631 u104 104),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7196 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4907,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1491,Z5996,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6773,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7322,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7643,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z5156,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R (R Z6220 u82 82) u110 110),Z1812,Z1812⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6938,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z273,(R Z4060 u86 86),Z273,Z273⟩,⟨(R u88 Z1162 88),(R Z5504 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6492,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3009,(R Z7100 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z492 106),(R Z4576 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1343,(R Z5793 u120 120),Z1343,Z1343⟩,⟨Z2235,(R Z6699 u110 110),Z2235,Z2235⟩,⟨(R u118 Z3208 118),(R Z7230 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4949 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R Z6036 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2529 113),(R Z6811 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z7352,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3745,(R Z7684 u110 110),Z139⟩,⟨(R Z964 u84 84),Z5192,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1846 108),Z6271,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2815 63),Z6989,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4172,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1277,(R Z5573 u48 48),Z1277,Z1277⟩,⟨Z2034,Z6540,Z2034,Z2034⟩,⟨(R u127 Z3062 127),Z7127,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4747 u48 48),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1392 u95 95),(R Z5835 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2286 108),Z6728,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3251 127),(R Z7254 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6080,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2549 49),Z6838,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,Z7422,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7470 u104 104) u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R Z5052 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u42 42),(R Z6143 u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2624 113),(R Z6880 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,Z7747,(R u1 Z206 1)⟩,⟨Z1027,(R Z5373 u86 86),Z1027,Z1027⟩,⟨Z1897,Z6339,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z7040 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z4324,Z390,Z390⟩,⟨Z1301,(R Z5649 u48 48),Z1301,Z1301⟩,⟨(R Z2108 u42 42),Z6599,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3111 108),(R (R Z7181 u82 82) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4864 u48 48),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1444 u84 84),Z5956,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2358,(R Z6754 u82 82),Z2358,Z2358⟩,⟨Z3321,(R (R Z7289 u82 82) u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7594,(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5112 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1787,(R Z6192 u82 82),Z1787,Z1787⟩,⟨(R Z2694 u120 120),(R (R Z6910 u82 82) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z255,Z3881,(R (R Z7819 u104 104) u110 110),Z255⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5412 u48 48) u86 86) u120 120),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1928,Z6460,Z1928,Z1928⟩,⟨(R Z2991 u42 42),Z7065,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1324,Z5763,Z1324,Z1324⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6643 u104 104),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3162 127),(R Z7215 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R Z4917 u48 48),Z612,Z612⟩,⟨(R Z1496 u95 95),(R Z6004 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2510 49),Z6780,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7334,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7649,(R u1 Z101 1)⟩,⟨(R u20 Z877 20),(R Z5161 u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1817,(R Z6232 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6970,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5542,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2001,Z6500,Z2001,Z2001⟩,⟨Z3018,Z7108,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z500 106),(R Z4634 u48 48),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1370,(R (R Z5811 u48 48) u120 120),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6713,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u118 Z3221 118),(R Z7235 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z676,(R Z4963 u120 120),Z676,Z676⟩,⟨(R u96 Z1530 96),Z6052,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2533 113),Z6819,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7361,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3763,Z7694,(R u20 Z160 20)⟩,⟨Z969,(R Z5325 u86 86),Z969,Z969⟩,⟨(R u108 Z1853 108),Z6284,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2847 127),(R Z6994 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4258 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1285,(R Z5582 u48 48),Z1285,Z1285⟩,⟨Z2042,Z6548,Z2042,Z2042⟩,⟨Z3073,Z7144,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z544 79),Z4762,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1398,(R Z5859 u48 48),Z1398,Z1398⟩,⟨Z2300,Z6733,Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R (R Z7261 u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z5012,Z714,Z714⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6092,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2569 113),Z6845,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7427 u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R Z7437 u104 104),(R u1 Z5 1)⟩,⟨(R Z722 u110 110),Z5021,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6108,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6853,Z2594,Z2594⟩⟩,⟨⟨Z180,Z3823,(R Z7715 u104 104),Z180⟩,⟨(R u20 Z979 20),(R Z5334 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z1864 108),Z6311,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7012 u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4294 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z5611,Z1290,Z1290⟩,⟨(R Z2052 u48 48),Z6567,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3094 u44 44),(R Z7157 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4789 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1409 20),(R (R Z5870 u48 48) u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2319,Z6740,Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R (R Z7268 u82 82) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,Z7487,(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R Z5078 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1755 106),Z6159,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2636 113),Z6891,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,Z7758,(R u65 Z225 65)⟩,⟨Z1048,(R Z5381 u86 86),Z1048,Z1048⟩,⟨Z1906,Z6412,Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R Z7045 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4372,Z406,Z406⟩,⟨Z1306,(R Z5676 u48 48),Z1306,Z1306⟩,⟨Z2135,Z6608,Z2135,Z2135⟩,⟨(R u108 Z3116 108),(R Z7189 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4878,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1478,Z5972,Z1478,Z1478⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z6760 u82 82) u110 110),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3372,Z7297,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R Z7617 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),Z5136,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R Z6203 u82 82),Z1797,Z1797⟩,⟨(R (R Z2699 u84 84) u120 120),Z6917,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z264,Z3980,(R Z7831 u104 104),Z264⟩,⟨(R Z1151 u24 24),Z5423,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1937,Z6471,Z1937,Z1937⟩,⟨(R u106 Z3001 106),Z7074,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4498 u48 48),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1335 u82 82),Z5781,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2212 u44 44),(R Z6660 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R (R Z7220 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4938 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,Z6019,Z1506,Z1506⟩,⟨(R u49 Z2517 49),Z6785,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3439,Z7342,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7664,(R u65 Z117 65)⟩,⟨(R u20 Z922 20),Z5178,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1824,Z6255,Z1824,Z1824⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z6976,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z296 u86 86),Z4114,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1242,(R Z5548 u120 120),Z1242,Z1242⟩,⟨(R Z2024 u104 104),Z6512,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),Z7115,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4694 u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1381,(R Z5824 u48 48),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6720,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3237 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4970,Z689,Z689⟩,⟨(R u96 Z1539 96),Z6067,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2538 113),Z6828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R (R Z7379 u104 104) u110 110),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7446 u104 104),(R u1 Z15 1)⟩,⟨(R u15 Z732 15),(R Z5032 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6124,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6863 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3829,Z7731,(R Z190 u84 84)⟩,⟨(R u20 Z986 20),(R Z5344 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1879,Z6320,Z1879,Z1879⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7021 u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z353,(R (R Z4302 u86 86) u120 120),Z353,Z353⟩,⟨Z1294,(R Z5621 u48 48),Z1294,Z1294⟩,⟨Z2083,(R Z6575 u104 104),Z2083,Z2083⟩,⟨(R u108 Z3100 108),(R Z7173 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,Z4816,Z567,Z567⟩,⟨Z1423,Z5890,Z1423,Z1423⟩,⟨(R Z2342 u110 110),Z6745,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7575,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z5100,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R Z6172 u82 82),Z1765,Z1765⟩,⟨(R u20 Z2657 20),(R Z6901 u82 82),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R Z7781 u104 104),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R (R Z5387 u86 86) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,Z6439,Z1919,Z1919⟩,⟨(R u113 Z2958 113),(R Z7050 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,Z5707,Z1312,Z1312⟩,⟨(R u106 Z2170 106),Z6620,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R Z7193 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4898 u48 48) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1482,Z5991,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6767,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,Z7304,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R Z7639 u110 110),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5153 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1801,(R Z6211 u82 82),Z1801,Z1801⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6925 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z270,(R Z4036 u48 48),Z270,Z270⟩,⟨(R u88 Z1158 88),(R Z5478 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,Z6483,Z1957,Z1957⟩,⟨(R u106 Z3005 106),Z7095,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4568,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1339 u82 82),Z5788,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2223 108),Z6672,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3196,(R Z7227 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R Z4944 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z6028,Z1517,Z1517⟩,⟨(R u113 Z2526 113),Z6792,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z7347,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R Z7672 u104 104),(R u65 Z128 65)⟩,⟨Z960,(R Z5188 u48 48),Z960,Z960⟩,⟨Z1831,Z6264,Z1831,Z1831⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),Z6982,(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1264,(R Z5562 u48 48),Z1264,Z1264⟩,⟨Z2029,Z6535,Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z7120,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4716 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),(R (R Z5832 u48 48) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6724 u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3248 127),(R Z7248 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4981,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6833,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7415,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7461 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z738 15),(R Z5047 u48 48),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1734 u42 42),Z6136,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2621 113),(R Z6870 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3842,(R Z7741 u104 104),Z194⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5350 u86 86),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1893,Z6328,Z1893,Z1893⟩,⟨(R u49 Z2926 49),(R Z7033 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4310 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1298,(R Z5643 u48 48),Z1298,Z1298⟩,⟨(R Z2104 u42 42),(R Z6588 u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3107 108),(R Z7178 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4823 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1432 96),Z5922,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,(R Z6751 u82 82),Z2347,Z2347⟩,⟨Z3317,(R Z7280 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7585,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z5109,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1783,(R Z6185 u82 82),Z1783,Z1783⟩,⟨(R u20 Z2667 20),(R Z6907 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z244,Z3876,(R Z7800 u104 104),Z244⟩,⟨Z1082,(R Z5395 u86 86),Z1082,Z1082⟩,⟨Z1924,Z6455,Z1924,Z1924⟩,⟨(R Z2986 u42 42),Z7057,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4420,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,(R Z5758 u120 120),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6632 u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3152 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4909,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1492,Z5999,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6775 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,Z7331,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7644,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5157,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,(R Z6223 u82 82),Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R Z6939 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z275,Z4066,Z275,Z275⟩,⟨Z1171,(R Z5506 u120 120),Z1171,Z1171⟩,⟨Z1977,Z6495,Z1977,Z1977⟩,⟨(R u106 Z3010 106),Z7104,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4580 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1364,Z5794,Z1364,Z1364⟩,⟨Z2241,(R Z6700 u110 110),Z2241,Z2241⟩,⟨(R u118 Z3212 118),(R (R Z7231 u82 82) u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4950 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u32 32),Z6040,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2530 113),Z6815,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z7354,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3746,Z7686,Z141⟩,⟨(R Z965 u84 84),(R Z5313 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1847,Z6272,Z1847,Z1847⟩,⟨(R u63 Z2820 63),Z6991,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4176 u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1280,(R Z5577 u48 48),Z1280,Z1280⟩,⟨Z2036,(R Z6543 u104 104),Z2036,Z2036⟩,⟨(R u127 Z3063 127),(R Z7133 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4754,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1393 u95 95),(R Z5853 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2288 108),Z6730,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3253 127),(R Z7256 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R Z4998 u48 48),Z708,Z708⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z6087 u110 110),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2550 49),Z6839,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3531,Z7423,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7471 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R Z5053 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1749 106),(R Z6144 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2632 113),Z6882,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R Z7748 u104 104),(R u1 Z211 1)⟩,⟨Z1037,(R Z5374 u86 86),Z1037,Z1037⟩,⟨Z1899,Z6340,Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R Z7041 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4352,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1302,(R Z5650 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2110 106),Z6600,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3112,(R Z7182 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R Z591 u44 44),Z4868,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,Z5959,Z1447,Z1447⟩,⟨Z2368,(R Z6755 u82 82),Z2368,Z2368⟩,⟨Z3324,(R Z7291 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7596,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z5114,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R Z6195 u82 82),Z1788,Z1788⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6911 u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z256,Z3883,(R Z7820 u104 104),Z256⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5413 u48 48) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1929,Z6463,Z1929,Z1929⟩,⟨Z2992,Z7067,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R Z4456 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1326,(R Z5764 u48 48),Z1326,Z1326⟩,⟨Z2189,(R Z6644 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7216 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4918 u120 120),Z618,Z618⟩,⟨(R Z1497 u95 95),Z6007,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),Z6781,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,Z7335,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z7653 u104 104),(R u1 Z103 1)⟩,⟨(R u20 Z878 20),(R Z5162 u120 120),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1818,Z6236,Z1818,Z1818⟩,⟨(R u113 Z2745 113),Z6971,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z286,(R Z4105 u48 48),Z286,Z286⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z5543,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z2002,Z6503,Z2002,Z2002⟩,⟨(R u63 Z3023 63),Z7109,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4636 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1371,(R Z5812 u48 48),Z1371,Z1371⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6714 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3226 u110 110),(R Z7237 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z678,Z4964,Z678,Z678⟩,⟨Z1532,Z6056,Z1532,Z1532⟩,⟨(R u113 Z2534 113),Z6820,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7367,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3765,Z7696,(R u20 Z161 20)⟩,⟨(R u20 Z972 20),(R Z5327 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1854,Z6291,Z1854,Z1854⟩,⟨(R u127 Z2849 127),(R Z6997 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4260 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1286,(R Z5583 u48 48),Z1286,Z1286⟩,⟨Z2043,(R Z6555 u110 110),Z2043,Z2043⟩,⟨Z3080,(R Z7148 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),(R Z4764 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u20 Z1402 20),(R (R Z5863 u48 48) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2302,Z6735,Z2302,Z2302⟩,⟨(R u127 Z3258 127),(R Z7262 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,Z5015,Z718,Z718⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6099,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2570 113),Z6847,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3538,Z7431,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3557,(R Z7440 u110 110),(R u1 Z6 1)⟩,⟨(R Z723 u110 110),(R Z5025 u48 48),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6111,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6855,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z185,Z3826,(R Z7717 u104 104),Z185⟩,⟨(R u20 Z980 20),(R Z5335 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1867 u104 104),Z6312,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2882 u24 24) u54 54),Z7013,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4296 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R Z5614 u120 120),Z1291,Z1291⟩,⟨Z2053,Z6568,Z2053,Z2053⟩,⟨(R Z3095 u44 44),Z7160,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4790 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1410,(R Z5871 u48 48),Z1410,Z1410⟩,⟨Z2338,(R Z6741 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R Z7269 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7567,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z5083 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1756 106),Z6160,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,(R Z6894 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7763 u110 110),(R u65 Z226 65)⟩,⟨Z1065,(R Z5382 u86 86),Z1065,Z1065⟩,⟨Z1911,Z6416,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4374,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5694 u48 48),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6615 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3117 108),(R Z7190 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4879 u48 48),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1479,Z5980,Z1479,Z1479⟩,⟨Z2401,(R Z6761 u82 82),Z2401,Z2401⟩,⟨Z3375,Z7299,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R Z7627 u110 110),(R u65 Z63 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5148,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1798,(R Z6204 u82 82),Z1798,Z1798⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨Z267,(R Z3986 u86 86),(R Z7837 u110 110),Z267⟩,⟨(R Z1153 u24 24),(R Z5439 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1939,Z6472,Z1939,Z1939⟩,⟨Z3002,(R Z7078 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R Z482 u42 42),(R Z4500 u48 48),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1336 u82 82),(R (R Z5783 u48 48) u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2214 u44 44),Z6663,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7221 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4939 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,Z6020,Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z6786 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z7343,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7667 u104 104),(R u65 Z118 65)⟩,⟨(R u20 Z924 20),(R Z5179 u48 48),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1825,Z6256,Z1825,Z1825⟩,⟨(R (R u118 (R Z2802 u86 86) 118) u120 120),(R Z6978 u110 110),(R (R u118 (R Z2802 u86 86) 118) u120 120),(R (R u118 (R Z2802 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4126 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1259,Z5550,Z1259,Z1259⟩,⟨(R Z2025 u104 104),(R Z6520 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),Z7117,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z506,(R Z4696 u48 48),Z506,Z506⟩,⟨Z1382,(R Z5828 u48 48),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6721,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3242 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4971,Z690,Z690⟩,⟨(R u96 Z1542 96),Z6068,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2539 113),Z6829,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3512,(R Z7380 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7450,(R u1 Z18 1)⟩,⟨(R u15 Z734 15),(R Z5033 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),(R (R Z6865 u104 104) u110 110),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3830,(R Z7734 u104 104),(R Z191 u84 84)⟩,⟨(R u20 Z990 20),(R Z5346 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1885,(R Z6323 u104 104),Z1885,Z1885⟩,⟨Z2912,Z7024,Z2912,Z2912⟩⟩,⟨⟨Z366,(R (R Z4304 u86 86) u120 120),Z366,Z366⟩,⟨Z1295,(R Z5622 u120 120),Z1295,Z1295⟩,⟨Z2095,(R Z6576 u104 104),Z2095,Z2095⟩,⟨Z3101,(R Z7175 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z576,Z4817,Z576,Z576⟩,⟨Z1424,Z5906,Z1424,Z1424⟩,⟨(R Z2343 u110 110),Z6747,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3296 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7577,Z35⟩,⟨(R (R u79 Z757 79) u95 95),Z5103,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1770,(R Z6175 u82 82),Z1770,Z1770⟩,⟨Z2664,(R Z6902 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3873,Z7786,(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R Z5388 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,Z6440,Z1920,Z1920⟩,⟨Z2961,(R Z7052 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R Z4406 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,Z5753,Z1314,Z1314⟩,⟨(R u106 Z2171 106),Z6627,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3138 63),(R Z7194 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z605,(R Z4899 u48 48),Z605,Z605⟩,⟨Z1483,Z5992,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6768,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,Z7320,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7640,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5154 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z6212 u82 82),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6929,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z271,Z4050,Z271,Z271⟩,⟨(R u88 Z1159 88),Z5479,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1960 118),Z6484,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u106 Z3007 106),Z7096,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4572,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1340 u82 82),Z5791,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 Z2224 108),(R Z6691 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3199 u54 54),(R Z7228 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4946 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z6032,Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z6806,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,(R Z7349 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7675,(R u65 Z129 65)⟩,⟨Z961,(R Z5189 u48 48),Z961,Z961⟩,⟨Z1834,(R Z6267 u104 104),Z1834,Z1834⟩,⟨Z2806,(R Z6985 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,(R Z5563 u120 120),Z1265,Z1265⟩,⟨Z2031,Z6536,Z2031,Z2031⟩,⟨(R u127 Z3057 127),(R Z7121 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4733,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),(R Z5833 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6725,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3249 127),(R Z7249 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4987 u48 48),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6835 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z7417,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z7465,(R u65 Z22 65)⟩,⟨(R u15 Z739 15),Z5049,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1735,Z6139,Z1735,Z1735⟩,⟨(R u113 Z2622 113),Z6871,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7744 u110 110),(R u1 Z200 1)⟩,⟨Z1023,(R Z5353 u86 86),Z1023,Z1023⟩,⟨Z1894,(R Z6335 u110 110),Z1894,Z1894⟩,⟨(R u49 Z2929 49),Z7035,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4316,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1299,(R (R Z5647 u48 48) u120 120),Z1299,Z1299⟩,⟨(R Z2105 u42 42),Z6591,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3109 108),(R Z7179 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4859,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1433 96),Z5942,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2356,(R Z6752 u82 82),Z2356,Z2356⟩,⟨Z3318,(R Z7282 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7587,(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z5110,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1785,(R Z6188 u82 82),Z1785,Z1785⟩,⟨Z2681,(R Z6908 u82 82),Z2681,Z2681⟩⟩,⟨⟨Z247,Z3879,Z7807,Z247⟩,⟨Z1084,(R (R Z5404 u48 48) u86 86),Z1084,Z1084⟩,⟨Z1925,Z6456,Z1925,Z1925⟩,⟨(R Z2989 u42 42),Z7058,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1320,Z5759,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6639 u104 104) u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7199 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4912,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1494 u95 95),Z6000,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6776,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3418,Z7332,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R Z7645 u104 104),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5159,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R Z6224 u82 82),Z1814,Z1814⟩,⟨(R u113 Z2739 113),(R Z6942 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z277,Z4070,Z277,Z277⟩,⟨Z1174,Z5511,Z1174,Z1174⟩,⟨Z1978,Z6496,Z1978,Z1978⟩,⟨(R u106 Z3011 106),Z7106,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4606 u48 48),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1366,(R Z5803 u48 48),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6707,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u118 Z3214 118),(R Z7232 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z669,Z4952,Z669,Z669⟩,⟨(R u96 Z1527 96),Z6043,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2531 113),Z6817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7355 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3747,Z7688,(R u20 Z158 20)⟩,⟨(R Z966 u84 84),(R (R Z5323 u48 48) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R Z6279 u110 110),Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z6992,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4178 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1282,Z5580,Z1282,Z1282⟩,⟨Z2037,(R Z6544 u104 104),Z2037,Z2037⟩,⟨Z3068,Z7134,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),Z4758,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u108 Z2293 108),(R Z6731 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3254 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R Z4999 u120 120),Z709,Z709⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6088 u110 110),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2551 49),(R Z6841 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3533,Z7424,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z7476,(R u65 Z26 65)⟩,⟨(R u79 Z744 79),(R Z5054 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1751,Z6147,Z1751,Z1751⟩,⟨(R u113 Z2633 113),(R Z6884 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R (R Z7750 u104 104) u110 110),(R u1 Z212 1)⟩,⟨Z1038,(R (R Z5378 u48 48) u86 86),Z1038,Z1038⟩,⟨Z1900,Z6348,Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R Z7042 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4354 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1303,Z5663,Z1303,Z1303⟩,⟨(R u106 Z2113 106),(R Z6603 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3113 108),(R (R Z7184 u82 82) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z593,(R Z4872 u48 48),Z593,Z593⟩,⟨Z1452,Z5960,Z1452,Z1452⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6756 u82 82),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7604,(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z5117,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1789,(R Z6196 u82 82),Z1789,Z1789⟩,⟨(R (R Z2696 u84 84) u120 120),(R (R Z6913 u82 82) u110 110),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z261,Z3885,(R Z7822 u104 104),Z261⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5414 u48 48) u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1931,Z6464,Z1931,Z1931⟩,⟨(R u106 Z2994 106),Z7069,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z455,(R Z4458 u120 120),Z455,Z455⟩,⟨Z1327,Z5774,Z1327,Z1327⟩,⟨Z2203,(R Z6651 u104 104),Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R Z7217 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4919,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),Z6008,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z6782,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7336 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7657,(R u1 Z104 1)⟩,⟨(R u20 Z879 20),Z5163,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨(R u118 Z2787 118),Z6972,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨Z288,(R Z4107 u48 48),Z288,Z288⟩,⟨Z1235,Z5545,Z1235,Z1235⟩,⟨Z2015,Z6504,Z2015,Z2015⟩,⟨(R u63 Z3024 63),Z7110,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z502,Z4676,Z502,Z502⟩,⟨Z1375,(R Z5813 u48 48),Z1375,Z1375⟩,⟨(R u108 Z2273 108),Z6715,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3233 63),(R Z7238 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,Z4966,Z682,Z682⟩,⟨Z1533,Z6060,Z1533,Z1533⟩,⟨(R u113 Z2535 113),(R Z6822 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7370 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,Z3771,(R Z7698 u104 104),Z172⟩,⟨(R u20 Z973 20),(R Z5330 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z1858 108),Z6292,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2850 127),Z6998,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4262 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R Z5585 u120 120),Z1287,Z1287⟩,⟨Z2046,(R Z6556 u110 110),Z2046,Z2046⟩,⟨Z3082,Z7151,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R Z4765 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1403 20),(R Z5864 u48 48),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2303,Z6736,Z2303,Z2303⟩,⟨(R u127 Z3260 127),(R Z7264 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z5017 u48 48),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1659,Z6100,Z1659,Z1659⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6848,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3539,Z7433,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z7441,(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R Z5026 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6112,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6856 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3827,(R Z7727 u110 110),(R Z188 u84 84)⟩,⟨(R u20 Z984 20),(R (R Z5336 u48 48) u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1871,Z6315,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7018 u104 104) u110 110),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4298 u48 48) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,Z5617,Z1292,Z1292⟩,⟨(R Z2055 u48 48),Z6571,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3096 u44 44),(R Z7167 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,(R (R Z4795 u48 48) u86 86),Z562,Z562⟩,⟨(R u20 Z1414 20),(R Z5872 u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2339,Z6742,Z2339,Z2339⟩,⟨(R u127 Z3291 127),(R Z7271 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7570,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R (R Z5084 u48 48) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),Z6167,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,Z6898,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3864,Z7767,(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5384 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1913,Z6428,Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R Z7047 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4383,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z5703 u48 48),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6616 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3119,(R Z7191 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z602,(R Z4890 u48 48),Z602,Z602⟩,⟨Z1480,Z5984,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6763 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z7631,(R u65 Z65 65)⟩,⟨Z811,Z5151,Z811,Z811⟩,⟨Z1799,(R (R Z6207 u82 82) u104 104),Z1799,Z1799⟩,⟨(R u49 Z2712 49),Z6921,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z268,Z3996,Z7841,Z268⟩,⟨(R Z1154 u24 24),Z5464,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1942,(R Z6479 u110 110),Z1942,Z1942⟩,⟨(R u106 Z3003 106),Z7079,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4502 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1337,(R Z5784 u48 48),Z1337,Z1337⟩,⟨(R u108 Z2217 108),Z6664,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3183,(R Z7224 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),(R Z4942 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z6025,Z1509,Z1509⟩,⟨(R u49 Z2524 49),(R Z6789 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7344,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R (R Z7669 u104 104) u110 110),(R u65 Z126 65)⟩,⟨(R u20 Z927 20),(R Z5183 u48 48),(R u20 Z927 20),(R u20 Z927 20)⟩,⟨Z1828,Z6259,Z1828,Z1828⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u120 120),Z6979,(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R u118 (R Z2803 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z298 u86 86),Z4134,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1260,Z5551,Z1260,Z1260⟩,⟨(R Z2027 u104 104),Z6523,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),Z7118,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R (R Z4710 u48 48) u120 120),Z512,Z512⟩,⟨Z1383,(R Z5829 u120 120),Z1383,Z1383⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6722,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3244 63),(R Z7245 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,(R Z4975 u48 48),Z691,Z691⟩,⟨Z1545,Z6071,Z1545,Z1545⟩,⟨(R u113 Z2540 113),Z6830,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3515,(R Z7392 u110 110),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7452,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z5034,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z6131,Z1712,Z1712⟩,⟨(R u49 Z2608 49),(R Z6866 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3831,Z7738,(R Z192 u84 84)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5348 u48 48) u86 86),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1887,(R Z6324 u104 104),Z1887,Z1887⟩,⟨(R u49 Z2920 49),Z7026,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4306 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1296,(R Z5628 u48 48),Z1296,Z1296⟩,⟨Z2096,Z6580,Z2096,Z2096⟩,⟨(R u108 Z3105 108),(R Z7176 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z579,Z4818,Z579,Z579⟩,⟨(R u96 Z1426 96),Z5914,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2344 u110 110),(R Z6748 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7277 u82 82) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7578,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z5105,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1773,(R Z6176 u82 82),Z1773,Z1773⟩,⟨(R u20 Z2665 20),(R Z6905 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,Z7795,(R u65 Z238 65)⟩,⟨Z1075,(R (R Z5393 u48 48) u86 86),Z1075,Z1075⟩,⟨Z1922,Z6448,Z1922,Z1922⟩,⟨Z2965,Z7055,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4408 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5755,Z1315,Z1315⟩,⟨(R u106 Z2172 106),Z6628,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3140 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4900 u48 48),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1490,Z5995,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6772 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z7321,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3689,Z7642,(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5155,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R (R Z6219 u82 82) u110 110),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6936,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z272,(R Z4058 u86 86),Z272,Z272⟩,⟨(R u88 Z1161 88),(R Z5495 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1969 118),Z6491,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u106 Z3008 106),Z7098,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z491,(R Z4574 u48 48),Z491,Z491⟩,⟨Z1341,(R Z5792 u48 48),Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R Z6692 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3201 u54 54),(R Z7229 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4948 u48 48) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z6035 u82 82),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z7350,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R Z7682 u110 110),(R u65 Z130 65)⟩,⟨Z962,(R Z5190 u120 120),Z962,Z962⟩,⟨Z1837,(R Z6268 u104 104),Z1837,Z1837⟩,⟨(R u63 Z2814 63),(R Z6988 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4169,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,Z5565,Z1268,Z1268⟩,⟨Z2033,Z6539,Z2033,Z2033⟩,⟨(R u127 Z3061 127),Z7125,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4735 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),(R Z5834 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2285 108),(R Z6727 u110 110),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3250 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R Z4988 u120 120),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6079,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6836,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R Z7419 u110 110),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7467,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),(R (R Z5051 u48 48) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u42 42),Z6140,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2623 113),(R Z6878 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,Z7745,(R u1 Z201 1)⟩,⟨Z1025,(R (R Z5359 u48 48) u86 86),Z1025,Z1025⟩,⟨Z1896,(R Z6336 u110 110),Z1896,Z1896⟩,⟨(R u49 Z2930 49),(R Z7038 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4320,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1300,(R Z5648 u48 48),Z1300,Z1300⟩,⟨(R Z2107 u42 42),Z6592,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3110,(R Z7180 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z589 u44 44),Z4863,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1439 96),Z5955,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2357,(R Z6753 u82 82),Z2357,Z2357⟩,⟨Z3320,(R (R Z7287 u82 82) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7590 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z5111 u48 48),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,(R Z6189 u82 82),Z1786,Z1786⟩,⟨Z2687,(R Z6909 u82 82),Z2687,Z2687⟩⟩,⟨⟨Z250,Z3880,Z7816,Z250⟩,⟨Z1093,(R (R Z5408 u48 48) u86 86),Z1093,Z1093⟩,⟨Z1926,Z6459,Z1926,Z1926⟩,⟨(R Z2990 u42 42),(R Z7061 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1321,Z5762,Z1321,Z1321⟩,⟨(R u106 Z2182 106),(R (R Z6640 u104 104) u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3154 127),(R Z7201 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4916,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1495 u95 95),(R Z6003 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),Z6778,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7333,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R Z7648 u110 110),(R u1 Z100 1)⟩,⟨(R u20 Z875 20),Z5160,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1815,(R Z6231 u82 82),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6943,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z282,Z4074,Z282,Z282⟩,⟨(R Z1181 u95 95),(R Z5529 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1984,Z6499,Z1984,Z1984⟩,⟨Z3013,Z7107,Z3013,Z3013⟩⟩,⟨⟨Z499,Z4632,Z499,Z499⟩,⟨Z1369,(R Z5807 u48 48),Z1369,Z1369⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6708,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u118 Z3218 118),(R (R Z7234 u82 82) u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z671,(R Z4962 u48 48),Z671,Z671⟩,⟨(R u96 Z1529 96),Z6044,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2532 113),Z6818,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3756,(R Z7690 u104 104),Z159⟩,⟨(R Z967 u84 84),(R (R Z5324 u86 86) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1852 108),(R Z6280 u110 110),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2846 127),Z6993,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4182,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1283,(R (R Z5581 u48 48) u120 120),Z1283,Z1283⟩,⟨Z2040,Z6547,Z2040,Z2040⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),Z4759,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u20 Z1396 20),(R (R Z5857 u48 48) u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z7259 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,Z5000,Z711,Z711⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6091,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6844 u110 110),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3534,Z7426,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7478,(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z5056,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),Z6148,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2634 113),Z6889,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R Z7751 u104 104),(R u1 Z213 1)⟩,⟨Z1044,(R (R Z5379 u86 86) u120 120),Z1044,Z1044⟩,⟨Z1901,Z6404,Z1901,Z1901⟩,⟨(R u113 Z2946 113),(R Z7043 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4356 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1304,(R Z5668 u48 48),Z1304,Z1304⟩,⟨(R u106 Z2115 106),(R Z6604 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3114 108),(R Z7185 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z594,(R Z4873 u120 120),Z594,Z594⟩,⟨Z1470,(R Z5964 u82 82),Z1470,Z1470⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6757 u82 82) u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3326,Z7295,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7611,(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5125,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1791,(R Z6199 u82 82),Z1791,Z1791⟩,⟨(R Z2697 u84 84),(R Z6914 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z262,Z3886,(R (R Z7827 u104 104) u110 110),Z262⟩,⟨Z1129,(R (R Z5415 u86 86) u120 120),Z1129,Z1129⟩,⟨Z1933,(R Z6467 u104 104),Z1933,Z1933⟩,⟨(R u106 Z2997 106),Z7070,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨Z1330,(R Z5775 u48 48),Z1330,Z1330⟩,⟨Z2204,(R Z6652 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3165 127),(R Z7218 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4920,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z6015 u110 110),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6783,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3436,(R Z7339 u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R Z7660 u104 104),(R u65 Z115 65)⟩,⟨Z889,Z5167,Z889,Z889⟩,⟨Z1821,Z6248,Z1821,Z1821⟩,⟨(R u118 Z2796 118),Z6974,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z291,(R Z4108 u48 48),Z291,Z291⟩,⟨Z1236,Z5546,Z1236,Z1236⟩,⟨Z2016,(R Z6507 u104 104),Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R Z7111 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4678 u48 48),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1376,(R Z5814 u120 120),Z1376,Z1376⟩,⟨(R u108 Z2274 108),Z6716,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3234 63),(R Z7239 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z684,Z4967,Z684,Z684⟩,⟨Z1536,Z6063,Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6825 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7374,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3773,Z7702,Z174⟩,⟨(R u20 Z974 20),(R Z5331 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z1859 108),Z6304,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2852 127),Z7006,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4266 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,(R Z5594 u48 48),Z1288,Z1288⟩,⟨Z2049,Z6559,Z2049,Z2049⟩,⟨Z3086,(R (R Z7154 u104 104) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4766,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z5865 u48 48),Z1404,Z1404⟩,⟨Z2312,Z6737,Z2312,Z2312⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7265 u82 82) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z5018 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6849 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3540,Z7434,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33686 ok33686)
