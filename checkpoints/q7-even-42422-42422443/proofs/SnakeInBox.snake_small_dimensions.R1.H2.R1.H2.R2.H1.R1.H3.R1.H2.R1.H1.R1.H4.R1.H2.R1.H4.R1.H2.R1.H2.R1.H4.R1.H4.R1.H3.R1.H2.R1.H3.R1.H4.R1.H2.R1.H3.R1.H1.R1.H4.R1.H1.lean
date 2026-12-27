import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s26241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 9150449837458353291292) (lf 10805813401) (lf 10805813401)) (node (lf 1941707) (lf 134155384815652) (lf 1941707) (lf 1941707)) (node (lf 16175177961) (lf 91263491948580) (lf 16175177961) (lf 16175177961))) (node (node (lf 110511187370119) (lf 864791194952532022) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 927851479636181044) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241820693) (lf 891820491177246788) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477940) (lf 9003074048749571244070) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 819734300642934800) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9298276011418640646208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 7305676339897124077576) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 1044942872669356092) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 7084369463003828371480) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1004393985764278284) (lf 680003) (lf 680003)) (node (lf 13282196226605860028488) (lf 882782497342455820) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 8855419025868775440412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 1044940128051331110) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 882803388063301668) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 1135012670153392192) (lf 13624270987) (lf 13624270987)) (node (lf 131954281660560) (lf 1080981565829988404) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 1062972120894373958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 8707746001783609655338) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 9150449830861283524624) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 981897974504915022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1098953083654209544) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8707809066472044118084) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 7896071238244798824472) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 1044957718492545036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 9003001976861882023948) (lf 16846266603) (lf 16846266603)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 864780748853870616) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 7600959373956556062766) (lf 15637733513) (lf 15637733513)) (node (lf 16174932113) (lf 882810542271004722) (lf 16174932113) (lf 16174932113)) (node (lf 112434676543674628493180980) (lf 120952453562404) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 702640716170477700) (lf 131952334995540) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286643) (lf 1080963973643927606) (lf 33538930286643) (lf 33538930286643)) (node (lf 598041) (lf 1099000919389798492) (lf 598041) (lf 598041)) (node (lf 141304224719069) (lf 945853783786094642) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 9150666003643397701648) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 9150666042126304673878) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 747674506507878412) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 990879889489084564) (lf 1134990677303263256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259986953) (lf 1004418175557320724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 765693304540315668) (lf 16175177963) (lf 16175177963)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 1134996726765027356) (lf 13355835527) (lf 13355835527)) (node (lf 4093992997) (lf 900819985864507444) (lf 4093992997) (lf 4093992997)) (node (lf 981902380672499858) (lf 129757338239032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1098999263142838308) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 7895891089861657165840) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 900825484228100160) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 666607515668217864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 990899676335603768) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 7379481339386699038744) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 860285394489851912) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 765688906225369100) (lf 16040927463) (lf 16040927463)) (lf 3309863)) (node (node (lf 1564827) (lf 819740897712701468) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 14965768228) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791)) (lf 3309923)))) (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 12953329817) (lf 8043681221830785957916) (lf 12953329817) (lf 12953329817)) (node (lf 1810629) (lf 105014500982822) (lf 1810629) (lf 1810629)) (node (lf 17248952553) (lf 801734195516096548) (lf 17248952553) (lf 17248952553))) (node (node (lf 110511187370117) (lf 927843788759089210) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452175) (lf 1080973869248479284) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 1004418178778546244) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 891806189405798442) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 927820693310439440) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 1080973869248577608) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 1098987168514752572) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 7896026202248525037592) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 122604942196748) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 1062926485121630220) (lf 15638257865) (lf 15638257865)) (lf 3408193))) (node (node (node (lf 872488965) (lf 783715955024183312) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 9298239962830412316700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1504262753983447054) (lf 860285396771553322) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315699) (lf 107756703383588) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 109964249694280) (lf 1155085) (lf 1155085)) (node (lf 32439150206995) (lf 1117024657037197364) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798001593970114710) (lf 1062960575552520266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 8707854088174666743850) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980840614172431630340) (lf 8043681215233716191248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998078634) (lf 981902372551442516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 8560181037701221892104) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8707908145663846449220) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 7600959361861928157208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 860278798225293332) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 765693303332306964) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 9298059828740921819182) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 1044957721042681906) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 891820483057057828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1117010368419266646) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834789) (lf 9298122883533751631926) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1099005867393450088) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 1098976173398392882) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893319) (lf 6715317487938654404632) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 9298276025712291807322) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 76969840771084) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 270363) (lf 8855419023669752184856) (lf 270363) (lf 270363)) (node (lf 7047028745) (lf 1062972117538930708) (lf 7047028745) (lf 7047028745)) (node (lf 16980484325) (lf 81367887446036) (lf 16980484325) (lf 16980484325)) (lf 3211609))) (node (node (node (lf 7305658333200028598407) (lf 900815593925050414) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 864793387331960884) (lf 7315365931) (lf 7315365931)) (node (lf 6241820755) (lf 122608700391484) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 765703200144965670) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 9297843639466133225488) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 801715503818375176) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 1044943972181000248) (lf 2056383) (lf 2056383))) (node (node (lf 84122774184073) (lf 9150368770466037219352) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564847) (lf 1004410478170505224) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 8117333081340843999244) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 1826967) (lf 85767544537116) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 122608834625572) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 9002893894868871446548) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 963856087936303132) (lf 303139) (lf 303139)) (node (lf 1810573) (lf 1004410480183771174) (lf 1810573) (lf 1810573)) (node (lf 7852679251) (lf 891806189405683748) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490135177) (lf 1080966176089964602) (lf 13490135177) (lf 13490135177)) (node (lf 96218744414351) (lf 963883575726948404) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1098986074036666436) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 891806189405831210) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 7084369458605781860368) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 8855401035659521736776) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 1062924286098341896) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 1062970465587003452) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 7084387477402337886232) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 891817738975625228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 8560172032700990390284) (lf 15638241481) (lf 15638241481)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 95663149187118) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 891817740988891178) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 120952453529636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887580933094851559428) (lf 981897979403911246) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 864791189650931766) (lf 133603213631667) (lf 133603213631667)) (node (lf 712729) (lf 1004423677276291154) (lf 712729) (lf 712729)) (node (lf 114852675792889672658419772) (lf 882803388063350834) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86321931657349) (lf 981863889644453904) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026805) (lf 1080983764853276756) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 9003074032256896827400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 8707854105766852788298) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 9150485864056349065240) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 122605479067668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 882786895388770324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 1134996726496591896) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 1080959575597416494) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026183699) (lf 122608700391480) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554908754148) (lf 1044942872669356068) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956875) (lf 1135043456478969976) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 864793388674187322) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 630578718380752904) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 111055640952888) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 7895909108658213191704) (lf 14429642899) (lf 14429642899)) (node (lf 4094074909) (lf 127558314950719) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 990868890009763852) (lf 15906676933) (lf 15906676933)) (lf 3522847)) (node (node (lf 10551816850932691550222) (lf 9298275989428408090648) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15638012103) (lf 122606686879780) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 1098959680723943444) (lf 7584211047) (lf 7584211047)) (lf 3375457))) (node (node (node (lf 9739988966106397196292) (lf 102265520603188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315169293) (lf 1135009369000722484) (lf 7315169293) (lf 7315169293)) (node (lf 51132995625029) (lf 122609640030268) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131113) (lf 91263492096038) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520417976457) (lf 7379400270195359711248) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 963875879145603136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 891787497707962376) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 1062964968028782648) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87971199107220) (lf 900803493190074392) (lf 87971199107220) (lf 87971199107220)) (node (lf 96718788228421268288241696) (lf 1004418174752014344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 9002812825677532119052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 4362346525) (lf 7084369465202851627036) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 120959097602084) (lf 15772278987) (lf 15772278987)) (node (lf 1657386792662171752) (lf 8707809040083765051412) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 1134992876326518812) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 945860936248999974) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 1044928579017981988) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 105564055699520) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 119852807913524) (lf 1974447) (lf 1974447)) (node (lf 65426781003847) (lf 990900782491205702) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 1044928579018129450) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 7379535378184181071888) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242404376) (lf 9150666034429723279432) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1990885) (lf 945830694041911304) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1099008059235991612) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521685) (lf 9297996766251510611992) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026930679425286276) (lf 1004418175020449804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 8707754992490189996044) (lf 7315742795) (lf 7315742795)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 981874338628845584) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 837765193840148526) (lf 15503515783) (lf 15503515783)) (node (lf 1695945) (lf 1062972119015325738) (lf 1695945) (lf 1695945)) (node (lf 112434676557187077582389332) (lf 107756703416356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720901) (lf 117653516222499) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 900819986669961270) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696345) (lf 1099000918718709842) (lf 696345) (lf 696345)) (node (lf 114852675792886373586534460) (lf 1044932977064607794) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83572884127876) (lf 8855401004873196158992) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124085) (lf 1135039055815114836) (lf 4094124085) (lf 4094124085)) (node (lf 7047258181) (lf 666609714691473420) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 9003056064037875679324) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 963853888913047576) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259987013) (lf 1004410478975811604) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 1098959680723779604) (lf 8389533805) (lf 8389533805)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 864780749122306076) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 9298239972726016966702) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 122610311200824) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1062958370958917668) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 7084234350616960499728) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 9298059835337991585850) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 8559919828922833928200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 129749620326456) (lf 2105595) (lf 2105595))) (node (node (lf 7896026202252887867526) (lf 9297861658262689251352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 122604673597448) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 6272640659568023879692) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 1564833) (lf 8043564128240474112028) (lf 1564833) (lf 1564833)) (node (lf 13490495625) (lf 122607492284452) (lf 13490495625) (lf 13490495625)) (node (lf 7449731119) (lf 1044916484390223892) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 9740205143287027277828) (lf 136350381572148) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 963875879145439284) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 129755190755388) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 891803990382575654) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187981) (lf 783705505637187600) (lf 1187981) (lf 1187981)) (node (lf 855784546461073558) (lf 1135012667535818816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766813) (lf 747672308961034248) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 1098999263142838328) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 981868287690702872) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 1062954524547579912) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642313) (lf 945832893065134092) (lf 66528037642313) (lf 66528037642313)) (lf 3309881)) (node (node (lf 270361) (lf 9297996768450533867548) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 129749620351012) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 9003056024455457079316) (lf 132507192107241) (lf 132507192107241)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9298023790048298139676) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 1004396186532397094) (lf 1663117) (lf 1663117)) (node (lf 16175177961) (lf 882796790993436708) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490004103) (lf 1135007172595253302) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 109956800512052) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433477) (lf 1004411581708681284) (lf 7852433477) (lf 7852433477)) (node (lf 136905708437736) (lf 801734196187250730) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5570207763) (lf 837748699420852240) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 927851480038883400) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 1062957271447273532) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 7379517368183718068248) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 891789696731414540) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 1335443) (lf 89620667195420) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1044957720237375526) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 990889780730806308) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 927851485340483656) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1117010363385823284) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1099000917913403462) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 9002893906963499352106) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 9298023783451228373008) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 1080977167783460942) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 7305793433487435923464) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 9002956971651933814852) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 8855301930079440338968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 1062954524816015372) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 927831143637172248) (lf 10000375941) (lf 10000375941)) (node (lf 1908873) (lf 900815588623450158) (lf 1908873) (lf 1908873)) (node (lf 1974473) (lf 1004410480989077554) (lf 1974473) (lf 1974473)) (node (lf 112434676557187076642734132) (lf 127550328635428) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1171471) (lf 136352529055828) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1116992771199762486) (lf 31339638579237) (lf 31339638579237)) (node (lf 991257) (lf 1062977068226936936) (lf 991257) (lf 991257)) (node (lf 139104664527069) (lf 990889780730888242) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838659603) (lf 9298275985030361579536) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 9298239994716249522262) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 765688905285795852) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 990879889489084556) (lf 8855401009271242670104) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047028805) (lf 1004423673115541524) (lf 7047028805) (lf 7047028805)) (node (lf 16980484331) (lf 8707628896098669903892) (lf 16980484331) (lf 16980484331)) (lf 3227987))) (node (node (node (lf 11208417415) (lf 95668450787374) (lf 11208417415) (lf 11208417415)) (node (lf 2885984269) (lf 100061195714612) (lf 2885984269) (lf 2885984269)) (node (lf 1089988771729391762) (lf 134153237332024) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 1062977062656868388) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 8043465042451602014224) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 7896107289032050409536) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 8707529810309797806088) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 1044942872669356088) (lf 2056439) (lf 2056439))) (node (node (lf 1677893641) (lf 7600842268271616311320) (lf 1677893641) (lf 1677893641)) (node (lf 1581247) (lf 105012487716872) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 765688906493804556) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 1826971) (lf 837755296490618908) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 107764957872164) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 8117450179329202356244) (lf 16040911055) (lf 16040911055)) (lf 3178857)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 8855337961075482624028) (lf 12953329809) (lf 12953329809)) (node (lf 1941701) (lf 122606687027238) (lf 1941701) (lf 1941701)) (node (lf 1974505) (lf 93462246801444) (lf 1974505) (lf 1974505))) (node (node (lf 13490004101) (lf 102265520816186) (lf 13490004101) (lf 13490004101)) (node (lf 16040452267) (lf 1117002666804314164) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 1004423676336767044) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 1062942977796014122) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 79170474770448) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1117002666804412488) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 74770817679368) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 1062960569982206012) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 8855256894083166552088) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 105012756185100) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1098955282677465100) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 89619861766160) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 9298275991627431346204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 105014769418282) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 108856349229092) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957195) (lf 963880284506996808) (lf 1140957195) (lf 1140957195)) (node (lf 63225878470707) (lf 1135039055815114804) (lf 63225878470707) (lf 63225878470707)) (node (lf 712789) (lf 1062972121162809418) (lf 712789) (lf 712789)) (node (lf 68727329235005) (lf 9003001993354556440618) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83418980840616371454885892) (lf 9150485859658302554128) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 1080981565829988436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 8707754990291166740488) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 9003074065242245660740) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 900803493995544600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 860280997248581652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 801722100888141844) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 1080953530968047640) (lf 1006706695) (lf 1006706695)) (node (lf 58827831894059) (lf 927837186387722286) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834460741651) (lf 1062954527366152242) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982863588) (lf 909834881834975268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 1080983768276009050) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 9150666024534118629430) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 5460866824533992112136) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 9003074055346641010738) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282175639) (lf 7084252369413516525592) (lf 12282175639) (lf 12282175639)) (node (lf 4362575901) (lf 9298276037806919712880) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 882782497342259212) (lf 16443580645) (lf 16443580645)) (lf 3408159)) (node (node (lf 270351) (lf 9298140881439586730008) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 1098983322371915796) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 882786895388934164) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139))) (node (node (node (lf 1122313) (lf 95668451049518) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 900822184887795764) (lf 7315218445) (lf 7315218445)) (node (lf 5704933445) (lf 122608834625596) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 8707628905994274553894) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971768328) (lf 6420169578360718196752) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 9298059838636526469184) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 74770549080072) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1062958370958917688) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 9297942723055982067736) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 891817738707189768) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 8560054939110678544396) (lf 16577781959) (lf 16577781959)) (lf 3408175)) (node (node (lf 8191210140627507527822) (lf 1080949679992504348) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 122609103093796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 8560181044298291658772) (lf 1974385) (lf 1974385)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 981870486714220572) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 891817740720455718) (lf 1941645) (lf 1941645)) (node (lf 7852679219) (lf 909820588183601188) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379382255801213173892) (lf 1135009371618508858) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 1117005965339246644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 1099000917779185732) (lf 5839151175) (lf 5839151175)) (node (lf 16980599019) (lf 909820588183748650) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 819734302656217104) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9150548940839411433544) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 1098953083654176776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281792) (lf 1098999263142838332) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698373275) (lf 7379535382582227583000) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1004411577950584844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081641) (lf 8707745985290935238668) (lf 16712081641) (lf 16712081641)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 900809545336029200) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1116988373152989230) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 990896932791222314) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 127550328602660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 1080977171206242382) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 8855301946572114755638) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885273) (lf 1044957723190165586) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 891810587452309554) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 702645114753925252) (lf 1080943082922999824) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362575931) (lf 1117012562409111636) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 666609713080860684) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 9003002015344788996178) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 9298059816646293913624) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 105013293056020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 945837291111481364) (lf 1941613) (lf 1941613)) (lf 3260747))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 129204361715851) (lf 1116988373153251374) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 122608834625592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105316) (lf 1062957271447273508) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956871) (lf 5756068777307456864272) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 9298023806540972556346) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 630578718649188360) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 115454224334904) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 8043483061248158040088) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 860264503768612872) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1044912086343516172) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 1319067) (lf 783712100559470620) (lf 1319067) (lf 1319067)) (node (lf 13490512009) (lf 105014769303588) (lf 13490512009) (lf 13490512009)) (node (lf 7584211023) (lf 882786895388966932) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 105564055535668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365901) (lf 900825483422728244) (lf 7315365901) (lf 7315365901)) (node (lf 64327672045651) (lf 120959097602108) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 1062940778772758566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 702640712344371216) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 981890277923520576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043740) (lf 1044909887320260616) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 1098993765584617528) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122707067016) (lf 927825091356950552) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806492703664705601568) (lf 1004423672310235144) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 76969840934924) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 270365) (lf 9150404801462079504412) (lf 270365) (lf 270365)) (node (lf 13893197963) (lf 122610311200804) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200723052) (lf 9002956945263654748180) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 8043744272225569259548) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 1004418176765280294) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 1062942977795899428) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 981890282822516800) (lf 10403029131) (lf 10403029131)) (node (lf 1581201) (lf 131948912214068) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 1004423676470984774) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315707) (lf 1062942977796046890) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 9150422809263519252496) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 9298239987019668127816) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 990866690986704904) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 7379562404179991855128) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 990896930777956364) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 9002956940865608237068) (lf 8255266891) (lf 8255266891)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 1080953530431176720) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150422825756193669166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974479) (lf 122607492333618) (lf 1974479) (lf 1974479)) (node (lf 112434676557187077582389300) (lf 108856349261860) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940485) (lf 117658683621460) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 8855337975369133785142) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120868937) (lf 1044957723861254236) (lf 8120868937) (lf 8120868937)) (node (lf 139105067245805) (lf 1098976173398360114) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85771907383428) (lf 9150548910053085855760) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 1135043453861691476) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 7231790286609372577804) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 9003074085033454960744) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 981868287690965016) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 891817739512496148) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 747678906030800916) (lf 8389501029) (lf 8389501029)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 927831143905607708) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 9298276001523035996206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953375891) (lf 127556167467064) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 1062960569982205988) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 7379382255796850196496) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 1080966172667183162) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 8707493781512778776584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 134148203708472) (lf 2105591) (lf 2105591))) (node (node (lf 1253401) (lf 783709901536215064) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 860278797419986952) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 747674507984289804) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 1826977) (lf 8855220867485170778140) (lf 1826977) (lf 1826977)) (node (lf 128106595131529) (lf 12818251812) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 1062930883168141332) (lf 16175194347) (lf 16175194347)) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 136352529055796) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 1080969471201902644) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 129757338239036) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 945847186716327974) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187977) (lf 7895990169053459496976) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161190) (lf 9150548936441364922432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 765686707202113544) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 1099008059235991608) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 1080947480969248792) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 860268902083624972) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 1044912086343680012) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326265)) (node (node (lf 4362346513) (lf 7379562406379015110684) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 129755190755364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 9003074038853966594068) (lf 16175194349) (lf 16175194349)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 900805693018800156) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 860285396503117862) (lf 13624713357) (lf 13624713357)) (node (lf 17248952557) (lf 1062940778772611108) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731907717) (lf 864793393975787578) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 963880277192015924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704818709) (lf 1004413780731969604) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477928) (lf 93462515351594) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3422773267) (lf 864770297587728400) (lf 3422773267) (lf 3422773267)) (node (lf 31339772813337) (lf 963880277192114248) (lf 31339772813337) (lf 31339772813337)) (node (lf 193522637176864) (lf 8707628889501600137224) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056833) (lf 1098986069003108412) (lf 1056833) (lf 1056833))) (node (node (lf 10537361547) (lf 7600878297068635340824) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 860285394758287372) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 990868890009960460) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 113260637044803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9298140883638609985564) (lf 30239724199943) (lf 30239724199943)) (node (lf 1504245711217672206) (lf 1098983323579875366) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880243) (lf 1098976173398310948) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 109956800512035) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1117012562409111604) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 1004418179181199434) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889492573) (lf 8560181056392919564330) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801155093) (lf 900799095949033488) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 1117005965339295822) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 8560172030501967134728) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8707854102468317904964) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 9150449835259330035736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 105013292859412) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 9003056020057410568204) (lf 15906726059) (lf 15906726059)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 107212584943640) (lf 13221601413) (lf 13221601413)) (node (lf 15570616456) (lf 7896107279136445759534) (lf 15570616456) (lf 15570616456)) (node (lf 1646737) (lf 909832140035276850) (lf 1646737) (lf 1646737)) (node (lf 139104933028083) (lf 129749620326436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 1080981569252753494) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579221) (lf 8855401025763917086774) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120770585) (lf 1062977070374420584) (lf 8120770585) (lf 8120770585)) (node (lf 9445872513900345131228) (lf 1044932977064640562) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838921751) (lf 6420169582758764707864) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 9298276023513268551766) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 801717702841630732) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 9150548914451132366872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899512329) (lf 1044957719029415956) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 801722101559345172) (lf 16175177957) (lf 16175177957)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 819750800632234030) (lf 13355901063) (lf 13355901063)) (node (lf 7315218469) (lf 1080963973643681844) (lf 7315218469) (lf 7315218469)) (node (lf 1089990970752647314) (lf 134155384815672) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 1099005860212703268) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224988445433233416) (lf 8855121781696298680336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 8043681241621995257920) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869909) (lf 9002677715489687502856) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 1062957271447273528) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 783709903683698712) (lf 3825410069) (lf 3825410069)) (node (lf 1564859) (lf 122604673761288) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 7231889365801174908940) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 1237135) (lf 864776894657495068) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 122608700391460) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 8560172037099036901396) (lf 16040911023) (lf 16040911023)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 864779649611399312) (lf 9150485866255372320796) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1613965) (lf 122606687060006) (lf 1613965) (lf 1613965)) (node (lf 2105585) (lf 93462515236900) (lf 2105585) (lf 2105585))) (node (node (lf 10268844169) (lf 963872585778118714) (lf 10268844169) (lf 10268844169)) (node (lf 11745419407) (lf 1135017065582231604) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 1044957722250641476) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 1098971775351849002) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 1116971880478572560) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1135017065582329928) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 882780298319167496) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 1062964968028782652) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 9150404799263056248856) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910847266882) (lf 882810539720867852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835899593) (lf 7305793435686459179020) (lf 136904835899593) (lf 136904835899593)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 819750793317351470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714443) (lf 105014769451050) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 111055640920100) (lf 2007157) (lf 2007157))) (node (node (lf 1140957189) (lf 1117002666804314147) (lf 1140957189) (lf 1140957189)) (node (lf 92487031301390908245950482) (lf 1135043453861691444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 712777) (lf 1099000918181838922) (lf 712777) (lf 712777)) (node (lf 68726792364093) (lf 8707908131370195288106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840616371656237060) (lf 9298059812248247402512) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372998013082) (lf 1117010363385823316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 8707854069482969071624) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 8707854103567829532742) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 7896107267041817853976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 860285395295158292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 81367618846740) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 1543577607) (lf 1116982327987077144) (lf 1543577607) (lf 1543577607)) (node (lf 90068884532267569981440010) (lf 963865983540953134) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026200147) (lf 12818284600) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105330) (lf 945863679390810148) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154239495) (lf 1135026963804553306) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299827) (lf 9298276005921082507318) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978123) (lf 630578717038575624) (lf 67626206978123) (lf 67626206978123)) (node (lf 1139548161054703836) (lf 107756703416376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429659287) (lf 7379400274593406222360) (lf 14429659287) (lf 14429659287)) (node (lf 8389140541) (lf 122606687084582) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 891789696731217932) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 221199) (lf 9150666008041444212760) (lf 221199) (lf 221199)) (node (lf 128106595147973) (lf 1099000914557960212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 945837291111645204) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 40133315338245) (lf 963865988708352046) (lf 40133315338245) (lf 40133315338245)) (node (lf 4093943821) (lf 102260219002932) (lf 4093943821) (lf 4093943821)) (node (lf 7852433491) (lf 122609103093820) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 801731996895559718) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 702640710196887568) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 927847081992372288) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 74770817515528) (lf 8389369941) (lf 8389369941)) (node (lf 2023647) (lf 1098987168514752568) (lf 2023647) (lf 2023647))) (node (node (lf 720660063086346376) (lf 819738698689445912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806208975238779568160) (lf 1004411577682149384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 1318945) (lf 1116978477548339228) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 115461539381284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 8707754996888236507156) (lf 70926084186217) (lf 70926084186217)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 1080949679992766492) (lf 352291) (lf 352291)) (node (lf 15906611397) (lf 1004411579695415334) (lf 15906611397) (lf 15906611397)) (node (lf 7986896979) (lf 945849385739436068) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 900825489529700416) (lf 5033271307) (lf 5033271307)) (node (lf 1581231) (lf 1135020364117164084) (lf 1581231) (lf 1581231)) (node (lf 7986667603) (lf 1004413780866187334) (lf 7986667603) (lf 7986667603)) (node (lf 16980599003) (lf 945849385739583530) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 7896026197850478526480) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9298122893429356281928) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 882780298319200264) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1062977062656868412) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 837753099212242968) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 1004413776973873164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016073) (lf 9002893890470824935436) (lf 16712016073) (lf 16712016073)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 927831143100301328) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 1135002771930906670) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 1044940128319766570) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 129749620293668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940491) (lf 1117005968225271886) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 9150449851752004452406) (lf 133603213598867) (lf 133603213598867)) (node (lf 696393) (lf 1062964973599031378) (lf 696393) (lf 696393)) (node (lf 114852675792889672121417788) (lf 945853783786061874) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 702645114753925252) (lf 1116971880478834704) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738222026781) (lf 1135026961187029076) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 6272559594774731063308) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 9003074072938827055186) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 927825091759816728) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 122605479100436) (lf 1646665) (lf 1646665)) (node (lf 7584194667) (lf 1044916484390027284) (lf 7584194667) (lf 7584194667)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 89620667072540) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1135002771931168814) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438002440724053245970) (lf 122609103093816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1098986069003108388) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 684626311687372816) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 900822185693216826) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374874) (lf 7231754255613330292744) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 120952453562424) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 8855139800492854706200) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1004384089891045384) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611204) (lf 1062926485121433612) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195173)) (node (node (lf 1319063) (lf 7379481341585722294300) (lf 1319063) (lf 1319063)) (node (lf 128106595147913) (lf 122606955348004) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 891794094777925652) (lf 7584210991) (lf 7584210991)) (lf 3473761))) (node (node (node (lf 9740205143286557491204) (lf 113260637044788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351139265865924644) (lf 927847081589604404) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 51132995624981) (lf 122610311200828) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131065) (lf 1098969576328593446) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731940489) (lf 9150287701274697891856) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1080969471202066496) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1062924286098178056) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 1044956066809086008) (lf 8658067569) (lf 8658067569))) (node (node (lf 87971199107208) (lf 83568521281560) (lf 87971199107208) (lf 87971199107208)) (node (lf 11806492703664705568800) (lf 1044940126038065160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 882782497342423052) (lf 66528037642343) (lf 66528037642343)) (lf 3473719)) (node (node (lf 2214797329) (lf 7084387479601361141788) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 127556167467044) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723048) (lf 9003001981259928535060) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 8855401011470265925660) (lf 1466531) (lf 1466531)) (node (lf 1062970471896088716) (lf 990896932522786854) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 97860293378084) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 1080969474624847936) (lf 11476770955) (lf 11476770955)) (node (lf 1974465) (lf 136347495596084) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1044943978019749958) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 7305793452179133595690) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 7379562399781945344016) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 9298276015816687157320) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 1044909887320457224) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 7600923333064909127704) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 1004423672578670604) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 8560280119092047478796) (lf 7181262891) (lf 7181262891)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1134996725959720976) (lf 9463472261) (lf 9463472261)) (node (lf 1368201) (lf 7379562416274619760686) (lf 1368201) (lf 1368201)) (node (lf 1695889) (lf 105015306321970) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582258228) (lf 111055640952868) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537279629) (lf 117653516222531) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376418857106) (lf 9150485880549023481910) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120868889) (lf 1062970471157170268) (lf 8120868889) (lf 8120868889)) (node (lf 139105067245789) (lf 882803388063383602) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85772108734596) (lf 9298122862643030704144) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723570860085) (lf 9150566962934502342742) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 8707529812508821061644) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 720662262378037388) (lf 1080947480969510936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047028807) (lf 1004413777510744084) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314408036) (lf 9002758786880050085908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 981874339434151964) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 837769590141796404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 127558314950712) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 1098993765584617508) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 7600743184681767469072) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 1116994970223018042) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 666607514057605128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 891820483057057848) (lf 2105583) (lf 2105583))) (node (node (lf 1677910025) (lf 6862972505321892069400) (lf 1677910025) (lf 1677910025)) (node (lf 516155) (lf 1004393985495842824) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 7305658327697637818380) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 1269911) (lf 9150368772665060474908) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 14965735460) (lf 15638012041) (lf 15638012041)) (node (lf 16175194343) (lf 1098959680723976212) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 9731907719) (lf 138549404860468) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 1116998268757737524) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820741) (lf 134153237332028) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284712) (lf 1062940778772791334) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319057) (lf 9150368766067990708240) (lf 1319057) (lf 1319057)) (node (lf 1107989974220161174) (lf 9150666030031676768320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297944732) (lf 765686707470549000) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056889) (lf 891820483057057852) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 1116976278525083672) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 1004384090159480844) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 1062926485121597452) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359035)) (node (node (lf 270353) (lf 864776895999770652) (lf 270353) (lf 270353)) (node (lf 1663173) (lf 129757338239012) (lf 1663173) (lf 1663173)) (node (lf 16175194345) (lf 765703198936973348) (lf 16175194345) (lf 16175194345)) (lf 3178869))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 7896107269240841109532) (lf 10805780625) (lf 10805780625)) (node (lf 15906463885) (lf 1004400584578973734) (lf 15906463885) (lf 15906463885)) (node (lf 1974509) (lf 1098969576328445988) (lf 1974509) (lf 1974509))) (node (node (lf 10268778629) (lf 900822190994817082) (lf 10268778629) (lf 10268778629)) (node (lf 11745452199) (lf 981894675969933364) (lf 11745452199) (lf 11745452199)) (node (lf 7852433429) (lf 945863686705791044) (lf 7852433429) (lf 7852433429)) (node (lf 140754200461544) (lf 882798990016839722) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5570256915) (lf 900799095143563280) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 981894675970031688) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 801715504489578504) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1044943972181000252) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 819738700702728216) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 105012756152332) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1044912086343712780) (lf 16712016103) (lf 16712016103)) (lf 3375425))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 9150666010240467468316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1504262753983479822) (lf 1099000915765919782) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315731) (lf 4026990628) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 109956800512067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 1135026961187029044) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108007568553853078) (lf 1044957722653294666) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 8707755008982864412714) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 7896107262643771342864) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 1135020364117213262) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 9003002007648207601732) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 9298023787849274884120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 122605478903828) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 963859940656201752) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9150485876150976970798) (lf 1400875) (lf 1400875)) (node (lf 131955221397648) (lf 1004423675128807474) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028069) (lf 134148203708452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 1117010366271782998) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864371) (lf 9150548930943806783542) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900401952093700120) (lf 1099005865245966440) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1153060609606975724) (lf 1062947375842558002) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893331) (lf 702645108243398680) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 9298239996915272777818) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 76969572335628) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 990879889489035404) (lf 9298122867041077215256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259970569) (lf 1062954525352886292) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517101) (lf 9002812830075578630164) (lf 16980517101) (lf 16980517101)) (lf 3178841))) (node (node (node (lf 13356032135) (lf 837765199141748782) (lf 13356032135) (lf 13356032135)) (node (lf 4093992973) (lf 1116992771199516724) (lf 4093992973) (lf 4093992973)) (node (lf 8929206034056095482002) (lf 107764957872188) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1099008059235991588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 9150269686876188377104) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 8855337980866691924032) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 765686706262540296) (lf 8389369947) (lf 8389369947)) (node (lf 2056415) (lf 1098986069003108408) (lf 2056415) (lf 2056415))) (node (node (lf 3825410057) (lf 8855220865286147522584) (lf 3825410057) (lf 3825410057)) (node (lf 1564855) (lf 882810539452432392) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 7305676342096147333132) (lf 16040911047) (lf 16040911047)) (lf 3391789)) (node (node (lf 1564823) (lf 900805692213329948) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 108864469516324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 8707745989688981749780) (lf 16040714415) (lf 16040714415)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9298059818845317169180) (lf 1335331) (lf 1335331)) (node (lf 1941725) (lf 882810541465698342) (lf 1941725) (lf 1941725)) (node (lf 1990771) (lf 882798990016725028) (lf 1990771) (lf 1990771))) (node (node (lf 110511187435657) (lf 981886984287633466) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 113255335444532) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 1062957277017636932) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 882798990016872490) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1134986279256490000) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 8043744296414825070664) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 891787497708126216) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 1044956066809086012) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 9297978751853001097240) (lf 12550627467) (lf 12550627467)) (node (lf 11953868501719538221060) (lf 1004410478438940684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016101) (lf 7748515293456293724172) (lf 16712016101) (lf 16712016101)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 837759150552727568) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 900815587817979950) (lf 12282355879) (lf 12282355879)) (node (lf 13893197967) (lf 882810541734133802) (lf 13893197967) (lf 13893197967)) (node (lf 68727329415253) (lf 115454224302116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946296333) (lf 1117002666804314179) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 7379562420672666271798) (lf 102816619585683) (lf 102816619585683)) (node (lf 991319) (lf 990907379560972370) (lf 991319) (lf 991319)) (node (lf 114852675792889672658419804) (lf 97860561862706) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86321931657363) (lf 963849490866536464) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 1135024762163740756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 8707908146763358076998) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 8855337958876459368472) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 105013293023252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 81367887282196) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 981880382318870574) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 14965768248) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 990899676335603748) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 1135039058432458864) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 7379562422871689527354) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398212635) (lf 6272523563778688778248) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609204256988) (lf 108856349261880) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12282159251) (lf 702645110390882328) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 122608834625599) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 909804095509135372) (lf 16443613413) (lf 16443613413)) (lf 3490079)) (node (node (lf 188431) (lf 9298239960631389061144) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 105014500835364) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211051) (lf 1062930883168108564) (lf 7584211051) (lf 7584211051)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1116988376039227438) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315365925) (lf 1116994970222805044) (lf 7315365925) (lf 7315365925)) (node (lf 5704933397) (lf 115461539381308) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 801731997163995174) (lf 2039929) (lf 2039929))) (node (node (lf 1187983) (lf 7084252365015470014480) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 9298086860234290741312) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 882780298319003656) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 990907372917112888) (lf 2023615) (lf 2023615))) (node (node (lf 720660063086346376) (lf 864774695634239512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601592) (lf 1004413776705437704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 801717703512834060) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 2214830097) (lf 1134992876326256668) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 122609640030244) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 8117513229723985657876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 1116978477548601372) (lf 417827) (lf 417827)) (node (lf 14832672909) (lf 1004413778718703654) (lf 14832672909) (lf 14832672909)) (node (lf 8255332435) (lf 990885382684229668) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033517067) (lf 927847087293972544) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 117653516222516) (lf 1433745) (lf 1433745)) (node (lf 5839151127) (lf 1004418178912763974) (lf 5839151127) (lf 5839151127)) (node (lf 16980598971) (lf 990885382684377130) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 9150404794865009737744) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364184) (lf 9150566955237920948296) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925349) (lf 891787497708158984) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1099005860212703292) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 9150422813661565763608) (lf 51129237069845) (lf 51129237069845)) (node (lf 15369576645) (lf 945860934504169484) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052579048063176) (lf 8560181039900245147660) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 89619862028304) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 819750795330633774) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 1062954526829281322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 134148203675684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537246859) (lf 1135020366734786638) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 9298023804341949300790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 991317) (lf 1062972121699680338) (lf 991317) (lf 991317)) (node (lf 114852565098911132447113276) (lf 990889780730855474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85772108734610) (lf 1134986279256752144) (lf 85772108734610) (lf 85772108734610)) (node (lf 68723839311931) (lf 1117024657037197396) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 666609714423037964) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 8707908158857985982556) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 9150512885654113337368) (lf 121506840682645) (lf 121506840682645)) (node (lf 4899528773) (lf 882810540257738772) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 1062930883167944724) (lf 7584194661) (lf 7584194661)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 837759151358033948) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 9150666020136072118318) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 122609640030264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1044943972181000228) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 6715299469142098378768) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 7896107285733515526202) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 127550328635448) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429905047) (lf 9150287705672744402968) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 105012487553032) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1098955282677268492) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 1319055) (lf 783712102706954268) (lf 1319055) (lf 1319055)) (node (lf 15638012101) (lf 105015306240036) (lf 15638012101) (lf 15638012101)) (node (lf 7449960495) (lf 909808493555843092) (lf 7449960495) (lf 7449960495)) (lf 3490145))) (node (node (node (lf 9740205143287027277830) (lf 131952334995508) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351139265865924620) (lf 105558753935412) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 64327135158341) (lf 127558314950716) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032761) (lf 882796790993616934) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805715085) (lf 7379481334988652527632) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 1116998268757901376) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 1098953083654012936) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 1062970465587003448) (lf 1056893) (lf 1056893))) (node (node (lf 87971199090824) (lf 963853888912785432) (lf 87971199090824) (lf 87971199090824)) (node (lf 17248559265) (lf 1044957718224109576) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642341) (lf 891789696731381772) (lf 66528037642341) (lf 66528037642341)) (lf 3277113)) (node (node (lf 4362346521) (lf 7379535384781250838556) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 127558314950692) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706664) (lf 8707908119275567382548) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 3557072901) (lf 9150548916650155622428) (lf 3557072901) (lf 3557072901)) (node (lf 1695823) (lf 1004423674323501094) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 97860561813540) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 1116998271643877440) (lf 11476787339) (lf 11476787339)) (node (lf 1974417) (lf 138546787287092) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1044957722384859206) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 8560172049193664806954) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004465171) (lf 864770298930003984) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665754) (lf 963883575726997582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 1062924286098374664) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 864774696976515096) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 1044940126306500620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 8707854071681992327180) (lf 16040960235) (lf 16040960235)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 783715955561054232) (lf 10000343173) (lf 10000343173)) (node (lf 1908903) (lf 864786791604420654) (lf 1908903) (lf 1908903)) (node (lf 16174932169) (lf 122607492366386) (lf 16174932169) (lf 16174932169)) (node (lf 112434528969722038816768052) (lf 115454224334884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537246853) (lf 117660831105108) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 963870381587464246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 991305) (lf 1062972122370768988) (lf 991305) (lf 991305)) (node (lf 141304224719085) (lf 891810587452342322) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 9298140877041540218896) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 9298140915524447191126) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 9002677717688710758412) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 8117288054694580748428) (lf 1116976278525345816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528713) (lf 945860935041040404) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 765693304271880212) (lf 139104396091627) (lf 139104396091627)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 1080953531236483100) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 864791188308672564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 129755190755384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1062970465587003428) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 684626313834856464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 7600959383852160712768) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 6272559592575707807752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 945863679390810168) (lf 2105567) (lf 2105567))) (node (node (lf 3825410071) (lf 7084333434206809341976) (lf 3825410071) (lf 3825410071)) (node (lf 516151) (lf 860280996443275272) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 8707610877302113878028) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 1269903) (lf 9297942725255005323292) (lf 1269903) (lf 1269903)) (node (lf 1044945627757707400) (lf 12818284580) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 7305793440084505690132) (lf 16040943823) (lf 16040943823)) (lf 3195235))) (node (node (node (lf 10268778631) (lf 837769597188259894) (lf 10268778631) (lf 10268778631)) (node (lf 11142112669538808283150) (lf 1135012667535654964) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852499029) (lf 134155384815676) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284712) (lf 1098969576328626214) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 9297942718657935556624) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 9298239982621621616704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827035) (lf 7231889363602151653384) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 945863679390810172) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 1134990677303001112) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 105012755988492) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 1098955282677432332) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391803)) (node (node (lf 532513) (lf 8043645193033766928412) (lf 532513) (lf 532513)) (node (lf 1810635) (lf 134153237332004) (lf 1810635) (lf 1810635)) (node (lf 1974511) (lf 91263223513124) (lf 1974511) (lf 1974511)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p26241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c2801c36702960be2800c28704b13ffe6f4846f1e453ff66fa8f2708f23cca7fdc6db0dc61b12231c62b08c53fe62808667074e129a231c11b08c53fde021853286570d941954ff59fd608040ee81c09fe704442324ff197e611a45f74fef857e0094127818f06593fb627f850108bd15a62b685690de10ab610b82ac9fd708040b64fe9871204442314fe78d2e0caa7f2c70b06f13e5e1c484628fd3156c028857f00ea1f3e3f4872f8f9e1cba3b4cf970ed13f8e06482849fc3080c27d8fdc865b0d941964fdf86ca1a5c1964fdd830e070a7edc5af014a09727ecc5390afd3f5e2f285e10a613f5624984c6871f0dec1c74fd39eaa0f7a7e8c957015e239a7e7c16702c634da533c3c70a720e4a4b6c98112da3f3c52f831514cd3f3e184830d14f925b64c0897d12da0c2c4b74fcd8dc61b643424fcb829a12927e4c0351f853f1e0e981dd02dd3f161b2861d0c420ca27e1c53f07291e763e7879c8e7f074c0ee81748c131f3c39f45fd8c1217f437841a7824e069a7e0c70b0d953efe2ea836101920a0a7dec81110261fca1b9c6f706b607fc1a683729f7717542dc85f29f731be41b84fb78e0214127dacf9d0e0e1bc23b8c3850a0614041d9453d90161dc20bbc1770a8a150479541779ca614f472a417382e607540bb4fb38236119a178c35f05e13ec634387969f170d6c7c54faf805e0e427d6c4ab096227027d5c81d0ed13ea628281a51f4f1f4c3a0c8130e813e961048fa3829a05d27d0c7010ba610a42fa8f9f9f2e1ee27cec6930d2214c27cdc5a70bd13e660e680e69f271a5427c86ca9f2307fc7c58f8f8a0a1e3c3ebc7d90fad3e2e0ff83749f13010c00480249f07052c1048174863f1a3c0c0831e9f030d9434f85db0de13df6315811b0575071e30d85310cba193a0e2c1c503a6071a7b8c53b04413dbe2af80550741393e10381749c9701cc394c7550d0f203439446838d0e1b6c3414e218e121b12701c20102e1353e06081af036a07aa3f6c8070fd92f9635486408f5f19ac0ab82fc8f5b1eb440587948f5305ac0b481ea8f47150c01c848f07291d8e23d810302551d7e335815709491d763ab873d8fde1cf238dc6790cf61bc209ec69509b904de09e8015026d14ce04e80c08013043408581ea800f001c004840d001200bc0168f8e80db15747c9857f1f221d72004c02f005a00a47b84007819201b406580e1018614cc003840d00111c5e28185e7086d1b3e1348e168d9b384c1348e3c801300bc016802b004e00240018be517c636c42018e4b0b320fa43d7871b0ebe1e8c7c98f891c06392410c838500ce15bc7aa8f7d0c7706bc0da80b70ec5001e20680068c731b3436c86ce800f00bc0168e511ede353c016802f0806392c3d487af0e361d7c3d687170ffa10447278e510c1600ac6d88007000218e411582291c92141c287855705d20f442cb866f1c520bac7108f531caa1a9c31d8f7f85b238e27a9c21d1ea5353e016802f1ca2353c7b7c23f1c05353e017802d0a3a146c28b84031c961ea43d7871b0ebe00ac6d88be317ca009c00380010c7208a472482e91a9e091c04e825d1efe061c0da81eb1ebe042c0328f6302b1353e017802d0fd7383c1348e388f5300240018f828ec73d8c0f547258e4a1d8a31cc009000e00042af822b073e1d842bac7cf0f5114ce03680cb005e00b401480270012000c0008f6f1a960e0c2998d570aa63e2a299c02d005200bc6a58f6f0a6a00240018f8107fa10246a78d510b320fa435387ad0e2e1f8c3f587fd0a6616f42ba847f0c713e5e40e87f09f2b202c3d647a18e2e1e827c9c007000215741154f9190161f8a3b2c80b0ec93e3e2098e529efb3df4017802d1c713df61348f7c9f1b007c09d4f8b87320ff41e58d4f1a9a16641f4855b073e3e143d74f81805a00a40178d4b0706009c004800307fa353c2cc83e90f5e1c6c3d18f891f0235323e2c14d03d51dee392877a8e3f1c7c3e24f89801200047c3c55b073d1f9638d87e48c7315fc28786389f0b1c6c3d145338a66154c2bf86711aad3e0e2cc83e89f030f2c1cc4f7f805e00b40138f6f1efb030404e840d1c1d3dee3d888070f853de61c183989edf00bc0168029004e3dbc6a58d531eef0e0c1eb83989eeb1bd42fa4f73901a1d7a7b8cd4b081635523dac10f02751c8639087b49edf352c2a68d529edb202c3ae4e4b881a392a7b5c7010be93da6088813a9ecf03ac7b2c7d50e6f1fdc39b4f6382a205540124f6182a6053c0124f5f8292051c0124f5d8d2a062426e4ab5819203a24c6c77d103a203a329c35b06e5021608782ba80fb01f404280248c9b194c28c864c9303263455a8313060e260255ac98d156a0c144d2498d86220c0c187898c9eb712e425b84ab13892b4619c8ad09eb324d4257892e9eaf11a423e8ede9eab0ec421c83b29ea7043c31082ba9ea307540ee81c29e9f08040a581749e9b075c0ef81c29e8f3be41718e309e8b086429082b104753aee75d8f471e893d2e6b78d4905a2362a7a3cf471c8e0b0c7644ebb9d760b6416082d51c493d2637086d9030e0caa7a3c2c705ba387a7a2cf451d773aec16682e31c393aee71b82c91d753d167138eaf05a23b6a7a1c05f00c607aa7a0c04302753cfe235847d1bdd3cf679e8f3f005200b46994f3f9e7a33740198cca9e7b00ac01880371999) (ReplayFast.packedGroup 6 0x2a721b9ca3315521c0448681fd13da21ec43c90110faa1f6c39b8791052a29f484a8813204a0dcc1998aad14de061c7f38fdf05120a2c1438251213602a4201841301ce3d9c31c80cb00d618845498245086e152c2b28530a1371a5c0c38fe71ea23f74100896d05fe0ac436d86690d96172429850998aa6193a519caa9121a27b451982a1040a42647f28aaca1331c040fe908b1f224042845c5d501921f443ea8fab0e6e1fd47df908b01cd425e36d86e30d95425627184fb204a0d3455650938cc61bc2213c5d9084d424631286f0a11f1764141508d840a3f72845c26b0be542262bf90878fca1d52842c69f0659420e06485d51f5140f61a7903ca1034004073501f8192039a4f6d01f13d941fe3758292a0fb13c483dc6f70a09407e486907b14fa0d2c48681ef203e409283dc1ef053a0a545548a330e0202bc06485d520ba3ea40738a6f0b6616e439b8aad0faa1a5c80884e31f8141e60bd868d064141de7be832aa0eb169412c50738aa63de23e2c5010f8941c637c906f8ca61ad4836c7ef0f1140de098812f004940662219036954b40642228a8a953b2a942728a9ca0d71a54834c1892069419e0ff9024a0cb17548255063815e4172825c70320954186110905f8eb61e7a82ec0c90492039c7df905b9f561cd282ccf6105fd415e2dc8fa8a0ab13c47d350538d4213827d3c1f3015e40447d387d5039a1cdc073505182960bf2811c5d32045413e064904d8ca640a4073504ba05e412680d85f2a08f064c26f474b8e821d2a3a3c74710311a3e0c0868f06411d0e0d4874301cd411615782f8a087052c17f504187de136a7e1cfc30a0940fe8148652a07b1be4329503b8312137a81cc56f076140de80c8a8aa06b0fbc26f4fa783e63e9a819c3f3014d40ae37a902b2021405e346881b0baa09243f88fab0efa405c141503187de3ee60c986a109bd1b4e37584a68bef3ee44be45f18bee1b4c2f8502f83e240b2815c7d30faa1fbc3fa902aa05b1c0c329502b8d6a1b542f950298e721e3a813c7050ca53e9e8088fa7035140963828f8f0ca5408e0658426a0431fd42fa501f89de2a7280ec5d3073a10a280dc7910ff5406625a8a9ca02f073419050158a0a1f5e3eb87f8a0271cec07450018f721cd27ffc73b0be91d0e39b87429fdf1c7c3cd44d58d1613527f1c1e502e93f0e35a87ef0fa53eee8088f6501d13ee625c8a9c9f5f015c02c81ea9ecf3d9c80847df83a21f7a7d4c0e70be61cee39d87fa9f2313b454e4f878746129a7b8c0cb01d13d5608d862b0579353e008801b0275299e10e8fee8c77140431d41a583de0692410c0431a9d1fa61e087e8903f07cc7d4481da00a3ffa40dc6f51f75204e1ad8f90902300bc533480d84324002405c3611fc5201e1ad8fb890030dec7e147f786f63eba3ecc37d1f0d1f2e1088f7086eb0d6c1ba428386c20a0a126c21504990fb61bf83ec87430df41d042f386be0bca116c213045908ae109822a8453084c114428586c20a1213fc36104fd0fa61bf83e885030d841404221842208821b8c35b06e10dbe1ad836e86db0d6c1b64793870a3d521c8c37b07210e361bd838c872b0dec1ca4455870211521cfc37d073d114e1c084528e931e4c3a447918f261e4239dc7930e7507463ec81d08e8b1f643a247bd8fb21ef23c2c7d90f951ce63ec8738801f1e14007475b8f0a1d6a399c7850e651cc63c287308feb1fdc3fa47bb8fee1eea3b6c7f70ed91fbe40988108eff204c3bf476790261d9a3eec81d0fb91c8e40e87228f7320743dc477d903a1df23f0c7ef10011dde3f787768f9b201c3e647b1900e1ec23e4c80d0f911d4640587508e2b202c38a47c190161f0236bc81f0dad1f7e41086d68fbb206c36b45138fbe144a3a8c7dd0a251d3e3f0851283a31d3c0e8474d8e9a07423a4c75103a11c8e3a481d0801f1c8c007471d8e3a003a38cc719001d1c5638a800e86430d7419043e786fe0f9a1f5c37f07d5115e1c084569e7f121479f500d843640322eec3650bb90e661c18398827b13fc09e4fe586c63f927e5c5011f953f9e1b28fe69fc302f47f04ff387123fca808c1fd1f6d3e2e3828f8a9f6718ac7d947a386f61e8a18fc35d063d3dbe1be8f6e9ebb13e47ae429386d20a4a21bc503086d095e10d825684b7086c12d42598436096226cc4ff09b10fee1c383fa810b087404242fb86ce0bea17fc36705fd0c061b3830088bf0e2422f432f86ca0cba194c36506510c9e1b283268477086411d425d8436097215bc21d056d0aee10e82ba88cf0e242334461871211821d8c385076112a628084a8894f140425344a58a02129217cc36705f10bf61b382fc857f087415f42b9843a0ae215ec21d0579097e10d825e87670e141d943af870a0eba1d5c38507550eb61c283ac88cb0e2423244a18a021282251c50109450de61b1837889c313fc27044dd89fe137226dc4ff09b5137e27f84dea0170e148054fed87123fb27edc21b1fb51d7e280875e9efb08747be47af86ce1eba3a5c74b03a12026290864a8ee720243b9500f830e06f2806c289013e096a02dc05b00ce0f7a805c0670ade0eca804c0d901aa00921c9c37b0725401e1b3866102960bf2802c46d090e120c6f044638712118a7ccc47b1e3d1d1e3c987468bbb1a5c19441a5815e3e640d2439980820e622edc5dd0bb6)) (q (ReplayFast.packedGroup 6 0x453611e83daa297014403a4c5b98b60dca874c03702c243a28a4c5270c9544c68a2913117ae2f6c1608bdea26344c416482c31899451e008801b027144c68a28c051852098461e4a6f94de0882897c36506d245145eb8c4b2262147c132912e96c308f45b0513186ca0d9c1b4823b00320994898514586ca0d9c1b4914385720adc2909141803608ea648c36506ce32445e78c4084bf027412f513f847a2d7a89ec02d0ab60f04028836906c61e7c3cb87310fca01cc2be80e10bd60a8289dc7cb059231e289cc36506d216bc052825ea26f12cc2bf5019a03215fa843d0870af944d611f83da993318240954bbb8b3a0fa25c8cb911776067464c511b8a6e0b4c88d47a78e3e1e9a844c53b21121f2a899c93b0962239a898c257185144be12c8c28a237184c88d512d86ce0da4663c56f00ce08ea62dcc5b0cee19d46634c5b98b619c4631475d806e0b6c0b0875ca257147c00c823aa25303e41505061a0c20e52893c16700e944962498b2ca24701741d85121812e16741f5511f8aa644761ec8398a23719c4243863ea233187c324511786ca0d9c88ac11b0c560afa889c36906c643f630582a098130d941b48c0e980b0d941b49074979f188415c43db979e43f460283db05863022888c61f152544061e18390a1f306ec7a04c258c3e1b0c3284c2193ca278c19b89ee981f027412b475d82521d743e54b5b8782156c02883a087b730241ed8b5b181e44041b990f9184209143398091184a443e2a98398a1f3079c0ec90f9221b02440ba510b806e04a4883c75d04414406884859521f315340f381d921f12d6e1ed81e703b22d6c0b850f78772156c7ec4c1986d20d8c1504b5b8076151c11087590f3a2d6c1ed4c138aca0ec25adcc090dc21bbc5ad8c250d0219d41b94b5b83ce07640ba807f010e02446048c1306e619dc610854b0c9e148430f8b5b183211ac1c94c1d8c32042422a4c1383ce07640ba86e10dde2ea6121868496b7079c37481e10dde0edc60983b1075e1294215861f02223fcc328813b09f2137a1edcc0903ce0d9c377836312da44041ed910b0b2a161c8838c1d181e151c1e283b704422d6c609875900ba0ec430484a521ee2ea401f90fb822204e287bd0fb02ca12140944c1d86ce0d8c4b685950a9643dc7bc8b5b008e059c5d489750902102460e497992f2139c4bf510b86ce0d8c604896d22131b843778684a20f0d9c1b1910594c225c41848a72a20703ec04943db8dc21bbc013802d00762d6c60785531ef20f6c342510186ce0d8c604896d0dc21bbc34050fd86ca0d9c1b182b9056e3df4852862101fe30645d48c2508f60b9c01b854504421d643ab86090fc204a487e815b0cde25b460450ff87b643da87ec36506ce0ae430786210c7e309287dc36506ce03fc08082b7180943e67bc90f7008e05b287bc54d073143d630f8ff2a1e717542f948078692201a878c703209b07ec826434393ce2a341a18a6aa1df117425450918c524242876c68d0d69109e0678426a1d702f410181c2a1d301d4394c7290441439e027802f00ea3ec41c740d381a2034c01250e5a0520dd253ec1fd14f941e61ab824920f1438e2a38392968b130c2588b449f13174c2f942f3813a086c7c4413f861a04fc32b82f2a1a343444df84b51361436686b90d8a1c3130425f8956967b2cf487084af162e139c58e50e1940e13c458a4b3d897e12b459e84e71689435e26090d6a1bf16e435c50dd89ce256286dc68b1f85436686c8b13098626b286cc4af096226c286bc4bf095a271208cc119022a07aa86ac1c31fba061412e50d3898212e458550d1897e12dc4d541f783ee0d2437c830f06e1433e1b2818703d543360c3832c87eb06241fa84dea19708bc1495033830a035c81950c9a14a3aea863c3210ca643163bf8788a18702748604f939f260e42860c5a504b5409e0ff9026a0d713d483550bf830e3f9a85ec303122d42ee310864ea1730fdc0c98a9d065918ee3ee863aa16f032c0f7907da0fa3d967b280e694671c040fe8a32a16b1c7c22b487990f2039a859c03d018142c60f9907ca15f1a2c35a50ad807e024a855c0c92026206a854c7bb0fa90c7e152831ea14f1fe42f950a5821e0ada851c157094d42860a684a6a13f13b48154fc38dee3f0a84ec2491f7d0fde1fb819109bd426e00d8132a12b02bc7d447478e8e06a2815c5b92055411e02180c0a06b05347c350198fca144a7c9c57f1f231f943cb4aad807e3ebc0124aa986962a2a552c69520692a8e28b85270c9d2a7612d82570b5e411a549c54b0c9d2a2e32981a90e8a1e3a53ec0cb01cd29be82f83929467174c0658fa886e72a941b9407d8306061403e49ed8ed217ca4bec183030a0092486c189038521ee30f8fe890f31cdc3a6463b8fe217ca2fbc1871fbd0dce80c8a3315521c0448681fd13da0dcc7c88aad153a29f42fb80a90c76074c0ea820112fa130454584391526032c073904d0e6e0ccc3c68a6f1f163f7c258896d050e2a8c33582fe8c77138c4f69095121a07f44f68369015202fc05b84130c7221ec43c81c10c7641341998a6f1fce1a5c7ef8f530d960a1c7b086db05fd18ee05f887b10f2030c065863b15262a8c21c84ad151517de4f68f93040217da7c9c37309c6426c4f64a9d93da0814385909d08263e4c54e509d89c6426e0e190958312) (ReplayFast.packedGroup 6 0x126624d8499084610843ef512980320302836c6df0dda1a1483650dd9ee632ca847c409191941b605885011eb641b2830c4ff20c141be28084ff192141b625789be9397043c09c495392a613a427889caa0c326ec274894e9fdb124c64f4fc9819e423a45ec5c7088d1cce16e8bf6816302c43998cbb0dce1b7c8538b3f117a286e20986ca917b140465d84e509fe13bc50d81db03c606fc7b9846919651cce058840920c23232058c73301623234204873389fe140459486e70dbe076c0f18cbb214e13a459f8a1107ca329c2658cb31fda3dcc30f81bf08261b121f2c40308022e848378cc4816302c41ff8ca68163138c27f85011652140c58f88bd07ca41b459585d3081e10446628ba11f9200d43cf873320721c0405881f320434084282506d8a02138c2078411198a2e841399067053a2bc2830d06d20c22f12836cf7320d9429e28084ff09ce13b45944b3f8a0213fc59784e5167d1f263e48796a0df09c45fb506d88d632ca830c48f08f2332464e8cb2a0bf1c0c2e981fb1fdf3fbc1ba50398e024044810c7d70be93fbe810878c900f140c03a8071076a038422346b383fe1c1434584e70692201c83686b29ee7140427f8c98993b187c7f64c9982221182648c3891f65321e5c9900b1701320602e83ac98fb2864637c4e71425318e35081930659312e37c868b20dd3116033903892a743744a94c418e1a1a122becf910af930de2619132984b01541154bff84c634125fdc565075d2f96293825c97af115400683a08ec70b940cd876297a70a1c8604bcf8ce215ea5e5c55d009e08aa5dfc59907d12ece34b86c6975f156c1e0857e975b3dcc38c4bab806600b466a4b839fde0e52545cb8317151d4e01d8547072914f62a3803b04410ab62a2861304420ab429e87528eb307c4545431d86d20d8c305912884bf151c1cf412ba20e04aa125c1090c32115a113c47b04960c7461e8c6717662e2c01d8547059e08843ac879d044e31e440084851765089e01d8547187a2ecc16782210ea60dec12f8c2d044e11e4245848f18de31cc5d58c7c97471b0c155c54f0ca1089e0a1821306ca0d9c1b48a6314da28c41558226863b11ec18e8b8384c209bc5c18c0517450c7623d824b063a09845d6431785d60c5a5d6cc09185d29762a3803b20c10c761b28baf177e2eb41648a6d063a29725dfc36506c60b84536833314ed2ebe130848514b92eae2a78c2494bb30245d5447b84962f6c5eb8bdf0582050c175836506ce0d8c52e833314bd0a8e28b91488497092c1518b7f222e0d941b382b7214a0ae407f862108f5200e1e8859688f72ffc5f68be3174a07640f08bdf05ca200c23d8bfb08362fc40e086ab033e27ba401c6e90dc21b1c20d86c888f7123c01c836506c60b943548bd314e229fc401833519310a8e12582a30a862f8a151c24b06ca0d9c5e78bfe84970a8c12585470a8a3242125c47b04962ebc242803b177e0b9c11087590f3a1e8a5dfc03b20c20d941b382db057218846314bafa22e0d941b38bcf177e00ec5e58baf08ee41825dbc03b05b64182304c56516bd18062a4860088f7092c88b82a3190e2edc01b8be5186e0884308847b02061d4c3ac87570f8218243f08455025212cc31f4c3785463242614c04f02c201c25f2c2e719212f4e23d861117c9092e1b283672149089e113824b0ea12d860a1822304892d7e30585968e5f013c03a43db8ce618fa1cfc03b0f961d643ce83c30725097e1b283690b4a097a1acc0f91831050e1ed914502862d7c1ed8b85082644ba0a1cb5f17a6050c1ac9139186e098c614435996be0f6c8a28c4482872f4c5af8143186e09c46254143812a0dfc82f8bd316c200b40358b5f226a14ec10883db225a0d642d991310f961d4c3ac87550f421cbc3ce87e5193a3104640916122ba445c2ad83a1073e452c38a80730afa15fc64381430ba6108c0fa81070df60744853505f97a62d7c205840d186e312c1388b84986f45141ed4b6187b645145b04c31812a132c1f54b6196be2d841ed4b8d8782452a5afcb5f17a60f6c8a78b8d1862098c138840b186d30c61ed914f17a62e0c132840b17452e362068b5e8f9f01cc3e7857c96bf0f6c5af8b8d229a0f6c8a78bd304c644fa5c6cbd316be0f6c8a78b8d226a14ec6188c9c971b2e341318c2e96d719dc2bf4b5f87b608f45af4b67a0be1f2a5afcb6722ae0f6c8a78bd3226a14ec8968b6b072230c45af826508262de2618c79f0eb60f6c8a78b6717a644d429d912d227a1f2c618913104ca44ea8abc3db229e2f4c61782650826323a8a6c23d16a52d9e1ed823d17a600b4019803b16ce10345a95135a26a455c8a68413198545365e9913507b609948a65157a26a2e7c5e9913507b6098c8a6d14f186943de04a83e8993b2f4c0168c9d07212f4e1ed823d21ee2f4c5ab802916fd43de8a68bd322ae457a5e9cbd321ee457e2068be297a7457c5bf8bfb22c609ac5e95163a29e0f6a8b0cb6700a232028afd0f708162f8a8aecb670782320287bd13517ea14e41ed912d047a2dac1c887970fca2f9c5ed867721ed327689a83db225a0f1c1dd8c9ca2b7187c7cb4baf85ba0b9c5d751598442417c1c85157807600bc5ab5155955e0c34574515397ae445c5f6515185ba0882300c6010b2d2dae1dc83c716d5453e1b2836706d244ae12c912b04ad))) (q (q (ReplayFast.packedGroup 6 0x11341ed87fd100a1f043ad8221000a115c265841703410f3e0f481db0aa63de41e7910d137d2f0e2b989c5177b3dcc3dd49c583d2076c08e81710ab615745bb81650dda15cc36f86850cee14044e284ab137d2e8e28085031836402c64b43db8a0e143c1ed4ba1847a30525bec5010a062db48058b5c96ef14042818c532016302a5b8cf7318352dbe2808503190d2d3e7b68726968f043c599c043027129be01d8a6e88a3140428184509453027412d4a138a02140c64048bb83d21bb417f8f52900f201c16182d5187d22e68058244900f313c1648c3a8f571cc43d54801895e130c4bb47bb81fe2df43dd841317911f9e01d83908f7f00ec8ac47bb974e09bc5da4045808a3de23d9c7b307191e8e0fe8f668ee31dc45144749853e172a07fc0ff08021e8c3a480ff225e09ac5ea47b39f223f623d8c3c31f251e967c883908f471d245fe4763803e04ca3a4c0ff225e1d243b1477189d22d1a3b1c27104c630e23a4c40101fd1cae08781328e3b0f1c3fb40ff81fe1c7463d826d17f91c76138827317c11c5650b80af126903fe20780fe8daf169412e44518aba156c227cbd120162fa2083c621174503fe05481db03c6041c07f8bc3037e113a1cac3951665113e5e680b10dbe1bb433e867108fe0f8e228839589d2285a07fc107072a0f8c07f844f1ee61b7c37684ff0cfa1b5c265846916651b5e37386df09fe32e423f8b3309ce2cec20586c4889f0e5408383e301fe3dcc28084ff0dae32e4234844e8daf19c405840ff816232b436b867101fd1b5e36f86ed0cf903fe6568f73194a11cc0588f73194a1b5c58583c9077a2dbc07f8c948daf14041e591251929185e28085030aba156c60b900b19291446288850d17ad166e28085030aba156c289cc112016320a1f2c37f0e6604241f243e3872a041c05886df0dda19f41f18c85192619c423f8451099612667b98c8888a313fc59943e38dda041c36f867d072a02c4228867107c5114605886ed0dbe19f41f1867718c9113e26584af165111362808503184e402c65143e387c632b423e8f7309fe32e42658b3287c71b9c36f84ff09122ccc27386c916750e565f9826d18e9068628085030aba156c60f900b1935041e0588c9d0ec6041c0d08cb1191611ac05480b10ec6041c22681a11916107401a8539012a076c0f184ff072a1e541f18a99038631d41a88a1287c712642a780b10a723274658837f0a02140c22788bf163e22ec1f185130212114462387510c42155c32885c30a61144e3e08c9d19621b7c37684550c32311c34290ba889f113c38a85130926326a289c0490a02140c80583ad183e0f4c0278b72893308445f941a1834211a464e849788fa32220d0c44d193a06842658bef04da31c224ac5a50b95068627f80a903b6078c0d081c31425068664e81a109322f82226cc6d04da2faa083c0b10aa6011c7bc83b508160f641e584450886041c38e8caa820f3274226849508d2041a24accb716e2325c29a802900a2156c24b87a5092a0e8224bc7b10b35125639587e7226e201a083c50109fe140c2658b21165224c459881fd0196174c3808493169e32842148599092e12543df87bb18621d2436b87b3020e185c85a444d812a0dfc64e8501196232fc5b98c9b0a6a166401480510ab6124c1d087ab0f4a3e142ba87b107d6113445c874f08a2003a226ccb1089a144c1088ff08ec7327405481db03c613fc5e18bbd037e2f04265876308d2284a3b1cbc303422ed2399c4cb04951c7e08782bc8e3b09c45f5459b8b3230c41388bee893300cc29d85010a0609b46348c7518e231b426583950f2a3db47ca87c11862092c2868511187e115c2298f53001a124c1748c6b201608b460643e78c0e172a1e7c4c30a0212c459640b18b3632ec0588bc5079e12646468553008e3de464e8cb31fda0f3c64e8cb308d21264646850109fe2ca426583e681630f3c24c8c8d0aa602c40b1911d16ed166e8478499879e3274659846b01621b7c28086ed0962130c3428b2c889713ec0e0441589622c121f3c3fd194d0f9638f871c879f332436f86ed0cfa317433a873306e502c60588bf6800716643e1871f0f621e6c1f58003100102c6058826f18ed04b602e877081ff1404281812c816302c45d08413198902c666283e5194e03fc2078cbb0816323464e8cb3099611c427f80b10dbe1bb42578685166504b602e83cf075903fe1f28ca7012a3314664812d197603fc7b98cb3089610546468477006a150c1ca83e70f29112e7b98cb30162112c22784ff0dbe1bb433e84af16650f9e28185010162124c64f900b1846084c1f28ca706fe41b438a8049009e0eb40488b7681ff33245e2803101fe32cc24c873d0f361e8c1f3449980621d8c63b40ff8932140427f83891f66118462480ff05a610540948c8d0e7a1e6c3d14499891e0f9e20a8c8c825b3314096803508163232096ccc9025a102c86e8cc9191a12242a183950f2a1f047ca83e5194e025430884cb18620f9c22b859b020e12627d0c1e90a021bb4281900b07560bfc5a8c521057512661f28ca709963324646848901622d4427f8499095a2c1a24cc4ff0886111459889310e0207f406584991f4104b65e2819d091a2fdc2a282e7220e04b2898c4ff143213a459a512f89fe140c05285af07f53fb61e58feca25b043c24dc6210579) (ReplayFast.packedGroup 6 0xc244d7430d922e0c3446a830711ad0c3618683131201245e48b8373060a239a565cacb06260c1c4c54acb95960c144e64afd93460c4c57e4c179cc633d41e38e52982b13d43624c118982268a603cc07139a12e459b49a5934a12e457b4c0d9f6201e25d0cba10475302e0278bc4980f130c25b89bc980713042618b1896df2dbc8684bef802244a23b0ce2917de33aa2bac7610aea3dba5fecbfd19de0edc6784bfd877e0f147244bbd80262ef25fbc3bb17892fbe1dd8e2a97d700ac6774bd7801204ca5eac3c1078e3c725e8c01f01812f2611782fe978b00bc5e243d587aa01745fd4bc580e62f0e7d887f6977b00640494bab82260aea5d1c05d075d15f62be83909743006412d43e58146096a10bc21707c91ec629c87b0918f198c463451388e2144a156c2d105592e5627390da97031bd486f4b7d8d4242e25bbc341202d2dce0fd904e91b7120c46d47fd8ac21ff2269c1fd09a52dc607990b286fb00dc1be4b3fa14e2cfa5b7c4c321a52d761ab9054969b07f481247e78a8e1f9a3ddc1530f752ca61a5902e963f00ec5d54b0f8cc643ba1fac4f707e92aa60f8903c954b13d45524a1389ee41a24e2c70506dd24be27f8f5c8e3b14e438e48db8a860f141c948c78a5e14b47b180250752129a45dc0090275212633590a28caf15842b186f0862f0b0c18b42f18cae0bc2423c505215210a222cc69908b1204e03283ac902307740ea81be88b3062422c84f709b920162d383fa8ffb167c2a485308fdb13dc23247df8ace0eba3e1c06103d51eee11a82fe8c2f185c25a84c111bd1d7625a84c11369185e46d84b91249109606584248c2b185458684b91365185625a84c1138108ae2ae822a8b7b424415e459b908e2124298451389961ccc27987cd0f85144625888c68a1f143c2888a770242267a288c127024625ba287c94b13ca04944fe45078bbe14c2269c0c91eca4042268c1f30e0a2aa2228c7051025113e2dc86f50be5113606585d30851108e04e825c87b71c1c33e41a1840a0de2029c5d3207100360298c9d089a00342048cb0801b113421180530ae6003408e80ff08122e72006c00d00a6124c20485730f760684029844d0716140422783db17e5113e0f4850103b605bc5b9816313711136006842300a615cc22784690926138c28081db03c6114450881bf023a03fc22684cb07fa2e52228c4e90899113e2118c9d0ae62e6407f844f02ca315a227c42303b6138c0f18573193a2e6407f811d037e06840f4817120c1113628084ff092611a45944423881a014a210c4931839014e006839b0ae6108407f87bb1ee6014c211823d07bd108e37685730dbe1a141de850109fe108c33b8c571712124c2018411161e31542658c588847140458984ab16151086210823d00a510860d0800d077a0e6c280857307be105408e81db03d205bc006839b0ae60f7c0d083bd13550f6e1ed8a9687031884325412b806e04aa1bec2db0441014e00681e903b615cc1de805306fa3044210811d034211345ae816f0701108607f850686fb00341de80050ae614e421084230f762f441088b7106fa124c23583930f2a1e843e085110ea2184430c8c271176301a211c4210a72014c00683bd0a0206841c9879b0fc2108c60d84931609108e28084ff0845108601d8bd080a711446088539089e305c00683bd0a0213fc0298b810822307c23e838d0f361f842108c1b0926132c59444218a0213fc2b983891f663dcc64e8c0708421eea029c451182214e40068573089e305c1de8b4d000a140427f850301fe00c488081a10f2a1e6c3d087c10fc2014c60d842387123ecc64e8c070843446c61340538206124c5948b1f07421154222844309a61344211842100a618544978b2b03fa1c043ef445188a2141e2068b8088a307a40ed81e30ae602a407f811d0342102460f81bf07b206745ae816f02c6253a227d12f1806100c5c0826317a1113602081a1001a0ef436f86ed0ae641cc33e8b0b0ce2309a1edc2e705b6319416d911f18a106860d083cf879e12142438c92879f11bc0d08c9d090a32220d0c1a1193a1024240846f19610686240848708123302006c00d03410e060b189aa83431404281844e801b15cc00687bb03423dcc5d141a1870200342b980ff16de0684206844c834300341ed81a116fa00b429d88110f3e1d6c1108451079d115e07c8ff6889b1404281851287b715cc07f8b6f0f7614042818f731746113480583db190611c42088c9a87b715cc1ed444d8ae61eec7b98ba301fe2dbc2268c1108e2104460f444d882e11a460f43cf8a02140c1e7400d83422df41e4844d16ee14ec16d875d001a43a2226c48708de1132228c2d516ed06865d0812d87a6284a002c5570aba156c0d08b7d025a00145bb41a1834201ac2ad855d03d21b7c0ed86ed0ae62ddc0ba868502ce19dc4df4005800a156c22882d518d511362268c9d174510162588a9687b703fc2068b6e879f31ac8058c0c873f1e643f685bc8343156c2ae839f089a32740d08ba308d6166a1cfc55b0aba15cc2368487177a2e8a0d0c55b0aba15cc64e8ba308de11a407f81a1082e2dba002c55b0aba15cc4e280ff16de2f0c5d1800508d211ac0d084170b3500162ae855b17862e8c5bb8573138a11443dd80ff16de010c33b86ed0dbe1a14283850f073e166c2028617079e)) (q (ReplayFast.packedGroup 6 0x3a7c1e08cfe8e5346543948c86a32f15bc1d7519599e633bc1dc8cf0a327199c25346358c6a31745418633161531763188c5c8c47189c31186f0a323198c3788627095126364c68320a31f187430d86f0835307bc1ab80af035146361a68652a12b07bc84a518b83f60ccc32951898a92165a8c3c65d0cb614c2872c6d50d6116360fd90e501d116162c2858d1f39461638386c4a307127c03283b080f3197c253407780f2000403b51818a9a3de28bfc5150a323254628846500360eba8bec3ab1fe245ee2b586f0a2f3195c2cb51779f8e06fa8bac5511ef145ce098812f06d240240f58185206d41fe10c8292993f01fc64f4301a0fe0c02030c061075945c62ea911a902320440b8516f83f6194a88dc6fb223545b687280e6a2d7052c0b651498a9e45242e551698c3e117a8b3c5210b2d2b465688345066629b2568cad114ed32ee2928cbaa2cb4594539834d151945961a2835315d5458e2e9913ea07f40fc0755125819643c2877c5150a3e172a863c2691c851d1e0f78357015e1d1a816c5a10b951dfe2c585831f391dae19982490e0617543b5828303960734863476b8ed63eac3bf878706420724816400d801a02c2824c70320920dba82fca9b14ee242c82f8a8ea1bf1c0437b8afe93ff13bc27289fe985300ac6144fd38a8e43ba7adc5b32249236e01788da8f9700b43e54c578d2a315a613c66b184d2c3e0a88b0e87eb1a741fa4b13a1a23f4a582cb0522c612ac589443188621f7a662c2711c1521367ad8cc521bd14468b285111099459626184af0b3533162618cc49b1345146c45163896e2c1658584af160935966b2827104d6383a6b2cd6504ca352a8a2cd432289392e7318e4b1b45350e139826904de350a8a2d1451a9209946b1514584e245128b0c05d0fbd40162b085e8903b2074802848508d637ca8afce431b0e098c74c515d93fa13a457947cd8aa20e623ccc7cd0f311efe2a387bea2b335041338dfca27344e4130826d1ac9312662489bd0956270a624c4b91891405638090150be5436e86d8374a2af09b46b6514d9c6a35f41318e8aa28b09ac1398e0ca26b44d4135827119cd44fe86d902ca27b335c1dc8cd8a1b7406c86d4097812e2eea89dc46f09023cca6f7c48708fe11b46f751399c1e099c6a54d5984da09846ac4ccf84c2333a89bc26719cd39762358e5c825711e409550ef8a7e14e473147ad8a7615042a38f288c83184c32043e98f5a0fa219ac33521dd40863809020a26b333c1328ccc9c97098c7564bff99b62ffc67a4221809e00b47258220a267394c75082611e0544be7af8174981b1fdc0178c0c9e6b3cd4795846d1e413cd623584831e6924863158920a253150411051258a7e05da5b3cd1f1e2a3914781802f16ce1c7288fd11f13f60cfc567511f86960ccc4fb50ef82f61d624d2c9a5098643ba88ecd8704e2390a6c4cd891d36098c72244618232118288dc5790be911de6f784771bc5302e2a38c0a86eb1c0c1ba510d894e43623ebc7d70be1441e1dd8d96a203086412250ef896e267a874c1631b91437e59684b1137d42262ae90888bdf1c0c2f790dda03640b205dc4c3096e331205ac0b501763d82658c5dd19623f9a86dc7030be5434e261894ca1a30e141c183dea17b153c1c046ad8ace1ab285cc4e31fb942d60ee81e5014e3d7a857c05504593fe67fc853087470e8c25450a986760cf450147758eda1dd2853cdc91d5e0b3c71350a38fde1aba839d0731335248608d846492232444851892106262362851c30f0622239a488c373120a0c5446a4901920224444904901a1460c441858900a14742f41b9508f807a024a61bc15b186d41ce1898a72a0db0cf44fb43718dfe0dc248bc917098612bc4e150698c420aea82ac1ff03e607e44a54a87951a139c543504fa09e0f0c1e48d14a09f3c041e28d1ca07b0d54580502f89d213bc58350259092436280bc54b0bc52bf657e8a7a9fe3159c1d5401d803a006400882351ec201a2642cc8d19090cc61988347069227e27f6c315062225c27d9c3111579291625f84af14893e3e25f8f85895e2b8a7b3c347069228aa7aec09b013207aa6f8c0110026037a6f6c061075d379e2d4825a9993028c0f54cc5895e26e2660c5a904b132ee00e83ae996f148429385e899670c3c1b943e586520f941954cb1831e096a656c3a3094132ae2cf85ca994f086410e82fa994b16a451445e38ac2165a283c5e30a0d328e6f8846b1bcd327e1188068826b010c09a4c8b8dba1bac6454c9b829a02347274c95894a12840aa83ae991b0e241c284a0991716543424c879cae0eec7284c859ec6129a477c1f311dd31462538c51094131de04f825a8c6b2c7458686351519317631b837298b3062427b84de98af13e481d4c5582ae0c023d5cc550f5627aa62ac12102462a6a3d5c125142901ce0288b5b0f5601ca629c575183531460a884648e33077418046878d0e1c624e2c7051f1e2712394c3c707823922038c72900e131262588b2a988f0c8c0f546ad874617a2354c6ad0d523be261cc19303161192613c15705fd309600d80929847368c66d83c11b31307e6978f2907763cba60dc55f18492aee6f683c11bed1d1e0be8747215d06b60d68d2b076e349a0d6c3c5077e3c720d5c1ab039206b248bc9cd09622d02488c911060e241246bcae71576) (ReplayFast.packedGroup 6 0x21962e981ff227d218e30382a090a703e4060483f853e030219ac0a9066920a610e8f131c820b4476145238b2a091225ec4bd10c621946e5821d0042086400b870f053620a40d08853018202bc6ad8d7305d635ba25ec86f0a4612f441f48638a4620fc10e821918aa21b48ff84b310dd148e10e82190a46400c43245239ff2372c2918867043a21bc43182a5060e3aba6e5c52310ce0ce443146d18dea47c225ec4bd10d5148e10e821b0a450cbe0c9832e8bc3178414946b98d7211ac2378dca8d7337342428ede8d6f1ae436886b6a2b30e143bf85fca26b0cac19390b98b5a28a2851c187065a1b640d04fef83fe174c6ac450d92f616e44bf439f8a1a0e7a7eac55d0a7615fa78fc45114e5160e1c2869b0d3e160a752c48308da3c7a6f1c47f08fa11a4791432f843a086c350832e9b3707c40f788309b2b0e140f280d701b605d407581709ab31c0c7f74cf999f239e41dd8e7697ff10dc223498d8e1a42e2464d13517fd230e37286c8917f0f1c75248ab8cc20bfa3a5c0c90e9606a2454c25b065921160178bc28f931b8c36447c783922632343c68700e914b66ac91588a531bac21b4523864e0ca40e986d906f10e2685187d2870b0e141c4451b9e7e378c2378f1e871314a428d8523095612b41c488a88a5314b4294461988d23782291c3890a45166e10081bd08ab07740b841099faa124c08486190f8e1152296c4ab095e230a294c8bf096e2322291c8bf096a22aa28dc52d0a3614a42918845117e12e42cd438f8f920e3a646c5950d05213e38185f4870b0e1464691e32402213a1c4c0910711211625584b11089363e6cd8d8f08da3652901c46f090a3bfa8f1c4b923c5480625b88449d1b19843404b839c6e3a341318d7e8e6700ec2a38b830e6547fe33082fa87db061c193400f801e1edc1f64ea18cc23a825e1cbc300e947f637186d90d0142be2af90aea3f719fc8fcc6e30d8d47de06491f583fa039a85cc5930cfd3d960fe8f650a09069e1a881a69b8f42e46e351f383fa40528f8c5b921d9333e6698ccf1999388e7308e23058e38c28f7c68d23b143461398a7c871316548684385870a0e248f6c14d0945323632f8c8ca3d707740ea81c0a3d31b3c8f3cf111d2e099472046cfa3ce1b3c72f51e784c209bc75451e594fa416c7e451e3898612c48f188c30cbe22fa8f1c4b1191a22fa38bc0dd0e2d478614c825aa19f080486751df897e12d457b42cd859a0b8c6e342cda3be36e41668daaa3bf0b2c1728e24a3bb12fc2618970a3b7052c335c2ff0ad619ac8914337866e43b28ecc4f103e63f0a8ebc56b0cbe448a8eac59f0b421bc2623c61f0ca10bd617a8c46a3a71eac4aa812712f52ece38386848237046c3af498b93162ecc184830514f5474616d848514dd473e30f84649fa71bac36e86848f5b1eb47e98e530a6a39428e6c6450c8e14c28d5c70f23552ece4bd830313452ace3858bb2931729944c5830f1565472e6f4847f1bc5472612d82570b5a0caa8e3c56b0cbe0eca22ec385074e0544252845d0a61471629c855d0af9267e71986711c6d26564ca899e94df151c53751c39eaa1eba8e0c14d237f197c252516b83e613a42824c558cd63152893c20922d52dae2ae8b6a9f37013c893442d885a3e6a8dec56f0f5e08ea8ddc0190026440a052c0a50b5e096a8dcc62308c946de28b8b5ea36b148428c8596a367154c32850b985a20b8c1738dc49b8f371c16782e11d91371e6ee82c91b8d42a63309042a07f07ec1a580af207d40a681480e49ff31c3c7fc4c218a2e149c328433198420cc485489f4a12729c41998a7e96fb090c0ba49bf8a02424a15fd091057d0e5e75d8372839742fc195869b0ca103ae01f839681cb03940e580ea93771be40be84eb0eb1265685c829b11be26fc4a780af052a25942699063132a138c2748b7d137546c634b8fc09f531454290865093830d4c81549bf938246bc4df47d78fae40424e0d1ad13821bcc102829b053a0a5446f89bd1f52259285cc29d13793ea62ea85b9019207f45bb8fa9211614144ca80a9217146be38781a0a35b08147f24cc984ae027c66451ab8cc21a12831c1ef20c546a62c3858f0a612a2e5458b7e9adb35541308d6ca0ff09cc6a34d9b88d6120c6cd4f21843641fa750c5931881323e4be81bc98cf02440b94c2f9aca3a8472982631b252f8e6338be304de09846478c05185d32fe079908e9947002401f88bb027206c43d44bf3994612142378f20973b2e745f94c7581f2411a5cecc7504da09bc5ce8413197d43962a486030b95412637c85b921ca41228d3d0bf030e3f745a381c0a34b032443c51a38cbe12822f2c3690bca1bc20c8c565075506360c8818ca34305347f5481990321ac28cfc7af233b24843af519b8d3214c41fc84dea0a7064c34e846320a546660c990538d420caa7fcc20906f1206640c87910ca53e1e32f8f86870f0e1c2a78ff8831b0634012469d8326414a34cc6990d3a14c28cbc0471ef11d8e0098762a32b158c33185309ff3168c29845fb8bf61bc2727c1bb208d03c604d8f5d0f5203c484747c78f821f1a1cbc11100490e0e1c183971ff116663d08b5a8b0319dc1e4858080f701ec72743eb8b320faa4e2c1ff13893d0e32286470a0d3a761b386610de1162e03391968b07162c2c1853099ff3d0c11d4c879d3a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c4060914505da0cbc19a84c90df220e412485110d1a1e1c3c48e831c1a358c7d5877d0fde00cc7e4907906421ac4411885b039a04140bf82ad07de0a0c1128e930bae003a0f8c1ab025605e413d80ad066a092414f81f0866b13c442b432f89e221620f8c1ab02f20fb413d81330a3a14ac10d85cb1d3616e419a41ab8a3a14ac1f3821b07da02b40d58249025609ec09982791b123a6c05480bd0d4a0a84221843b0c16103465d8e991d1e3a441dc889516e620ca0d5c17904f604ac276888a825705e41f681330256419c442412b83560fb4056821b04923a5c095840f1d3504ae10d83ed015a0924706821d1d06065413d852f004645142dd81bb1b82040416784170fda3a3c0958e94835705e41f6827b026602b4010821b002e06ac42c885704921a343b5885f03e220fc8a241f18d1a1be419b87c720e106ae0bc83ed04f604cc05681ab110a09240bd832e835705e41f6827b015a086c554878f0f0e1d147d5877d20f211040f8826b228a09940d58e41082e222c2f7c4851c7107c6056827b15521e1c3c4877d20f21fbc0f8817907da087401080170d6e18b432585ef018216dc7a588708c970fb413d86b70c5a05e441488708bdf09ec1f690710daa05e410e851d0a56086c14f85cb112236247228ec70bde03cc1688573082e2d9a220c17907da02b428e852b04363f2444484411d3610ec2e5444182f209ec010821b002e16e48a2889108820302197d0790f061e043be87450eda203c0d486d1106222742208fc9112d05e610e821b064e061c197827b02f20bb627882ec82f3087410d8327030e1ad4054864b02f209ec1948689065e0fb438c829f0eb11c660ff90708d6b1d24325c21d04360c9c0c383ed0a3a0084295801701820f9c6c442ed89ce21720bcc21d04360c9c0bc81870e320cbc1f6827b026602b41b080210432005c44d888110b213ac32588310182366c057874b1ab60bb46b7464b8266087410d8327030e216413d832f113613ac38c888106521a241f682190e92104c32583ed04f604cc10d86b51d3616e414f889c8d6b04cc05683ed04f60d8410e827d053e227437a85b90d6a3b1c3ee880e8e930fb428e852b04361d246c443ed84f604cc10e821b069a0d5c6e683ed10b109ee099821d0436228413d83330696224c1f6886084f702b409988a1043a086c41b824911260c9c38c818702f2220c43081f110fa0c0c13d878f06d920de09988a1043a086410d8e691d063a141758883106e400c468831510a109ee0568361043a086410d83031d5e39c474282ed04f6074241cc6f922de2aa441347dd85de1f7241bc21d043247fa38cc21d0432086c19483270dc61c62325ce691c02099473e4511815a086410d8249068239a2099c29b053a04cc288883710ed144614e852f043a1474010852b0436005c75d864b0e1e06841bc81d3064e172c06085111b1120de056821d043620ac41b86d906522ddc438483783422d7442a4133826614bc10e851d0c963aec43e4835843a086417d82f90db620960ea83788267087401182190436005c3878ff903420de48ff885110fa218409981d31106048419383050a2237223ccc205121916de42b80af105d12f61048fe4815b12f414b80ac8a4b149419c835110ad1496438833f10a914462888871068221f2288c3530672224a279c21d04323154297851d0a56149480191ff0a210aa60a6807884531c042e98fff14f902b642581ff107612f44338299088e0ed405688350ba608a4417833320ce44fc2dc85b7107a0aa441c84f3119a209a279c21b032a315c20183fd1aca11f4279879907190aa62728836845321b425e40ad897a219c10e8899113e419c43485b9116e02b419790bf116213a442d40ad897a219c44f90270f1a1fd43c7873903fe1c0444480ad01863c842e685f50ae644040488fd31086130c45a40ad897a219c412821d041e086410d904d01d202ac056827104d637f4704804f10ea0a941548bad045121a625e8899113e419c271886703fe086410d913f10d2173405480af05263d3442d489f90ce21b46e54899876a0dac25e821b113244945198333069a43c4134826f1a8621b444984fb081a385c707847d111522662e981ff0e02086410d80ad113216dc139827104d6409c6fe878f0f1a1ce43de87f51ee211342fa8c53095e12c43f4489981520dac25e821d0432086c89f90db11960ccc878852d04ce09b4271886d1e9a3d44704830105d621fa425c4bd10ce0a642238295109612e444c484b897a0a5442080911182212c44f48c18432148a425c4bd052a12dc44c483b897a0a6441d84bd119e0a6414a886d113a1c140fe80cb112221bc8c59067209a1e3c27180a9015e1ce442f8f7100d623048b1884a918308048bb88c1137612ac0a688c4a2c712e446049bb8046005c0ba8138919f219c14c88b2919b13bc41b4335913a1c1446788910a3a14ac2e5821b10be36242788334919707fc80a47598eb2217c46789bb11951d6638185b910c223340be8758a1e321b476f8859067e221276fc3330696215a761c1fb06e9373645083411109372e199888890df2274199889090db087410d83270652077c3728f2090d707ec8b1486983f643c4061913f0b9a3c82433c0dd0bce3c8225ec4bd10ce110c43444bd897a21a4433c4b510d512f625e84450541) (ReplayFast.packedGroup 6 0xb5c5f047a78926125c3d38c1c905b151c5db482b877e0edc5b4482983c626ca002c005179d19062808503032115161de85010a06320c1e48c8116d1125e2498f6e87c71514168864083c712c42608b148007000c1f184970a02213404881e28007000c373c6df0dda1a12001c00303d2076c12181750dce04dc414449783d214040ed817510990f8e24b800307c520a64148bb102ce2d52414c16302ca2d92373c4970006418227fca11095e285a24bc46909fe327424b84ff193a154c2408bc1008e3de41eb840d01fe2e6227fc6df0dce138c27f882b0d8913fe00184ff105244c227fc4e509fe13bc2768a24905720ac418882d1ee611fc5e6848b105d20c62398471105f102c649482d997212242058c889057000c27186e70dbe20a436491309053000c27f84f118dd184654c84e913d10e7606585d320ad092e7d68b2e83c7140425f8b048007184459f84ab03c6138c0ed81c30382184459f80030dbe092c2738a9f068a0de457c424b89fe2cd41a98a9880073dcc27f850318e21034201841318d231b463d84710996000c5908b35049616e461f8b31021e110c5838fa1073a31aa309c93109da24fa308c4e303b6078c0e186e70dbe286a302c29904ad17ee3088613191241bc62145c58c0a17ea2e0c5c10b8a0bba413c5c30b9214b2411c82312ca130c5294823896e12e44b446b7a176043c7a990a902711a8635b81510945064e0c986a118c60cac0528f7d0d39203e21d82a0900307fc2dc913e8ffb02bc83e47fb8b261a0a3f6c7f11f5642723eec65f0d011d0e0f780af0e851f1e7d2865f17511f0e06486d083531d040d44783876e365a0b7c32102dd1e062a586508eff2a142558a828edb15242e5474780ca1f0a275c4eb0e8d1dae057904c8eb308047e381bc8e973a0c70f82651d8d0b4e72382d31c3d1d2606d80248e670d2c833471989fe13d438d8ffb0de102ce05980b906411b460fe8fba8d6f1284424866305751ad6034802480df07d4037901322351ac602390fa8aeb15d485745678ace45ea352c23f05250e161c291cc81d70e140754699870a46a2325c3852335176e1c286988baf0e148ca418d870a06322ddc385191d16de1c2897c8b0b0e142c24531870a1dfa296c385230d14ae1c291728a4b0e1482c4511870a3d0a283c385225d02d61c280b489a30e1485a407d870a01f200ec385003913361c2850688830e143fe40d3870a034a20bc385206d0bce1c282f287db0e147eb43e7870a2ab21bec3850bb50cf61c28a66866f0e147da41c7870a071a19ac3851f390cbe1c28f6086430e147af431f870a3d8a012c38500490bbe1c2853085db0cf418f42ad90020dca13ec4e909a109ee32f8c40844b0d04368422188fe3a92107c4710e6507c62ea884e8357019c8de417f8a76454206cc0d9193d05e629d837c80f7052403d412b8e0a437a082c38504f202b48044073878201ca011c4872275003e10d80ad001e092401181050c16181c74c8d89015203e4221843b081a32ec7478e91077220cc8f288a2820b086c01180ad001e092470682191cd204ac0708105017a362421e8445081603ec65d8e8f19fa3a442a3804f17ed003e056827902f205fc150800f235a04120bfc29d001e181c0bc821b043a17740118d89015220bc05688850e0a2dca0bcc21d0436003c2ee817911221c0405685d5020a02f401191450be61fec3c8822482f3041405e8179004707c419c80ad049206ac07081050432086c05e91450a5a05fc21e84450802102c65d9139004609b42a38d6701f6333c1dd82208047041400784fb21d606240ca86a30a5e0874011821b1c12384c70b851308ca38520f8c0ad03e217540d58105043a086c00785dd06c2086405e84fb21d645142968189087a1114380888f1112221c2f980cf0ff21fc43de8fab084e40747e4888d04c2099c62a8d451aa221fc26682ef0c7507c60d5821d0436003c2ee81f1053621ba0f8c29f035706ac19981f103560ce443941ab843a086c00785dd03e206ac44241f1853a04ae082800f235a04aa0d5c34510e10416082821d0436003c2ee80ad0042086400b824910ae06ac0f8826304ca083c060882f1b12356c064827d0c0e22443809094841f0a7c10e821b001e177442b821d0436003c2ee820f015a087410d800f0bba419444841f1835602b412480210432005c700827d10a607c2112d027041f0a6c44241f1843a086c00785dd10ae45146c48d490b6e171c448829b209622120d5c21d0436003c2ee8524825702b413c82a0820b087410d800f0bba02b409581ab110a3b7c08290270f0e3eac7e4843d111106ae10e821b001e17740568021002e0a6c060882f228a04cc14e8890825704ac14d81ab025603e410d829f015a45140f8889d0baa1c0421e889713da3f220f8c21b067e45140f9817b204e1e1c3be83210daa10f405690270f0e3eac7e4829f227e22ca0d5c21d0436003c2ee85250436383410e8e831d0a0b0c42a412b843a086c00785dd015a008400b80c1228a041409588270266217c292817882ff086c8ab8e1a82f3003c10d85c71b1104ce2ea870113da3efa095c21d04360cfc7418d63015e20c441a882d054a20aa082c0170042030410e821b001e1774056827906d63b7c4318d88801f02b410e8021041e086c00b813304f60fb40bc812b0356)) (q (ReplayFast.packedGroup 6 0x1e0c6c683bd1b211e0e1e1878295e32bc472483bd1ca12bc61e183b71cad02c6058899509622bc2058c4b901612d3e5a780748c27184c27284e7126d2f5e0fc88d897ab13b47e14bcf826e082431f4bcd82ce05946714bc19f9e05946654bb99f9e33425dbc6711af52ed659d84f1142d2ec62768a2a975b130c49a4ba9890a121c2408f26974f159c1d746698cd219941774b9d8aba35725ccc5db031a137a2d5c5ab03b52e4e1e483bd19ad2e3e2d282ee97132abc1838ae896e70d5c4d34a6782ce299a5b6cd0b1d9a0eec7674b6999a235d41dd8d7696cb027c06f4b5987863b32556caad0cee19d478b4b5596aa3c041de8efc96ab0edc1e18f06967f307c5ea8d27077234aa45fcc87167e22fc6804b3f87720eec6814b2da05e281258ac52d0cfd2b8e05789fa955b3b6c3388ed69553027489a8256950b23342e54a6782ca338250dd0e91a1527b638386c69377077c0eb81c0935b1b8c36c867e916b26b445a89fa935b0d341a58a0e837306e40d9812c92fb25f41a6834b143125f657c835713f924fe16d910a82b30564096490d8aba39e2478c2010f89234676d82e71b91233e2ad857c919b14b419b48c5807a423c85983211021230635f86ec917723c41ab892c916f12447b748b586ae2baa2bec5390af922ce72183c719d922c665b844085bf0b7c72348a38b261c347e68ea1093208ea450cc410d06153c296489f8b6e04b207bc10f004903b607b80ed025922762a98c469137226c44e88d5024e234a44ec123024a23b244dc8df1216048447948999132355429a8d52913314ec2a08da2912f126c15c814f1119225638383350d89224e1908e02912347741b9488f814e0092446c8ab05fe158c2cb45098dd2137a229c4cb0a12142c6188f7b08a5222e18f84a2911300341b945458a8a0aea441c883111236641318ea6911309941388d6687f716ac1fd48878bb6137a442cf551f723242006c4bf0019220e6a68e5904d63842440ce171aa209ac72f487f89e2139c504487d831e21de0c580248cb71a0432d82ba90eb12b453c4873814a318a438c367029604b2068c0d701a2111a437cc63124105b61b4814d040214ac3e2816d010e16da169cdc705a636ba436c14d02e121a6082829290cf0a1c05248638856402a430c06300be04b242fc481129d118e613846290bb007c09c485b8c7e12260d7812c88ef12947e58151027111ce01f883688e311dc2388df309123782238c47108e637a223bc4771be9216634b86c890af16545fd4855814604b2429c205201d21462a782ab1842186c30e85c50b95212e32f8684907b20f40b381631b5920f6675816519b915a632487470c3618742b44747a2ce1922001c0030e8d159e00185668b8b000c2e2483b8006456241bc00317ad20c600191d49043000c8dc48118006433a17ac00305e91ffe0018cc8857f000c15f45e580061792078c00301e11ea60018ca288c3000c230477f800646422dec0030b791c6e00191788a57000c29546f180063d72311c0030c451bb6001918e8dbf000c8be46d1800633fa32bc0031d3918fe00188ba8bfb000c3d445fb8006195a2b4c0030bf91516001909085e7000c1794119800604621f3c00307cd140e0018fae8a03000c4104499800615a219bc003066d07ae001871a83d3000c7c04009800600220edc0030de104b600181ea81ff080440840b189562682047c52d0d01001600182190d761afc2e1856905dd000e0028003076e07a40ed83dd1095000e002800301620f0c09680ff011e2fa2096c12d03b5023e42880048007076c0018b9d0a060f5424c8b93081e023c6504499800610445ce40ff800a0e2c24c846b10a5023e0ed850307aa09c45f4400590620012006c4af1509001607f8499192617ec0ed806b001a000c36f85010dda140c3bf80b10cfa14dc3388545109a18fc5928b050ffe023c3f28f59000a032c368477f81fe12640ed800d0a020f7441e86e7895a2a5a320c4ad165903fe0018b9d106203fc2088b8e879f06ec09b40ff879e03fc4188c9d1912140c0ed83d51906124c00685010c822a5c25a877e8c830f740ed43cf801a20c41e78501193a322428181db03d20f546418493152d07a641881db0a0202c42a286e7109a024458241db83b6190442a800d10621efc5b441db9076059c0f481db02ea20da42ac83b03d2076c5ac817502ce20da429cc9d192d21460068a6e8c8320c4320484f895e2a5a24cc3cf0932324c5e6846b1ee632e224cc3cf090611b424c8bb890970034280877e908712ac25c89ac907f2b8c258899a907b0034541483b97ba313c0018b9d04da09bc5c4841b18c120e62c482ee906f00342808975105f12ac4bb482b8a42193a320c82b076a1514058864116da0f14641472f805a1cbc8714545876a0f0c2a2472f9f62041e016872e801b00340838c65189e0b8c5ee4807803e0972083c82f001a201c61d8003173a043c08390f918c22f741388b88900f003440382c917b91e9e1df87a6906b004484d4831800610245ce4807989e003600688308e5700fc048872a801b1bb40f4880705fe20d411f800c900f201c4174835905e1bb40f4822305fe201c418c83118020b645f04833807e04ea418c2dd05aa31fa403cf53100e2f641608be0905f20bc4188bb105aa2ed2418c2db05c2313a417cbdd174e) (ReplayFast.packedGroup 6 0x1ad27bdc4b706e53dce2dc8b0c8757162c1d54f63984e435a7b0c0470c7d348e1e48d2299ff33fc1ef471184121c441bc40b3801e02ca7afc21b1d3d3d760ec8f5b83ce05d2280c21b0086027460483210a013d2e0eb8fe29e87159460f425384a60a4a427c84f06e53cfe2fd82ee902719a417f43ab984e0eac409856b05fd3c862f38f209e47197c1d84f2181ba0a4a783cbcd04de20f24ccc34d06662662263c66905f50e3e1c784c69c1709a41378e0a994316a42d681ea826b04d43b1810d021603b48234c93994238d231ec63d1d2e324c71a4ee984ce382a647c5b91891190e02391808c7b3a5c647907e8a17190c285863c9aff3e247cf844c976f2edc6bf4ee3a35a193276fc4b713293b768d681369d8f11340659080855735641554ea7813a3a961458de69d3f19ec33c8e9e9a1f0f141db8d0e9d3f0cdc376878092ef12b426089769d3b16e430a48d191a2389a74cc48f05793a5e6b98e2704e23b62105c20b0e1e0de274ac873110921de194832b049e21da632d15d144b13bc2768a248c3301b4844451b9e7e146c2408618975331945d44da384da368a6cad11d1e2935662938d948aeb124c2ba40b19ab202c2749c4ab0972271a662d14519893a46862868e9afb35f472a4e8b996e3c126bec46d1c9932de241846d1dfd0b4e247833c859b0b3416945ef8bde36ba5f4c6bf0d762fa244ec6830cbe468c5d9889c93670af465b85bc891f044c6be4471891e11c424689b29d0b12c4526467f8dde1b8433f4e838a9e20c435d85ca87f71af434a83fb083939e683486211a03045c0898d01057139ae4d58a83024228122d5ccb70dd9169e2d385aa88b7116c8df4415882a26aa659c315196539a600783369c930d5c1a58a7e8eff1b0c8a446d38da61dfa70bce171dc60edc7744e17877a0f0c76e4d3b807634ea58ac7071629385638386c897d30d9c5f44c5198a2213227cc4f90389384e27784ed141d341601a8d049a7700cc01b8d3a9aeb1c1c6ba4a11942212c44a74d958a32172a002c5c900091dae1a5876a97ef075c6ca40f1813203c22ddc00f0b7514ae100852a93c70d144f1429185222fda458c5f911611a962f386a4829f053c82248598e162162707c03b21c5170600785c081b3052406c4dfd87b21f326fac08b010637ce00780248933088c24c41cb830e072a6f0c34d209103c600c80f09197174c46542f586ce0bd26e6c20122ed0b8e17082e31ba1319623e8c6497532ea48e549a9801e26a2632c48318c9372e25a884298db1bf437b8b0085fb0bf4653832e843331b410c82f89b8f40f450049b388ea26cc7914d9b9fd213826ccc2f905fe08743344525994e14924d8c30f13612e265c483031f6536361df8edc93074414181830f130536261c286809afb045c09640d3801e034a587d1df15d212dc570431f863e12924d4c37d161d123e7fe848f1f3211c2320cb05096a12fc32043898dee0e24282475d8eba26a425c8b029af7197c5d946678cce076a6bbc7090d9535d62968b150d76076a6b6c6ed1525359e34b8c7e97331b94365436f8dfe0dba24cc14309310ea600781c3038a00fc2db43a7874e0ea45cc450983c2142267ec26319f935466a882671c2d359613682611ad1358e0ee80a7065d357650189e5069a27ba5c5cc051715355619f89e49a9b3134615826117b5278e199834b13c5350e6b98e2704c63a12616c32d031615141944bdf9d2e36141318e4097172f7c5c5826318591e962788a048af714e43d2857a82b3140c0ac477f8efe464c1774d05807234ca681ce871aea098c7144d0186ca04b2665cccb04de332c1328e98997332e467a4071805a01c243fc87f205e283a512c4e5144933fe032814d0765327e64f8e049947328c132826f1cd132e665c8d0499cf3a1471382651db1337601d91c499af09941388d6a99a33344673826919d93346132826f19f9332e8638e18999322d40c38ace998b36246b6826704da386a65dc27104e638ea404c515101131a663485069973098468f4ca39bfa09a47004ca19d16098476c4c9f9cd6098473e4c9d864200940048170992f16b412c4c9384da35f2647c26f191309c46b94c879aa609ac70c4c83a29a320c1358cc49907351c1328d6098f7138c833433198f60cc2640c51f04b531ee1a58357067e2b4a567cc7b15d60d045674c7f8e121b1a63dc34d06662b6255ecabd1362260c185899a94070d141a8835314052af68aa8309062a2af2638c373097e2a0a637ca3f1f922bb2636c66905f92f06334905097732f045dc4c6b808e45d224ec49d03b52c3e2d882ee918f028c12e445d918e11745874c69808605ca2a1c5430a8e3d6c7334c65975237d2630c311060627ca510ca0113ca0c1c4f847718ee213c42738a208d3f1bac36e86808d371a6c34f86988237046c3d74c558dde079c2534c538ce63a7a627c8310b95311e387884a988717242e18668987f1eac8e989bc9877402c618d1c30ebd307e00183b08cdb1bb432785150cd9300610181be97f7450415d4bf7a29e075c63b851f0da12fa633481da97b32f6489e83c7220d2f862908f9697bb1c1c32b4bd99b1a36441e08cd4937f3df435049b3891611c2247c471091e3ff2489c91f11be0c2448945a18b421a6c17746f38de62c72333c9bf0cce0bba379c4c3136513ae37984ea8f07))) (q (q (ReplayFast.packedGroup 6 0x2a664648c2f0776220a45fccff15320912394c729117e098c5ec4e5199de0f247284ee7988a0a4c7908ff09d0739147818d1f0e5e39f2580c6e30db23a0a4f1c9e31aa9165e29085190b2e2c0274acf431c973114122487590ea29ca66bc2731aa5321e7258cd7190d33c61e483bd19e1335e66b8e4a9d1f12fc43f4bd783fe2f5a648cc911d2a3d52724c2651d1d26fe42489be978700bc2a38bc29abb39246ae4eb18962287a579c1ed037e4152275caf715f2247c57984eb13f92f5e0fe8bd68a8b3f8c2a248079062201a6d9cee705a23ac22f2c3850a5a17926cdc49904752ade1828ab68f6319dc3d84d6588d636ca54cc56f07bd228649a84c311bd0c5618a83728c07180c45042e59e8e0b9416c82d51cc11bd67ce8a98873b1bd41ce4c7da1920b8a22dc0b72065094e37c918c81ab0354129415182a2116a148c1df05211a9606e86a4979f0f5c32140f7843a03da5c7c21b171d225e31088969693176c6cd466d8db619b222ec51908b9231600788c48e331c1c38c485b8086216a2b4c54b0ad12c961b18bce944b289463e4b218c2631f427480af164242dc59a48398a9220e2515c9b509862c92511ce8f04c63602490cfb90d2a0fdc36b47af969228ac2738a228d431a8414a87af2182004c6b247af909a23443d782e31d76367409b46a1854241b41438f130826100420781c509ae1b5c7dc88d11d763594426892101161a841e88244a0db104c207906d1e2704dc789506d838a213446887af20cb367475d406987a201a26b2c8d105c6272c75d4d5185c6021475d4bdf9aca35445ef506194a62b7459d8b77166d416689b8cec8b7b0d8c46188590e1616f282bc5b70385414615089f584660a4a4f1c35113c60ce44fa4bc997920794865504b868a0ce41a98ad2969313c42748b489b3b043c0428d9d056d3ba66a1826d1dd1412638b82a09cbb120c72e50478b4a32c483a4a3394662a3a673c1f919cd40de15d82b9022e3f7a7d6c22f054135564f18d5514d1204638f8085029620426b2cd6517bd3dee1178c269e270b8c468c3731ef63eb2172ce4105ba3c4a171c2e305bf40dc17282df1b5d0b9616c82d71b710b8e46882e31c6e0b946d6504581020092705c6db1c152b1e2558ac6a07b0f4421b4fff8e3e3ffa477c1fd11dd3d1e7a38ed48b431684196503785b60b5416e8ddc80b7016c11d4b018476091217ccb0105f13bd677c86711de9404e11f8c26a0130cc45564fff9d760cc47fecaad06e533fe67f817490bb0f5c12247af90ba1eba7f6c23705fd0c564f28315128d3fae24782b69b8f371c1b94fb18ba617544b14c259f62281c258894c830b06147a68068911704444454bf1802a30925d2cbf1033a2e923d9c5390f653f8e1b282b69faf1ea40de4f099e0a3c241dd8d209f6b3ed40e245d78bae42823b4d0f30ed23efa550c4af15413f3e35d86bf0e353eee54689e723de29aa5dac6d520292ec65da862389de2ec20c2c00f030a373224ec62309393ed609c810d03853e667cc8b0c9ecf1afc2d5864e95b331143af8cc688e33fa464c8521110d0ca64be8331065211c2498c1df03ae06f21a1cb2112622bcc4358b3086770d0c19d906d141d0cee1aa833b15b1371e7b38dc69f67390c3388e469f63130425689509f031bf437b870116951d2606b874891871b7446147c98db61f22447cbe3078a0f0c5ba41b7836e06c4096485d9f021d7a26bc01310b912767f984d7093a378a1d2c3a5086610ac4474faf86e63eb626189749b3b18a4866419b8336367249bcaf916722c9c43589369bc7188c7f442219bc6088254cca9f09ce2a627cec4e509da2a9a7ccc4e7160d3cce1008f989e4f05342528c398db63e72313c75f10990ca66318921065108861108f2708d63cca194c329064e189c61c4fa18312136a7cfc40117fd3e7637186eb0ccd06160e18185082d3e067c089209f3307147ee871e9f03318c7aa4f5986c24692791ce3d012e3832705c6e30dd61bbc3334d019a020aea581c6350c9a22d443f84fd1e25232e57b8b3711962c92437c86f2229201e2b382ee864b39046d7819d1a910afe2d68325100e0afa561cb0d140a249485b8b028617382c185831106062b0a77bc02f009e2f0a705c30b15620c1c57b4da58cea19dc6d247fd83fa1ff26c8c60b048936368ad84e09ac70fd422c82ee86170dcc53b830b14c5343e01c802f19c12bee19a86c6958f2b1c1818afa8cd319a48214d0d86423faa67bcb8919ed215604f885499ef33dc1b94d0997c61efc23d4cf794c20c2c5394bd1802a2f4266ac0bf016e0c825b9c6f1208d05be05f80b702dd25665b9895912952dce1a58b7299a3334466c83c319a933461e283c91b212cfe59f88bf04ca1ca2557c65d1e45260e882898313360c145574ae3838210440de490d95c62472355c55b12191aa63548efb0d563bda40cc6f9103125661a689589973334465c4ce9814a10724d8cce91fda26c41b94ce9a0e62ba2580c1e51ac515f64d3831316010e7e1c8839f0af9339e0fe81f311a5324e6498e0b19cd268625f89d09313262441fc83f098212b44d04989930625dc26084ad060626224ccc999134e0d044c8484f909e3d6249dc93b05ba0b1c674493b9a120b0c67b48439a1e3634686441590861052427c4b7095624ea35ac373096e213a053c0a709a2) (ReplayFast.packedGroup 6 0x147615086830a320914117818f9aba2ab4394410b821607b42a7854908bd063625384a30db61b8c26f882082170a5430381ab1832152428a8209031a09147c1810a831b0a5430381ab183207b42e4840f0a9e152406d84130aa2021c03f818d0412181c0f681ab0802111c2a785490d0614740c78c9d17ee47b4320418f8d06034421b86eb214219020c6c209088e1a0c28e85190a2a448c219814d0f8a32740b8810d031a063c051880d1d1e2f7a406c46504424182394cd5106e513ae01f817083db17240f6860708721004207854f0a921a0c06d85510a3216cc3948091117e319c1048bb1119608847f98fb91ffd07b630381ab0a9e152434185b30a32154406d840f080210e440686a1012205343418fa502ea05cc0f690091f723fcc110897d068613ac49b8b211895203621c85510a921ca404888b907bd1ca6303854f0a921a0c0d586a08cff267c33b86751cc914a617b823a88b73e5c11041ab881e0a6c03d80db026e03e422d80fd01de153c2a485190a2e1a0c14b81ab1d3209641718ff11ff906ae200854901f6091414b854f0d0601ec2a885151f7214a41ef805b109a46740d545298a9e152434180fb01b615442a485c91aba2c0a06dc54f0a92036c03d844508bf1a0c5b7445b8a9e15241b3867f180a25b460843a99f3233ea085c73f0da1036e2a785490c0e042c209840f01b60a54846851704b21a0c28e83a90872116c5b78d0501fd0ea6102844701060ea206dc607021646b4209840f211a100410283630a9e15242a885170a2a091414a880d01b6111c1ef8c3b00b5036e28c843908b6228439480db08be062426f8fa1037e1b643728de288bf117c1108f4681b7147428a88490476004406d8529190922866228ad91eaa06aa0b6cc271099042e30385b30a92153c2a8841308020a84341810b048a0a1c1478231051a228428e8be502da2dba450c245045e08c4341851d0a2a10e41ef8b13073605b44b68b831a06269460384830e0628ac6bf88a08217181c150840f0826071428e810b00fe33f2085c03f0a9e15243419147027243ec049810b07a6128c4264d0580fe105a67ec1690a5533e66ae8aac99e733cc2428d6499e739342378db08bf31c242a586bb0b7e17e44608f3e99a33a6415e801f01bd0a961528c3c80df03242ea806e994f0eac424482b99a2413c136826710560f2470c42fb994e0bec31082ee999f34d469e82651a6532d669d8d04993743740f84c9983e2406c8134c2b8e0e209c2e18d8898232e1c5ed826318551d1e2a5874697fb3d5c770846b1ddd2e6636e8b9897cb111c21b8bcf9826392a466c549119a46225b6c48b14b921be03f873e88c7118c4374b6989f60712582c6071831037e02b80de958f0f141db8d289153333c415d05904da33f205cccf1017233ca400d0d314191ade7ed841c8b5b13044bc456d8b5a096a236cf511fba1ffa1a7c94d069e266a039c49100e510c63df8cec885b145428c8bfa877743bc24a85a0845b1a9c586420798222b9a0e5c5d3100106c603d844516dd01ce4418c8700e62322069c3bf1e5d02e61df8e568167197c1ed408d8aba08b203dc08d1eba0eec103807b017202cc2b640a7882e05c203dc3bb0ada04bc09880d3047e023414b829f01de111400781b10a961adc0e58b690b0e3a7c03d873f0862330421680a6836306c400783bb115215b20d8c0d31056326c222856d179e0eec14d823f040e02340d88f4323fa103c1dd89ed09ee32642368bfd035a09bc784446d82ee056c14f80e122ca11b47418f73161111b62368c0d1d1520ae222856d01a603bc1dd829f236a204441583bb001e22a6098820700f6415a415cebb06e606dc0a6800c8dcf18f42cbc30b0d6a12dc563456d811a05ca069c08d01a502ce09780b281a7034c39f83bb1e9e081c14b82450da21454290882b0ada32da2a1ccc70489034e10384451f461a0c32040b38166034c42d446d9a3211b469043bb81f60eec1038f5a877703ec07c81731cba2f3c1038fa30e7e0eec1e88e9487773974222843d0b2e003c2a5820702ea052c0b98f53047e0a6c14b8fa30e7e3d2c31f801307762f9442888b10b0e19e473443bb801e0eec67f8d5d17fa3f9c12b8d5505aa150a2cbc43d088a397414d8207052e05d40a58fa30e7e05cc7a5807b053e18fc009801711523aec75f85b30a92430420784010b2e32d419384710b8635543738fba87772c145fe8b6d19f20eec16182eb096a298a582c54b160a161c6628de71d3d3c261388d83076e3602454cfeb010a18a429388a89d7f47246624e5d840e05d40a58fa30e7e05cc7a58f61048a0a5c36885150a4215b465b8245198e0f7c3204cb78d062ecc32846e79e1232dc3734d7d9cba35f2744c56707613a1e1e283c319e533ee2288ae096d346d45494b03a09e2c0a3b0c04f1a150eee75e8d0707763afa2a1cb690ec2098c7448e87077633ea0bbc54302ed3fc66ae82cd0bba35527f1c553232d168600785a0996b152414f82970b0e22c45424bed996a09c45f64f9d84e633b27b3c8c9185e0f1c6434f4794862b545848b77161920ae28a882a97cb193414f854f087a3d9a191c0a306462f9474c44a99c1612a2789c621206d35765018d5c99ff447c7f388b497b30d141a889fa95432a841b94889a08e12522cbc5971d7622222cbc5970109)) (q (ReplayFast.packedGroup 6 0xc740158a5f16f500ae18e8a6517361ec45a9911301c2050c015810108ea2e1c61481610e5a1cf409482db16fd06fe18e81d903c2297c0df85730dd20d9437083630d8a0cc417183670c1628b2080c10102062e1488b8b9694cb10241134a5f8e4e190c11347b1a1fe089a393c443088a30621b3c143189a0bac61e42a580fe021c012422786ce1c9c3d88227054a2e7a3d8c72706ce2c145ba8a5f0e4e0d9c5fa827119851c9e3938a650e4e2f6c3d8827118bd1ec63938b0515151c9e3938be3006a1ec40a14b578a723e4a582c36700d62d82545ca5f16c5299611382a5170d297e07d8b04920325b403d89008e4f34b4545436794ca2f8c0a1836706c62f6c1218b5714be3d7454e83c50e4e2af43d08f6d07a22f9c857849705d6454a52fca6504862d5c5ed8be306ce0d8c2ca8a5f078a260a532cd33151634cc138826d171631e252fc07b222528b61b3836906c628b452f8c9b14c92de616e8a5c80e3050c5bc8bc718be013c0b082db00e134ce0548d2d854a089a694cd2904de09846e14d299b6e09a46d447eb8fd644ca684cd2d07923cda681ce0b063d33960ce8d2c833f0f1c8e2419b8336067c0ce8d868337066c78741bd840a06f265ac9bd136a3fbc4ca4caf9f0214125e2c04f078e2f12648c26f1b691fae3f5826f1c91312e6668f9d19e90a162ea82848aff156c1de857e866b0bbc19a88310d952b66682825a8a5f1bac297445d8a4e117242dc2a510b503560078c4a8043008406a45a98b52340a54ec02f15b10afe36c82be8a0301ec28040f1854a03c2179c2a505e515b62b68a9c98e70e2c65a4c558b4a403205ac29f0169030602180c1091306d4152848891df07fc82a807b11dd0616100818485a70da4169439f8a6a0e7a616c54b1d3d225e2a588968da70d9461643fb8d760fea336cc550da514be377866c88bb14bc22e47198d2a1c62490c4f512412dce1528b72857f1b9415f4135854a04d243bc00f10ed316e2a58f5e97d3153c5f44b1590aa096a3b1c00f0402415a38dc0471ed106ae2e4871b0bf630aa05ac0fb0169055e818887e816b0a5c0d585a504b6007c00c9075016a086c82382bb1e8a14841228c2b088a46d205ac21b0356172462d81dd03aa02d420781c3162a06ac2e48c5b081e102c0ab807b052e169412d9075208e32443b1869704420b8c70a8fae98b7169410d829704b641d48238019003e30d440941ab8356125261acf4505de08dc15d4c05980a2304310828b208d2c562a785a504362c548728c050d761afc2fd82ef0c420a5c8234b15852e153c24a8b152176222258ac21b0e0e169435d8385093203ec12245e58e0e179458a4c3388fa439a604c2d50f7d2e266a98e1904ce457a2f4c59f0bd115ae25284a30ad60eba39dc0e90e763daa4c6c6fd0e0a2ba2498c4ed15c1009e01380c11e79106e4dd841b1261223e2a785ca8f6315743d845138a2637ec6dc826f1bb9144e4c68ce5111e37e42898ce4911f36e44478de9078e374416f87be931b223c6f48db90076090c6fc823d1b7a15743d88dd0911f36e42058dfb081a09c469f459989661662397c3ff0e2d144e2058de9078a37440b3823f1b7a36e4397840f175101866228f2100c23b9a23dced51da63b3475785131da10f3e0dd863886b3425c5cc8336854b0d640a18223054a090c6c842a5853e0a944c6836506ce31f462d42a5863a0a942218358854b02a47f1847b1712223c1b38f531fc62f8c60482a508fa11ac61983cf14d643e2152c36506ce0d8c55c8ad514de2b441524c3398e609846194b899fc630d40548c091a120d9c1b191091712353261acbe3015211ec60483c3186a03d4582826519850f3e02183cf21f632ba354c6a91db63b543538ed896cb08dc33445f98a9e17e47e74861a09621848494a698402003c0e081c51f8e026c0c1803d208921861a0834d14d11ae612181728133080404c817104aa166a1d4ce170d720ea212ac00f19a90906833891e81330d940c382550bfa0904100812f0262160c04c8f4c84ab09547a7886084ab08041b28187025e04c42c18241013a095486a4583801e0f9c2834241825e061c0078ff90482160c4308b65037604c4097818706ca08040078105049e3f5c2834b6580f60a82430c1871b3a0c9a120c131025e061c1b2820100f6003c8548f4f10e22184082874916ca09047e690cc8b071c342c1832b0cb73d4c32d45838b063f3268cc2a11a0b0a1c122498d8dde263460c4d03851640123b0c7611ce133f667e827104de356a67ece7d04da357a67dcfd31ae932161718372989721f47ef40d585de0fb406a4c3ba292331261cc70f1d19304634c89ac894330e42504be583ae07940b84927925612bc4934b21803e004c1278868960705cc4a74ad9878a3e6a515ce2514562b646b84afb82ce2112515cec91c4a09bc5154ad984da3b22535c07b025e2f42515c4131d95267e3338e8892fb40a47614937a33e2132465c00f0e0e161c2c78afa917f191434c48b98db647e2450c6970d9508c611882a0901b0a84394c28d0489063e362818f03d915461998a6a8a3b097412b851f0b520da419b41ed935a1b120c7c6930d221a62085d1ad0541036e30381ab0b92153c2a480db021614740d5860703da111c200810b05421c5c2e480db0a9e152428c8515047a448c6138683031d) (ReplayFast.packedGroup 6 0x7d452580cb14fa3dc43b580a902ba275c3918593070601e4527839b099e10922c9c83111f21c1452580cb0ed6275c02d81d5234e214422cc44314a10fd641888f900b625940fa852306da1e3c2608a4308a2138c3de87390f0e0d6c51c859307ea292c0658a7d1ee202a40ae87230302293c7a8838287eb290c418836b087e0a821c1c3f510aa20c447c80ad08b201e47c383830736292c20e83e10849164e02d896513ae04dc0d54523868a28c202dc05b10620a847fc885480b7016c52188550b2612b4620865f149913ae0a68201055e13ac7d1435f8122148a02dc85506be295418380ad0b2a2ecc32e8827012218ec122840900b518ee5d986e30e0e1b2a1afc44314a21c0441888f910aa0c1c51b835f16ba16e44eb809914721a3421c8a4b0ba635fc31d839b0caa19648508a4c911310341ef48559112110c42a4889911220c415048899046082442a8a5301223e8c2578a4c90ab294c25f8a4290a32954525834d039520c614b8830907720ec4c3830312e920ee187830914c520de2608a42906320c42228a42906301ec2608964904316e480a480f99fa3502403c00f0bf115c684b85710669144e14782a08047008c6f7851290030b0c16e8a2a8fff333c13582711b51132e7168e2f099638c23eccce319ca336a3e6c23d2086024a0d5c121006500ae01581aa866b00ac19a45838056160a3e5c02b19f50d6601583588bf300ac2fc47c5805621523d8c02b133d0636015818c894300ac25047a980563342236c02b08d91dee01588cc8eeb00ac744432380560c8a3b4c02b100d1276015849c836f00ac0db475180563c9a0dcc02b03710afe01582be8e7b00ac616472d80563d0a393c02b18b51c660158ca0891f00ac24746f18056313a377c02b16011bb601589b28b4f00ac2d346e9805639a22d5c02b0b55199e015866682b300ac0ac46e18056327236fc02b183d1b460158ba68d6f00ac460463f805623c22fec02b150917ee01588a281db00ac07645c580562142239c02b08e515a60158568800b00ac00245bb80561c62001c02b0005159e01585668b6b00ac2e24599805620ea2afc02b106d155e01588208a8f00ac3ff450b80561ea2230c02b08c1142601586ec8a0700ac36f44b380561b42249c02b0c7d123601587c488eb00ac2fe446f805617ea08cc02b02310f9e01583e688a700ac281433780560cda0f5c02b03d50026015800883b700ac0ed412d805604b2203c2891be109f60be827c874324940578a04870b0fbc38b437b86f634146108a2886f700ac10d864d194219ec34c86ed051628a21b4ca2509d213bc2788b3486cf00f46344365981e33a21b1c4230d6d0cc681b85dc863b004c7c643079ff23a84854807b1f590bc61e191d085bf00ac10086f104250b5e1458888858300ac42a8c9c855f00ac100889e854f005415782fc842708042dd41e78056152433d86790b0e20c41c28c4e833f11ac53741458f6a3ccc4e54107820e0efc1db8d14820f3bf41e28d16806736bc03b8dd30066376c20682711a7101de03b8ce1047a041a02ac55f00aa00ec109853f06f61f9c66e8b570f7e1e542da82650f423db43a887d90742306c8578fc9060e0a9c0a2877505e1041e03b8ce1020e067c6d7803b1b7600cc6ed853f1b920e440198ddb0a7e1e5c3f28b6a833f01dc67083c3020f090c6ec40779b5e00bc0198ddb0a7e067c6ec83c704e209946e0871d0f2a1e7c3cb87a11eda1dec39887e503ce375403b8dbb19ba2f145e5810701923efc0fa905b01cd01de0198ddb050e331c1748dc902ce19dc2c0831900ea01dc2f680c72099067e1e280331bb614fc6e48167047e3bdc6dd4097805635b2019c02b033e37646d7853b082634e401982c1076a025c6e9860707221efc6e4879504c60b8c1618f6d1b82153c5808dc5092a188435f8b8f000a0b5a04bc0971bfa3382160c09719c21f343038dc90056374c6d784131a7200cc0cf8dd90a76003c16083910f7e1e5413182df1eda37042a78b010b4a125460282ef000a1afc16bc5571b76159c5ab8dd5060e42ba160cdd3033e0f0c6ec40978816067c6ec8dd3078e01ac04b422797d2223a0f3cb5b171a12cc5d7419f8816090c11f8dd319c236ec1e28daf0a8e3384027884502ce372204bcdaf033e025c6dd419f99c236bc3f3879f0eb61f2c00784131a72098c6e08bd3050e169400c801f20ea372417182c30a9e30d46e2409799c21c743cf8d0f0f2e1f9439887951f2a3db41e385b3033e2f2c7ea8c0b020e1bec13c81e71afe089c69c84072186375c04b8dc0844f098c3b441e78b321e520f0cbd914e60d2c4f341d9887a203a0dfc1bf03b2391c1388f1883b309b41398e66837f355c6d3826f1b1506460158b1482870b5416082d71b5504a603f808710f901a61ee8068820305e43ab87e105b619cc24686a70a1500ae080836906ca1c9c113802b0286088c12283990a2e0964020917519890406206822680e34384400402b844e0c743d8911307fa10f420581e114ca297c6008101005601ec070872703ce1bbc2528c2503222e945c8827117da124c65e8bc7195201c423784528203297c88b8a65063a444c03d82270a9a1c9c0f08363020100ae532831d222601ec113854d0e4e07841b1802b172e445c52f81019ef20ff420580150a122bcc8e781be8057))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c370802502d622f438b88770f620ad45d48d5118e10b4e0a786070b4a036c2e5828b0802090c10d80b5117a1c5c02e87b108bd053e143828b0c0e315414a840f01b610042d285cb0436090c3e58159164202d46fa80910116020c0c5814f0d421a5c62a80b500d230147f3820d05a505662d280db0b96102c05a821b0dae231c00f84cf01221a8437786bf00d22fa4333820d02b1133e36b80190b4a231c05a821b177a11d445e87170f620b8c5d48c7088cf0a2c05a85a5043643943bd84010e2e22f20e3c6970c0e02d42d2821b08ce0a8414581db081e1b242a781c688cf1a5c233848b881e1b22233c37903aa169410d854f0c42001440982952182007c83441278246049c4b84125824604944f343d59d5636841318e60827b137409e8fa90bb50ea602386210f6a13ec8d943658e5e111a153c43d053e16a407c8561052e17a466241e9951a16e454440df817e02dc15340638bf60a7403183d5081a104421d84430c161fec2ff80df0c0a181c0f483651aba133c2454365801e02dc66a882e83d310341ea84110876110c30587fb0bfe037c38685090c0a100c14f84f9177a42cc8f588ab17e201e47e6888f219a119c43083a9099e260a06fc70d0a121814303829f0152091c04e844b0532478406f8365217215b446281e90132195c00d865f09f2119c1d4851b17ae016c48980c923ea1cd439b8fab0f1a31bc7e48253164d17ee6c880638c161a0c206829d047a181c14c860b07aa110c14f800f0c0a0dec0ae8ea10bf6004400c806300be2fbc0608d0d1306324a153c2a7004920be14f829901be0fd2402c6ff0a450f56221843b0b1636441ea8c4123ae36423b4c769078a0f0c69747699e520f2469346279d0e394230dd10f0d050efe5c98d97077e33622daccdb199a09bc669459980ae10da27ccbbd00b242b402b80c088f718f4649844b813a42ca216c6a51fb61c5a19ac4cd01bd0c7e6518c9e86033c840ec42f792ae252c188894685af091414c8d9a84af1654549421d8512095a0c1c239043a3d5431082b90c4e188410e82bd030644b4100844a843b061c34b85f705ae152c28b82390c420874180833505ee08f4216824f08f60aec7be8015109a166418f447b829e37d45b7442d8bee28a412d84f9003e24dc15d42f7a35a341412282a1085a1c2417b85ff03b50cd6087813909ae00fc56c4301840240344388e7885af08e485d406986b21b0c20981c51ea201a4007854f0d761afc361861f1fd21da48c9833480d30d64361841300d208e47a884a50c8101a635d86bf06b2076c2da854f088a0b5c056861f0c4201a216bc1a1054101a649786bb0d7e0d640ed854f0b6a0b5c85f86c3082607147a68f5100d208e43518195051e179c18084d7100a0a544b6840b08f62ff4568406988261aec35f835903b616d42d385e7051e1b0c0078f4d1ea20714157807b117a020403482448b4f01ec08543598c36153c32782398c8e08e435d800f06b216fc29685b486b308e400786bb0e0e0d64254c82703b50d6611c86bb0d8619143238707015a042c375800f0ed211042cf807b040602f45b490eb1f6a06242228047007e12a41ac437d801e0df228ec0110032006c2c19146884712e441740ad84f202b41f643fb8516330211cc707047213ec4504239884608e45b4435982ba105211cc423001e191432387070b320fec03d813104721af40ed83ed06fa042a11cc00f06b21d8c03f8587047209121fdc599084646b4383800f0c8e135c28e84fb17321b2c1ac8f4d07f63f8c222844320a10fee1fd89f503b1166627d90968847003c38384230376425c36586930c8a191c45f8cb68847108c07c91ad001e191c11f8605054208cc4514423884646b400788c101f219143238707048a19e42cc82a1117e0fb434985a70b61230621180f3001e191c46084fb173226ec149810b117e1812460c00f1181108e00786470846230628f88a389f60d6244fcff523d6164a3d2c1eb012d0bf607b82fc831f1c1c0c7405980b242b2157c131055d1dee2e185c70aca1dea168cef91c620b4475b456b9c261e94586448ba2ca0a7c21d8cc501522f4420684111e821fac01991e709162b0a1d6c56b075918167e686470c8a1c34007837d03b619743038605080626a2302c6070e1a027420888a10c09223e0c48d8c90ab152c28482ee90a30f4c02e908e9007152c2b288029097153c35f85c30ace0bba31fc63f02621d220a2c62102891ec62a786bf0b861aec3d848378942468c1514723878614e41c9465980b2015c2444655806a14fc1c844a9838a3d447f984a88c77130425689b88b2726ec1fa452383f645b2267c24316a911666ef83bd1bc9035e007813102d20aba053c201001e079402b80d7014d0fd6007808700fe0aba1adc00f086601741574321864204b20aec15d07862b1a0aec15d077e0ef4692415d9a463c6a02dc05b12ca05741ad8a3f061e28c21adc05b12ca28c41ad91ad13ae048409b838386a200ca1adc29d06b646bc42a435b93ae2954528883116ba23e20aec05b12ca20dc42a815d147e1c3c02d89650b2a12c44258a4c82bb28c402d89650982290c291815d0b6610e4525886508b1057602d89651d0a20c447c805b12ca07d4291836d0f1e130452184510f7a1ce43c383f508722154271870506b620c447c805b12ca) (ReplayFast.packedGroup 6 0x74c19147b1a10e05e22bdce390af6390a24fc49f17c2460a1c3c509070d06a63fe90b1039a06a43e947afa00229f2040c0810e7d1b561ab81f309e216e441086d523b11eae3de8429073606b23d3d0bf053e060c6b347a582c60d62279c8c91906058427945b58b6a312c138826d1a3d1e6e37187a511711dee65989d1062225fa3b8c48506b11d4e1ac82e11db101de16d82d500ed196605b8893040206bc53585828c0b00f42258659004914e629c86048e7b2ae45708303150517d62769066850b175439a87391f561fe42fa82848e772bf4659897b062227322fac223048a15cc2fa46e1a006199438f46dd92ae0c3c50046d79b3e098c754422d88fe08b2093c127163e33bc0148d4a8d9f3dfc72a44a98e0e12a202cc16900b1071e09d816907e9042e00781c70215176e09b82391841145628a85210cba32da292c5870e79137e6ae8040806334ec6a580311b61114e2ad8b5685a3176c168442f9a2209bc68543e7890a29721d4c1db1f9a1c9c34043978cc214921b3c33b014618f219dcee91ac2351c1308d72836f457c5c4826104da35aa0a2c77110fe15e43d74025801e3fdc04e81af036a03dc0128aa90512002209cc3a90289015e3418c8480830f6488790ff0d06103487f910f008245d402b82e306e606fc31e86731b29015e020910f21fe015c5568683027601f6087839680af003c02b81b5035e02f405b8453082e13e202bc0fb0082015c03f84090ec5015e02c80410126015c0db90ff221e01047bc85191e9a0cec03e8bf1027101f6007807d21d50cee4088aad0d060e5a162c6d711b5084e6e384bf1169036601990a705b60b1470f40a79ff208240538be501b2123432041499b2a051c6d18e62828f09bc66b40eb806632446fb40a78e2201ec223820906f21b7436d800f01d60f9c0ba803f028e1664053833b1f962fdc59240a7814e084a0a3c20907ce05d401f871100f6111c007842f07e601fc37040eb8e2201ec223820906f21b7436c8ff9097a003c208840d0826100c1b3873b03ba07940a4814d02d2335426f814705e603ac59e872d0d9e413a39dc20906ce01ec0ba80f10b3211d45e880248b3301742cc4475816e105a1b3c01306cd051e03d86e10253111c1f9843681d7051c10483790db61c447fc84bd00f6003c19d8fcb029a3e8c253817116e6090c11e807f01d6476c08887c50252445461d8ebb1ff90a0e2ea80c9156a416c14143e7829a0cee7fc8640825308241bc86d9001e05c40ba812908ea0f9c04f832c828f08241bc86d9097a003c19d8295028e1cec0b88175010e01fc094847506560cb404f80f68e7708241bc86dd0db21c4403d81dd03ca0cb40528bfe828f1cec10483790db21b6c62290430ea607740a3832b16a21b7a3a9c29504120de436c800f02e205d4094912308ea0cb428f8c768e7708241bc86d90db6003c7e5814d1f46129c11e812923b641da397c173001e166c01e88928e47059449f46d78f3e1cc454e404b8096013443c46c98d86079c8a446c198a63a8a2fcc5c9001e1afc21c84010bf21b04266843703ae0de2360c5c90b86003c322861f094219022fcc40120910e8e1d185f9097a1c2c00782950b2a162445886a10b8621521d1c5f91fca075c0ea84bd0e16003c2ca85890d421b0437584410c3e0e8c42646c1a07a168c42a45f99fca075c007840f0d82079c2fc46c1801e230c3bd8f9e8c0b0f0c5b58f910e4502260a58baa81030204044887c8abf07540f28f510abd17ee00f8b21057904960928e6a8a1f04dc28783588bd300cc1ac81431aa9176e4008e2287db22741ef4335801e0fb419a45d78a9a3dda1c2c385088d171e1fe83de8b8300e401b8bea8b7f147c8db45a98f5615b609b80328ac312b44e344f38ffe333c6db82631b850eb621983ac89bb1bbc35f8509109511be237856707bd133e1718cf906e5132e048873e88e30a8411f85e088cf2f44299886888ab07f439d421381ae084a1acc4551a6e36b413883591b9d11562098dcf1b5a09bc6e443e3801e145428f8b6486b3098c0518dbe824f00d4017803b1999049609281271299037e06f83590472003c38388270d010d6627d80df0472063e007818e85a7003c2e38c431f5a149206fc2d301be3f841f140df85a613cc27d91ad08aa1a5c85f82b106b21eec06f8f5105fe3fb47d685c11aed115616983e3986221321acd09706b21f221a1c6bd0d82076a169d1ad12d90ad638382390fb9086e34d8fcc838f16fc30141598daa44fa0a7cfbd170103660e984548147036430385a50146036c2e540a3a182028c05a86070542169412c870b038e3f9a06cc6070b4a02d410d828701b6172c0a7824508ce165441c8c050d42181c2d280db0b96086c143814f048a119c41c8c0507a210e42ca83b5080224842078295081602d42d98c670cd2175c06c86d7003e1cfc3518471044209142b982b715a20c2c1a1905f099636cc3a987950f361e843f0815907c63bcc7768d130f4e39d20acceb51d66125c73640d9850e053c12280db08ce0f4410d85a50bae03643348c670e7e181c2e58839180a10e42ca857308261004207828b052a102c05a8b21082e11c4110830b20be213c27f80af06a235ca0a7c0db0802181c2d285cb050e103c14582950816315405a821b04861f2c0ac86971642053c169866900fe)) (q (ReplayFast.packedGroup 6 0x301c1c28c4882a3056c57a84c3166e0544624436381662ce2061c36316721bdc21484e307da24cc00780a919aa06e40618f648853008444f4425801e224a1fbc137187e0d621f6c07b137a11142b041f7869a419a0a8c129137a16546bd8b390d0618b47e68a9b03ee0d24187878f0d6627143de8439088a2cc42718b231266054462c83f707c237d4212839b07d90e162ca8c4681670d8c4de8c071892158411c859501650d8e0078021096601fc0488be509d6158c320422988722c8a0f8c07b106226d406789ab053e26f42b981f10ff21ef480e89b90baa10a41cd8cb5109220ea029c053123e01ec4ca84450b4d014e3058af50ae60d8c1ee843915da014c11484e30152165405789a5088227f21b1c5a7132a090c1b184b313f90d8e12185a7132a182c070844715ea15cc0ca85b700b61a9405181a915f20d8c7d3835114ed0d8e22385e709c645741c290310b760f342df83628b6f06542ea903922ba13c439f8aa515f1169e2608ae08ac3130458441e39052078c2b045a3864e278a2cfc0210f69166e35880210e35166643e832c828b05140db459796aa2e8c827458d93c61a5c6ae4583975220c21aac295145d06ae1aa81aa879b15341e686088ac708e400784fb0aaf3854297c6930d223042295c0210b3506ce00781b30472003c2c7858709f6225228ec707119647ea23cc2390c16181c27d89ad1c410ad638382a923820ad43ee8d7b0c3e191c29284cd22c21f7c6a7817288970c4c1ac4441804237321d6c02123410e8e6a78493027604441d641e781e6112a04bc60b0a96025c0f387470cf219ec37841e78c16201c00781e6812f102c3058595088a45241d182a1048608fc034800f076a152c23c9111012e1bac220859f051618842638fc5026e278c0ad8fcb0b2e389c685876117863b3204bc60b0b2a452435f809688f3182c2ca91490d7e025c3058595088a45241d182a1047e01a400786c90a9615cc220859f0516179c30f8621098e3f144f185e901b211e428d830a88f33b4c766847920bd141e010883289a3100c21b41a989e206a2259c02102e5128e38181fb015e2ca41a5878f0e8a1ce4073903f039a01ac0d1811d02e5123625b8b0c88ef12dc2558a1e88eb361472082711e21024e0498599088d0e460df840d1e560e441e184748723399c795803b02ee0e443cb87e5048608f477d8f3b16d63a0223ac2431e75105e5338a1a87e70a3c66343db8aca18021d2c5630c010d9603d829b12d90c86341837285ff13dc81842af8cbe32b20e3c9c30b72271a0e1c29500b507060108201038106ce11c870709f619f44138ffa82eb003c0b74131804204be100889f03662b8a094c02118cd03fe01080fe8217099c1398132820b222422340d78b2a190a036c55d00da2d5a068c01f111502860c1864c80c3220436b826504e235a2010c061052a04c4007865900c2008410080a70122132c7a782450386331c20483de80cf1b8417f4061825e019c01080a1040201ec0988fd3020a071c7d1873f0a3a341400785070a2a0a64030879307be222420481c280c3018409440a181a2080401080670a2a0264341912d200e028403d80d71842003c12c824500fe11d466240d184020084033851501321a0c8969007014201ec06b8c21001e0914301809100fe016420b80d1055d035e11c83db021622e2050c4b310de08ea033c06701ae0084098820100f6003c0ba8fa30c820f7c32c83fd08863464268406781ae08047d180a10c9a04bc0988201001e19041d2806720160c843a4814b0d6a0d94179906486cb0c84098812f0402052c2b7800f00ce16dc259836520150e9606b802104890c860978131001e019c190900a86cb0a1c1d243218e920aba06bc0a1012201ec007807f08ea105c06b812f02621d2402c82010f8a0c841d588490c810c86061806b0c9a0c8431a8cf717050c860c28b0f096a198c25f858d1269061625a830a814304bc098820100f6003c0c2809100fe016420b80d70a561f1405087490bee315c19083650c8211dc2538ff30a422e8a1b2c0590db61b8c37586d10aae128c29788bd11710c8603f823d012201ec3e690030cca1ea20c2cf4f030904b66438883119e30ba010c12d012216547a78021235a0616097813104021cfc2c18fa31e9614740c2840f0f761d8a0c2c5971926027431e4021825a08040488fa30e7e04bc0988583047e3d3c2c885890b2a01ec326818521fa00841908ebb0d690c868528629049e0cb20c2c12d0b2a08040488fa3047e3d3c2c8860b030a428c3268c7d0d69061632682011f461cfc09781310b06027424a86b50c7a16d40df82d905ba3804162885d0d9d04b63fe860b025e080403d800f025a111c31f872d06ca029c150412d8ffa04c4305812f040201ec007818519aa04b43a48446830b06143fe81312302182c097820100f6003c246841d088e1d241f98320891b182c00785490eda12542d184d116f906163fe81310c1604bc100823f0486169c082848d0a3a169c609813100f60d94007865903091ff60ef81dd07ea1f8610081748f7708040078cd510b5198e3828c6c8bb74334825449f844231ac0114147828e447222ec5db15450876331845c822b045424f403198e600c204fc09f0439060e034818281eb03d4428432383be0c8a0c2cf51030907b638381ec8647) (ReplayFast.packedGroup 6 0x86a04fc021007e04ec00f816b092601ec00786450c8e0cd404f86bb0951027e03d802102d605a45b983071ea600fc249813b021a33147f3809e843730841058cc50322097410d88768417308430182aa81af008406b81111065035e06b8087004205a40b58091074647b206bc0910c81025e3068712811f02c42c7870f001e025c293808e812f025c10585950c16111c2c780b105f61c3c1bc81d7001e1c3c3ee83091f2e006c06b4309903a050217dc0b1191a182c105844701623fe48d7870f06f2075c41a800f0b1e035e34f8681011e2abc05ec3f1086d008e2308022812f035c04b859505c643fc7fc870f0fba0bdc206840b017a18f217bc97712e10bb617689e5128e0c244f042ed85da252c181894885db0c3c18289f084cb0c5417b83130db902c62a580b10c16099400788030c9e2a8c30f84a084531114058822916dd025e132860b012e003c05888030a960dc2145c6490a4e187431083e4812f1c2c04b80b10c16200c1328fe503aa129c375879a84cb02c4114884c817b3c1c20b40b18c1602f412180b1107a025c1768bcd07f20a2c13240b181620bec2c3823f0b2a025c33c867b045210b48d7842e85f708a409b41b39936014a058c37b089602c40078525017a08fc1218595012e152c22384cd0602187c0a081b3082213ca0d9c51b081a13ca058c44b001e14942e6837b017a161c11f8595012e19e4114854b026e06cc22e865105f6187c8d782290ae643f405886a5192909960b3816504ca337a058cbd7016213044c1437b88960a2e00787190d32187c45f824306f6161c33d867907520a2c05e8595012e08a41508ea50282004c26b9181107a2ee41388bf28897161c22a80970895116e46481671905115633c867b054e0ea21fcc0bd0b0e090c04b80f9054e1c9c27941d9826e105a05ec5870b2a19e4114854b0ae6076414d82970ac202f482a820308aa21044a5899509e213bc1fc445588aa251c4a2834519311156399834b09de32644184203a0aa25641018c990a621152101c9a70daa252a05ec54b045216542c381d9053615cc14b8561047202f44d3884112be2ddc4c8869b054e07aa05ec2390c2a07dc0ff820309c610f405e845b1fba26622b0c00f135e268c2b089550472273c1a6906709ce12b44e48d631385158639984ef07d91426276899489d715844b041d9801e161c2ca86790452152c22384f10a1213ac4e788e503b206a48d7895489d713ac11485950c2d158625a805a89d71654223850909d514c636a89448a13161c33c867b0d4a179c1d444eb8a9619e42c3800f09e2090c04b82290ae643f4275896b0daa46bc4a244f18a220cda275c7010baa03247b582850fe247dc7d580a91f7e091c662445b8df2194c3c687f519363dd42e9896288ab273c64d896a889703e4662442f8cf2152c4c5888d23fe0bec0ee88970e324212216cc930c7a3a9c1d443fb8baa032422a43f99f624082176c7a505d9095e27684f10982253a114c6b907ee182c2a58257045215945af824302e600841fc91c11a9e2f3a1fcc54b0452095c2b28b5f048605cc7a5807b001e187c43d86991f4a1c6423842298d72095c03d83fb0c160fe4114901687f3095c1fd823f001e152c21686691ea60fe2216c5bf0d2607aa1fcc3fb0486182c39f825700f6029c1fc43fb84861cfc12b860b047e1d1c854842d0dca025c7a9832b07f63312216c60b0e8e19ec284878087f33f9c223842d03b1095e2ca864d07f20a54305870b04ae10e42d544059cee11ac73d43f98b2a319c007854b2222025c85d8aa317821d4437383f780420e0e5358f4086e3446441b43639a5200ca073c28501cd0bb604b82b5885e33aa114c00f117e14942ef84468387116c11081111751068e007853103d505067fc91af045228447fc91af06d626546738141045204dc0d181210809068e05982b50385038e07181a2856b0d641b5899505da1dbc15a84b1157e0c1454b42ed81921ce40b380e8856b1754387880b0446209445542299ff246bc11491af1ff204dc1b58995070a094c090838284a71304541422984520e14502422986d613044ca41ab88722a3a0a8c40f10b105068d788f31ff204dc44d83831215030e09b81aa8167094c1f6893301662854057814115ea1c141a5916f0f1e1ce453e8b2304522ce413e8b310d2a0544383800f07ee030c15a8b2b0a22191432384ad0a4a076c2968b09099614541fc8b4918cd094e0a08af504a62a6a15ac2291672054400780c3165612b46468b0884a705441878303137a0c1c5604141852a08a459c84bd137a05440a083850ac1050625e89bd165605040598a1507da24cc05781ef00b63d640bd817d15b62cc4439905282a30544114c0b3142a0fb40d4893282a32ce459b80b3153608a425e8150845302cc50a8351166e0fb449980af03de2bd41888371097e1e3c5848739045105464de8137187e112a061cd7b0b2a0ad2059c0b316721bdc1f6893303fa054459b8a9b018626f4214809909c60c1c27b8adb0a0a2b0459887d10efa0bb2061c0c30ac1054606184bf1611030e1b183ed126605444de81fd0852138c01086f70a0a1f443e987d50efa1fbc39b825315ea13dc0618b3110a62b6c1a090ed0d1e09ac114ca7d0451094e1f6893302a226f40fe842909c61bdc28287db0f22094a0a8c15102b6))) (q (q (ReplayFast.packedGroup 6 0x3c0202fc38b209e017a06bc1850292035c0c2c18508263c520c2c0411e02004402f83b501e1054e4168e4280bf390c02f87be828f2ab4190405f80be332a076c14901af028c0db405f828e027472180d700863b5c16182dd1d8a3c5c07b83231ea6054c0768ff70182060c806805f025f0e5c15140d79c8600cc16d8ed6804b010c012407d801e00f4299859880af015c048803080af110c0d6403181d608f4305812f035a1c44018814b1156476c043819d0c0e01f2018c1ad00ae00c406b809f035900c60d68711025e06740188185010d00c607581ad0a56181c018860b0f5a0524388823d025e17ac33781b300fa078401986ab0f6215ea03ec14907860ef43c18cbb1e39015e07586070c16052409781bf0ce6015c305860701d6052409781bf0ce633140d6829f001e01640b586830f8a01f4152419d808206b4388860b0c0e06740108fe308121a0c31c8212833b03ac30381ad0e2210240e2910f033903ae206829d03620a7c078860b025e181c031808708221fac8f483c308fa03ac665882d1cc5071e25f8372836300f414f8533013a06c2097c1ad038e0a7c0788607025e11ea0e3c6070c7906ce8eb8c40836306b40108424835b2dbc305827b1b9618ec20a419d8c72137a078c4f90042016407890b282d30a1c895407386d62a240b48a0b0132158c5678b1b00e6419a0b4c34720ce13bc05941438022247209ec011024a021c150412584f204660438cf702323dec4d8812502d23e3c188800c824b33dc4d8814b0042380a08cca4701fb12dc02d408781fa021c14c8a45148d021e092898d19ee04640a580fd001e032409e876b033a01fc043814300420b7c449419d824a263406480fd023233dc0a5813d0ed61f840a1ca0d095e281a09ecf8515d1049607e829f124d046686c80fd99ee10ec65340fb8192032c52040f98532331a06cc0d902860d6417082cb1c3903be2098d451c3e099c0518e0881c30384067c047019e080464687b5200e05ac10481d308120f5c28a8fcd1fa60ff4206840b0aa6003c2cd813d1a9e011c3da83d7048a08ec68283270b62278c2f2836908e9033e0678c6701de011c0678129092503be06780911e9503867f180470bae1a0a067c0cf0d063f8c2a9839902e5033e2a6919702e643fc30d40b582f60742029cbb50711005e09280328023005c03d80ef087a111414d8053002203ec05a80e10e0e033c31c80fd082902d600b807b01de037c21e8445016a0a6c029801101f6138c833858d068a078407c8cb30e0e033c4f680fd84520c5207cc733128d038644890d9194e2602067c7071af602c43ee40b580f602d414d844506f6266a05ac4c109720a6c2228ae0802f03bc00b843d016a0a6c03d829f088a081c222829b00a6004407d807b0b7203844ce899b0ba60a5c227895f0ff2033c3d540e1853601ec41f84c1194e260a05ac29b00f6269c22280e0802f005c14d80ef061e0a7c260844503d210f405a401780f60a7c21e801712fe14344bd8973069a219200bc07b087a03bc14d829f06060d1400b898b131e072c4c2401780f610f422283ab194e1054029801101f6005c0d640ef80a603e431e40b5a2ca29cc54488651501014e222807b00a602d42e2845e816b014c07d91010b8617240d887cb00a706c402987070a9202c422282a701f20a6c05a807b0b0e3a34374865f13120cea029c40f01620a6c05a801100f6014c09b9055065202c42b98011053e160c5d481b30165014e14f840101fa03bc0ce903b00a604646ac846480a7111414f81c7036202c42b9829b00f6127c8d188310166014c30a841512ee0d2464c41c781f206c403d81c5087a451c42b419d8a920a7c81640e189822baa039c4ed0165008e1998e90802f01ec14f84ad038d0046206801106cd004e2c386828023008c14d844500f60a7c00888d7096a0fb2008c011016210240d8840b23fa4614222801700f63a72008c0fb0536008c00b840d087a111403d8011157a09142c583bf04e202e2008c0fb052e008c20684450d063f342a98fe3048a3cf421e84450b16005c206840b01f603847bc8011002608ec6cd851f0e0e096c039819c8047008c14d8445087a329c03d883f082a12d426081f08047008c3308445087a329c00b8bb3033b01ec14f8c8f03c5008e222807b087a0eac81240178362005c204840d088a1a0c7f181c501f60dc414d807b20aa111400b86831fc610f4205840d0812008c14b8bcd053e1854275875d0bb206744d7899b069e44fa0cec2571a11008e7e98fcd01be1c1c6bd8bdd0a06260c1768c230fb20cd40ce8aba802f0a6c03d8203109a080c058837108121034205844501f646043218017179a155c8fe81c5088a01ec32180b108120ff44ac802309b2221416682f6804702c407e80ef06d2008c83380528407153422282a70ae60dc4204840d00f60a7c14b901306ca260c4c585870cbe13048c08643002e0cdc0e2820286f712d44ca4371881a102c31e424b9d26092a19acf3707823cb218ac15d1f9a140a17dcf351b1e09c46be4139808e04e2160c02101bd050614d814081e703cc30242ab8b3e272a12ec2bb0a8a1c346ac421b8c7a19dc0a4416980f628344958ae909462c6209dc00f01ba0b04790410d8b4a180c24a409f8042027c01f813b003e353c1838f5300f605ac0b48b73001e) (ReplayFast.packedGroup 6 0x78e008890883c3004449541d9802223ea0e8c01111f9072e00888ec836f004447041b38022239a0d8c011128506b600888d2833f004447a419d802225020bfc01111b105e6008893c82df0044491412d8022238a088cf490341040e0588684816b0d7405a410188b20edc1e18dea817b147c1d880bc8143003c29691d7017901261ca803b95ee1ccc50b4001800201e4020801101ae00ec1da8b5507862d6402c82c30cd6044201dc03f00820284303854f00763b4c7668e7108d6383c3ca87970dde1e843e087e5092e3f54767866f00ba1dfc8a48ed50d7e159c0248eaf0c4244b45c780d48093003c60e820f09223b441d98435070d00ee01f80410586012401d808d1d8239bc2358538811b00fc15540498a9e181c29d800f1dfe39dc75e8b6b1ea6188489687e305d23db42ba808d1dfa012443e83bb0dde212a050c0411e063c3473e803b08d614e476c400180f208f408080d70082028400083c30146104c511400180023b4c0cf8ecc800314ec33b81031cee2dac84487e300023db404682e905d604467a98ebc820700ec12f90890809040606b80411c7238fc70083c308d6157471386770f6502867818f0d08d6097a03cc111007e141c87d404781ae00dc020803300f2028471385ef008d028601980d7008202840818ecd0cee05940bc87570eee08f473b831702023af2081c03301ae0f0c242823d14de0364080c0a308c5028678182f11db101e601980370082035c03c80a101ae00cc020920302060404023ce39007214e402341018a761c8a050ced900f7104c1b340799dfe38fc1788ed280c7056c0ec4037806e01ec2da4037806e103468a8ced02de05fa01bc03700f204d201bc063025a104c68f80370202035c05080211a16037c33b80450b722c72050cced02fe00dc008803305ce0b3c69080a11a0d066e2dc804482ff04042068d15209e10c2096c3b519da103468a8431025a05be03b8d0a825b0ed42068d15086233b43f3879f0eb600ec209810101ae00dc00880431a1605fc1618d211972341c0508532806f00dc67640638202103482740379a16018c08080110826347c65c812d235e10447fb80371a3504b608080111a310406676810102de3452080c0b11a4233b4685848316f101160668072806f035c01982db006e44a43aa87e50a8204045b68d211a2a154c096804482df10342058cd304e2347a096c3d70796035c68b86770afd01e60b98f4b00f2104c03dc0a3115101e62da8501197100d61388ced0ae60e2c827815b04e214d4422804f1c0215cc0ad838b209e09c401a86550f3e1cc48a58e270a6a211402487970fca1e547b6807b1c7601e42c0856f047617ac7c18fac81f71044221860b087617fc20680fb0b1600c412240fb8c0e35dc34a87090532182c85c8691212e0334031800f01f608f42b8917f0c8103ee3058607167d033614c808782de0dac303808722ca07843d383450aa1021e096816f06d6021c30380cd192503ae29d85351c8903360cd8247053e04b40b7836b010e06743c38fab0c16035c05485eb01d6389c1228d0b0a7600b411180cd11ee291c37f8523087603ea066c27f0502032406685590f9d06761b7836d03f624aa0cdc607198a066c0b7836b03c204b404386071d2d066e096816f06d6021c303819d04b2325c0cd8607154631fa0cec12d02de0dac04386070f4e066e8b28e96830b12dc596416f853a2c3c096c19b0c1610ec2f5800f0c0e0a6414f819d02de061403184d7228e42b43fd8fa918423f8c1d7825b024e04b20c2c29d033606148b2819d00c631ec0e2416f8042080402b816f0eb106760cd819d0309005e09b8016833b0a740ce88b520cd06760cd856a830b066c14e8aeb12620a7c14e891d03fa10ec56f8aeb20f606143e887b9084e0f847d58fc901921bdc7b2819d13f645941358b951f862b943448c58833b0a7c14e891d03522baa0cdc29d08f2066c0ce8ae115ca27fc4fd817d030a0a7c14e891d019211e44fd81ad0e85067614e8479033606745028a0909ca06b4833419d833606720d6c47903c1067681787328337181c34a84f51aed061614e8299147a0614524847913aa066c39941858bd60a7414c8a3d069a419c0398299030a292423c89d5033713bc02d418580e60a64276805a82c3084410a827480e702cc0b08185016601cc0cd84ab1621066e38787c680e706140398ae6830b02cc25b8b1882c312e44d74153a17e060c31c41398c0e3e7a076c0b10489033e137826d1b25025641d899515620c1453b4047847a3802014c02908163912014c029008233b404a8033008e3f8c8c080d70792102472385b3019e390204ac029012a391c243811d0812103472081c5064a058204ac0950aa6011408e804119da138c0a940cf8c7208b204ac4091c8100a6204802880f309e41358bcb1c1a0a1c7004029808233b420683d7079638ec0288e410b66061402385c71c7a00a47238fb30c7211fc3538b3b019e157c03c40299a9202540208ced005204e470f859b01da38fa0c2c04119da10340a941618b6618b43538639143101e603c824a82a70c940e280331c8201ac2408163160503b6234821681af3b5c06b8f0100be00cc24280d71e02017c0a9803281af010468e805f02e600cc0b0840d00661024787819b038a217a02fc0ed0826035c78a805f081a)) (q (ReplayFast.packedGroup 6 0x3f941b281d5052a004c06c82ad064a1ab41904013801e12f476e400f8a9e00142d985c500d2003c2e180b106ca004c4f1840b003601ac048823d066e25b47138001008d006e2e2800f0162181c1ef83a9072a0912009c54f0b8a003c05885c306ca181c15086bb0d7e00142ee832b049e30140c5825b213237d4237400f8c0e1714002840b0d761afc034854f0b8600ac1b2800f13c6004c150813d16aa159c1d485e70b2d004e30385c50d761afc0158069000a003c4f180a30826350a007c5c30bba32c40eb8d04800b006c00980050576148483482b70c0e007c0078231047e08f4040811a803f181c0a88d58801f004c00290690576006c11f868303ae020486c8173003e02b4021800e815b004c00290690c0e006c11f8683010243640eb817300420adc11882e501a9020600d8013000a0aec31285190a420adc7be89bf094a331c0ee82870b41006e009800505761464293852120d2181c00d869f0621006e00d8013000a0aec29090690c0e0cd40eb86010489007e3038d588037004c00282bb0a4e148400d81d7048a18041a490e48037004c00282b70102028c009800505760adc28c85210b41001605680050466043c00980db03ae05cc00f80151efa181c147801b0a4e1464188837121b1006e00982b9000a02b4146828f003e2f4c08980db1efa04e462284a50db61b8c3694005802602b400d86070009036e00d860701b60016150823b2286148400290ee81b708f411f810f18ce006c00f801504660a54146848f041a036c15c8145043a106458940db81b6007c5e981170b41046e2058b12815b104c05681d701da003a056c607015a323405886ef1fa60ecc10540ad821e319c08d86070669004e3038013015a04bc113823704ba05b400a801f072e193419a425d8c0e04bc11f91ab217a0cd20b6c0db044e004c0568237057a0974455812f02d90976303849521de07742d042378b92170c12d82371b3207547f24227802602b414a86071ab20acc158870b08721bb2002c40f000a2162097c0911f0502b6009860706da02b412e809118ce1cfc821814b07c6036c0338665171e1682056c60705420db42a7862101da02b404585fb044e0b4c097425d8c0e0db46138c8d1099046e2a790ba8027104c00781d70a9e02c43108013070246ac303836d0489004e0028244801f181c08d868300261a7c2a4823f06920c44007825d115630e40f283aa84bb181c08d801306923564341869f04ba3df40428015060246041844301847e0c02172c5a5201a075c30382a11a0a46d40428d0102e6083208dc0a303ae181c08d82e51e9e0c341508f7b21b10c3608d8607235a356418690a30e3d0c3620781c485cb046c0eb860705ca46b414a90ef1ab218045fd824485cb046c30382a105ca152411f85e30526367420d42e58236075c30381450bee35645d587e108bd051630390a505722da46ac411b83ae181c08d8d59236a1a440a2845f0e7e05cc19690a4828b075c303811b236a0914315836d0ebe3e0c86c411b861a029c0a2840f206e046c2de414583ae0c3414a80a70c0e43bc300824517f6046c15e8c63028a103c172411b82364362186c1d70c0e0a8418690ef0c020914267836d01090c362e4840f206e02b43e48bc883af075c2e185c904860d9420b80a716dd075e30390ef1ab2090c1fc82a5081e104c06d80a3038a10940ef81d701ba0c341508bdf06f21c3c0a244258c0e036c2e580a3054a10940538b6f0c0e32ac050870f0de11096150823d0bc10fe601f86070802036c65586070126029c20b42e585ca0fe41b94417847a0c0630382a501460c0220aca4904222d744ea4407953e02cc4f48b5d052d10166d28bb687f33bd433b86751e71073640f81cd1ec90fc635484110c7900a60148e3887db1984387810287cb181c15040e182e603841ef43c187820a7a0a9c20901223e8a008c01102a504e60088138804b0044012407d802201f2086c0110c25003e007810c878300445d6420b801e082a184c0110611020600780808777003c297410580220412068c00f01a1089e0078226874300441d040938022024a1dbc01111750ece00784a88763004438a43af8022119a1d5c01108e10ea600784dc874f00442fc43a3802211ea078c01101e1060e008818285a70044169439980223e7a02cc01100b10e560088512870f003c425437b8022101a015c00f0055030600880c086e3003c68140278022009a1b6c0111f590906008824086d300448564365801e1f2a1a7c011101908c600882308693003c615434780222f5a19bc00f098d0be600782f8866b0044350432f80222f42194c01112190c9e0088bee864b003c3364321801e199a18bc00f074d0c5600788868623003c2fe430d801e192a17bc0111c9d0bc6007858485df003c29642ed801e1442175c011186d0b9e008891085bf003c26642cf80220c32166c0110c2d0b2e0088fd0854f003c19742a180220a82152c011088d0836008820c853f004446f429b8022239214bc01112150a06008890284ff0044487427b8022241213ac011120d09ae00888d484cf004448d425f8022246212dc00f05dd096600888ea84af004447f422d80222372114c01111d1085e0088924842b00444964213802224a2108c01111ed083e0088914840f004447942038022213a0f8c0111271) (ReplayFast.packedGroup 6 0x7f40228fb70faa1cdc3e98741096605cc507811d034908762468b1c842f12dc10b40318062101a050c0310141009e0188026816700c4059410580620412049c03101250866018873a805700c401541e9806207a2105c0310729081e0188cae83f700c41b641f180620d3a0f6c031046107ae01891b483cb00c455041df806241820eec0311f01076e018898a825700c409541d78062301a0eac0311891071e0188916838700c460141b980622b2a0d1c0310541067601882a4831f00c414d418d806227aa0c5c03112cd05d601889cc82e300c4562416d806207c20b2c03112f505760188a5682a300c40ce414d80622aaa0a3c0311681051601889da828300c44d1413f8062287209ec031144d04e601889ce825f00c457f411b80622d0a08ac03114b1044e0188b4a81d31dc406d40cd818e03a202bce3b1c2209a472c40318886045402b860b0c0e03340188cf102ba10340894115822a10ec221858b1b21045e1e485b4822b0f4c0184113877e0f241de82711a550066007801881a7033c6a540b9851606fa02bc4430876015c0188d9080af162c11e85eb008a015c30580b880af015c30581130c0e34bc6c885eb0876110c022858b01a5044e305826f01ad04261b181651925040e3388de081f7162c6f68292802b05cc265814d002a0f7c2218713004203e424e8fcb09fa1b8c27040f982e600840028383083900561e5840907fa00540c640ef91de12cc1a340db81b601ee03d8e291dca09bc76640db81aa37f4206863c81ab03540028d1081ab33ac137803681430c2c67b80a102ba1b7c08a8809044102868da8569038500660028018813f29dc13d80d513ca07bc0508a7b013e174c0658701096e13bc42384b909560dcc1cd896f055229e206aca7701b612e44b7409f94ea03bc21c80a114f6005c06a80db013d035606a8a7281df0dcc25b8a76814303bc06a80a114fe09ec06d81a913c9028605080ef888629ca075c021040205d206dc0db025229ca06dc3b500420804436887481ab13044b740bd8f5e1132050c017038d027e4f2827b16ba29fa043c00f0e0e3052031c00f031d00d60078682804f0a941fe871680331c1c36282f103d9005e00787070a3a0eec245400f8162003c00286450c8e425c65b400f8c8a191c11c87070d861af401a800f01f60df40d1865703b6197c00b804101aa0a642218086802f018c01b865d01ae19bc14c80eb01da0b5c07c8bfb0032353c06c802702e6251c13587e9015e360a007c00f01623f4a007c0170d7a1c1c0ed81eb0cbe003c21c840907be402c076400f8d7a1c1c0ed865f002e00d400782390082024409b803309ea45a49014017806a1af432382390e0e102415282ed03b607ac32f80d5002e02f404f8be5014102f60f5840903b6197c06a801705de05cc7a58d4f0179035608b8b5500ba413a01ac6450c8e00d41be82df19160a9201ac6bd006a3fe438381db0cbe003c11c842306a2011e25584b912a100d632386bd0e0e076c177865f0cae1b0c0078645006a011c19885af20a645a42048bf304de33ca023c23913c500d611c81370d7a1c1c32b8047006a0cac4f1403583a607740ef81710a161cfa007c23901b6040c007834506a227f2007c11309c6035438380ef03b6036c007865f0cba07ac32b86450472046c01a8109138a143a084c3a302e500d632e865f02363b6406b84e30cde047409b80471fd2353c0ad84091d5e3b4c08b8ecd02123b3c55791c7087e02cc2f689c504820f4c4fe80350399046e04a84090236353c08b873d01222c4a08bc3b5022d046e04a817318ce01fc39e81178eea2d52089c0d50e0e036c00786ca81df001406a870701de036c322864706fa02cc08981171f4e090208bc11301b608e41038b4d13f9044e08180db0472044c1a289fc82270d44081c0db047227a453b834b01b629dc14b80d50e0e00145a680ef89c61b2a06dc29d028103563718707020501561dc805481a322cc01440ad80421cba051c02114d102060a88ab2802b00540684073800a0f3a034c3911a6100460028010808f043c32d402b82b616a200fc60b0755004e12a81b8800b00ac1da801f00260014205840f07ba08fc20980a3008e0b4419d8801127603bc0b382c71caa30cc7034047802600ac20784130146007c1ee8549080232341b9833b0cea0f542c484b711a2319c39f8021062a1842015c01f0a92181c0eb802b0bc60f6c1d2839903ca3d2c886402b8816004c015870f0fba011c303840f03860502023c607002647f434f83b31ab100ae180801f8026001475d840b003e0ed4009868306e619fc3df841301460cec20282630d81007e01580130d06007c0538890803f007c1f2402b8026001475d401f803e075c00f840b048a341414a822f0056104c415402b848a088c00980050c0e01cc75d868319ee0dcc539827514c207ec1ba878b0ee604fc4b8873f02e6008467f8aac803f007c3038413052a004c34180051a0a3aec19a8147099614ac2d1401f814610040098683000a104c14a8091011608f417c896d0675006e3d9855b1739004e00780b10a9e0014303801303ae171438585c31fca075414a821900361adc2d583a707e6091200dc54f001e17142e18fe503aa004c05883650d76029c12d838723264362009c5c5001e181c37780b10a9e001438585c3097a)))) (q (q (q (ReplayFast.packedGroup 6 0x1847b38127015a218c248845b08fa19dc1c740ad985e321c464871d0f3e1cc4093888301760c4c5c640a587de067204dc00d07ee04d48d791ad0136043c3268eba81370fdc599408192a60202001c09b030e068436c832d013a02b414a8a290a4e029436d91af040a04740dd80252076000c628411d81360a540c381a10db20cb451491af00fa0a8c086409b823a31d422b809b065a1b641bc82090269047614a832f021a02c408e870f06f2074c89a91ab20d10476086807d0c990436171800c8103021c1a88fa680fb1c2c34b80051f821b1c03e8183217d01f634b8081064e02c403e82951fca074c89a8fdf194a28a41a182450a3e14a2059c12d023a04e405981f7028102ce08680b303aa12d41c28044821b0434059412d823a08e409c411d8166005c086c4b702e903a63f690f2810f0a7c0c780c5035a1c04043812d22d61f4c3a084e902fa07cc0d3800c810f03a434a829f000a021c08640e9818a06b40c786d50451031608e91af018a03a4114800d06a605340bf40c5823a031400b8228818b065c096800d018a18dc14f40c589ce1a2c08e82cd031e1c043578389102e20540e487850fea13542248165036e0abc062416589560a7a0a6c5f5053d047614f810d896e06ca062cf890459027e1b581a2813312ec05940319f9a02c48fe402b895602ca006c00d045e00ac04f800d006206341298732806300340b2802b013e02641b98031014712fc0224099802e02644308c7b085100c604883ad03c900ae0158373001a12dc059402b801a005c7fc870f029a05940d0818d06ae00aa006c00d0062005c468400d8062072c21c8031002e0dcc25b800d021a1c044f48a8f01961dac062400d804200c400b837309f647ac05185930019028e01884fb0145031625e809e80630474062803103d212d454f4031818a09fc0fe8701006240448458a350fb61e443ea8737023a066c13f90d1204e0882018c0c5153e09fc01884e30dea06240e08222823b047427181ab038a078c0e081890de9078e0d580c512fe12e454f41ab802e234408e84e30356028c00b8373096e001484b82970d6a27a481a80af146506ae0d581cb802e0dcc25b8c70835704740e280c501c6138c0d541c5818a00c413f41ab8852089a08ec0c50e0204340fe9011211604740d58017146a038c0188295013e2d344308099044d06ae08e810d03fa1c04808908b06e612fc517829502323c7a08ec10d23e6174c062811d06e6005c0cdc4391529047608690110fb61e448f985d30fae130c25786771f16027c21c897302a62a42086c0c504fe005c12d40e98336315a062c0e90d46031413a84b5052d03a621c80e903c604342e981f9049e2082074c6a3006204a4074410d8daa1a8c0f181cb04d6174c1008021089e2b8c3f9818703121fbc140810d044903a606285b901d2027c1a6909f10d606aa074c0c5006210e4074902b023a130c8d78372823b138c0fe897312f20e74054879881d307f48d78373052a130c4b9895b02160e72062c5b9006207f406284e3082240ac029834d0682027c10280e900423fe48078c5d14d903a680881fd0e02422c1aa84c1052a256a062c0e90b7200c400280c5038a0084118811d205609b472f4231800a367c08ec5ad150d0316074819d083e00c400280a9081a100c0628a87098210a44bc40c58b721c040fe88210fae3cc47b287a31e4a173c06283e90e3903a60ce8031000a062417f84f707de070482080e9017e43ec5718231040a218484f40e989ee062412081c4806303a44f7811d09da00c208ec9ef0e0207f4808902b211608dc6ae40e9815e2d7408e8aa704fa13a404f84d301d104761318b5d015e1c041f7825d14e21a747dc919909c63df47d387a3039a00c46ae806b023a048c893897e84bb2d7419f825d1f4d098e5ae80af0e022a540658f6504bb13bc54f425b86e612dc14b425389de02ca127c4ed052d090626d859b083908e627680b2846f0a544e9423184a625d2006c66f001a0eb4448422f897202ca113c4c112fd088e25c897e84430a5404f421da28e0da206ac03901a908561f68c3881d30a5451a40bb824e2a644418c8708a630ba03ccbcb009e2d3a01cc039017600140748753007201e403580db076a29ba074c0e9007209bc12180d681d300e403580db04de0f4c11e8e7100aa3b3a01cc06b01b602ec1ac803900f200141da8e350a7e0e4c3ca87970f421f94048823d048637fc719855d1fb219bc1e98e2b1ede124442640bb842a01e403580db01d214fc04883b5047a090c1c68dff1c661e543cb855d07a61e843f28fd91c5622dc05d421580f203a4048803f00d6036c1da8e0f0f2a09bc3e090fb05560f4c10a40e9812200fc03c806b01b600141da8e351c1e1e543d0823d21f639cc778849707a63baa03cc06b01d2036c235838b000a01e47788bfd1c5e024403c8137037609c46bc42159d5e3b3c2108ed28337100c0cc80051989066627d80111fb5065e2dc818e80eb066c071404b8fee1e7c39881210332065c606804b00e903ae13c81a2815702ac062852281c703ac30a40b58e8a05ec07180b481d7087410a804501d601ac11087c31492088c04c829515d62b3c8334223842a03ac035804504421e8c0578a0e844315ac0d2c4e3085103ae0d2822101d615aa110c1a509c611042b541a5842a) (ReplayFast.packedGroup 6 0x22940528fb906ea25f440280ab09862b543c781cf018e001c34380b5023e2a0a013c0750006009c05484fb01fe000c3378b6e8077000c27d8027896e0e82010cb070d1e2b52005ce6307ce37da001c0050006090c01381490042002c1e180570d06443c0028048804f000c1218021007a100c0138ff91fa6024a013c403007a090c0d180951fa602b4049400380160014013803b000616d41e28049819e00bc1398e528007009c0108009000612cc076804d168e0432001c017001a280c1a9833906a2000c4fc403b881a002c0028117006e0522013c00b000a009c206811701ae00de058854d232e0432013c0370042002c004904f020e02c404785650d3e04340d1802700523c8407d40298512019422b4027878a00a2010c02103460024030805116de05cc7a5850100120084028824503d62dbc0b98097034600ec01384b30e7e00140ce8aa500923fcc17d4097801203b2026cebb001900ee02680510042068c0058027209e00840d180510016009c0268107016200840d1805116de05cc01380971e9602e40028009033a10ac2f38f210a021074271849d05f600ea013c009048a0f3401340b996de0144259404d96de01442598021009902de1a2800c809b01340064065836a122403282f2815b06742f380dd09a209541ad40518042068c028809502622dba04ac0f1002a0434310803d00122dc41978327075e46ec37586e520860cf2028c0510019015e020802880a30014010863d00160024028852b1ec62602028c021000a090c0a4800b009a01041e18029800a00a46c082711e0501361a283511401008614a800b009a0084028819f00ae0824260808680af1b547f281b080a30084005804d00a2015c38081fd21162ec4282405780160084028804d096a00140fe87012116141427191b115ba0ec482e4051809a277436a84c114b612f44b440218016015c5b7804d235a025401080ad00a228ec52d8341213e077a028c0c90e02014204ac1d1036202545bb802104ce02b6001885280af015c5b740958982031202bc0a90a5501360a8815d019201348d681dd098202cc01080510152214c25a81de80a306947b2404d82a204f40d48113097a1304059400b80ae002c0268563235e0144002807522ca3912028c0b10ac646bc0718075000a00348b283f105ba3c62026c057001646bc00482450ac601d4002800d22ca01347228ed900670b6c019404d800a002402c80f1004222ac4c1863c8017015c056800f01c601d4316809500d6011405b804d052a1054005819c809b011447780508017038c022804d1036002c0a740b781c6011445a8357076e0a544ea81fd215501460288159103101460288044815b0254121868300ad025602b8085011e021402b858f016200140048017021a01d445a91971db239f478c8037058a3c0a042c00904890186790819c80af2c2c030805703c207f402287012022422c523829503c207f402287012022422c574811908a101860f081fd115e22b4022807501c613b43eb882100a617442e785370c5e406202bc4e509de2c5c506869514260672028c6d513f501360228b770daa27da005c4e302ad00260058287034600240b4829100a2013400a82bf1a022fec1bb849880a314842938ba0809b02140888d4f063a320411d402f81a63602004c04d050e08f40d1802f224e005400480050b6a18f411f8323037a086c0b380b3010e25a44ab82cb0e0207bc06480e6809b0a1c0d1823f235500be14381a3009a46bc017404d85d200140048287047e052411e85b50c7a068c1b58247009a045c10d8167063202cc04389690ef21c04064828502661e748fb82710caa042c014404d850e08d400480050c7a08f411f81a3097a052c10487c50a8e06441bc851705461b6c00680b91d760bf416c82dd05ea0dec0688e45087201d2017c307026d002e0028cc500130024005809b002a000c24d832f235e3b8a00ac0d90019002e20680090162068c11e82870826002c009ccb90fd60f1c66580d71d5a098460b400b8012103411e81a3050e104c04a815b1972324c05887ad0fd61ca40fd820b0152018460688450fee002c02887950f3e3e543ad8013009a00bc02b8e3b1e46383471e841f002a448202bc53d058601dc7a9874a805f32e405887ad0fd61fdc3cf875b0f2a3e540ad884500a2002c606802f0d4602dc05680570a7902de0588e4516ce015e1618f130e9501360308009016208f40d18287081a104c64980951972056c3d687eb181a211400587f70f2a3e543b2804d00a2031c01782790152302402b86a3015a2fe472d8e1b0b3a4484126818101de21e2056cccb0d9a0e7c05e8bbe80af068c1438009081a08f42098cb901621eb43f5809502b621140288c931812015c03081fb0e52303400587f70f2a3e54009876504f2082c05686cd177e0fac20f80158992402c0b9801521ea4702056ce5b1c361674126831b10c1004e0548cf7008a07f400b807501c60e740568cc9116a004c0e040ad9e162eec74d409583460a1c0fd840d0fd6324c20891e908fa0252004c40d021a026c0d18287046608f411f81f103f607b4021806100121a0c00285550fd6324c65c83c502ce33dc58983df08220c5c31c91e901f2254a004c10d036a002405f80b71be5018611e800d0802219c201823f190e320c1fe8c2f07fe)) (q (ReplayFast.packedGroup 6 0x4c00a810d06b2036c3a9862105c2035c73880551d9e03d48ed819d0866022483483f5065d006e00d803f047a016410e816b00fe029c0d1813b0339006e002800d00260d643a982e11911004e16a80328017002c0048245032a006c0058013016200141da801d0041009614a8024804305dc004810d08ae0c7c65c8c930fd6013c57d401b815e002c004800501da00b2005c00b00d6003c00980af03de03940d487370faa006c10384ef052a00942618b3a8037002c009800f000a16543378195070a0a5400b80251fa6008403580af01ca1cd47d581a9076a0f641e9801b0962046a00dc06b015e00247df84d307f6091c277801b185d002e035800f002602bc0f78195012200e409580e5035240fc39a8737134e04bc3dc84390f462bbc2718c6502be002a007c00f002602bc00281950c7200a4208802d837e002440785b5048a18f400e82c5005d00a604881370219003e0588013001e008e0488084801f065401180b1001200142088b99001e0914010c009007a079c1d781090136068a007c00500460654009841117320024007803d075e0082007c0b30046004c0588439001e02bc0f7810507363b1c4db84b71369008e0588013015e0014011802906a20032014c15b0012203c0a483b51a92008413c80910b6a00b403c4023800a004c05780b1113200244078149076a065401481a3041a09e401b8d490046087c01d85b50ada048403c403b998a068c144805708e601dc31e4023834609e40a480230c3100de007834b134900ae14a8016805302c4004824503de0a540358005198a091c00780170506075a009c0af000a07bc00380110006005c3378029203e1cd47d5802b097a004c66282471f7e070c0594013802212f40588007002e0d840ca807d181e026c1938363197e104420685c11972004c8f487ad0fd6012c006402b805200440028ab30e16001c31c86c7192e1044662402980061bf40038017015e07bc80f80290e721fe48b880988053001c00b804500ea420a010c1a30033009425e8025000a02cc043836b002e0084380908b2022138c8d880191dbe02cc0438017132e0924831905d01d2255c054827304e208142368e0c804b0094014836b00563b7c4e8402b810e02cc00b87010042422c808836b0a1100a601283850e1e06841b58029008e2652014c0b3010e2d741254025804a00a40948153005604f4257813e805700a40a9802b022612bc08d402b82a600dc0158146806f054c0d484af02d900a600b802902a6080c0948b5d08ee13fa014c70102a604a401481fd2116404401b8623167500de25784b7165d00a60bc84af0361009e0b180d4804b165418380910a86038200bc017004a009c10a81a2804f009c00b86a3007600940068029235e064c01b80c30102062a01bc14513b2139c4e082588053009c04f802912bd009e00b80251ff2068a00bc1a3004e013400b91af1ff21c0412b89df12d602bc02d84ef02460732013c027006d00ee01d81a2806f03f401b403b80a201240148053004e0024337803a80a746b4002808703162514411833f1f4e138c0314051805201240288053025203f40014053810e062c4b581fd0b72016c346834117a901460148051010e062c4b58b5d1289014600480fd00060d7c01b404d8cde04540078c8d0005012602480fd14750126337802912ba002401dc35f000500de0128a5a804f068c25e8822804b00940e881a3097e12bc261821103b2054c043402581fa00940138969005312e402d40278252000a012c02513ba05140fe805b0c6213b42dc8052804b03f45ae815c804307f40fc8086803b0f5c01b4011800e068a005c16f0196408c1f08fb915a60d740bd874c800f000c00e8023081a000c00e8011004600f4012910300ba03c4003800515e204045aa826f05c200842bc800b1e5100960088003003a008c04a803d0159008e002821a80430044003803d012a02b401180028023007400380210022413a011c4c50165004600280110ed10086003801d081a00140a48005022d007600180050162007431e8675037d00760018007052a090c010828901620434337809d08ae009401482f7018206d40d7807302aa007420680a1108500860028cc519720f1420687ea802309bc3134007852a001c05b804c800f009c0fe80030cde0494004802300760674790824700220ca400389fa8023067400184fb20d60044010403b8046009c02280e3213e2b82011c003004e01240718009033a3c8401180a5033206145a640238046001478580050092038c02280030cde04940138ec30f1e1e243b3802300120674790824704ee00ec054841d00a21e343fa85f10aee1bec2f985590b9e058439c886b03fa09e41bf90f70f6e1c84392874f0c1e018484c8e8080c32f2c066822a80a30114001866f024a009c761878d0fea008c33885f08093008c02280030cde04941a6836f0f1a1fd43c487ef020617c2013c2170005008e001866f024a01140048075033a3c841238027009213ec835801100a2050c109825f03fe008c1ba405180ea00440228003095e0084026897d09860ccc0358993075a2b5a026c0030cde2c3a010c1fd0cde2c3c02283750f0e12dc3be80208093000c02484b714090126001866f024a085c4778027000e0d2c58740078006011437d8fa709c613bc8178ae1114e) (ReplayFast.packedGroup 4 0xe417382190052003e01880df001e0992018c77b0af9006e006800501d61a0c01a8fd300620044019801b03b60124014c5b906a600a200dc039007e006c2ed8a02806703ac0fd91ff115603b4310804701160a9a000c07b006600dc46d87951eda306c1e88000805f00ec0178041058a00b2024c049061e2ada024c9a70606263a00bc3b501aa01ec77b8036800f001c00b401984f20062023c5fb002d011612880168003000471540438002398a020c0011ca500fe0008e26807b000471a403b8002381201bc0011bfd00ce0008e36805f000467a402d8002399a014c0011c89009e480800b18c22882010c02706b1006e68280168003003400d80011d7602c40104001800215cc042402181ae0b541648eb880370034002801b016200840868043055500860df82dd0c79006e0008084802b16540014013852a0062000c0150122003400a806b01aa004c16a804105ba001411e82430f5a017c000813501360b040d1827900421934006801500d60354009800101e608f416a82c3000a006c3a54021876a2ab473f806d1e09000600a806b01aa003400982d5048608f416182dd005200040468020805300140358d8b04e201a2010c2711add006e12186831fa6020c01f872b01ee18848d785fb0345005600d80f1047a0014006806b0486))) (q (q (ReplayFast.packedGroup 3 0x341218039060a003c0e38c270371003e0008385235612c40b84005800200ac00385b90d46005c0fa8005007a059c85540078006028c00080a70002003c001866f000e00748d686f300de2682007c0030146003400186330b720014016803d0162003a00ec00b000619bc038401b82b6005e0128000802b19bc00a401189720f02007c67700850006002800d0002056c075800f003a02c4121823f096605dc0b98f4b002216442ca8017004e052c6cc8067008a007a007c01100460006075800d003600740588243047e00140088595001e000415a400f800a0b9c10c802f0b72003a00dc00d000a006c0088009048a) (ReplayFast.packedGroup 2 0x1c261800a801f056c005c013000100160008007001a00ac00c8005060a008404d8366800b0004003802b0032002c0028009001e00548d689f3184e3ac200ac009159a309c5a2400f8002001c0158019000a00541c291ab006a12c456440058d46001c00d8005000e00240078245002a075a007c0b30012)) (q (ReplayFast.packedGroup 1 0x323400840018006003c000800d000a021c18280030962001c1678385041d001e00080050012309c10a82ea8007000400180050986029c0434005800a) (ReplayFast.packedGroup 0 0x18005000200e4005815b012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26241 : (runProg 6 (evenMask 217) (s26241,get4 s26241 0) p26241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5146,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6232 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z7177 u82 82) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z176,Z4426,Z176,Z176⟩,⟨(R Z1151 u24 24),(R Z5543 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2149 44),Z6534,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7397,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4813 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5752,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6784,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7694 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4980,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u20 20),(R Z6982 u94 94),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z5184,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1989,Z6282,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z7217 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5574 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2236 u108 108),Z6596,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z7451,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4857,Z471,Z471⟩,⟨Z1471,(R Z5818 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6838 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7757,Z3326,Z3326⟩⟩,⟨⟨Z691,Z5006,Z691,Z691⟩,⟨Z1789,Z6092,Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z7033,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),Z5465,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2066 104),Z6410,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2990,(R (R Z7244 u82 82) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z294 u86 86),(R Z4662 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1289,(R Z5635 u106 106),Z1289,Z1289⟩,⟨(R u48 (R u44 Z2260 44) 48),Z6700,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3215,(R Z7582 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),Z4901,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1509 22),Z5860,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2548 49),(R Z6901 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨(R Z720 u94 94),(R Z5041 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1828,Z6148,Z1828,Z1828⟩,⟨(R u102 Z2782 102),(R Z7071 u94 94),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1081 22),(R Z5511 u90 90),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2131 u106 106),(R Z6488 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7289 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4745,Z353,Z353⟩,⟨Z1305,(R Z5710 u106 106),Z1305,Z1305⟩,⟨Z2347,(R Z6737 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z7648 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,Z4956,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5978,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6934 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),(R Z5102 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z6192 u82 82) u94 94),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z790 79),Z5152,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6246 u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u88 Z2903 88),(R Z7189 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z182,Z4482,Z182,Z182⟩,⟨(R u88 Z1158 88),(R Z5548 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,Z6548,Z2153,Z2153⟩,⟨Z3124,(R Z7425 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R Z4818 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5771 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R Z7704 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4985,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6056 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),(R Z6990 u94 94),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5191,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6298,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R Z4564 u106 106),Z247,Z247⟩,⟨Z1241,(R Z5584 u90 90),Z1241,Z1241⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨Z3195,Z7484,Z3195,Z3195⟩⟩,⟨⟨Z483,Z4863,Z483,Z483⟩,⟨(R Z1495 u94 94),(R Z5838 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),Z6853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7766,Z3352,Z3352⟩⟩,⟨⟨Z695,Z5013,Z695,Z695⟩,⟨Z1800,Z6106,Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z7038 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R u22 Z1025 22),Z5472,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R Z3012 u106 106),(R Z7248 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1293,Z5642,Z1293,Z1293⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,⟨(R Z3226 u94 94),(R Z7587 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4908,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1513,Z5868,Z1513,Z1513⟩,⟨(R u113 Z2568 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),Z5048,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1838 44),Z6164,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u102 Z2796 102),(R (R Z7107 u92 92) u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3726⟩⟩,⟨⟨⟨Z139,Z4330,Z139,Z139⟩,⟨(R u22 Z1085 22),(R Z5521 u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 Z2137 44),(R Z6496 u94 94),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),(R Z7296 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4750,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨(R u48 Z2352 48),(R Z6751 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3256 127),(R Z7657 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z593,Z4964,Z593,Z593⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5992,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6942,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨(R u79 Z753 79),(R (R Z5108 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z6200 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z7136,Z2855,Z2855⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6256,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2920 49),(R Z7193 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4502,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1167,(R Z5560 u90 90),Z1167,Z1167⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7435 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5776,Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z6827 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7728 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4991,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1735 u38 38),Z6066,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u84 Z2689 84),Z6998,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R (R Z5424 u90 90) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2009 104),Z6314,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,(R (R Z7234 u82 82) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R Z269 u38 38),Z4630,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1274,(R Z5601 u106 106),Z1274,Z1274⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6660,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3199,(R Z7568 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z496,(R Z4884 u106 106),Z496,Z496⟩,⟨Z1501,(R Z5844 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2540 113),Z6883,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z7813,Z3359,Z3359⟩⟩,⟨⟨Z704,Z5019,Z704,Z704⟩,⟨Z1815,(R Z6124 u92 92),Z1815,Z1815⟩,⟨Z2750,(R Z7043 u82 82),Z2750,Z2750⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5491 u106 106),Z1064,Z1064⟩,⟨Z2102,(R Z6456 u92 92),Z2102,Z2102⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7254 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4730,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1297,(R Z5656 u106 106),Z1297,Z1297⟩,⟨Z2312,(R Z6719 u92 92),Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R (R Z7635 u92 92) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4915,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1517 22),Z5942,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2573 113),(R Z6913 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3467⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5056,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 Z1850 104),(R Z6172 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2811 63),(R Z7117 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3758⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4374 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1095 22),(R Z5531 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2141,(R Z6512 u94 94),Z2141,Z2141⟩,⟨(R u44 Z3085 44),(R (R Z7332 u92 92) u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z390,Z4758,Z390,Z390⟩,⟨Z1364,(R Z5732 u106 106),Z1364,Z1364⟩,⟨(R u48 Z2364 48),(R Z6755 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3263 127),(R Z7676 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4969 u90 90),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1629,Z6008,Z1629,Z1629⟩,⟨Z2645,Z6970,Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u15 Z761 15),Z5116,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R Z6218 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7161,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),Z6270,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),(R Z7199 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4526 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5567 u90 90) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2203,Z6586,Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R Z7441 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1419 u20 20),Z5786,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2527 113),(R Z6833 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7732 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z684,Z5001,Z684,Z684⟩,⟨(R Z1762 u106 106),Z6080,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2706 49),Z7007,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z953 84),(R Z5447 u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6344,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2986,(R (R Z7238 u82 82) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z284,(R Z4649 u106 106),Z284,Z284⟩,⟨(R Z1283 u90 90),(R Z5610 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6672,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3203,(R Z7575 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4891,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u22 Z1505 22),(R Z5851 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2544 49),(R Z6890 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7850,Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z5036 u106 106),Z712,Z712⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨(R u22 Z2768 22),(R Z7052 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),Z5507,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,(R Z6480 u92 92),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7263 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4740,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z5671,Z1301,Z1301⟩,⟨Z2342,Z6728,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R (R Z7641 u92 92) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z562,Z4920,Z562,Z562⟩,⟨Z1553,(R Z5964 u82 82),Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z6917,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3495⟩,⟨⟨(R u79 Z745 79),Z5097,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1857 104),(R Z6184 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2826 63),(R Z7125 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4414 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R Z5536 u90 90),Z1129,Z1129⟩,⟨Z2145,(R Z6526 u94 94),Z2145,Z2145⟩,⟨Z3099,(R Z7344 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4806 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1388 u92 92),(R Z5737 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2384,(R Z6768 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7684 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R Z4974 u90 90),Z618,Z618⟩,⟨(R (R Z1655 u92 92) u94 94),Z6022,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2664,(R Z6976 u92 92),Z2664,Z2664⟩,Z3586⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5137,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1911,(R Z6225 u82 82),Z1911,Z1911⟩,⟨Z2886,Z7171,Z2886,Z2886⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5147,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6236,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u88 Z2898 88),(R Z7178 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u84 Z177 84),Z4466,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1153 u24 24),(R (R Z5544 u90 90) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2150 44),Z6536,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7412 u94 94),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4814 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5761 u106 106),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6790,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7695 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4981,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z6983 u94 94),Z2678,Z2678⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5185,Z917,Z917⟩,⟨Z1990,Z6284,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z7223 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4558,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5575 u90 90),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6600,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z7452,Z3177,Z3177⟩⟩,⟨⟨Z472,Z4858,Z472,Z472⟩,⟨Z1490,(R Z5820 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6839,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z7758,Z3327,Z3327⟩⟩,⟨⟨Z692,Z5009,Z692,Z692⟩,⟨Z1796,Z6094,Z1796,Z1796⟩,⟨(R u113 Z2732 113),Z7034,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5466 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6412,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2991,(R (R Z7245 u82 82) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z300,(R Z4668 u106 106),Z300,Z300⟩,⟨Z1290,(R Z5636 u106 106),Z1290,Z1290⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6702,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3220,(R Z7584 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z525 15),Z4903,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,Z5861,Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z6902 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩,⟨⟨(R Z721 u94 94),Z5044,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u44 Z1832 44),Z6156,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2787 102),Z7080,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4314 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1082 22),(R (R Z5514 u90 90) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2133 u106 106),(R Z6490 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7290 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,Z4746,Z354,Z354⟩,⟨Z1306,Z5711,Z1306,Z1306⟩,⟨Z2348,Z6746,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z7649 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4958,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5982 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6935 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3506⟩,⟨⟨(R u79 Z750 79),(R Z5103 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z6194 u82 82),Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z7133,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z5154,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6248 u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7190 u82 82) u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4486 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1159 88),(R Z5549 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,Z6556,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z7432 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4819 u90 90) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5772 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R Z6818 u92 92) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7710 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4988,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z6058 u94 94),Z1712,Z1712⟩,⟨Z2684,(R Z6991 u94 94),Z2684,Z2684⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3994 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5192,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2004 104),(R Z6302 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z250 22),Z4568,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1248,(R Z5585 u90 90),Z1248,Z1248⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6624,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3196,Z7485,Z3196,Z3196⟩⟩,⟨⟨Z484,Z4866,Z484,Z484⟩,⟨(R Z1496 u94 94),(R Z5840 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),Z6854,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,Z7768,Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z5014 u106 106),Z696,Z696⟩,⟨Z1812,Z6110,Z1812,Z1812⟩,⟨(R u113 Z2743 113),(R Z7040 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4110,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,(R Z5481 u106 106),Z1038,Z1038⟩,⟨Z2087,Z6442,Z2087,Z2087⟩,⟨(R Z3013 u90 90),(R Z7249 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4698,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,Z5650,Z1294,Z1294⟩,⟨Z2300,Z6713,Z2300,Z2300⟩,⟨(R Z3227 u94 94),Z7632,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4910,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1514 22),Z5872,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),(R Z6907 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3462⟩,⟨⟨(R u15 Z728 15),Z5050,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1845 104),Z6166,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2801 u86 86),(R Z7108 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4342 u106 106),Z141,Z141⟩,⟨(R u22 Z1086 22),(R Z5522 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 Z2138 44),(R Z6500 u94 94),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z7305,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4753,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,Z5716,Z1343,Z1343⟩,⟨Z2358,(R (R Z6752 u82 82) u92 92),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7658 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,Z4965,Z602,Z602⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6943,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3538⟩,⟨⟨(R u79 Z757 79),(R Z5112 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z6204 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z7142,Z2859,Z2859⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6258,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2921 49),(R Z7194 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z189,Z4510,Z189,Z189⟩,⟨Z1181,(R Z5564 u90 90),Z1181,Z1181⟩,⟨(R u44 Z2191 44),Z6568,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3152 127),(R Z7436 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4831 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5777,Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6828 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u112 112),(R Z7729 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z660 79),Z4992,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨(R u84 Z2691 84),Z6999,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z5429 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2010 104),Z6334,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,(R (R Z7235 u82 82) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z275,Z4638,Z275,Z275⟩,⟨Z1277,Z5605,Z1277,Z1277⟩,⟨(R u44 Z2252 44),Z6664,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3200,(R Z7569 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u90 90),(R Z4886 u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u22 Z1502 22),(R Z5845 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2541,(R Z6884 u82 82),Z2541,Z2541⟩,⟨Z3380,Z7839,Z3380,Z3380⟩⟩,⟨⟨Z706,Z5020,Z706,Z706⟩,⟨Z1817,(R Z6126 u94 94),Z1817,Z1817⟩,⟨Z2753,(R Z7047 u82 82),Z2753,Z2753⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,(R Z5492 u106 106),Z1065,Z1065⟩,⟨Z2104,(R Z6460 u92 92),Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7255 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4733,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,Z5662,Z1298,Z1298⟩,⟨Z2313,(R Z6720 u94 94),Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R (R Z7637 u92 92) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4916,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1518 22),Z5954,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2575 113),(R Z6914 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3488⟩,⟨⟨(R u79 Z742 79),(R Z5088 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1851 104),(R Z6174 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2814 63),(R Z7118 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4378 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1096 22),(R Z5532 u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2142,(R Z6518 u94 94),Z2142,Z2142⟩,⟨Z3086,(R Z7341 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z391 88),(R Z4761 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R Z5733 u106 106),Z1366,Z1366⟩,⟨(R Z2373 u38 38),(R Z6761 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7677 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4971 u90 90),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1630 u24 24),Z6016,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,(R (R Z6971 u92 92) u94 94),Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5125,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1901 102),(R Z6220 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7162,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5178,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z6272,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),(R Z7200 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4534,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5569 u90 90) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2204,Z6588,Z2204,Z2204⟩,⟨(R u127 Z3163 127),(R Z7442 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z5787,Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6835 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨Z688,Z5002,Z688,Z688⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z7026,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5452,Z969,Z969⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6404 u92 92),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2987,(R (R Z7239 u82 82) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u102 Z286 102),(R Z4650 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1285 u90 90),Z5614,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2256 44),Z6692,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3208,(R Z7577 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4892,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1506,(R Z5852 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2545 49),Z6891,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,Z7852,Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z5037 u106 106),Z715,Z715⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u22 Z2771 22),(R Z7057 u94 94),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),Z5508,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2122,(R Z6482 u92 92),Z2122,Z2122⟩,⟨(R u127 Z3045 127),(R Z7270 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4741,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R Z5690 u106 106),Z1302,Z1302⟩,⟨Z2343,Z6729,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R (R Z7642 u92 92) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z565,(R Z4952 u90 90),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5966,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6921 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R u79 Z746 79),Z5099,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1860,(R (R Z6186 u82 82) u92 92),Z1860,Z1860⟩,⟨(R u127 Z2834 127),(R Z7126 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩⟩,⟨⟨⟨Z172,(R Z4416 u90 90),Z172,Z172⟩,⟨Z1141,(R Z5539 u90 90),Z1141,Z1141⟩,⟨Z2146,(R Z6528 u94 94),Z2146,Z2146⟩,⟨Z3108,(R Z7347 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4807,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1389 u92 92),Z5741,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2394 102),(R Z6781 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R Z7687 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4976 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,(R Z6979 u92 92),Z2668,Z2668⟩,Z3587⟩,⟨⟨(R u15 Z766 15),Z5138,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6226 u82 82),Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z7172,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z5150 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),Z6242,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u88 Z2900 88),(R Z7186 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u84 Z179 84),Z4470,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1154 u24 24),(R Z5545 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2151 44),Z6540,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7423 u92 92) u94 94),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4815 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1397,(R Z5768 u106 106),Z1397,Z1397⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6791,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7696 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4983,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6050,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R Z6988 u94 94),Z2681,Z2681⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3943,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5186,Z934,Z934⟩,⟨(R (R Z1999 u40 40) u47 47),Z6290,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R Z7226 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4561 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5579 u90 90),Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z6608,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3191,Z7458,Z3191,Z3191⟩⟩,⟨⟨Z475,(R Z4861 u106 106),Z475,Z475⟩,⟨Z1491,(R Z5821 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z6845,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,Z7764,Z3328,Z3328⟩⟩,⟨⟨Z693,Z5010,Z693,Z693⟩,⟨Z1798,(R Z6102 u82 82),Z1798,Z1798⟩,⟨(R u113 Z2733 113),Z7035,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4096 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5467,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6418,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2992,(R (R Z7246 u82 82) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),Z4682,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1291,Z5640,Z1291,Z1291⟩,⟨(R u44 Z2262 44),Z6704,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3224,(R Z7585 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z531 15),Z4906,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1511 22),Z5862,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2550 49),(R Z6904 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨(R Z722 u94 94),Z5045,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u44 Z1833 44),Z6160,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u102 Z2791 102),(R Z7096 u94 94),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1083 22),(R Z5518 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2134 u106 106),(R Z6492 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7291 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4748,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨(R u48 Z2349 48),Z6747,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3254 127),(R Z7650 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4959 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5984 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z6936,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R Z5104 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R Z6196 u82 82),Z1886,Z1886⟩,⟨(R u127 Z2850 127),Z7134,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u112 112),Z5155,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6252 u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7191 u82 82) u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u84 Z184 84),Z4490,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1161 88),(R Z5550 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,Z6560,Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z7433 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4824 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5773 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R Z6819 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7721 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4989,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u38 38),Z6062,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2687,Z6992,Z2687,Z2687⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z5418 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2006 104),(R Z6306 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R (R Z7230 u82 82) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z259 22),Z4581,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1259,(R Z5586 u90 90),Z1259,Z1259⟩,⟨(R u48 (R u44 Z2247 44) 48),Z6628,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3197,Z7486,Z3197,Z3197⟩⟩,⟨⟨Z485,Z4867,Z485,Z485⟩,⟨(R Z1497 u94 94),(R Z5841 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6879,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,Z7792,Z3355,Z3355⟩⟩,⟨⟨Z697,Z5015,Z697,Z697⟩,⟨Z1813,Z6118,Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4114,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1049,(R Z5488 u106 106),Z1049,Z1049⟩,⟨Z2089,(R (R Z6450 u92 92) u94 94),Z2089,Z2089⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7251 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4706,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1295,Z5652,Z1295,Z1295⟩,⟨Z2303,(R Z6714 u82 82),Z2303,Z2303⟩,⟨(R Z3228 u94 94),(R (R Z7633 u92 92) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4911,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1515 22),Z5890,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),(R Z6908 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3464⟩,⟨⟨(R u15 Z732 15),Z5054,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1847,Z6168,Z1847,Z1847⟩,⟨Z2806,(R Z7112 u92 92),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨Z154,Z4346,Z154,Z154⟩,⟨(R u22 Z1093 22),(R (R Z5525 u90 90) u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2139 44),(R Z6504 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,(R Z7320 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),(R Z4754 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,(R Z5725 u106 106),Z1355,Z1355⟩,⟨(R u48 Z2360 48),(R (R Z6753 u82 82) u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3258 127),(R Z7659 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4966 u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1627 u24 24),Z5996,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),Z6944,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3540⟩,⟨⟨Z758,(R Z5113 u90 90),Z758,Z758⟩,⟨Z1897,(R Z6210 u82 82),Z1897,Z1897⟩,⟨Z2870,Z7143,Z2870,Z2870⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1967 102),Z6260,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2926 49),(R Z7196 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4514,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5565 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2192 44),Z6572,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3153 127),(R Z7438 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4832,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5778,Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z6829 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7730 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4995 u106 106),Z671,Z671⟩,⟨(R Z1737 u38 38),Z6072,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u84 Z2693 84),Z7000,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z5430 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z6338,Z2015,Z2015⟩,⟨Z2981,(R (R Z7236 u82 82) u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u102 Z277 102),Z4642,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1280,Z5606,Z1280,Z1280⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6666,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3201,(R Z7572 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z507 u106 106),(R Z4887 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1503,(R Z5846 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6886,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z7842,Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z5029 u106 106),Z708,Z708⟩,⟨Z1818,(R Z6128 u94 94),Z1818,Z1818⟩,⟨(R u22 Z2757 22),(R Z7050 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4134 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z5493 u106 106),Z1069,Z1069⟩,⟨Z2107,(R Z6464 u92 92),Z2107,Z2107⟩,⟨Z3018,(R Z7256 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4737 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5665 u106 106),Z1299,Z1299⟩,⟨(R Z2318 u47 47),Z6721,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R (R Z7639 u92 92) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4918,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,Z5960,Z1519,Z1519⟩,⟨(R Z2593 u82 82),(R Z6915 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3489⟩,⟨⟨(R u79 Z743 79),Z5092,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1854,(R Z6176 u82 82),Z1854,Z1854⟩,⟨(R u63 Z2815 63),(R Z7119 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4390 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5534 u90 90),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2143,(R Z6520 u94 94),Z2143,Z2143⟩,⟨(R u44 Z3087 44),(R Z7342 u92 92),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4766,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1381,(R Z5735 u106 106),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z6762 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R Z7682 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4972 u90 90) u106 106),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1631 u24 24),Z6018,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,(R Z6972 u92 92),Z2652,Z2652⟩,Z3577⟩,⟨⟨(R u15 Z763 15),Z5127,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R Z6222 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7169,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5180,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),Z6278,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4542,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5570 u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6590,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z7444,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨Z1452,Z5788,Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6836 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7739,Z3323,Z3323⟩⟩,⟨⟨Z689,Z5004,Z689,Z689⟩,⟨Z1770,Z6088,Z1770,Z1770⟩,⟨(R u49 Z2719 49),Z7031,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5454,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6406 u94 94),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2988,(R (R Z7240 u82 82) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u102 Z288 102),(R Z4651 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1286 u90 90),Z5615,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2258 44),Z6694,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3209,(R Z7578 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4893,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1507,Z5855,Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6899,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3417⟩,⟨⟨(R Z718 u94 94),(R Z5039 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u44 Z1826 44),Z6140,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2774 u38 38),Z7067,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4170,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R Z5509 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2125,(R Z6484 u92 92),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z7282 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4743,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R Z5691 u106 106),Z1303,Z1303⟩,⟨Z2344,(R Z6731 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z7643 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4954,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5968,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6923,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),Z5100,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1863 104),(R (R Z6188 u82 82) u92 92),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2837 127),(R Z7127 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4418 u90 90),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1142,(R Z5540 u90 90),Z1142,Z1142⟩,⟨(R u44 Z2147 44),(R Z6530 u94 94),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3118 u108 108),(R Z7351 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4811,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1390 u92 92),Z5750,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6782 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7688 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4977 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6980 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3589⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5141 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6228 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2892 88),(R Z7173 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z5151,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1960 102),Z6244,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7187 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u84 Z181 84),Z4474,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1156 88),(R Z5546 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2152 44),Z6546,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7424 u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4816 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,(R Z5769 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6807 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7702 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4984 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6054 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),(R Z6989 u94 94),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨Z935,Z5190,Z935,Z935⟩,⟨(R (R Z2001 u40 40) u47 47),Z6292,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,(R Z4563 u106 106),Z244,Z244⟩,⟨Z1239,(R Z5580 u90 90),Z1239,Z1239⟩,⟨(R Z2240 u108 108),Z6620,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,Z7459,Z3194,Z3194⟩⟩,⟨⟨Z478,Z4862,Z478,Z478⟩,⟨(R Z1494 u94 94),(R Z5822 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),Z6846,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7765,Z3351,Z3351⟩⟩,⟨⟨Z694,Z5011,Z694,Z694⟩,⟨Z1799,(R Z6104 u82 82),Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z7036,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R (R u104 Z2081 104) u112 112),Z6436,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3002,(R (R Z7247 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),Z4686,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1292,Z5641,Z1292,Z1292⟩,⟨(R u44 Z2266 44),Z6706,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R Z3225 u94 94),(R Z7586 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4907 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1512,Z5867,Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨(R Z723 u94 94),Z5046,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨(R u102 Z2793 102),Z7106,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1084 22),(R Z5519 u90 90),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2135,(R Z6494 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7292 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4749,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,Z5714,Z1308,Z1308⟩,⟨(R u48 Z2351 48),(R Z6749 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3255 127),(R Z7651 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4963,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5990,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6937,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3528⟩,⟨⟨(R u79 Z752 79),(R Z5105 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z6198 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),Z7135,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5156,Z811,Z811⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6254,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2912,(R Z7192 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z185,Z4494,Z185,Z185⟩,⟨(R u88 Z1162 88),(R (R Z5559 u90 90) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z7434 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4825 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5774,Z1406,Z1406⟩,⟨(R u49 Z2515 49),(R Z6820 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R Z7727 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4990,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u38 38),Z6064,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u84 Z2688 84),Z6995,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5421 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2007 104),Z6310,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2971,(R (R Z7232 u82 82) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u22 Z261 22),Z4583,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1273,Z5598,Z1273,Z1273⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6658,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3198,(R (R Z7567 u92 92) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z486,(R Z4883 u106 106),Z486,Z486⟩,⟨Z1499,(R Z5842 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6881,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z7794,Z3357,Z3357⟩⟩,⟨⟨Z702,Z5018,Z702,Z702⟩,⟨Z1814,(R Z6122 u92 92),Z1814,Z1814⟩,⟨(R u113 Z2745 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z5489 u106 106),Z1063,Z1063⟩,⟨Z2096,(R (R Z6452 u92 92) u94 94),Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7253 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4726,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,Z5653,Z1296,Z1296⟩,⟨Z2304,Z6716,Z2304,Z2304⟩,⟨(R Z3229 u94 94),(R (R Z7634 u92 92) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4914 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5918,Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R Z6909 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),Z5055,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R Z6170 u82 82),Z1848,Z1848⟩,⟨(R u63 Z2808 63),(R Z7116 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4362,Z159,Z159⟩,⟨(R u22 Z1094 22),(R Z5530 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 Z2140 44),(R Z6510 u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z7321 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4757,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,Z5731,Z1356,Z1356⟩,⟨(R u48 Z2361 48),(R Z6754 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3259 127),(R Z7674 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4968 u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1628 u24 24),Z6000,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6960 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨(R u15 Z760 15),(R Z5114 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z6212 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),Z7159,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),Z6264,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2929 49),(R Z7198 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5566 u90 90) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2193 44),Z6580,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3154 127),(R Z7440 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u20 20),Z5781,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2526 113),(R Z6830 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z7731 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z678,Z5000,Z678,Z678⟩,⟨(R u102 Z1750 102),Z6078,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2694,Z7006,Z2694,Z2694⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z5436 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,Z6342,Z2029,Z2029⟩,⟨Z2984,(R (R Z7237 u82 82) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u102 Z282 102),Z4646,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),Z5607,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6668,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3202,(R Z7574 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4888 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1504,(R Z5850 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z6889 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z7849,Z3395,Z3395⟩⟩,⟨⟨Z710,Z5034,Z710,Z710⟩,⟨(R u44 Z1820 44),Z6130,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u22 Z2766 22),(R Z7051 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),Z5506,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,(R Z6472 u92 92),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z7262 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4738,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z5666,Z1300,Z1300⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7640 u92 92) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4919,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),(R Z5962 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2594,(R Z6916 u82 82),Z2594,Z2594⟩,Z3493⟩,⟨⟨(R u79 Z744 79),(R Z5095 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1856 104),(R Z6182 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2821 63),(R Z7120 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4410 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5535 u90 90) u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2144,(R Z6524 u94 94),Z2144,Z2144⟩,⟨(R u44 Z3091 44),(R Z7343 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u88 Z393 88),Z4803,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1382,(R Z5736 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R Z6763 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7683 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4973 u90 90),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u88 Z1652 88),Z6020,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2658,(R Z6973 u92 92),Z2658,Z2658⟩,Z3585⟩,⟨⟨(R u15 Z764 15),Z5128,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R Z6224 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7170,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z881 22),Z5181,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4546,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5571 u90 90) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6592,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7450,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z465,(R Z4852 u106 106),Z465,Z465⟩,⟨Z1470,(R Z5817 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6837 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z5005 u106 106),Z690,Z690⟩,⟨Z1788,Z6090,Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z7032,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5457 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2062 104),(R Z6408 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2989,(R (R Z7242 u82 82) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u102 Z291 102),(R Z4652 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1287,(R Z5632 u106 106),Z1287,Z1287⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6696,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3214,(R Z7579 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),Z4897,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),Z5856,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2547 49),Z6900,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3418⟩,⟨⟨Z719,(R Z5040 u106 106),Z719,Z719⟩,⟨(R u44 Z1827 44),Z6146,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2781,(R Z7070 u92 92),Z2781,Z2781⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4178,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5510 u90 90),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R Z6486 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7288 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,(R Z4744 u106 106),Z349,Z349⟩,⟨Z1304,Z5709,Z1304,Z1304⟩,⟨Z2345,Z6733,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z7646 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z575 44),Z4955,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5970,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6930,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨(R u79 Z748 79),Z5101,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1868 u108 108),(R (R Z6190 u82 82) u94 94),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2846 127),Z7128,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4422,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1150 u24 24),(R Z5541 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2148 44),(R Z6532 u94 94),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3119 u92 92),(R Z7352 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z406,Z4812,Z406,Z406⟩,⟨(R Z1392 u92 92),Z5751,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6783,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7691 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4978 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6981 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3591⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5143,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6230 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7176 u82 82) u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26241 ok26241)
