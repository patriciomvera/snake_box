import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s20090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 466953) (lf 864791188308672564) (lf 466953) (lf 466953)) (node (lf 1071971074416656582) (lf 6936777493816350752788) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 68727597867061)) (node (node (lf 13624254603) (lf 864793393975787578) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 9150548944137946316878) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 101162049536048) (lf 134704470204565) (lf 134704470204565)) (lf 68727329366077)) (node (node (lf 12013723795) (lf 9297942718657935556624) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 114355585286192) (lf 16644571321) (lf 16644571321)) (lf 140752254009504) (lf 3285391)) (node (node (lf 103914654638229) (lf 10469408796) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 801715503818473480) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15772246187) (lf 3195211))) (node (node (node (lf 1335435) (lf 1597464) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 16912449588) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712273) (lf 6936741474914936373286) (lf 1712273) (lf 1712273)) (lf 1135043461982863572)) (node (node (lf 702640716170477700) (lf 16107724912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825639475) (lf 74773770788872) (lf 3825639475) (lf 3825639475)) (node (lf 135254360342678) (lf 114356189265968) (lf 135254360342678) (lf 135254360342678)) (lf 141304224653533)) (node (node (lf 85771907383428) (lf 138548129792016) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 936852082962071612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892547) (lf 3424537)) (node (node (lf 778255) (lf 138548935098396) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 1098953083654569992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 138554573168868) (lf 3277139))) (node (node (node (lf 9463472261) (lf 1116999920441557020) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 119859653066816) (lf 7315365933) (lf 7315365933)) (node (lf 8929188018558074372242) (lf 882796793409601574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577650871)) (node (node (lf 11745222791) (lf 79168327057424) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 747678908379611156) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 8707800052675719594040) (lf 138003542139091) (lf 138003542139091)) (lf 1007711)) (node (node (lf 1677910037) (lf 1080959575597105176) (lf 1677910037) (lf 1677910037)) (node (lf 68723839311917) (lf 990900776048754758) (lf 68723839311917) (lf 68723839311917)) (lf 7852564549) (lf 3309861)) (node (node (lf 2214797329) (lf 954865381221548076) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 936825693676109836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 70926084186217) (lf 3318163))) (node (node (node (lf 13355835527) (lf 11678277678) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 138552693194836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 8707709972986590625834) (lf 7852433477) (lf 7852433477)) (lf 8389615731)) (node (node (lf 114908697043081) (lf 837748699420786704) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023607) (lf 105014500917286) (lf 66524816023607) (lf 66524816023607)) (lf 14832853149) (lf 8658067521)) (node (node (lf 1286173) (lf 16107044888) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1062964968028889170) (lf 516151) (lf 516151)) (lf 66528037642341) (lf 3440961)) (node (node (lf 100617059360903) (lf 981897974504865836) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 7748380189865518874644) (lf 129207314768011) (lf 129207314768011)) (lf 1990771) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 7046832137) (lf 864793387331960884) (lf 7046832137) (lf 7046832137)) (node (lf 1071970524325265550) (lf 9002839851673342902292) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 112434528969722038816768052)) (node (node (lf 13624369291) (lf 13087801408) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 630578720997998600) (lf 7583703057) (lf 7583703057)) (node (lf 1098995421161226388) (lf 936852081955274800) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 1080943082922737680) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 860288695843356722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 942181) (lf 3293453)) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 74773770403848) (lf 581699) (lf 581699)) (lf 13429788193594314408036) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 136352529055768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009387) (lf 9150449851752004452406) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 846767993437683750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2023543)) (node (node (lf 85771370446980) (lf 963883580894396494) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987412501) (lf 765688908842614796) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167513) (lf 1062970465587003440) (lf 5839167513) (lf 5839167513)) (lf 139104664395965)) (node (node (lf 954848892909928580) (lf 9298239956233342550032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026797) (lf 1062952873400983612) (lf 35738222026797) (lf 35738222026797)) (lf 1925283) (lf 3473693)) (node (node (lf 1319055) (lf 95661001654316) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 747674510937079820) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194347) (lf 3211609))) (node (node (node (lf 13221601413) (lf 100066497314860) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 7896134310629814681664) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 945847188192903206) (lf 6241820755) (lf 6241820755)) (lf 8121131065)) (node (node (lf 26939175854093) (lf 1080943082922508304) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 801722103908155412) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 1062952873401057340) (lf 990912328639266970) (lf 990912328639266970)) (lf 2105595)) (node (node (lf 3825410057) (lf 131948911951896) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 1098987168514957382) (lf 68723570810909) (lf 68723570810909)) (lf 15906676933) (lf 3309867)) (node (node (lf 12953329821) (lf 1080969471201902636) (lf 12953329821) (lf 12953329821)) (node (lf 14027366537) (lf 1062926485121531916) (lf 14027366537) (lf 14027366537)) (lf 62129454063665) (lf 3342691))) (node (node (node (lf 1122313) (lf 102265520603188) (lf 1122313) (lf 1122313)) (node (lf 26941189365777) (lf 138552827412566) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132995510293) (lf 882803388063301680) (lf 51132995510293) (lf 51132995510293)) (lf 8255135803)) (node (node (lf 936828446616682632) (lf 963849490866208784) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023605) (lf 882798991828877354) (lf 66524816023605) (lf 66524816023605)) (lf 16980353237) (lf 17249050873)) (node (node (lf 51131384569877) (lf 963883575726948376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 134148204068959) (lf 1564855) (lf 1564855)) (lf 8255283307) (lf 3547567)) (node (node (lf 1035923583015338118) (lf 1135023662652096556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 6936741465019331723284) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577896691) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 864780748316999696) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616842) (lf 1080969471201902644) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 184723389923344) (lf 8117450179329202356244) (lf 184723389923344) (lf 184723389923344)) (lf 136905641320661)) (node (node (lf 15944059559947) (lf 13826023502) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357093109778) (lf 801715506838388744) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 5839151175) (lf 1062952873400696880) (lf 5839151175) (lf 5839151175)) (lf 139105067245805)) (node (node (lf 29139004497941) (lf 7896071233846752313360) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 97863514972210) (lf 103916399583387) (lf 103916399583387)) (lf 13060808272824844976194) (lf 3440913)) (node (node (lf 8117288054694580748428) (lf 8855301932278463594524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 801715507442368520) (lf 1630403) (lf 1630403)) (lf 13429788193594314358828) (lf 3211601))) (node (node (node (lf 73733) (lf 107212853116956) (lf 73733) (lf 73733)) (node (lf 59927477723179) (lf 105565599039546) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 91266444820518) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712130803)) (node (node (lf 5301739535) (lf 1117009268907638868) (lf 5301739535) (lf 5301739535)) (node (lf 4094074901) (lf 891789698409218060) (lf 4094074901) (lf 4094074901)) (node (lf 189121772027928) (lf 1099008059235991600) (lf 189121772027928) (lf 189121772027928)) (lf 9445872513899808129212)) (node (node (lf 5838675991) (lf 3490021400) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 945863680263340100) (lf 33539064504349) (lf 33539064504349)) (lf 8929278100447367282850) (lf 3408159)) (node (node (lf 1237135) (lf 1116988373152940076) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 6936741460621285212172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943823) (lf 3391835))) (node (node (node (lf 4764803079) (lf 1335340) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 117661569302606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 1098969576328986662) (lf 51132995625029) (lf 51132995625029)) (lf 141303956283577)) (node (node (lf 44533509398541) (lf 702640710196887568) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 891794096455729172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1099008059235991656) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 6107389979) (lf 1080963973643681816) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 1062960569982378058) (lf 139101174472861) (lf 139101174472861)) (lf 7047274567) (lf 3162419)) (node (node (lf 1581217) (lf 14227767340) (lf 1581217) (lf 1581217)) (node (lf 13960249480) (lf 846753702739410956) (lf 13960249480) (lf 13960249480)) (lf 132507192107217) (lf 3309929))) (node (node (node (lf 79174032212100) (lf 116561319460916) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703087) (lf 136355548954736) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 1098976173398310960) (lf 134705007206611) (lf 134705007206611)) (lf 16980598971)) (node (node (lf 1204243) (lf 1134986279256424464) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 1062942977796333610) (lf 8120705081) (lf 8120705081)) (lf 778331) (lf 17249018097)) (node (node (lf 85837127663781805736280076) (lf 837755296490553372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241712) (lf 8707493781512778776584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040960235) (lf 3260741)) (node (node (lf 466983) (lf 819750793317351470) (lf 466983) (lf 466983)) (node (lf 100949364644900102929465358) (lf 846758097833033748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880275) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 10939105304) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 14362001460) (lf 129204361715851) (lf 129204361715851)) (node (lf 14027448465) (lf 945837292588253204) (lf 14027448465) (lf 14027448465)) (lf 136905641205973)) (node (node (lf 9887652990688889487364) (lf 14362894422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 936823495659749384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164759) (lf 1062957271447273520) (lf 135804116164759) (lf 135804116164759)) (lf 139105067049149)) (node (node (lf 83418980840614172431630340) (lf 117657408552976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 1098983324787834936) (lf 138001260109995) (lf 138001260109995)) (lf 1876163) (lf 3293461)) (node (node (lf 778273) (lf 117658213859356) (lf 778273) (lf 778273)) (node (lf 1459221260487139394) (lf 9002839845076273135624) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1135039063399416036) (lf 3342673))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (node (lf 133605361361107) (lf 7674674288259443916838) (lf 133605361361107) (lf 133605361361107)) (lf 16577880279)) (node (node (lf 11745239183) (lf 1135043458626453624) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 990868890211549196) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 9002947954557074407474) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056887)) (node (node (lf 12282159239) (lf 116553870049304) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 1098986069003329604) (lf 35738221977645) (lf 35738221977645)) (lf 860261) (lf 3522847)) (node (node (lf 1318945) (lf 116553870114860) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 828739301008605196) (lf 15503843527) (lf 15503843527)) (lf 16040714415) (lf 3244381))) (node (node (node (lf 10134560903) (lf 131952334995500) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 138552290541646) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 93465468076074) (lf 64327135158293) (lf 64327135158293)) (lf 136905708437688)) (node (node (lf 82209907429036952849072136) (lf 8855139796094808195088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772813337) (lf 990873288258060308) (lf 31339772813337) (lf 31339772813337)) (lf 1567303803656110108) (lf 1958079)) (node (node (lf 14698127515) (lf 13825064984) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 1062963868517261392) (lf 138551150198940) (lf 138551150198940)) (lf 16577781927) (lf 3359035)) (node (node (lf 434221) (lf 16643981356) (lf 434221) (lf 434221)) (node (lf 12175328513094792527882) (lf 1062926485121990668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507124990160) (lf 3260781))) (node (node (node (lf 5033517067) (lf 138551552344116) (lf 5033517067) (lf 5033517067)) (node (lf 4362477613) (lf 8043735292514105196622) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319253) (lf 909828284765110320) (lf 134704470319253) (lf 134704470319253)) (lf 16846119099)) (node (node (lf 10134659219) (lf 7822203192758487072784) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 103360468844592) (lf 12886417590) (lf 12886417590)) (lf 14832771233) (lf 17248952513)) (node (node (lf 103914386186381) (lf 1080949679992438812) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 747672308155727880) (lf 106115557171361) (lf 106115557171361)) (lf 16040943819) (lf 3211591)) (node (node (lf 7046750217) (lf 8855301942174068244526) (lf 7046750217) (lf 7046750217)) (node (lf 114912858300559) (lf 990873288056373268) (lf 114912858300559) (lf 114912858300559)) (lf 16309182643) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 860217) (lf 12214255668) (lf 860217) (lf 860217)) (node (lf 936862535504150670) (lf 7674647256766074994708) (lf 936862535504150670) (lf 936862535504150670)) (lf 66528305913909)) (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 9298122896727891165262) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269653364932) (lf 1062950674377408560) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329235005)) (node (node (lf 14161207443) (lf 819734300642934800) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 6980100144) (lf 1531963) (lf 1531963)) (lf 17181573280) (lf 3318163)) (node (node (lf 103914654638221) (lf 963856087936040988) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 828737101985349640) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 9224444023324234301610) (lf 3244363))) (node (node (node (lf 1597579) (lf 116561319460888) (lf 1597579) (lf 1597579)) (node (lf 3288703019) (lf 1080980466318344244) (lf 3288703019) (lf 3288703019)) (node (lf 16174948497) (lf 765703203097755686) (lf 16174948497) (lf 16174948497)) (lf 1117027414004498644)) (node (node (lf 702640716170477700) (lf 16644595832) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074931) (lf 1062924286098661384) (lf 4094074931) (lf 4094074931)) (node (lf 135254360244374) (lf 1062963868517138480) (lf 135254360244374) (lf 135254360244374)) (lf 141304224653501)) (node (node (lf 954848892909928580) (lf 8855391997673941401616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 945859282216828988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892515) (lf 3375389)) (node (node (lf 86441664369572614215221262) (lf 8043708243428550230044) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 666609713886167052) (lf 15369674949) (lf 15369674949)) (lf 1957999) (lf 3293523))) (node (node (node (lf 10000343173) (lf 1134996726765027356) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 131954281152576) (lf 7315234829) (lf 7315234829)) (node (lf 8929206032956583854226) (lf 9002893904764476096550) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2039929)) (node (node (lf 13892706439) (lf 819734300642705424) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 765693306889125908) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1062950674377801784) (lf 138003542139083) (lf 138003542139083)) (lf 974943)) (node (node (lf 1677893641) (lf 100059182432280) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311901) (lf 108864469794886) (lf 68723839311901) (lf 68723839311901)) (lf 958565) (lf 3326245)) (node (node (lf 4362346521) (lf 1080966172666970156) (lf 4362346521) (lf 4362346521)) (node (lf 14027382981) (lf 945832893065068556) (lf 14027382981) (lf 14027382981)) (lf 62129722695761) (lf 3514795))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 119861129461846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 8707800044979138199594) (lf 5704818709) (lf 5704818709)) (lf 8389615707)) (node (node (lf 114909770817677) (lf 864770297587662864) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825655833) (lf 860285396503117862) (lf 3825655833) (lf 3825655833)) (lf 139103053766869) (lf 8658034801)) (node (node (lf 15944730714125) (lf 16643981336) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 120953259155548) (lf 516143) (lf 516143)) (lf 8121098345) (lf 3473729)) (node (node (lf 127005875364007) (lf 1080977167783411756) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 747678908983590932) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7852679251) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 10920940896786848202760) (lf 1080966172666970164) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1712209) (lf 846758100785922068) (lf 1712209) (lf 1712209)) (lf 112434676543674628493180980)) (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 666607518017028104) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 945859281344233520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672121417788)) (node (node (lf 7748434236364146507923) (lf 9150404794865009737744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 882803389875388466) (lf 103916399648939) (lf 103916399648939)) (lf 876647) (lf 3326221)) (node (node (lf 121506572181645) (lf 8855274910680699322396) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1062924286098276360) (lf 614467) (lf 614467)) (lf 13429734148749317144620) (lf 3359055))) (node (node (node (lf 1089541) (lf 89620667007004) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 116560447045686) (lf 3020251149) (lf 3020251149)) (node (lf 102157552558725185994768402) (lf 882796790993518630) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147479)) (node (node (lf 85771571798148) (lf 981897979403911246) (lf 85771571798148) (lf 85771571798148)) (node (lf 4094107701) (lf 801717705861644300) (lf 4094107701) (lf 4094107701)) (node (lf 8120885273) (lf 1098999263142838320) (lf 8120885273) (lf 8120885273)) (lf 139104127525053)) (node (node (lf 116558702747780) (lf 85764859985944) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026781) (lf 891820484734795844) (lf 35738222026781) (lf 35738222026781)) (lf 1990851) (lf 3490077)) (node (node (lf 1564833) (lf 864786790262095916) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 8707610877302113878028) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 3227993))) (node (node (node (lf 13221666949) (lf 107214597963820) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 8855401031261475225664) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 9002956955159259398182) (lf 5704933445) (lf 5704933445)) (lf 8121032761)) (node (node (lf 26939175854089) (lf 1116971880478343184) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 860288693830090772) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 9002956971651933814852) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105591)) (node (node (lf 84626873552489231146975240) (lf 136347495333912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570745373) (lf 936859779543466058) (lf 68723570745373) (lf 68723570745373)) (lf 16443547845) (lf 3375405)) (node (node (lf 1319069) (lf 1116998268757737516) (lf 1319069) (lf 1319069)) (node (lf 13960265924) (lf 1098955282677366796) (lf 13960265924) (lf 13960265924)) (lf 111225898279995991999184944) (lf 3178857))) (node (node (node (lf 1677860873) (lf 105564055535668) (lf 1677860873) (lf 1677860873)) (node (lf 62125695688749) (lf 131956025983066) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672045589) (lf 936846584397054000) (lf 64327672045589) (lf 64327672045589)) (lf 16980599027)) (node (node (lf 936836693155233932) (lf 981863889644126224) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825639449) (lf 891806191083634730) (lf 3825639449) (lf 3825639449)) (lf 14832803997) (lf 17249050865)) (node (node (lf 51131384569869) (lf 981897974504865816) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 6124949611188743929864) (lf 1564847) (lf 1564847)) (lf 7315742795) (lf 3178821)) (node (node (lf 1035927981061849222) (lf 1080981565829988396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 8707628896098669903892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846332147) (lf 3195253)))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383498) (lf 1116998268757737524) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1513271052884099088) (lf 9002893894868871446548) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139104664576213)) (node (node (lf 24740152582155) (lf 14228414548) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816619585683) (lf 860288693024784392) (lf 102816619585683) (lf 102816619585683)) (node (lf 7986667603) (lf 936856480001851440) (lf 7986667603) (lf 7986667603)) (lf 139105067245789)) (node (node (lf 46731190542357) (lf 8855301925681393827856) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 891817741928415288) (lf 138001394393259) (lf 138001394393259)) (lf 1892581) (lf 3457297)) (node (node (lf 8117414157133615939732) (lf 9298023790048298139676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 9002812823478508863496) (lf 1663171) (lf 1663171)) (lf 139104396091627) (lf 3244369))) (node (node (node (lf 4630585349) (lf 878301993364799516) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 8855301948771138011194) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953392339) (lf 6936777503711955402790) (lf 120410953392339) (lf 120410953392339)) (lf 16712130791)) (node (node (lf 5301985295) (lf 1135023667417153620) (lf 5301985295) (lf 5301985295)) (node (lf 7852236853) (lf 909804096918732812) (lf 7852236853) (lf 7852236853)) (node (lf 189124053729304) (lf 6936804531906789441586) (lf 189124053729304) (lf 189124053729304)) (lf 9335178535360133824700)) (node (node (lf 5838921751) (lf 105557411594264) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 990899676537126980) (lf 33539064438813) (lf 33539064438813)) (lf 1876069) (lf 3440927)) (node (node (lf 1564823) (lf 102258474123308) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 7674611223571009454092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040943791) (lf 3490139))) (node (node (node (lf 4764852231) (lf 1597484) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 119860592590926) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 828755793683021866) (lf 64327672045651) (lf 64327672045651)) (lf 140754200477940)) (node (node (lf 44533509398537) (lf 7084252365015470014480) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 909808494965243924) (lf 1515577) (lf 1515577)) (lf 68725718605853) (lf 2056431)) (node (node (lf 10537361555) (lf 1116992771199516696) (lf 10537361555) (lf 10537361555)) (node (lf 105565801365660) (lf 945870277333106768) (lf 105565801365660) (lf 105565801365660)) (lf 16040911047) (lf 3326259)) (node (node (lf 1368227) (lf 14362001452) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8707709956493916209164) (lf 1663051) (lf 1663051)) (lf 141303419347153) (lf 3178861))) (node (node (node (lf 1138699) (lf 117660831105076) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 138554572243056) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330785941) (lf 846777889042399280) (lf 121510330785941) (lf 121510330785941)) (lf 16846315739)) (node (node (lf 3422724115) (lf 783705503489703952) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 101159298072624) (lf 66524816023577) (lf 66524816023577)) (lf 778327) (lf 2105593)) (node (node (lf 86322065875085) (lf 864776894657429532) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 666607514862911496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846266603) (lf 3293509)) (node (node (lf 319497) (lf 102266258800686) (lf 319497) (lf 319497)) (node (lf 100949364644900102929432590) (lf 882786895388868628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13086588952) (lf 1335431) (lf 1335431)) (node (lf 129205167022219) (lf 14630469684) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174948559) (lf 9002956945263654748180) (lf 16174948559) (lf 16174948559)) (lf 139104664461525)) (node (node (lf 9887652997285959254020) (lf 14631067738) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089971177395601554) (lf 945830694914506760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116066455) (lf 1098986069003108400) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719085)) (node (node (lf 83418980840616371454885892) (lf 119856431841296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010609527555859234970) (lf 882808887433527356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1876131) (lf 3326229)) (node (node (lf 221207) (lf 119857237147676) (lf 221207) (lf 221207)) (node (lf 1459212463387459588) (lf 846751503716155400) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131957302051044) (lf 3162451))) (node (node (node (lf 172037) (lf 10469531676) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 113262583201856) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410819158163) (lf 828753597881057318) (lf 120410819158163) (lf 120410819158163)) (lf 16577880247)) (node (node (lf 13892722831) (lf 702640708586242064) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 76972794044428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 9002857885863061717048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056879)) (node (node (lf 14429642887) (lf 131948911886360) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 909835982755938374) (lf 35738221977629) (lf 35738221977629)) (lf 7852630117) (lf 3178789)) (node (node (lf 2214830105) (lf 131948911951916) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 846753699786522636) (lf 13893165191) (lf 13893165191)) (lf 8855513644349823500462) (lf 3277149))) (node (node (node (lf 11208302727) (lf 136352529055788) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 117661971955796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 1062942977795948586) (lf 6241820741) (lf 6241820741)) (lf 140754200477880)) (node (node (lf 79724190736521) (lf 783705503087034384) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 105013293416468) (lf 66524279136309) (lf 66524279136309)) (lf 12839492372788973043740) (lf 1153058960071049406)) (node (node (lf 12550627475) (lf 14227767320) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550108) (lf 990907373118521426) (lf 138551351550108) (lf 138551351550108)) (lf 15503777959) (lf 3350935)) (node (node (lf 1315106070263595012) (lf 16912449580) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12175328519691862294538) (lf 9003074034455920082956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1153054011731837136) (lf 3285391))) (node (node (node (lf 9597722763) (lf 12215148598) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9298113889528636407886) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206597) (lf 936849882931986480) (lf 134705007206597) (lf 134705007206597)) (lf 9298289549712696230074)) (node (node (lf 10403094675) (lf 7895990169053459496976) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 107758515421232) (lf 136352328261814) (lf 136352328261814)) (lf 17181671632) (lf 2105537)) (node (node (lf 121506572230797) (lf 1134992876326191132) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197728441) (lf 747672311913824264) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 3227975)) (node (node (lf 466993) (lf 9150449847353957941294) (lf 466993) (lf 466993)) (node (lf 131405666967751) (lf 81370840170516) (lf 131405666967751) (lf 131405666967751)) (lf 2007157) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 860169) (lf 1080963973643681844) (lf 860169) (lf 860169)) (node (lf 1071971074416656526) (lf 9002812830075578630164) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727329169461)) (node (node (lf 13624270987) (lf 1135009371618508858) (lf 13624270987) (lf 13624270987)) (node (lf 4362477585) (lf 9150566958536455831630) (lf 4362477585) (lf 4362477585)) (node (lf 990909030104334484) (lf 1098979471933243440) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672658419804)) (node (node (lf 12013756563) (lf 9664102416) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 129749620613168) (lf 33539064487979) (lf 33539064487979)) (lf 843877) (lf 3178765)) (node (node (lf 121506840682637) (lf 1080949679992504348) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 846751500763267080) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1941613) (lf 3260747))) (node (node (node (lf 1335443) (lf 117658683621400) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 1135023662652096564) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728595) (lf 801731996492890150) (lf 1728595) (lf 1728595)) (lf 1135041812513980628)) (node (node (lf 79174300680324) (lf 16912769148) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187605) (lf 1098953083654496264) (lf 3557187605) (lf 3557187605)) (node (lf 1108003719927611542) (lf 1098992666072973360) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527069)) (node (node (lf 116558702747794) (lf 8855401004873196158992) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548349) (lf 990895278490615868) (lf 1548349) (lf 1548349)) (lf 1990891) (lf 3391773)) (node (node (lf 1319067) (lf 8855392004271011168284) (lf 1319067) (lf 1319067)) (node (lf 14295801989) (lf 8707529812508821061644) (lf 14295801989) (lf 14295801989)) (lf 7584211023) (lf 3342675))) (node (node (node (lf 13221568645) (lf 10939170860) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 136352327729216) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 909818391173873702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8121147509)) (node (node (lf 13892968591) (lf 9663873040) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 81370236190740) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 9003074058645175894072) (lf 121510733373595) (lf 121510733373595)) (lf 909407)) (node (node (lf 3825410069) (lf 105557411659800) (lf 3825410069) (lf 3825410069)) (node (lf 33538661785629) (lf 108858631249990) (lf 33538661785629) (lf 33538661785629)) (lf 827461) (lf 3424553)) (node (node (lf 4362346513) (lf 12885426220) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 990868890009862156) (lf 13356277897) (lf 13356277897)) (lf 62129722695729) (lf 3195235))) (node (node (node (lf 13355901063) (lf 100066497314868) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 131955757547606) (lf 3288719405) (lf 3288719405)) (node (lf 7852433429) (lf 828760191729549360) (lf 7852433429) (lf 7852433429)) (lf 8389615675)) (node (node (lf 720655664502898824) (lf 9664036880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 860288695038050342) (lf 66524279136281) (lf 66524279136281)) (lf 121510733455517) (lf 8658034753)) (node (node (lf 33537050976269) (lf 16912449560) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 1062970465587028060) (lf 1581247) (lf 1581247)) (lf 13282196226605860044900) (lf 3506497)) (node (node (lf 819750800901554310) (lf 1117005965339246636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 9002758786880050085908) (lf 981897982089117834) (lf 981897982089117834)) (lf 7852679219) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 12885426228) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 9002857866071852417044) (lf 62127843434513) (lf 62127843434513)) (lf 112434676557187076642734132)) (node (node (lf 7453250302387237781643) (lf 1135012670153392192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 105012487651336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653250196) (lf 990895278289027120) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 114852565098911132447113276)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 891810589130145842) (lf 103916399648923) (lf 103916399648923)) (lf 942183) (lf 3375377)) (node (node (lf 121508719730837) (lf 105563585773596) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 1098953083654111240) (lf 680003) (lf 680003)) (lf 13429788193594314407980) (lf 3490127))) (node (node (node (lf 872488965) (lf 107212853051420) (lf 872488965) (lf 872488965)) (node (lf 7315234859) (lf 117659958689846) (lf 7315234859) (lf 7315234859)) (node (lf 102158438002440724053245970) (lf 936839987327270950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8121147447)) (node (node (lf 1171471) (lf 963886881576763476) (lf 1171471) (lf 1171471)) (node (lf 3825639445) (lf 828739303625916428) (lf 3825639445) (lf 3825639445)) (node (lf 8120868889) (lf 129749620686896) (lf 8120868889) (lf 8120868889)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 909834883244310596) (lf 68723839311931) (lf 68723839311931)) (lf 1990819) (lf 3522845)) (node (node (lf 1269911) (lf 11677319212) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 765688905688498188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175194319) (lf 3277145))) (node (node (node (lf 882786900221427845) (lf 102265520603180) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026049810471) (lf 9298239982621621616704) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 990883184466690086) (lf 7852433491) (lf 7852433491)) (lf 113643749955258445950943288)) (node (node (lf 26939175837705) (lf 702640709660016656) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 828743701672427540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 1062957271447568452) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105583)) (node (node (lf 3959660571) (lf 864791188308672536) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 990902975072010314) (lf 106115557187741) (lf 106115557187741)) (lf 134156258156740) (lf 3457325)) (node (node (lf 12953329809) (lf 1135012667535654956) (lf 12953329809) (lf 12953329809)) (node (lf 13289160840) (lf 8707691942095406694412) (lf 13289160840) (lf 13289160840)) (lf 111225898279995991998988336) (lf 3211625))) (node (node (node (lf 9731907719) (lf 1335348) (lf 9731907719) (lf 9731907719)) (node (lf 4362477615) (lf 136354072559706) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 97863514603568) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019)) (node (node (lf 936836693155233928) (lf 1080943082922672144) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279119897) (lf 936842187357421610) (lf 66524279119897) (lf 66524279119897)) (lf 16980353181) (lf 2105597)) (node (node (lf 85835946946058649289785356) (lf 1117024657037197336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 630578717843881992) (lf 1581121) (lf 1581121)) (lf 7315742763) (lf 3195205)) (node (node (lf 8486322024707295297670) (lf 1117024657037197356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 801722100888240148) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 13825065012) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470322704) (lf 9002947938064399990804) (lf 184725470322704) (lf 184725470322704)) (lf 139104933028069)) (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 882780300131205128) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 990899676335603760) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245757)) (node (node (lf 46732801155093) (lf 9150449830861283524624) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 945860937456959544) (lf 138001394393243) (lf 138001394393243)) (lf 1925349) (lf 3490065)) (node (node (lf 8117414155484147122316) (lf 113260167282716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 6936804508817045258248) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 3260753))) (node (node (node (lf 1409392645) (lf 837759151358033948) (lf 1409392645) (lf 1409392645)) (node (lf 4094042157) (lf 113262180548666) (lf 4094042157) (lf 4094042157)) (node (lf 133605092925651) (lf 801732000116785190) (lf 133605092925651) (lf 133605092925651)) (lf 16712130775)) (node (node (lf 9731956875) (lf 1117010366271782998) (lf 9731956875) (lf 9731956875)) (node (lf 7852171285) (lf 936825694683004940) (lf 7852171285) (lf 7852171285)) (node (lf 1794139) (lf 9002839868166017318962) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884)) (node (node (lf 12282159251) (lf 360472) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 107759119622212) (lf 68723570860077) (lf 68723570860077)) (lf 7852597349) (lf 3473695)) (node (node (lf 1564815) (lf 105557411659820) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 8707628891700623392780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911055) (lf 3539291))) (node (node (node (lf 4764917767) (lf 117660831105068) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 131955220676686) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 846770192460939306) (lf 64327135158341) (lf 64327135158341)) (lf 1153058410315284664)) (node (node (lf 82208726765350394861289480) (lf 85771570872336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 35737953558581) (lf 936830092729516052) (lf 35737953558581) (lf 35737953558581)) (lf 68725718556701) (lf 2023663)) (node (node (lf 10537361547) (lf 12885426200) (lf 10537361547) (lf 10537361547)) (node (lf 138551351550138) (lf 990906273606893648) (lf 138551351550138) (lf 138551351550138)) (lf 16040911015) (lf 3391797)) (node (node (lf 1400995) (lf 14630469676) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8707745985290935238668) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1153054011731837136) (lf 3195245))) (node (node (node (lf 2885787659) (lf 131954482479156) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 138555109113976) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319301) (lf 882806686598234160) (lf 134704470319301) (lf 134704470319301)) (lf 16846250203)) (node (node (lf 5570207763) (lf 7084333429808762830864) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 105015708942384) (lf 8120639513) (lf 8120639513)) (lf 778319) (lf 17249018049)) (node (node (lf 103914386186389) (lf 10469343260) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288176160) (lf 6789068426640514777096) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906726091) (lf 3342661)) (node (node (lf 860199) (lf 105564793733166) (lf 860199) (lf 860199)) (node (lf 114912858300615) (lf 936830091722620948) (lf 114912858300615) (lf 114912858300615)) (lf 16846315731) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 13086654488) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 16107044916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027448465) (lf 1098959680724336660) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513108)) (node (node (lf 86321394720907) (lf 14631329882) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376418857106) (lf 990866691188293640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135254360342726) (lf 1098989367538040880) (lf 135254360342726) (lf 135254360342726)) (lf 141304224719069)) (node (node (lf 117108525670547) (lf 131951059927056) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 891816086688284732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925351) (lf 3375385)) (node (node (lf 221199) (lf 131951865233436) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 936823496263729160) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 138554573168874) (lf 3195219))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 116561118134336) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605361377491) (lf 846767996390572070) (lf 133605361377491) (lf 133605361377491)) (lf 16577781975)) (node (node (lf 11745222795) (lf 79167790186512) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 1062926485121916940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 882806689014251576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056863)) (node (node (lf 14429905047) (lf 136347495268376) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 936857580520210502) (lf 68723839311925) (lf 68723839311925)) (lf 7315693637) (lf 3227941)) (node (node (lf 2214830097) (lf 1080963973643681836) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 882782497342357516) (lf 15503909063) (lf 15503909063)) (lf 1974385) (lf 3293533))) (node (node (node (lf 13355786375) (lf 138549404860460) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 131955623329876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 6936777505910978658346) (lf 7852499029) (lf 7852499029)) (lf 140754200461496)) (node (node (lf 114908697059469) (lf 79168327221264) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543159) (lf 81370840555540) (lf 4362543159) (lf 4362543159)) (lf 14832853205) (lf 8658067577)) (node (node (lf 14698373275) (lf 14362001432) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 115461539561554) (lf 532543) (lf 532543)) (lf 1108016365720617126) (lf 3375425)) (node (node (lf 1368103) (lf 954876376337989676) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 747678905225494548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140753663541456) (lf 3375473))) (node (node (node (lf 10403029131) (lf 13087719478) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 8043744299713359953998) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 945857082320945200) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 12013707411) (lf 8855220860888101011472) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 108858027065392) (lf 16644513974) (lf 16644513974)) (lf 14765654176) (lf 3187075)) (node (node (lf 121508719730843) (lf 95667980976156) (lf 121508719730843) (lf 121508719730843)) (node (lf 869299194305118368) (lf 765686706665242632) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846250187) (lf 3260743)) (node (node (lf 401417) (lf 131953073193006) (lf 401417) (lf 401417)) (node (lf 131405532717255) (lf 1062930883168043028) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867123) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 7046897713) (lf 1116992771199516724) (lf 7046897713) (lf 7046897713)) (node (lf 1071971074416623758) (lf 6936804515414115024916) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 112434676557187077582389332)) (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (node (lf 7583834161) (lf 9298140911126400680014) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653364884) (lf 882808885621522480) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 954842291477315600) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 134148203995184) (lf 32439015923739) (lf 32439015923739)) (lf 876645) (lf 3244301)) (node (node (lf 121508719763613) (lf 100066027552796) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 936823494652854280) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3293515))) (node (node (node (lf 1597587) (lf 117660831105048) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 105565330604086) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033618231379) (lf 828753594659766310) (lf 50033618231379) (lf 50033618231379)) (lf 1135043461982748884)) (node (node (lf 85771571798154) (lf 16913031292) (lf 85771571798154) (lf 85771571798154)) (node (lf 7852171315) (lf 666609717040283660) (lf 7852171315) (lf 7852171315)) (node (lf 8120885333) (lf 1098993765584617520) (lf 8120885333) (lf 8120885333)) (lf 139104664527037)) (node (node (lf 116558232961156) (lf 9150666003643397701648) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026805) (lf 103361073111100) (lf 35738222026805) (lf 35738222026805)) (lf 1925315) (lf 3440925)) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 15369543813) (lf 747674507178983436) (lf 15369543813) (lf 15369543813)) (lf 7584210991) (lf 3178841))) (node (node (node (lf 10000375941) (lf 13086654508) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 138551351017536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 936839988938145830) (lf 1744981) (lf 1744981)) (lf 8121131113)) (node (node (lf 1187857) (lf 954842291477086224) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 860285395295158292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241098) (lf 9002956967253887303740) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 115457138689183988937637950)) (node (node (lf 2214797321) (lf 426008) (lf 2214797321) (lf 2214797321)) (node (lf 68723570810925) (lf 1062958370959122502) (lf 68723570810925) (lf 68723570810925)) (lf 16443613413) (lf 3162411)) (node (node (lf 10805813393) (lf 954868679756480556) (lf 10805813393) (lf 10805813393)) (node (lf 14027382921) (lf 76972793659404) (lf 14027382921) (lf 14027382921)) (lf 62129722499121) (lf 3309923))) (node (node (node (lf 13356032135) (lf 107214597963828) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 136353804124246) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 846774590507466800) (lf 64327672045637) (lf 64327672045637)) (lf 8255332443)) (node (node (lf 7674566190327676371080) (lf 954842291477250064) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953542169) (lf 1098983323579875366) (lf 35737953542169) (lf 35737953542169)) (lf 139103053766813) (lf 8657969217)) (node (node (lf 51129237020685) (lf 954876376337989656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 129749620686943) (lf 1564859) (lf 1564859)) (lf 1925227) (lf 3522881)) (node (node (lf 1035927981531652258) (lf 1080980466318344236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053955576127045770) (lf 765693303735009300) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7718199347) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 963875879145439284) (lf 32438747504683) (lf 32438747504683)) (node (lf 184725470322766) (lf 7748515297854340235284) (lf 184725470322766) (lf 184725470322766)) (lf 139104933028083)) (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (node (lf 11289920813158069854226) (lf 74773166424072) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1761367) (lf 103361072824368) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460)) (node (node (lf 15944596496403) (lf 7822284257551779889168) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 936846585403932722) (lf 138001394393267) (lf 138001394393267)) (lf 942187) (lf 3408145)) (node (node (lf 121508719730829) (lf 7896071240443822080028) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 6789203534629336137736) (lf 1614019) (lf 1614019)) (lf 13429788191944845590572) (lf 3178833))) (node (node (node (lf 1409359877) (lf 89620667072540) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 9150666024534118629430) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 945847186716229670) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986667575)) (node (node (lf 3154255887) (lf 981901280086278228) (lf 3154255887) (lf 3154255887)) (node (lf 7852204085) (lf 882782499154460684) (lf 7852204085) (lf 7852204085)) (node (lf 189124053745748) (lf 134148204068912) (lf 189124053745748) (lf 189124053745748)) (lf 9445872513900345000124)) (node (node (lf 3691192343) (lf 1080949679992307736) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504365) (lf 936856481008582724) (lf 33539064504365) (lf 33539064504365)) (lf 1597603) (lf 3359007)) (node (node (lf 1269903) (lf 1080959575597105196) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 6789167508031340363788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175194287) (lf 3293529))) (node (node (node (lf 1105927) (lf 105564055535660) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 116562057658446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933397) (lf 1062940778773151782) (lf 5704933397) (lf 5704933397)) (lf 136905775554745)) (node (node (lf 44531361882121) (lf 6420169578360718196752) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 882786897200971796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 1098993765584797778) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105535)) (node (node (lf 6107144219) (lf 12214255640) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 111057654505546) (lf 139101174472891) (lf 139101174472891)) (lf 1892455) (lf 3359023)) (node (node (lf 1319057) (lf 13825065004) (lf 1319057) (lf 1319057)) (node (lf 13960265864) (lf 9002839847275296391180) (lf 13960265864) (lf 13960265864)) (lf 111225898279995991730552880) (lf 3260777))) (node (node (node (lf 9731907717) (lf 1597492) (lf 9731907717) (lf 9731907717)) (node (lf 3288719377) (lf 138553095848026) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785989) (lf 1062947375842476080) (lf 121510330785989) (lf 121510330785989)) (lf 16980599003)) (node (node (lf 936836693155217544) (lf 1116971880478507024) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543129) (lf 93465468461098) (lf 4362543129) (lf 4362543129)) (lf 1135028616763703452) (lf 17249050817)) (node (node (lf 85837127663781805736280084) (lf 85765396987932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96716463925156082222497824) (lf 630578721601978376) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7181262891) (lf 3227973)) (node (node (lf 401447) (lf 1135039055815114796) (lf 401447) (lf 401447)) (node (lf 61028197556239) (lf 828743699055116308) (lf 61028197556239) (lf 61028197556239)) (lf 16443662515) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 14227767348) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712335) (lf 8117513229723985657876) (lf 1712335) (lf 1712335)) (lf 139104933028053)) (node (node (lf 80999653353768227677749252) (lf 14362632278) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 891787499385962504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 107759119401008) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180221)) (node (node (lf 46732801187861) (lf 116557896908816) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 105015709335608) (lf 102816351084699) (lf 102816351084699)) (lf 1990885) (lf 3522833)) (node (node (lf 8117414157133615890572) (lf 116558702215196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 828737105206640648) (lf 1613893) (lf 1613893)) (lf 1135039063399416036) (lf 3293521))) (node (node (node (lf 106501) (lf 864780749122306076) (lf 106501) (lf 106501)) (node (lf 3288702989) (lf 117660227125306) (lf 3288702989) (lf 3288702989)) (node (lf 118211795902611) (lf 9002812839971183280166) (lf 118211795902611) (lf 118211795902611)) (lf 16712130743)) (node (node (lf 9731956871) (lf 1117010368419266646) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 945832893937762316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 9002857882564526833714) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 14429642899) (lf 113254932512792) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1062957271447494724) (lf 68723570860061) (lf 68723570860061)) (lf 7047258181) (lf 3490079)) (node (node (lf 855771900466610318) (lf 426028) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14430101703) (lf 801717702841729036) (lf 14430101703) (lf 14430101703)) (lf 16040911023) (lf 3178845))) (node (node (node (lf 9597689991) (lf 119857706909740) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 136353267253326) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 936842186350526506) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284664)) (node (node (lf 82209907429036952849072140) (lf 7822122127965194256400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 945837291984273428) (lf 3825655861) (lf 3825655861)) (lf 1567320846287716436) (lf 2023615)) (node (node (lf 12550643867) (lf 1116998268757737496) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 114356189388880) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16577781959) (lf 3359031)) (node (node (lf 1466531) (lf 16107044908) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 8707800028486463782924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140753663541484) (lf 3244397))) (node (node (node (lf 5033271307) (lf 138549404860468) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688721) (lf 7896161339924160348238) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 891813885987192880) (lf 117112149942421) (lf 117112149942421)) (lf 16846250171)) (node (node (lf 5570453523) (lf 95667175669776) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 101161445556272) (lf 136902151184567) (lf 136902151184567)) (lf 17248788689) (lf 2105585)) (node (node (lf 121506572230805) (lf 954848888547016732) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 666607518621007880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15906726059) (lf 3162439)) (node (node (lf 7046832167) (lf 7896071250339426730030) (lf 7046832167) (lf 7046832167)) (node (lf 131405666967755) (lf 945837291111579668) (lf 131405666967755) (lf 131405666967755)) (lf 16846315699) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 1335320) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 16643981364) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1974481) (lf 765703199339659302) (lf 1974481) (lf 1974481)) (lf 1135043461982863588)) (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 105012488110088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211594469526) (lf 990906273405468720) (lf 118211594469526) (lf 118211594469526)) (lf 141304224719037)) (node (node (lf 117108525670533) (lf 136349106503696) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 909830485197799484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1990887) (lf 3408153)) (node (node (lf 778267) (lf 136349911810076) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 1062924286098735112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 138554371817700) (lf 3227987))) (node (node (node (lf 565253) (lf 963877533110681628) (lf 565253) (lf 565253)) (node (lf 4094009357) (lf 117660629778496) (lf 4094009357) (lf 4094009357)) (node (lf 133605092909203) (lf 7748515307749944885286) (lf 133605092909203) (lf 133605092909203)) (lf 16577781943)) (node (node (lf 13892706443) (lf 783705503086870544) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 860278798225293332) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 936849884542795832) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 963870385950048390) (lf 11677319192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221912093) (lf 945864779774967878) (lf 35738221912093) (lf 35738221912093)) (lf 893029) (lf 3260709)) (node (node (lf 4362346525) (lf 12482723884) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 909804095509233676) (lf 127008023109831) (lf 127008023109831)) (lf 62129856913489) (lf 3342685))) (node (node (node (lf 11208351879) (lf 95668450787374) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 136353669906516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820693) (lf 846770195413827626) (lf 6241820693) (lf 6241820693)) (lf 2056315)) (node (node (lf 88520417976457) (lf 819734300642869264) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 1062930883168428052) (lf 35737953558553) (lf 35737953558553)) (lf 16980353243) (lf 8658067569)) (node (node (lf 8043618171440365453450) (lf 14630469656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 115455701016658) (lf 516155) (lf 516155)) (lf 66528037642343) (lf 3408193)) (node (node (lf 3691372583) (lf 963883575726948396) (lf 3691372583) (lf 3691372583)) (node (lf 129207314800843) (lf 7231871355800711905300) (lf 129207314800843) (lf 129207314800843)) (lf 140753663525072) (lf 3408241))) (node (node (node (lf 11476770955) (lf 1135007172595253302) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 8855401038958056620110) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007206549) (lf 990893079265738800) (lf 134705007206549) (lf 134705007206549)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 9150368766067990708240) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 114362027737136) (lf 136352328261814) (lf 136352328261814)) (lf 17181671584) (lf 3219847)) (node (node (lf 88521223348365) (lf 864776894657495068) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151800) (lf 8707628889501600137224) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16846250155) (lf 3162443)) (node (node (lf 860209) (lf 8855401021365870575662) (lf 860209) (lf 860209)) (node (lf 113813078204559) (lf 1098959680723877908) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867093) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p20090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x358e1b28d62870b07441c24d6b83a635aa66ac38f19a935961b38d649ae70e546b94d47839a351a693c3931a4d33fe1c38cfe9a1714fc6854d1f8396347a67ec1d719f934b61c98d2c82570dac0954cef86ce33ba12ec36b04b9098e1b58262843f075410f421d83aa08726bfc38f07510fae1c983ea87cb0e4c1f243e387260f8a313c1d70c4d0b3e1b482ce85a30da4168432386ce0c8a18ec36706390c6e1b3831a83d7074c0f541e783a6079a0f6c1d303d908860ea8220852f075c14b429b83ae0a6a222c395088907960e981e4859b0da4166494d86ce253214fc1d7053d0a660eb8298853b075c14e43c187220f021f3c39307cd0fa61c983e888870e54221437f86ca0dfa1c0c36507010df61b2837c9aeb0e446bf4d5f83aa357a297c52f1ae935160e48d449a37075c68d4d0186d23402389c04b0e2536660218d6d02411fd63f486088e431fd4390425f83ca07ac2aa825e9b2f339c1e64d9581fe04a26c9c25b018202e403847318e62068a6c8c03d073d363e28f861e8e8b1fd43a24d8d8b5e175a6c5c60917cb0e7c3b987ee8e5b1cb45f24d8983920e0a6c3c7190fdd36162a483a89b07016c03383cc9b031b6c12c81b69aff019c2ad83c09afb030405e8028873f0e1c1cf4c8d89d213fa61fcbf9191a05945e24be184f609f44894bdf889a11942308c0e88830e54220472d8e5a2f842368c3e8e5b116422a8bde8cd31da4396442782a219a421384ba9af719c418e45ab8b5616a429847f38fea1fca665c05b1827010c0384a299826113c66544418bf211024abca2912ad312e31e83bd0945310e31e84a297cb2f946258457188535e664d8bff08ae329a220c109088135de1e683d107ea0f026bac521003a07aa18fc367063d28a617782e31451255e4a982dd12ad35ce07f84429ae3005400e80709adf35a46b54d6d803201c26b5c05b03d535a62ac85550db5359e1ca80ff08813596338831e9ac71bbc1c04d61872a1102128c0af04a10c861b383209abf16040458220976b1b74300868884c30dac130470586ca07241be423180ea15b404b87051425089e11882251762089c5e94225847a08945da4231975a2eec1188bc89abb09746adc5b70b6614c21cdc3870735284e03a8212940f107c37b850292970f441e683fb07810e1637d8384928714dc1cf47058f9a1c1216fcbef02862e0a16ac2d512860b7c50082f3140d0b7e16f82e51425250e16a894b12860b844a24d598da21b2432d4d578dbe1a226aac3670bd617bc1914703871615bc38180790425354e17485ed09090e8629e83a08ee71f043b947198f821c626a8c5470d4e187a6a7c7750e371d6c38d4d4d8a3a147c33d4ce78ab6339a6a5c6fb03a20e0a6a4c5a706c609dc057824e8fbf1ff43ff87de9a8f02e40754d4586a2350e37783829a831b841b94d17870e14f41ce40318a7600c468b4d3f8f9a1cea697c1cf1a5d34f637d8d3c8ea3050c2328118842301e410840ef8ff21d42074c0ef035203a269ec1d10a05039e05d80e69a7714c430785969a7300cc1ce4d378722018406283c09a6b16740148153036d34ce3ae874f90121d3a392c7ff0e491f4e3e9878a8cdb19b433585309a630734697c0b901d902ae2bc85ba814f029c00780aa83d3074c0f44d2d81020f9a673c1d319cd34ae1b286f505ee0e12694c365070933760628cdc9a4f02041f44d258ce610e42654d23808e33b40144d2186ce19dc2d486da9a3f13ac27f4d1d8c2e1aba68dc5f902120a6a0cbc0b9039a03920cac195034a065a68cc2a908da03cc08d4a2785de0b8c5134d17856609040ed4d15808e0482689c1cf0df61084281465d808e062409046598cba1b2c32c4d118cfe163a687c6fd0ed5343635581389a1700dc12181da9a130c440db4d078ede1f5e3f887d69a0b060c06f80a09a0705e40db4d018c8204f4166477f8efe1fe43b54cff8a8200f423683a099fb17dc33c829c99f7150c15a81da99f3190409e84a099ef1dfc3fc870499eb06a40d382610daa0b3a095c5af04c104960958011024933ce11c823716e133c603f80a08b230e4c678458d8b22141c2c645df99da04822ecc5d90d9a177a678c58101160f9a677c677063933b607d80f9036d33762dc84048fbb0dac2dc82608d6b0dac12f46b38d661b2435a478783ae33723a3c7870e8d1f4e40487dc8eef1fe43bf46fd8dfa1dda389c38f0e251f363fc87468f431de43c047018e021e821d8c55107611bfe37f87cc8ef31bfc3bc470387b21c0c3a447878ff21f4a389c54b09020ea212dc36b04b51c0e38187868b431f8c389459d826e04ec01441398b4214542ce4135827204d4014438386ca0e0a675c159099533a6057827301b1339e03381ea929b0d340e4838286eb0d741ba462781fa0a6a310c09501a90ba631385170c410b5616a82e905da0b6c4a642e985aa28a416c895685ab0ba416a82e712a533966718bad0486316a671c239046e088c5da4bcb848608e45e54ce18b92171c6614cdd81fa17bc14d4cb399ba32cc15782a1196d33761558cdc99b70aac66d4cdf8d9e1b240ab831e996732cc66ec2b3054632d266dc2b3190932ce65982a71975336666c85c70b86323a66ccc910b92332266bc05f00c606da66ac0490751334e0238128982f112c22d8c16848b0e1c231839a847b091411e82311759) (ReplayFast.packedGroup 6 0x26a727c47f03160492726c01f024d1c1e383873c9c37062c6694ae78bda1a943124ae38a92386a570c551157f01441d949f188f203fc09342e393e22b8c55f82e29403076c30487db0e7d27c61b4836515ce0b8e1b482e306ca28041b58ae113e10b8e1b4836505f20b8a70dc0451afd2b962f28608928b17b46b942e39c360d9457282dd05c62512725c36906ca0be270dcabf15c60da41b28ae785420be45724ae184da2b8255fc36706d20a6470d85ef157e0ad45734e4986d20dac723c05b03c919961af86650f89372e37381c50516372a403c767100d39160ea81d304b917ce2fb85f29c871b2c2514e418d9a140a71fc5031c7b06a42024e3b8aee165a71cc15d0cf2132a71bc0b5016e00a271ac4eb1c671bcc6bc4dad9b5a0dda708c1d11c2138c6317813305792e7e1308dd90d9a25325cbccad03fa2e7a5c1cb83040a07f46404b83970607fc5cb4d2380fe07546914e2f85ca04bc31682bc9c5b090c11c8bc699a3090c11c8bb8979b08dc5e64bd9995a08dc5ec4cc5998a330c3248cd0998b191c3258cc49c57161c34744a5827a1292081c107020606da714c4330939389e006801701510b9e0e182e69c4b072c27584fc85cf0cf437082e706e5388e1b38157036d38860ab83209a9316e406284068e9b2eec1158c548e9701fc399c577043d1aee10f808300fe03aa123c20f0652091c3a5874d0e9e1d8c12786bb06e9188e24086228e4707146a486e70e9e1d741bb41e181820784130416d80820282065c433094103260a6835f037a032c0b680c9019a1ccc390814a81971c9c39187210e5e032c0a54e158b72385270fc25b03620b4270ec6fb09fd15fe2bf82208eab04440dd816e8d17198c34542b7856e1d5438f4e1b81fa0a5a70cc13d0945385e1ca83930991385606282609c2700640904e118df61402266c6c90d9a13340d784049c1f19a40b84e0d808e33c2705c6690d1135760628d5c9c1301246c24e07808634e40144e059a7201c2701c0fd024d38060e786ed0a0537fe28a85250c4537f61dc83ea9bf70edc1e54df986ea05c46fbc72b0ec937d62d78df38dd617726f8cdd7073d36fe3768dbe9bdf0f4c66e4da98352140a69ac6ed1b510c2604f8d3482ab0534184415382a605540144ded82b606da184c3370611350e0e68d428e6b168439a4deb841e31526f4c6390db517ce2f986da9bcf072437c83829bcb19dc1904de386861b841ba43098cca0c225d9c237176537863708ddc9bbf1be42ee4ddd86ea1a2c6edc7ed0ebd376612d82610b6608826ebc7430ee9375626f84fe9ba71bb46ce4dd1881613ea6d2c5a51b49373e5d982231781373602380a29b970dd46d680d6900b107c69e46698cd220126e4c40b0bb1371e1218bb28e5305c439480d69b8b0ee42984dc380b607a26e0c41f0dee36026dfc1cb09da14026dec1cb0a0536ee0ac84cc87e316941f84db9829e134c33184bc9b6f057433c84cc88070edc2014db5822605ba6d9c3b7080e36c636a84a29b5f1b9c1ba4dad8e2a1d926d5c0b90d6936a62768d789b4f02e46b74da581620fc26d1c7e10b9d368633784cc8fcf1d9c3f34d9f839e13fa6cec4211b03073c2814d79839613fa6bbc59f1b1935be2d786b49abb16e435a4d4197be35e238bc0d90e2e173a394c5a10e5134ee38087708feb1e6c3fa47738cc612ea1c2c36507091cde3b987369a73015c02c81b69a3b068c3e44d1981ae173438bc7170fcd344600b80709a0b15046c54cfb876e128a67ac0b101b133a621185d897c316bc12e4a29821217e414e49438d1214ec345480f86d63602406c3931aed202e2a38d3a84bf074c12f480986d635723ffc1d31add08c6119823084772f7c5144225847608923a8c02f0ea11ff629d8d108c4306f431047fb84f22f82213c4f1084d1fe601989428e0701e438143a987260ea2128c36304a11fc61ae8d4087430e1c1d047e3870e34e2108c56f04210ec60d58cf487130e241d847c3807633ea3e0c0411a091ece01e8d1887bb1ba468e437786ba0dda127c363049d0e2e1c583dc8ed3071467443ad87120eb21d9c38907650af61b082bc87b30e2c1ec42bb86c20aea1b9c35d06e50dc61ae837086df0d741b7439d870e0e72122c03d04890e661c38398885b0e3421643af87120eba1dac389076910a61c6842888630e34218442b871a10aa25ec4f109790fc627a83f0897313c425c47398ed21ce23b3c7690ecd1c5e3b4871683471f0c0d1472b8f861caa3c6c7c30f191d6e3e187b28e2b1f0c38a47438eb61d0a385c75b0e151d4e3ad87528f7b1f043de47af8f821eba3cbc7c10f2d1c263e087088f471f043d147e18fc61f823a6c7e30e991fb63ff87fc8f631ffc3d847558ffe1d523e2c8090f891cbe404872e8f1720243c5475990121d623abc8090ead1f6e3ed87ec8f771f6c3dd47ad8fb61eb23dcc7f10f711e4e3f887928f071fc43c147078fe21c1a3d4c7fb0f511e463fd87908f371fe43cd46c790161b1a403c80f0d8d1f2640686c68f8b201c36345118f8a14423e3c7c90a211cde3e3851083471cdc0d147358e6a068a39cc73903451cce39981a28e5f1cbc0d14d9b809611f46bf430986be0c2225dc4f109750fce27a83f287af0e2c1eb43db87160f6a1eac38b07a910be1c6842e982f118c60b4d85871e36126bdc3671af5)) (q (ReplayFast.packedGroup 6 0x1d263a4891304ce23f24fcc27904ca27e2796c6cd0daa196a68ec62d025e3472734c00d1cd1360e6c181ea9e2310847884f2b814e3ca60c78e1c9e4f05e40504f2584e20a2446d4b17808e2c5a791c41d1a793c8616281ea9e3f01f40bc80a89e23073c28a85131a5e3c426ecc311010e376278ec31104413c4e5d086d30d9a3c4a45ec28911793c6e0c681249e3301fc12d48ef851223ba78bc28704e226aa78ac4ab13d53c4e301860113ce3c344f746678cce0f6a788c0ed1e1f02ec2dd4f0d89d21ab2785c1cd1a5126c64778277136126a64d4827711b92c5e0c48b1702413c26784827704ea238a784c9ab0516236a783c6cd0daa194a782c11512ed233614488cc9e070a2414388e29e03271414389d691e30a244784eff8172096a77ec273135d3bee03f80a49df3276c4df832d13893bde20c85ba9deb06940d780e49de7040414d4ef181c23bbe02080a4871b1454289838c851f071c07240f381e60a3a776c28513910e3612a81e9002e087a148c38d0521091e133824684a307141284e2d80720e725ecce2d17b138ae36f8e2a8fff39243ff4eeb88c23b526f8c5451be1364629b8d909dd300e41cf4e7386c639ca391c28b0e453b962a28ee48ecf11c43b34ee78df234a26f1c1bf1bc532363768c8c8ff30e1c3fc494588f22512772c03f07393b8e0d281af01d53b861368265109d3b7e1aa8edd86b6055c1914edb8a6e1f8a76cc1fb17053b5e231839e9dab15041cf4ed3897e0fa270cc6411c313b4603f807b0d693b3e00f801101c606140514d33839613f265cc1ad034e06421b7c061036d0946139836f1a66094260ac1c7016e06da601cc03054a0ad465c4c03982a0a9c6014ecd8be60a72413c0bb036d209641288270a613b2e0df81c5038622ea764c7b90f3d3b1e2c0808b09ce0fa2762c5b10a613b0e36984049d8302c420685a507e538760e88e1c9be300fc6f84ebf80fe0882706c6e90ca50e060e48380851f17941474d4f8312383208dcd4f02350006000839e9d7b03f40944ebb8a96335275cc1891b99116622c86089d6f185c1ad4d8b807e362a75ac5250a2e167a669c18919a53ace3e585649d63191c303429181ee179c1484eaf803e0482756c0fd02413a7e74f876c9d57010c6b681269d5315dc1104ea78e6a0362752c6a90c493a8e6ba83cc9b0b012c6c24ea1896e346274fc6ff0ac93a762f780fd05393a6e2a386a71d1539d62a28e748367145c0d942e38a260b8a74cc5491b351ff611987fc9bb717bc14e4da38516368a343cddb0d0d3a5e2588e958f521db26d1c6e70b4a071420683771b461d8a72ecddb0d11377633c815d06412c4e282839e95b71b843318ddc8f4715ac29e8b128e3314d472e41198e321e8c56d81189caf16f472b4e9384861f0a5bfc22b16fd399e03b856b1ccd3a461858d5e8bab1bc432986d50ba93a3e159823f03b53a3632384ae9d1715dc2cf4e898aee166a743c57507cd3a1610f851d03d13a0e2c083e89d0301dc04c4e7f99f20a6a1ecc0770ad60f6273ec56d0466284a73dc2bf03d539e615f829a894b19042524e77878201741e84e75807e076a738c01f015139be69d839e9cb312fc6b94e51807e0e6a717cde30e5e1d726fcc1bf1bf1361e02080a88fef1a9c3fb4d1981ee179c2174ae78d4a151c31247f78a8e1f1e2ba859e8ecf151c57347538ece1fda148c2910ea61f1a683c6e506ed2d762b6858a9687005c0524b1980222c5e00f80a296270e7c683858a9613051c0f8814703de0da41b282f915e92b6e255842c8ffb15b43fe474984d209fc4fc47098e921c247284acb8902049a4abc5ed0a610b8e28e859e828f051c4ab82e2958f14742cb4a9f8aea34b2549c5470d4a18724abc95700d239b41e6495792ae392454f49578406255a546c597146f149430f4a2d8bda03fc23c8d609433003400c812692af39241b483651ce207fc1028a8c8ea30d9c1b4836b03db0a6414b851f003207b203ac075013112461418d18828f0b8c1b4836b028e144c0f3414785c60da41b581e5028e0b8c02d8e4b153e1b3c1b486d706ca196c549864b12ad0a7e2b783d8828f0b8c0a386cf03560a7c6cd84fe853f39b414f8e590ea212441028b5c8ea308145a1429f9cda0da41b5836515b607940a1800d12aa253c6bf82dd1c962c4c58b8751161106ce0088d7e828f1b5c1718e6d0366128c4ae836706d20dac50c8147029228b46bf800d002207b428f829e945b1b5c1718e6d0366128c4ae83670d9e0da45658a670ca6184414c4a1986d21b5c1718e6d0366128c5168367146e25740a3814302922b1c6bf804b14312b1e36b82e31cda06cc251895d06d228b41b38a370d9e2b2c53386530e26286650c828d158d2b2e1b486d705c639b40d984a3145a0d9451f86cf03561b9471787570eba323468f837314d20d0c4cc475188ee11d45658b1901e60aa458a8d870ea12c5629a82a91cdd2c4e589849116292b6e1028ada9ce713d405981a29ce30be458b4e6f8bca3972736c36906d6156c03381ec9cd715d46934e69802e028a733c73b0e821cf43bb87090fae0f6404c840d0b1539966fb816e9be337c40ed4e638aa20eb2730c4bf1a4d397e03b809a9cbb191c23286089cb7152c23d8cd49cb30d9c1b481090bf20a7a72bc67d0b2d395625f84ee9ca717bc14c4e5180ea) (ReplayFast.packedGroup 6 0x24c4467826904d62472467c26b057a03244d989fc856f04b4168426b857a0adc135428d8af60872135c931050609ac2de88dd129a0a342568e1d09d223e2146c93104d60a0c2de88dd070a26a41698d4b064a24042568e1d11f2134427584dd051a233a15ec6cd1b3a16bc17286cd1b3a16bc70f82bd12c1387e15e89310506231215ec5af057a24c415b8926857b387c15e86cd0b5e347c2568a5c857b16dc15e8e40974b08e411b8ba49c83387c2d78f35126138c62c38a209a8f13a470e4d2f8842351a15ec421057a34ba146c11103760a0c146816f029e246a70fc27d12610ec612a83b0979b33445e642bd857a351a5f5c23904462faa4d7c2fd1a5123660ea81d303ae387a466c27d11991d263a488d8924f26bc493492984fa24a2491c27d1245383e73b83ca92630adc4984bab8d4e1892498cbab1262201446d4bab9756275a6eccf0d0ba213ea4d9c5a9083e37624b8c1a7094121561ca8391094a21524b7c97112de0cac4d9497186760c9c4b84dd98b3e17626d8c1b101d510d621a84a09aaf06941c1466989aa19a269bc49d08ea0f32670c6171c19311e1db849c97571b346ce8baa986f15c42cc4baf8ae2166a5d5c5bd12620bb25cec3b713dd2e4e2da8ec49723005401180a892e70d244b94b7b872a0e4424e4a2f834e36c240cc819103614c232bc2f90cad24e61e083cc92630adc517492b83aa074c77f48e191c224c449c8117125528be2d78a2393ae0a244724a058d520ba24f7c4350939278e064859a91df23bc4f648cb8946232c24e42658106087a064c2651b8203224e4c663029e19a6344866902dd270e3028a1e937b151c32949bb83fe07bc5bd49ab838e38dc711490f83fe07bc62348e3895a243a132c9ab11c6032447285af04c926ae47180c90b5e26ac13f826913e926ae47180c90b5e26aa49fc41f0bb123d62d7893e91c7201406448db9376236c132c27904ca23d246dc8e304da236a4ddc27b13570a1413789aa936304f416848f384f6099447949a58d563842494c27b125124264d289091309269608881131445242608a89a491c32384782896e91c3044408989b88193032409c88e11a96242406449a9935209ac14188f292f30bdc32a48d992f209ec46c49af84fa23ba493c27b124d25b611b8223175d254613289fc929b26c4135828311fd242e09c89098d56387247ecd45027123b61538b9091d7069426548e989d21232470c2b705c9237e69a813891bb0a0478448cb826e110a401c1ff100522f60d682d0900707f45ce47f3867e26123f8c2811e1223b477e89c88eaf27e478b89c904da26ba393cdd9036d1c7e676813e8e3b04140db438d882e34f215dc1a70a05032606482bb071a07342108f0e871b0aec780823919c608dc1c681ef17551afe0df83430fe116ee3d8875e857716ec06485150a260aea15bc421056d1ae60a78e0f0d1516ee79880c90a2a144c78082bb85763c8c2dd82bd1e210aee36681cd07061454289809d02f2063c15d8ef71c2117164b68b76857b1b340e683831e1601040548f1f00fe23f46c942bb839a1b3478580b911fa2e7a15bc1cf1c810a3630086df0e4e1cac3f98803176a1a3c35f85c48193232c0f780c90472338c11b838d175503261728385117a07f40f781ff03f60a344bc88cd05ca23b417685b913c6352c1bc84f5127603244f682fd095627ac36684ad1c3a140c70c8cf913ce11c41e38f128193044419281bd05ee26f4097814b01921c7438f89c30eae1fb41a782bd057627bc35c86bf054e23c4344428d83fa07ec17286cd1b1225346a289ef119a24ec4e1832511da1b340e0828d13da347c25689e6851b0bdc71a89bd13ce04bc1468605022a0adc0a548bd85ca24241c288eb051209f446e874903fa07bc0fd88bd1a96238446f82f711de12ac25688e91c3a239c2388cf891e3134470e48eb851209f40f788dd0e9207f40fd88bd1a96238446f82f711de12ac47484ad1c3a33e4473846f0a99238619281bb022204bc0a5871d0e3e1d5c3f682bb1c620af4153828d11d21afc470834f11e2355c26884d309aa23ac47384331c71242613e828903fa07bc0ff82e50a2e1b344a68d45039234a4485895105ee24224b6c2a51721254646e88e10da61b3446f8299051a30d43ff8b90921709f41728d4511e20a2436681c91a5225340fe81ef0a2e22f448588ef095a347c473490b91ba238417b8e3511be0a64473828d0c0a04545c98c3719963012484cd1f05d1230e15a88c292071aa470e48fd8da61b3436a8f21101d232e05388cb031e387417245c58b8a1932466c9bb04f62422465c2e50d9a362405348c388da37c23a4c27d11990bb647e8f2511da09bc4d742e58ff63c0c77688ec85b735d469b825a85b30b64141874885b30b6417288c105b6230a172c2e505da240a16cc90b143e0b6446547498e92287c50282e512911d263a482ed05b625423a4ca2f05b225b2140c74905020a0c13588f49983338466085c5197d3cc613e8f309e77018c0f54f0f8a2a144c6a38f0f01d53ce626e8e1c9e4f01f47934f378102029247ec27d11f93cd613d891c9e6729742c38a6093f309f44fc4f3184f2290a033c06703d13c860318f209e5f01240544f19817a3c62491c27b12453c3636986cd1e1937660d78dd904b5244e0ae815906b123f613d826511f9))) (q (q (ReplayFast.packedGroup 6 0x103c2e38b0288e711cc6b9462188e639620d0c4f11ebd024e7b38f531e8e3b943b586fd0eea1d0c38d877700d213d4279809315ba304c027805d1ed1024e36284f509e206640d086bd0f860a0c2e587e50e2a0354310822b012608fc3d98aef07ae2c9c588830b1abe2d3a69dc4551a753da61d78b449ecf118406385331d9134ee1cf8d3b1ecb13c427985e308513b2627a84111a4e0e62229c4f109e6178c2298f651d9210a27b2c4f10cfe114c26b4f63810200a27b0c07f00513d4627884f308aa178c7a883a09ebf19fc26b4f519a7610a25b4c4f30286113c25880f516931e6c3d34b398f5a1df2552c07b010210121eac4f509e215ac1ea478f828612c22e4cb690b92081455245c996d217243c786fd1ea22ce473183c51691398e27a84f31cc517262e48b689ebb1eb42584f5b80ee0f5a07ac4f109e603d42154b078eee1eda2e4c4f5081e17245834f5996d207fc5834f5781fe00a27aac4f509e213cc5298a6309fa0edc0d3849e9caf01441d747b989ea13c43ce879f0f221ee42078e5709ad3d4e27a8ee51a4e10427a8cb0709ea3b947a3876d0f220a242084f4789ea3d1a1bfc6ef06fd0f6e2b583da9e870da431b86da84ff09fc7a14f4f8b5e387a7a6c08b1d0538f671e84fc9e9306a42034d3f81921772500c0130042029245ccd3f03b515fe189857e916716bc0958f4904b921c62f982988c07150c50045f58bea22cc45c860310f117d62fa88b10c0221c24e1c25d0d6a03040f545f58bfe270a2f8c5f50be21b6a7a5c41f0bb93d2605e82209e8f3b94693840e9e8b06ec0de88c49a4f1e4c3b745eb8bd617a436d46778ce20c8a2c0cd270cee16041904f43838a0dd61a08374823f047408f8d7c9e8318cc31885308b9b169420685cc81b3071406c4f3f89d213ea79ec6350ca53cd631a8cfb876e33ec792c1b1080d33de7408cf707b13c8e0e2806b050a03666d680d893f70a2c4fd4f17883616b4789c6f70bb93c461db83ce9e1f1bd47854f0d8c1e3832784c4751afd3c1631a84a29a131bcc20b84fa986334241018c309e07155c36d4efd8de613fa77bce45005235f402d8260987707bc0fd8c3a9ddb0a946044eeb838a0dd276bcdad01ad11ae2358c95195611b45fc4ac78a262b1a6e5c40d1b9534266848c808d7306f41a580950d713b1619e86e11cba0b9a738c57d07c5390636486d10ca538b637985029c3f1bc42ee416b82ce05ac5f84dd984aa07a2017c02f1dad375e29b8e2c9b8f14f47164b9799c62e5a6ddc5d116dd2e260c58b8891a7070446944358c7210d24f7c63913dd36d60198eea93671bcc6ce40678ab6019a08cc0f5023123e64d988f89b5f0bbc4e24c3183e230c2684c1f5184d27fe68489ff1489342617882f512a933960e78500983703841e54bd78c92192c65749ff85de258a11ec23d13fd2e5e5cb8ce504562f225bccdaf16f208ac5eb4be59a1211842318bfe847b08f4121822d17612f7e4878dba847708ec5ef84630896306a5e3cbc717c907a602d81e8999f06b42654c1d89ae30663dc876e97cb333c22b8c1c978f115423681f5183118362a0803d08da2f943064ba7978e07d45d34c8f9b6a323a235c46b17fe119c5f9446b88d611a464d4dbb994207d46164db583ea30a2631c7910faa16325bccdaf18c5039e0e7841d01cd26ee4dd8b788fcf1f9c4fd4daf845a371a5cbc22d19c927de5cb8205171527066d787e78fce27da14fc079053d25de4e38977065627020f9c1f317512dbe2a48bae96d72dac0fa8b6e937707f44dd4db19cea375c7724ccd8a7214fc2a28ccc83d315540f4460b8bca182a684cc9b08ca2fca5c4c04708e636525bccd0916f22e22684c20503e630c2656c2031711316e0088e7096f308140fa8b7896fb2e2c1168b7c96ff01f40544b7196fe2dc2467c255119d02ae1fe80aa97a700f42368d04973b08e411b8bd69467090c5e04a0b9466282a526cc59045a32b2525cce3126128ce120822918b508be117823d18b5282e62a822d192127fe5e9822b18c127f60098021015127ee373837693ef1b9c2e649f58dce172a4d9c391071e0f324d4c663029e134c25d49a5872a00541c780271323048424243f78af20fdc1f1498b89aa36d24c2c1a709fd1abe27486ae929b13846dd494b883e13ea358c4e90d61234e0e181bb11a5249658c8d1492230edc70c48fb89be1ab213bc277122223ea13bc92504ee09cc525492593ee0a2c4ff4911922209d449249418daa2e745c949158026008405149018a8e165a36cc6d90e3b040438e48ff839e02ec20e80ea86e71b941b947038bde0a6a182c3050e0523de47b8a4d13220cdc51948f99296154c1e648f791ee26141958a0a91ef0cec193898a91eb15e41f348e380fa01ec0db48dd973e029a393c6d904aa095c393428d8db20a341328d08861b04141868296919f15ec10f48bf81721d5a409c087036d20460b980a88b5314b422142698d9a367413442bd872a0e3c24142818b52167a135c1a71b6109a61358931050209a44624281857a09ac45f8931050623d44a0426b84d60af449888cf0502204413f89f490230a0415e88f6850324c415e88cf11ba0a04064826904ce204440985ab0d9a238c30984e91bb1237646e88ff04fe27ea46ec26904ce2452467c26b057a0bb46a5841f134a24fa135c0c91366) (ReplayFast.packedGroup 6 0x16361d3840b0d96140c0d3849f076e14ce27a8532874f0e9c2c4c4f109e6298a2b7c6ed1e7d0e9e27a840b0b920e9c1db853389e2294a1d3c3a70a6613f423783ca8a6713d427881a70352128c36a840714a50e9e27a84f1074e069c0d484a31e0a1b542038a79150a12b44b543a79c5a140c36586cd0dda128c79284f509e20e9c53c450b94ce29a42ff8a5a874f13d427883a689cf19cc33a85308873150469d44118026009409143a994b217fc52b43a7950a17fc54340c38b92030c27385c30a6a01ec20583a70126104428584390a662cac59d846f075201141e7450b8b8613d420787950f7611740d044398a6a14cc5a04411874e1724273856f0a1610e4208450b88ba1cf21d3c5c90186139c2e184f509e60e9c2b7850b0822191c22e840f0f2612ba2b7c4f31662191c2268b49095d142e1d3843980f6172421c8465089a366c56b44398b92191c06185c30a6a01ec63187a70f5a1ea43cd87cf0fd63d942b2850d1b36182415a8ad688232d6c2268c12874f172406184e70b8614d427a8647081e1e543c887970f5a1f543e88c630aca117428585890d0210441e283a7040a2a721d3c5c90a6a030c2e184f5081e1e443ea86470f2e1f442b2850b09ce024c3ca87ad0b121a042088c6308ba111c03d8cd508720e9c559443989e213cc25f8a631b363d6a208cc6308ca11742238b33159e3c6c58d400389ea13c400143bb88ba2cca067ce63152d030e03d856f1546033c0618d7f1c121632061c5c9088e030c268846f0e7a0f143f240c38b92111c1dd807b078a01141c784f509e2102c3238c630f4e1ea437e89410fd6398c23b8ab115a22c5458681d7021217e40618ebd1155030e5c98401080e020406180288777111c1c7807b0b92102c3238c630f4e1e6c7b28439090e2adc4a0804b0f723acc3d583bb076e0ee420885310ce6349426380fb011200a23d5c8ab1a5a131c26486d1035a128221cc5c9088e318c3d386fd1cc6191c1c7807b081611dc21c8ec9156110e61c78049079e1eac3dc843b087210cc45583bb17262a9401448ab89ea13cc54088a98de613ea3dcc4f509e239ac27d86cd0de638f454247ab89ea13c420883b7086622aa208c4f509e622a468488b4819f15bc55180cf071e01ec2e480451afe0f1422384110f561ee4237873d8e7a250637e879b1cc63d9459f47b981ce2d023d5c07b09ea13c4279840b09a2121c3d5889b14a6298c4a08f4909f91eae27a84f3087210cc44b8a5109fa2e4c7a4441180f601146bf8447078a17242058d9b08ee304c7aa8eb30f723d9459f80e79cc62ce463140cf8ade2a8c03d85c909ea102c0738d9b1b0a111c23b8c131eaa3acc3dc8f651536033c63184110f271e4c3d54eb38ae615d42634c139d662d6a5a4cb491ec9039e2b78aa31826172478880e70fcb08142238a9d18c611bc3d387e51535039e2b78aa318263c440734de188ca2a2a073c08f0b921b0427a84f1033213cc2058f5b14b6294453180e71a7a3d4c48c8a3f09c2137c068899914d20d0c6f04f5b89ea13c41db8a4f14a63d4c26f8a590bfe342c52b4f5388ca2b62788c38f00f6172427a84f308161344764845d14b63c445274ec989ea13c427984871d92225c5288a6309f60ee421c84cd1e6b15d42984ec989ea13c41db8ebd8866294a609c40b079d2a8e2e484f318262d9422e8647095e2a8c2b74c138ade01ec2e484f31b362b7c3238465095e2a8e3d386fd1cc62a8a2b7c56f18253ace7b2879d0f52318a746c03901a61dfc1ce456f8b92139e29a84e680f313d427880790ade0e2a700ce010271399e28e859a960f1bb427d478187aa2c1c0d0409389ea0f5420787910f0101ee04985490816176403d4e558de23cf2685c6f31e7901ee03d85c90c8e024c68585c309ea13cc2058a6514aa29c47838f349a171524582c1ff1609318e2798e8c95472d1c1e28799840a2a8a2c6c0450b191cf627987a71d1916361028a888a67154473186470dfa3aca1d3c4f50b86090c20787990f221e5c3a187d50fa2342c2c5858d0a1618042b2407b8126172403d8abb074614cc5b1854918c62d9c1d3845316be19fc278873d0e821ef422e84d68e7b3a4c6ca8adc8a6715246318b670a66342c74982a715ba2c44025847d1d7914ce01b854916ce090c29984f50e761d0439e8e670dfa1e6c3cb87d7169e10440678aa10a922d9c29984f509e213cc1d183c5168a0eb41d7850b0a1a00242c784310cfa39545af407b8126152403d8c6396ce13c42058b030bb2171c535841389c234ca03dc093009215245b3851b0a3217242058b030bb2171c03d80a3160608e427a85c7018e104c3cc87430f862b7403d84f318c6299452a867f0b3a0edc5b18b89093d01ee27a84f30816020403d8a650806295272cc0311635024e0498d7398262cd2631c4f50b8e08e4631840e982707fc57d47e58f363d923d9c161014d0f5e3b8839880071dec37e87830ed60f5c001839c81271724049853309cf13cc230864707323a5425740d389ea13c47ad40938b92024c2998aa109ce2d8c2338ec901a62c0a273c533006634ec5af851709e6139c2398add08da0e7c38dc7710f5a1e3a273c4f509e212fc5a787e30ed61db43bb879107aa0f5c208840f16ce01dc06385bd1576029c273813881271724299809308c213d41cc876d0f22)) (q (ReplayFast.packedGroup 6 0x1f0c6f88c5105621fdc61e495d808233b406f8070928307fc0f78c40919707fc0f78c44916b17641348df30b3d0a164e2828511c922ae0ff8c3a90cb1b2c36a85dc8233113c08c421d9d520874041826090bf3b4477b48218d4a240240fc6f30c6a196a3efcca508c2324a342c0b904c1172e31a84a0845f15dc75f42278d0a1f7c2e54225864a089c112822e8fcb08d4120823f17911f5632089b08fa331c41528bfe8e131c2473e450b8a1635d23cbc4710f2d0fe67ae877c810b02141fc83e48f9f138409247b9898639c23cbc5ed0ea712fc221471f854e0acc15a8c008e0f1c1c15282b1196d1c1e60682a318090efe28a83be8d87354c30f46bb88ce3ba2343c4bf128919ce28b859685170a2c20689c08c9b11ec30ec54b1afd18662a18e8e8c23010c7ab460988be11745ff45ff8dc2053c2698df88baf02c46e542cf86020b3a2e4c6f91e1516d605c8eff0d6a06dc2db8f3a8b53144c28f862487031bd41c044cd8106204a239c2f70c6e196a21fc889110e00a21d3c821103e00a2184c57507d109d638f81b6820f14a428d859e818734cc083818b0396104c28186cb0d9e01bc23980c283b7076c4ed832d137d076e1a083291471041e2098d3309d6072c28186cb00de030c5bd86cf0d9a34f46e08e2d1b7e041c09e813704d602740c783091dee074c0eb83a705f632cc432885f10d61d5c26641078272076c5bd84a10946017408381b701b602e42d88e37087e16a44e289d7135a274413a82e917c916a609c8b970d76145430e83010b5116c60ea8b9710a116a62d4875717c916a609c85ad198a297a184c0db013a05ec69c8308820f041c2d4815288e705dc13584a10b6214b423945b196f612840db80ff1c6d076e6bf83c50a2e232a04bc03703b61c1c04b40c3839634cc2758e2d018516b679989d0818716b40618a670952258a061c4a7018516b64ad8a5b0956297a2c7ce3701d51626294851b0b2d142e67c8ce689cf16ac2eb44d599da010c09344cd85ba077c613416b8ada163a0b4c16b174605a45dd443d8df2175a202c63509390f7e30c86110a610dce2d585dc8127132c2a584fd09f6069437984050bda11d430e407b80f6024c299407b881634f4049807b0bf61b0427a819f03321af426583df09aa0694266840506e610cc21e44cd812601ec2fd86c109ea067c0cc86bd099913561ef807b0816132c69e80930bf61b0427a819f03321af427e84cd89ba10f21efc40b012613d4209899486e7102c2658d3d012601ec2fd86c109ea067c0cc86bd09e62924541896906860f7c53b84dd09f622ac37b82f306e629fa265c6ed09be13ea21eca3b14b225641ef8a4e880b132c36484fa880701047b143bf8a4a18921d4c5ab1c3d024e20180930df61bb437b84f3077e10145328a3f14d20ea426e80c314b50ea603d85fb0d82066435e84f3081634cc4ae899905e60d0c1b9c3a90d0e0dca202c3bf01261bcc2798a6688070efc2c443a980f617ec36181990d7a170c2e383a8877f0efc0494401839e13f21c0c2f70701024e6e88401012613742c440938802024c3dc44018816140c0d381a91b65030e256895c8127024c27884f3081634f427d8dbd14c6134404984f309be142c4ae809300f617ec360819f03321af427980c3131e3b144c140c38bf6030c1a48343141d0f7e1a180c28127102c6d4809287530ddc3a9864c874f146c296861c81871354705898a812701ec205809301860e9c2f683b70c110e9e36a8447076e232a061c40b018509de1c985471e69024e205809301870edc203409380f6102c061854b01260ff41e540c380f6102c13b85ed0daa2dec2d885b5018614c2049c07b0a960e9c1d48b2d166a170c04943a987520f545a785c31e8d0ea63bb876b1dc90e9e03d8547160a2d9a13bc6d50c1212841fe86728187111c0098d7f081637ea03dc40b0b9201ec1d380c30802140c0d483a904ee133420142778752102c2008503035606a40d383a709f61374061807b112a224c13b83df0daa2e4c21e84a087bf139c36d84050c720f7c29843a9874e102c20084fb09ba13d4527840b08020e9c27d84df0186172427a8f3d0751100620583a701861b2c2d6840109ea293c20086ed0de6172427a83a88b5b137406581a709f9100606183bf88160af636686cb19f509de28f8523077e1002061c4f3057a030c3798a66818713d42798a51074e102c27d84dd09e6296c205850303520e9c27d8dbd1b0234f4061807b0b9213cc2ff87970f26337420285ad04ee067c0cc84f3147e26644ae83431bc637dc4c547979b361eaa2ffc40b074e13ec26f850b89e629a215ec3a700f6172427a84f30816142c15e85ff0f2e13ec28184df03522a0c26684048f2f172415e85ff09e61bb453444cd8f2e1e4a15ec4f509e6294428583a700f613cc20587b909ba0af427d84fd099a06940d483df1a4a101c44b8dc48f7313cc52d450b8c860e9c2e484f308161b3427d84df09ba142a3d5c46515b91e5e2238d7f009611747a984bf08ca113456b4795809635fa3c9c46108ba113459984bf16611cf60078eae87c310cc4f78e29093e1b4431e81ad0b3a14c41f084ce88032e4c200840707be06c462185308ce706b40d88ec3099d182624f849d03621b5420343a7874e16222c6ce2d0c6a25c21d3c4f509e2294c2c683a7188d) (q (ReplayFast.packedGroup 6 0x74011801509d20e9c392889485cf0d0c3aa8df705cd207637a8d8890370e04407c4a911291f2625583808f6308fc6f847319cca3baa235c4f103461cc43e487b108d51f8e1c087e309d620f23f1c4ad112912961c88395094a21f2392c969095a228a0b7c1bf029e05ba38fc6630dc21a2238bc4ab11611b8e01f85451cde3a822fac157063510c627984f10861169e29e87e281af035c431452f8b4e16944318971112112ee687839e891722ac618446b892612ea1bec38f07220f2a06bc0d706fa260c5c88d2e86fb035c44480b900462e7c29786e312ba351429585190046149c1c78395124e187c1be834d0442369c6d588af04d2122c2fa846a86fb02e40118b9f038e0074293852107060df43668e7b1b561c5c11046e38dc6071c05c801d0046149c2908b9f0e3e36ac110834d0e2e39ec1be471f838e1b5436686d31e163624162817d101d1b8e05c852b004e008c293852105362e7c38b82211b561b346c48d6b031e065a06bc6e301ad1c5e1a689568e0f1c7c38346e38572007429081eb1ae226ea0f9c6e30e2d035e06b888903e626c238bc0b1081a169414485630e2d07ce0f98380896f0b1c0f543819036076440e41f3902e0e040f98d71105a12dc17b8724896f005401384b71062048403582eb16ea0ac415a8b950d522e62416cd45108107ce1c08391072a1c942528d4503e51c966a2883287031c941c0882d03b2212a416c1d9095621521c0c725102e35c403582eb03b214ac013882d1096216c17b8381031a0d345ba829d054a2e3a392c519102e008c2938391072a20c443c884710ce072425288731ae201ac2558a1f05ee0e04773818f069a166443a82210b0e2dc20f9c4ab107d035e44480d710a607cc37c85190a4e35da0f9c817012a0584011801501421464293859911420a0c5e48587114d035e44480d7136105c610281f281af205c4b8880510a6228404a84df037a1344141889d1122053c058840d01ae1c3c3928171068a21ba4d8ce1d111122be28c80230a4e0d340c48221115d26ae2958519071e0e5430f8482915f16645cb8852896f07241a88d6288d70e3c1c9839508d632746558ca7096e22ba4c7c6f91b19262e377834f1aae35924c1c027003a008c00a843e92e316e41c88393018a10220c9c1ad034e064a4b4c63516f5252e37b894a92bb056470b495799be36224a4c2f70c6e0b340d38d2a925f144c28f84e6921b339c70a427984f609e44864927839a34aa489c913062a3532487c9ad04e2275a3eac7d505f1162e0e78e2c877b0e441de89570b9509be2b885730db502ee13780ba878b1d5c17282690d0909be1e3826f00ce0f146fa858b05c90f1603383c7078a23be2d78f12878b04e41e248cb8bda1892413c2531bda3aa23fbc92711dd1f766ad85310aee1ad23c8c909125e045c4a4426f872201741e381d31cda01bc6738067017209bc3b7c153038e06dc075809d026909be03380b9078e26cc0e7826901d636ac62d826e8cb71ba432d45578ae215dc6d543c5878e0f142ab8d3d13660c021f6ce1511ea0fb22abc3c70bb234f4172450b8a2a28da1bdc57f06f61b6a207c1370206155c28143c5878e0f141db80bb0a16339c680810900ce1e442c585d914520b943b7805d072201bc014821504d236aa1e2c3c501750fb62c8825c878b35d41f683c5078e07ec66081ff197a32fc661803f081e349c68b47d78de636f23c8c0bb1e5a356467386f31e851dbe0e980ba8c2304dc2e545c78bda110a2c7c60f0c2a14c22c5c3c71a79159e768816c88e71bd423945578d96128225ac1cf01d510be78a893a882b18d432082fc87d7155c31a83c0873314dc1cc426f83aa01741c880411ec102ee0f780ba817f0f0428e83ea817707fc1e3890f0176163c2e383c51282151411c8ee50ede1f5c2c5856b119602fc225846308b611846248be3189a1a1c62840bf83fe22ac1e289410176163c11c83c7121e3b943ba87431cea171c2a2876f0fae2d7461181d504de30f42c5856b1196022c2b3850f0ed61e6c0a3805d07221e445f180430c2200a405f8071189203c407d80f9085e105425a8dfc8f230a947488c348b1f07fc0f78c4e882b105417e83010faa073441383c0882b172c1e08827039a0be41ffc63705a102ee1e280bb1282112c22d846103de07fc6248c4d0ece314214fc6f11e0e177210ec0c9186d02fe07e804303ae01741c88ead00e206040c4858e81770f144a083c7121e07fc0f788ab1dca1db43c880bb017e308c10e827d04f6105210ec1d51be209bc10e8c3c84df01741c882b105660a8c5f18c51186a010c74e878701fa01c475682c11355087649880d1061630d41538e9b18a1084623f8f1a81a315dc10e40bf9dca1db43c887750e161dac3e681ef03fe00fc11180d117522a7c465821104e209bc20a40bb878a250477287750e161dac3bb81ef03fe00fc1e3890f00ba0e441f680bb017e1f7414f88cb07fe308c11180d11752214420140d181a201d21ffc08b0e650a7e14f8c230e962ea411b8968817f0fb406283ff017e257205dc3c512820f1c487805d00221fdc05d80708fef007c1f68ee50ed61ddc0f781ff0fba1fdc4aec8cb053e25724b4c0d11d011fde00f8ee50eea1d0c38581ef03fe00fc3fb8ba9046e034403a895d8e66308a3fbc1470e9625746118be30446) (ReplayFast.packedGroup 6 0x9400d81d50b0a1a5c35585011c2206e40d2832310a2223c40a8839087e220c0598095048d09c6293886d0dee14b400d851b0a4609c430f8625083e13ec238847b0b1a0f041e5427183ae09c420f8c028a4f075450088511a6a149a083c1070b610dbe2a38baa80cb01941b746b989a61ae2072ce2701c916ee0a787730b761afa31cc49d1c3218e414d480980fa204232ac6d50d9a19523f1c4dd09fe069c06547dd809603fc23b81268753154c7814015802a0ea23e4c0150fb91dbe00a876e8b1f00542c747b5802a24ba1efc01507bd100e00a840287c300541f044e7802a139a1b9c01506e51ce600a8ef6823f005408f4153802a054a39bc0151e811cb600a8b928e4f005471b4725802a348a38bc0151ab51b8e00a8e068b5700542d546bb802a202235bc015101519b600a866c826b005409a459d802a1672014c015005114c600a85308d1f088c5d9468d802a01bc42f80ea8cef09545254665846e08e45ea465f846e08e45ed462b98b207d460f4393807617941c9462980720e6a1ffc1d703a60ffa2aec3430ab9114622886e28bff0d0c2ff42678e4e099a30cc0370c31180e2a086ba8a5f07144fd45298c623c32276c07f0afd01ee03d8ad4871f01ec580437180f62cba1b1c07b15310d7e03d8b56869701ec5aa433180f62c3a197c07b15d90cb603d8ab4865701ec5ac432780f62d2a18dc07b16a50b6e03d8b3c856f005412480ad1af90a3626989c884cf15ec14641df9aba0b6a0d1c0ad03aa0adc18d8851041e3154056885103be068c1338d45110d0c6e0eb81d5034635ec441430784522eb215bc1df0346351415b81d703aa068c6bd830710d20ce44264307856e0ca419342b783ae07540d18d7b110221ac197884e83bf077c0eb882f03aa068c6bd8835060e09c415b80ad041e20aa15bc1d703aa0adc62e4271804a004c090426d815a09b4138888a83bf21440d189fd1a96075c0ea8d7b03be22041958602860f075c0ea81a31af60cc215bc2a517d1077e1998602834702b40d182b7041e077c0ea8107060e318215bc2b70346352c05681d51102099c0838a0a860f07540d182390b0a282a15bc2b703ae075418d815713f90ade0ef86030345077e0ef81a31a96075c0ea834106960d7c2fa883683bf068c6a581d703aa22340ef8329067e22142fa884283bf068c0568d4b111a099c0ea82b703be21fc2768deb11090ade0d180ad1a962234133852e849b134c3aa424b80f62c820d1cd4b109e02b4136838f1a9614b428d852903a6148c42e884d04961b846148af903e20dc43b2875d0346070c40c424b865a213a0d1c0ad06c6075c0e981d51852315463381df049a092c18388490cca068c31482b68b1313cc31587c4871f0e3c276887f03ae075418d8157108602b40ef8d4b111a09b40e98c29067621da1c7c1d703aa0c6c0ab8d4b071e162441b833d105d16266a5838f0686213a1c7c0ad0b12077c1c7458989da21221c7c1d303ae30cc0ea8c210636055c18e865f071e0c0c6a580ad1dc2213c42b882b05ba134c0df85ff072a2b6c01b82a70a8622e473e44ed83ae074c0ea831d06361b4445e433189da0cc4426834510690cc61978331105513b64228869066620ba193c3271089133e33b835284ff1b8413f40d981620362196c32d1099109e05886e702650cae213882b06562132213c329067e20d21f6c0b10a410d7e427888d066a22020b8c17116d5096e71a8300829b1b246bc4027838a009a099c2ef1e4502b643081d303aa24ac7228be10d9a02b46bc84ed0b1228042d840ad90c2074c01083ed10c239140e981d504b606a436684ff10c224ac72281d31c2a07545f0825b015a06a436a88d90d1a06bc36981b10d9a13440eb81d50646074c281888f1072220c40a887b09ea05340de8133112e128c1e389ba8267075c0ea832311060d7c449852d004a123c0998d610e72133c3da842711351a3636684ff122a13a42c485b08cf314a428d859b03aa28045cb460383aa180c11182371761180e0ea874c8abb134c38f452f83a630a2295c1c100d6052a293c107172d0e3e0ae838e8a431b9406c45198c6e0be2259c68f0d6e1a32253c113022a2602252c0811b9911ae3048bf8881318cc2ae43958dc239741b8430584520c121c9c2a70c050e460b48c3e871f075c0ea8679064507de6a0872d128207dc5e3438186ba053c717437d8a6e36442a88736803b25b400e428b98a608b4641412385d60bd450f401d98a608ac5dc401587220e5400a849f034e00745bd80d78d9613fa013c5a50515005600e852b0a32149c29080d7104a005469a8e33135622dc25688ac802b0074013838f002a0e544c880d7107e149c29085190a56209400e8027071e00541ca88ad0246044c60b8c110892303a06bc01d01ae269440d40d7803a035c69a89ab06fa208c253882886fb12a438b40d7803a38ca011c4b31d2a0e6a00ec01d00461f2445184d113660df420b83810262203c27584e909ba229c41e88a1102e3d1444e88910dbe198c0a7852f016211ac1ae836301ad008e1c78391083e0f2a00ec89912d200743f188a2803b1c94013801d004600541d384a503760e445bd86d507260e5424f81b1081206b436884cf06c2069c36589691146227444888a709e2053c36e8663140e367445088170a5e02c468e4725804e))))) (q (q (q (ReplayFast.packedGroup 6 0x187c14c88cd0c0208da09fc06f0446034409a834d014d04d61b580b91dfe07340cb825f0b6a00340bc84b681a3034442187fa81a301bc12480ad06d6088c05c8dab1dfe097c36a86cd019209a400680630e2e03441a98c1502f20a3a068c0d102ae12da068cd550cad01be0f0884701a2088c03782e704d204fc09a8269087a088c3fb8071001e01040218ba5040e0d346a288cd044224a428586010cbd081e0f1884d0e91078e13d827d119104d613482230172078a037c22303c2085442381c9069a04d4068806f05b21bd46c68207027e01c468f80450086248c33284631749081e2d983a7044104fe00b823480df088c42381e101a208540e4834d026a2f646a280bb049202b41b580b900da01bc0a981b7040e1bd47878217173e098400f86d501923c1c09f87170bda127210bcd6b109208e4289851f1a9a15fc329801f0c4a0f8409f420785fa081c5e64135849202b41b5807f02f23afc1b78d390a3a15ec05c813504c108561d881e10176211c068822307d6106437a8d8d050620d410a8d4706b1085612480ad06d6085c10a8313046a1ffc36d807108121cdc022884088330fac1d880d105b2211a1f5c3b101a20784423836b0172073407585df08462e9413e899d12c2044450e43b183c201fc6c342e78dea25241cd8d2b05ce0c2c0e4869506b1078606881e117b2082467942d984d210f416c82fd17990b9e37a8d2b05ee0ec47a141e183c2088c795884683c709840e88607070907861b58249015a01fc05c8847039a0b9c493826904c207840f18135015201241f54135813e04d21f5c8471a62106411181cd05ce02e4493826904c2181c78586ef03c607841ac830b1a0224e2173c22309da211c068836b05ce385442988550352030412b843d106e216c37a83eb0db5216e42b80a712521fdc111834d119a3afc30085250a160a6411b48578dde26ba42ac2e710a601fc46e884690a7211c428c4211a610b9e11184ed108e0dac129885105ce003437d8848909b044446642e799e20b9c426485184460dac4238253039a213403f8f2f1b2d21361a681791d7e06dc28e8f3a908f3cc406886f71b19163e2db858e81a30dac1118577109a1a8c34b8851069e3aa400b88471d12032436d80d104720e12428c8431e61213e62d8d14846f233411182d905fa08dc65a8b171dd921364218138908f0924056836b0b5e165442388b2909702ec1e548499ad207aa423c6db1ad218ec0f542479a36091a11ac00d046918f66f4863d0a6121162928220908716bc32ac6f71e95163e12480ad04d216cc2c7865487d70fac1e6463f8206358231dc63f0c7614c2420c3df0a990a0e1418125174920d612480ad0b6e16cc1ef8f06906315f436d482f8c9e194436d4237846e2f3a416ce1d05f50a0e41482830f2324243c8895a8fe71a5c35186da8cd7167c3358530896f2dfc77a42559e3205b211cc559096d04d60f58153026a06da11ac0190e7105ee0c2817b036d029605285570a0108be3f98a10844708e411a822303fe3322111c223105a01fc11a822f1de20952413ccbb056a301a117c83111de20c441780b9044615dc11789e304c108be111882d106220bc11a822f01c20952117c22f04ab07fc0fe8b9a845f01fc117825501720dac0d1804101be1a340ad8827026a040479d8d65158d20be416883505c9088e11a8223105d029602480a4907f04e441ecd35014d20de0248efa906b029c6f388fc9063352c4184833839a03aa418c8310842107c3f84831905a088c11a89f90bb21d2c417c1ff18bd20b611b823503fe2f42415c54b08ea232a414c8291056230408b88ba9057044c08a88d09053231c483811111ad1ab633686ac904b2f2c6584823973a28cc651481b978208fc6444819835606d407547d1856a1f4240acbcd1029205e63f8167177120566688c828feb1fd421648138b3a127a408c7ad095d07be63d81ef18711a3e6e7808f0d1e08ac62b45f38be60a6a407c66f02bd0a462b5829085430a8463982b117dd0a8615582a118cd202e27e84fb034e390a3e4cedd06391dce2a487c8840308040fe81ff17411ca61858a288d7f116c25846798dda37522fcc1090bf239e231ccd4b06010aa62a58f0881e70aa4079460b88fe386a2efc0430bbd181e1b282c7058a204c1bd439b8c6e25e2100ccaf040a2e320b2c2d304023b64656411b82360e6a04bc165047e025a2ccc5470b3116ee0068e12845b19f4303416b845a05aa2d8c043024116662bb86a70b31150e2a182a70c15124605885a50b0e1242296c5411b15149e17181ea8a37149428b859a8a0315242cd443f89be33921d3c00f1a210dbe0208e0485cf060c67842478c7204dc24f401b80363c5c12342738cc6134c1ca424d829e0932138c1bd012a1ca2123c67910a104a60de81110dbe0a32083c4d30b7502ce3798e3e803702cc08380210816009400d80131a7a10fa083c271113e04a4059840b140236fc0834129902a20e443680b30252224c37b840b004a006c0108013074e15bc27d88a509a21374173814f113504a601080ad04e6068c29680250036004c22381291b920dbc12383a684e302cc40a840d111d02ce05988510b7a19e2123c1d7022207565ff82a717d902ce44f852704e2075420f8021002602840598b7910a102ce20f802100261bdc0d180ad03ae) (ReplayFast.packedGroup 6 0x38c37984fb0ece1a942c68ac7186e02cc73b40e38e622c1c07147739a7a2f943b987b19e0e1bcc32c8e410f473d0c17c47739a7a0c0433281390ade297a3a6c1f50e932f741528c248e730444146473797f60ad465747318d4a038a32dc3690c6e09ba293c6510a4d0dbe1b781d5867a0752103c1390dd2196c32982f906d2081a2abc51d0aae370a064c36901911c2611b82d88a3314645ec45c1921a35222dbcdaf126914fe45f84b48a43320c63d8c810a7e31ca1d9c22b0e720bb21c4c40b19062ee463a8c8118ee00e429e839d0aa21dac3b686fd0dfe0e241d9848f0b6e02c42e084ab0a4225522e0c5650b822912378c3e108c60ec2377c66513fe29c436ccc8318f61aee2e18c808a7f170c47b452d97ca14b41b7851997ca0ec428c83e117a6143429f45e5927627ac25489e68b83170406c45af8b5e267229fc3b107c200f41d8851907c214fc682860d0bca161c637469b904618f209bc4a3093a04dc3cb46978e4e20ca347cdb1193110be21789ec8ce72f6430f445797ba30ac22b8c2e8c1331d45f7845718f907c637481f088d718242358465195518ee31d8c968a5b325c6578c6d0bca14b2332cbd71902191c642465f8d1e18f232bcbbd006a2fca31ecdb11925165600a8594840f151c34d82068c7707d4615462b94be158c52e461f9b62325a303c5131ccd097e724805b1c8e02e412f45f79b6231d22f8ca75148a0d0c4cf45c98a4a19ca2dbc8c5123e12ac48c45b5802235b22d9c48d0912137422245af94e6290c0838a6a86df37c41b7459580de3c022c7c9d70ac627622b3cbfb054a31b2142c06f050914fe29b8e9f073d149e327826f07bd005620f801483d307a46d84437886e1dca28cc65f1049025e1588096870306fc1c044cf80de2932183ce31136d0a06140896e84ab0954183416b8a7e05aa25bc06f1415114621b86ba83df17dc0f7443f8dda10fa21ec40d1b4910de495801a87d312fc237851507d2007c28b8442853f077414f4423837a1cc21dec3bd1e09089e36f8226870313c41c0437b86ca0dea119c2330e110cd65f78c7511863212115c06f1261005669e801483d32e9c115862a802b37040f4801b0bb20cd46e081e9003600542ec41e9860207a220cc07100b6122a0f4c65503d2122a204c2b1056630221f5cc73177231d45f782b10f610f8664c824317790ec60378bfd04862e8a1cdc041168601c21cacbf3054a31a21c9cc75190631e45f7803f08c61e8a1b9c489091a1394222436f993631a41c98bf285bb289c4aa82dd129d0db675a837286ab18f436d433f8de21ed219ec10d0fa10c1e183897313990ce61b480eb0ede078a19ac529044507ee36c829683e31cdc09f86910db507be1878298811302241f2409f83de07ec0f8409d813a027c0144333861e3b32194ccdb18e60ab45f8432186da0c1c1ad8c72863b06fc1bb4307867a0cec4bd42f58b461772178c4cf06b50b9e00683c085b30b644e582ef12790b6617882f512650b1e0ee81e7053f051c6b442958cc60e52147c93513a612ac4ec428b83ca0a4c0144283866625fa140c329067e26220adc32102b617cc18e40159d6a005213ec5190ca50056378801484f70a6c76f401590ca26f400a416582ca2e0a10bc137042d07a62d781e884f331d463c8c7f18ca114463e41f1985a07c463d426986ce06da11ecced02061222112c225047909760378b7c83b7076c5188335148d095619c8345068e264a124c06f103508fe124823f00de0c1a124c06f0e9908de03787e51776090c648423580de0a2a111c6eb0b2a0dca0a2c14502922dca0f0c0411a22078210ec0871e3907863e081e0842f10dc24f42158312213a103c26f0b3504fe39b865281bb0d3c17d406f80de037409f41e180823c9c1b740e38a8e2a3206ec0e319d20372071c22303c2038c35380dd08460a7a06ec06f01b9038e0f0813908461bc407141e18446078435186ab1b3d078e47180a883c307840f185c90271078e134806f0caa27e20f0c269060204e42118dde827f076447941358be23582071c5dd1a7e0a0206ec27d12a1034666b81e4815b038c06e81b680df210c056806f1e62034409f8d45026a09a42db858f05ee35ac12a8214826b02b46a2806f01a2159c67181e1026904fe03780ad1e62034409f821d19c60104038805b1b2504fe03780ad1e6204e435a80bd01a23bbc67140d19b563bfc0e682690b6e34ac6b540ad815a201405680d1027e078c13482f70b1d078e06880ad027e07846a2806f1b561ad44668749017a078c088822319c63ae45f541e18dde01bc1b582230d2e1a9c1cd826904ba1ad436d81a9058e34a209fc0ad01a211cc03782691b56078c134806f015a1ad46d588cd017a04e41118ce31d722fac0888f290e91032631d86da815b01bc0568da704f102b6068806f049202b411182e51b561b4c06482690e2e14a41aa82950f9104d611181e10dde1a5c10340d180de088c068813f0dea04d467182150b5e2f846b7820700be1a5c293421580de338c37a822303c21a5c3538f07040f0dac12e86b500be21220f0cac7043a270a0abc05f03d504d6111806f01a204d4795413f80de0344134825d0d6a06a402f885703d6055c563813f19c5055e293843c827f04fc037826904ba1ad402f81eb0a26147c11180d10352215c09a87f71252)) (q (ReplayFast.packedGroup 6 0x1bfc01181f50e9235ac2a7856503b223944ed89750252275204fc04f003a007c1e480530b6a1c0c04d8007081601a44828a03128e0d8409781c1082e387471a84dd142a260450d84f5016233d40a7873481370bf4271809b0ace192c09182d712a5026e50f864b0ce5007600f83c9009e014c00385b501362f941b2801d013e190c37a8f070be614644dc409f86ca007437a83328137013c029801f079216d42448d1b003a190c19e40978a3e17b46b581f508ad007617e8665143e0d5c0ea8329066a0a5c185801c809f014c003801f0792005402780970136027c4108e1c813f0d942b98571077e20bc1bf409b86ca006c1d8851d0a4e0e1204bc54705fa1cc41bf86c2809f014c0038365003e0f1c1e485b5002a2f9402786f50ca60ccc3188635142e123424483df0889013e17e804f0cca287c12381d480a7014c00f83c71c32001c23983c9002a025c0ec828e8133258453284ab14e1025e3398a1f00bb158c50e4053800e11cc00a80530e623872029c01f078e38640038473079216d400a804f97ca077c24684e90b9216ca003c05d000e013c75585b51c6a16c2027c01f00ba001c02986591e5a35641e480150de63d0c04b8e35009d025e16e852d102a2742045cb97061608da029c01f079201741e38007002a014a039ca4f0dce036202ac8d30e71014e17c8e190c861ec402983930816105c02a83e10de2008c48b8a5d147a109c527405593a62744254893480a7194468f804f9d6e08dc4ba81690335001e00f83c70792102c034830113fe2bdc5798c75177231dc64183891b8e00e4003804f00a601543ba80710e16010c5f78815013602640de81631d4d019e352813880bb005402e801f078e0f242da801b002a332c0338e490f621bcc039851d0cb635aa039c5470b2e1adc2aa81f080cf0c044ff8c75190214b45f783eb1b2218ac3b887ad00ce04e428d86a70b65019e24789ef095e3544332405d89160c0417c8637040d008622d846317f1007e00a80c300ce011402e807301e6007c010808b0d2e038a039c067002a01742da83a7008a0eca02ec06700ba027c411804501862f046508ca3006e14e407780c701e601cc00f8021016a022c34b80eb18ae071c2b685b117ea025c64483530606084c11887cd02ce1cec64f87c30c9a3292079c05d00ce03bc06188ff07ce164447a851d1b56370c5ef40ef808a01c402d8bde813f019c0618015082501d641482890f21019e69e884b00ce01741018ca080cf01740338c7b06020be432180c71782324c01c8aff01de208c772869b0eea1dc45ef870b0fb60afc04c807518d601cc62b809f05463764644857f105d03be02e8ca100ce09ac18082f907fe190c57f8c9301863b943b887db03ea30b415f8c6b013e19442a3857507960ef41b7409f9926151465287df054e2b92033c06706120174169869b0516332c04f406780ba31ec17c805d194201746498bc1007214dc1ce876b01de0ae400a81f5185a0b3415f8ccb0cbe18f434d8c6b17ea09242cc80f31949017602e8067002a0ff41c2853e80bb0ff403388ff070a0ff402e80670186005420984b5016a0c82209c5750a010ff602e804500ce10621dcc385136627fa1bfc6a706fd017669e805d11fe212c02e89b300ba031c03380c313fe31d45dc80391dca1dd4385859118a6007403a405d8612005420983b90b6a019c06183cb00ba0ff41db8071008610bc6ac8e2d0fae1bcc68481ab1e8617cc2ab44e3902a138a2abc6bb05ba138a217c9ff1902205464185c3085d14b663a846317dd138e26185f686130e9c0618309002a132c09c4413802a0b941d380670186104c19044c397de0a946324413874e3a1c06143218b220f945cb84cb08261d9c4db832113890f7e2718138877302ec6a487f08763185c48043339e0e17cc0ea42778af220c20f4c0150b6d077e50b862b0e6d019e69e806681c708ac6d5875680cf165418087b10de613ec03380bf808a1932033c30105f21ec437984fb0186162c2da879719f238b40d383a700361f5c2c6863706d200541e5805d017e0ff41dc882f0bd615f434984c304ee0f7c33d8067057e0ccc18c863b191e09540f4406785a2019c0ef8313046e038c2f28cd90b86095434743938cae00f401c8ba286df156c6ba827707fa17aa05fc3cb017e383c26183a8867b2f94296833d07620dba1abc2ad055e2ffa166cccb057e2fd41528c6a85170ab45fa40e38ace187a061c0e3096a34f405c80c3002a1d5a061c7a301c6162c69e83011b021bb436584b5017202d47718819039e34e4061826b002a0e4c02283570916074c723828b05990d5e18083570e1214821c9c7a301c6162c69e8d810dda100400a855705d211fc1c947a3802a380407147738dda04e2377c06f121d155e18086ee867715242ab859a81c70cec0718045002a16d41d383b28b6f01bc5114423943a0a24482433b9096038e071804500e2016c69e833b0de613ec3268e411e0e1e8c32c433b9a7a0c0424540e3802a038c69e858d07261bcc3eb84fb09a21aec0cdc9b711ca275c49a85b7138a25d4373852f06760444211876103361c8429546bb9a7a2e5c11b83b10de20d6c1a9856f0d520c2c19e8a1687270c044ff8c7b102a320c35d83928ecf26dc17589348b1b16d47558e250b61038e1e5801500ba01c402187730a8e) (q (ReplayFast.packedGroup 6 0x21e1608087036d076e36984ed1b5505ee246817b0b3a076a04dc06d0e0e35ec12b4087810e0c5c422809a820f294c51d810714b10226262808883c714d475841719c72357c1108675098d054e4768ba0828f0d9477a819701a1051670c8246822b1a9411840a1803600a40a980a080c3078c2f9401f800e0a0c00f80610a521a4432786510a8e006c1e68105961209bc0a340619d6a007c2a386250506007c00d8e4b05c6149a00fc289050603bc374801f05f23874003841f1a1a0a4414180ef1c1a18cc374801f1b060be431a85291c960f3469a810504260744092801900c218fc0a2823b03ee04540b84291850603bc374801f1a8e0be2144c00707a10a0e003828283ef07dc4dc428385060f42118c6ab04610a0e1808d4b083e242a140cd35024909b6023812681ab07146d680d4811b023424f415382a6042a135c06f07c1088e36f822283c339a40f042698dda1aba052c6e10149099623f8a0484c7148c19f42558af6095212fc01b1b822162111c40d092106b611185d8811b06b40d8808c84b3126c0db40c584b2239a02dc05b018909664ee89c713ce25dc0134231827208c412c88df1a8e049212cc23111be366412442318462352c2118a1f06021992118c6390461095e1408a09050626d212ac25704c909261808164847b1c5c35a4231846210244134235800e0592118c2ad05560abc606422f8d962612109c3cd07a2105c1e0420792422354269891a82b715cc1b38cef02b6080e1b482c304dd02ce20b80b283f7113c2328cc683eb07cc237880a83e7127424f86cb057507b61e18e1883d30b0c18786da83c70d9c14b41e180362c64201412982fe04a20efc1ed10e209640fd41db847a0dca0e4c6f3027d061e0c383d0838f28bc28140fb9a2a02b649280f901f602b20dec803194208145c3419b856e1ad20c3c4171d4505f63c38d1b090905b60078e4c811b02342ce416994a629ac206891a82c733f4675415f8d961b4436a8354828f0ea429841459e0e17cc383413d83ce0a7c33881dd028e079c0f280d1053e005c00c880e819b033467b4135802204d2097c5ab0bb504ae0ed8ef8825304740b980650051048e309861b0a61028e47180a281c70064071410593660404082411b828a0b7a08ac997012a245a082c7d7014d040620f883e81e737043b98d9c81df107c09c40eb8bd6188a062c5b9018a098a071c01702be335a06fcb8b04862db2063c06b038207ca061c7710c8e204205dc5cd0fa63b02054c5870dbe1ae2052c06f06e9027e67c8ce7093a127c2ac8f3a81371c7414e40998be6346c07e8486812f103406c4071822e0454496406d84aa28344c083431441016e7a68cdc80af061c0be81b6803b068c0c48410800f001c4d9809e802b060c6814007802a0f2469e809f1b8200741e28e49003a01bc003809f01b6037c0368dc1002a0f24020875704560b64768868d014a015c660893b13da12ac20789ea80af3704136805b05fd0076180801d0915013e2b78138803b074c180801d000e027c06d80df00da370400a83c90082015c16a8e4704be35ac64085c1009e01fc28e854f0a7200a405282211a5a040c38e8c83060631e463e8c6509860a4202bc015013e015c00381d300da0f2402080db060200743b780a900fe037c19c82c9035a37046ce86ed0d920c8c1ad83b90a41015e6e0833a802b015c04d801480bb144c6c74015813e001c070884b13fe001c04f805705fa320457a80db01be01b46e08041002a31cc02e85df00e22fba02ec1a318ea00fc57a816102a602740db80f101f2040c38e8bef0c120a8408d4015800e015c17e89ff19022bd404f80db01be3704020805d0bbe0d6c054807f002a08d42c7405d800e27fc04f80e100ae0bf463a8c811b82063c0c48c7f17de11a4712862a80af001c02e80bb18360da404c805680bb025c04f806d070a01740e9848a80bb001c07089ff1902036c06f8dc106d201043b785df17de017463980718562287c2fb8563045d01761b4800701b6037c07080410ede177c4ff8dc106b601c400ac67d17de31d46408dc10d4e321400a805d0c1902660038041074e16d40f0816d1bce0eca04bc3011a26027a027c0db01be0dac392804e80e30074003804103c604f404c89ff0db1016e162833880af001c020807100b6015c04b409f8736001a04bc2e50256236a021c6f30dda0ba200fc6370ca5001e00f842103d2001c02183a680b314941f140539da614943a9404f84be3bfa021c421003d008e38185ef020a04041348298803b27fc57a401586ae2fbc15a8c84800f007c210801f003616d41e4800706ca00540218ccb1d5616c403881c900b2015c3718e2302ea05dc38283830d961bd417e82d11bb628a42414015800e014c027801d0046026c37a801f079233342da870307260054034809f072a159c1ce87710f5a025c4ad80c305d6138a04bc39508b6118c225809717f22fdc3a6844309821ffa061c2d3070e190c2fd840b12b6245c52e8a2b03820d8409784171a9638742578a4f064a134435484f30c5e02c42d28cf514c21c44386870f0b421b7c390878b0fda1b1c29583f3096615a4330837c813f285c37889b681370bf41c24023803e16d4029801d0e06027c2b383c9072a013c223809b0c2e001c3218ccd0bf60e4c6a58e1d1c6a1374192839d0eda) (ReplayFast.packedGroup 6 0xf341028a9b0fba2a2a0f1cf5908c2078c12fc417045b13d427884f314a2294c2198a4e842b11847ac41e39eb200e421c81e316bd04fe7ac8215027e0d5c116825f083e08b4210801f155a13cc14882bb0b362aa423086490aea12bc55987a70eee01e212fcf59027e0d5c10a822d04be15d420f82910b35097e7ac813f06ae0854116841f1eb204fc1ab85411d1a00e409c867d066a2d343558b1f04be3b543ba87430c31097e7ac813f08c20d5a116c32d00720d7c0f1c461018504fe0f18215065a15247ac813f064e01dc12f822d0c8e0d7a116c4f509e213cc25787a70f521ddc3f5807907160cbc283850f045a3a2a12fc44708ca361403d413f83c615242ba841305723704375801b027e15d42a48413116a0e3a0f1c2151eb236ec1e181e306ca195420941e38786152427a84f109e6097c5588b4500ee191c1b484af0f4e1ea43bb87eb00f20e2c575850f1d1619f40f14369888e11946c28ad084bf0f2427a84f304be398c1b3c3af00a22a8212fc5490efa1dec37e87ad0f061f2c03c836715de15dc12f8b0286cf154429a854909e6191c2578565088e11942de8d851d122b0a1b2c4f3169e2cec3238e630efa1eb4257844708ca3614569436195d201e4596435786e23d6427a8b350c8e108420b801f0cb2295a1aac0e5071d0d462798647095e3a541cc433f8ba22eba061c4f301850cd6278860308ce307212fc22b00de13d4279859b0b3e16f42e9825f067e19bc19a841b13bd0cfe27a84f108362782183c44d16610a6676a825d9a1e398a061c0c31da9085610a8299060e39ac54f8139083a10fa10ac30708420a6409c8307042a0c9c12e8370842b0854704425d9eb20974233845508da0d2c18d8b8900f5097612e832f00f21ddc3b587850f761c047ac8299027219f47b2831b067e0d2c5c48cff00f50cfe27884d6860f20fc14cc41f071e1bdc11585dc84bb1d2c42188df04b9033603780cc852f13d42798e5683f70c1c50e41f18cfe11742a141cf83f6036a0d9c29703660a620e2c1c51dad03b61d5812d1e0903a62c981f0816b27446e980070842073c0748dc1027202d4076407180e2265a19ec321066506560ca822b0d6a1fc219dc8d5132a10344ce41ab961206aa081cb09020505ee584817a815b2c2405642599612096209acb0902690ce658484cc82bf2c240af42479612091a043cb09010d09be584826e83d32c240f44129961204a2075cb0901d50266584809881c72c2407140579612015a00acb09002909de5848276866b2c241aa41f1961207c2199cb0910910ca6584882e81a32c2406843219612335a032cb0900c90c7658483a884eb2c2413a431796121352184cb0911c50bfe58486e285cb2c2467642e396121b6a0dbcb09036d032e0658433199d0a1e2568c8d132d0a160e081bb1a6a23520cbc437003d0396072823482272664255892c81cb03943218301000e044c42881970b6d039603789d901ca26cc08982850b6e071c4c740e581ca065e6e088050509039611582e30b6e2c24374811300de1a1400389d7050e27146a281cd032e350c49380e503b62122171c06f13b1044e17186ef0df208ac7a5407182c2044c4ad8071128d044e0888113142d0b8e3ab8dc111b50b860fe8b76812f283450e8a15012e241216fc0071375097613e80a681fb03f430540db981607fc5f840b792be258449688c501522592051cb090092028a05ac0b50172036c05b825d1d0a26ea12ec0db04ba081426742dd8536346c00c811911f10b66349869d053d0616373831c82f7061404084bf1cc2040c042852502f50b5e0a18b84837f06fc68342af855e2fea168c37b06b50abe102800716e506d62f78ea4807714ec01d8e9280a70fa42378d7f001e004402941ab831602b430541198c2239fa01dc73f0fb61d0401d82b50bc604641574083836a020a025c04b159500960d580248513070c14442318dae08c2166c6ed0599018636a806084fb370413e423d83d6147c0e98513047a079202ac34900a9056e2b8815a8253011c09440eb8a9603aa0efc75103bd03ee0d580fa859b19bc47d42c986c21b7431686c6857b012c23b8d9484fb001c13e8e8885770a4474442b98a921f1a158c2b10dce1b8453942b194861b7c52341039cc212fc292808508863b3c081429d80823cda0cac195053906ae36781ab09fe062c42742a180de2f141218ca8828b0514220408381060a8212cc2590db509f62a4829107a108561588dc105721a8c15d8549074a104c5d78f1f0a36368410a823504fa121c1b283510fe6316c20a844485770ac415c821509190ae611a8d4305620c0472083dc856308d435082b1039a09f2158c6a10d560e0c13e40618d960b0c03042af8bc611620fbc6e706ba0b8431688070a5d04d60fb846f0269057e0af849c855b15cc33541c7827208ac0e38dde8557147428a8dff0d59087675f821d03210a8e60c839e854315fc12a86da853b08fc1c8897485231524210801f046909f613e8300838f174432a4127824e071a144c28705de0dda04bc6e7012d0a0e0ed8146838f105c1db82bd1b52101a093c417076e1b340e34025831603ea009c013004a049a137c1030f2d095e26e84330fc613fc36888ea848f1b6c1618870847731b41028b808463335c11c40e5816e0392055cdb70aa602aa0fbc46f1afd)))) (q (q (ReplayFast.packedGroup 6 0x2a9c012821108fe004c55b80ad09ea13c42798545007e0e7c3b587710eee1e6c3d68d19085210ac2578aab0a1e002c3218e9d07160ba409286711c423b1c5594013804a00b45538479015a00c455884f109e6004c4f88125005605842a2839f0ed61dc43bb87ad0f7601e42578ab90c86136c33e82e8815b00b45538025088e116c2258ab9156e1f3c4a24031805a2a9c01280ad0ef61e0c067844708b6112c55c8ab70bda188455983d50061033e05686fd0ed63942056ce63157501e60168aa7065a009451685ed128a125431084c115660f5403c8abd1552151c35281050ba638ea017c5e701ee10c2016cabb005e111c07387710f5a033c55c802d155e0cb427980cd0d7e02b455840e7805a2abc01e802f088e039a067c02d155e00f40178447019e0092073cabb01c314dc1cf40cf88e22aec55b80538a6e39bc07a402d805e111c016402f805e2ae419684f308be014c557803d157614dc1cf80cd0ee22ac43d684b1015b050c1e38a8880a700bc55c845f005900be196802f155e0f240298a88805f118c0168aaf005e2a240568ab11576033612e8d90815b0f1c196402f805a2abc01284f316d2050c55b84b10bda1eb43b8802f0a7a00c65738abc805b0cb41e483c3151200dc5584025804a00b40188355015a0f2454440ad805a00c4029c205157500c601283551eb200c402983c91bc208143d54053815a081402940c387862b42029cf59015a039c0298355004a0f2454b40ad80620d540128add07862d1401b83c9154100de279814307f20a5a018c037004a0d541e480311eb2014c212844d03c5014e012803387860d52018c355004a0f2401886fd078600cc0678aa0806700941aa80310dfa014c23b83c3027e3d6414b8b47168a03fc2798e630c8e00cc3a087af095e11745c48b4080a70d5401283c909e62a6c5af8ae107862cfa018c02506aa0f2409f8f590e76014c54d8b6100622c5c59140538e760d5401283c9027e3d6423b80ff0786014c019820516cd014e5508a9701ce11745c48a9c806700c46698205164d00967ac802500660eec10a8033818600dc01280e100660334029811d015a011c79b411d804a03840618033019a00dc0298047027e2d9401d8f37169902b67ac8541073e1dc43dd876b0eee04fc27880ad09ae2d4434180791652353c5784053804a038406180331eb2014c09f8f5915b202b456f40e1806e0094016813f1eb213c45578b37166619fc07087b70f66136a070c02d155e3d6409f8b37004a2ccc3c08b2d0cfe00dc278811d09b6058425280e0823b3d6409f8b37004a2ccc3c08b2d005a2abc06180370f7e1d0c07084a503123962070cf590dfa0d5409f8b37004a2ccc3c08b2d0cfe030c27a84f1052e2cac1fa848d14f20b3453d40c3806e0094016813f1eb2030c5578b3716662a540708781053a2cb2070c0c3004a0382061cf5908c2078401b801b004a04fc7ac80c316ca2a740d08ad9007e00ec5a68081094a06240b9817f0d662c9417f86810566047451241a1804a0d547ac803d078e2d0414c8b62818704fc7ac81a1007e030a0d0cf590a8206820f0cf590a820094016813f157a2ae423381a183421eec1eb40e187763d62056c5410159030e0618b66819b3d642a0802d027e2af455c80ad8546068201bc42106a900961aa8f59006e02b40128acf08ca03340708a95028613d4278841d12d613744b340cd819a029c01b417b810201fc1b04025804a2e2401b4025806e02b40bd8acf004a0d520bdcf59015a0c1c5988f650f361fa42f1817b0e322cd20bdc2b51eb103367ac813f015a2cdc01b818f16361a040c58acf08ca08242758d3513d1000e5458ad300060a5a056c0ad006e0d5401280cd024300cc01e8a8a819b3d6423080c31daa1dc43d680cd15163d64230803d01862a82056c355006e01040bd818b015a04820bdc17b1eb211841aa83c715a2039c56e417b9eb211841aa803701c2006c020813f021a00f421c80c316ce2d7c01d8b4f02f6078201bc02d006e2aba029c46d09e61c6c6da403b87aa1dfc1d04037805a3d6401f846101862aea016c02d1eb204fc1958037069600ec18d845d03421efc3dd87bd0e861f643f786190ffa07c4125832f0e520cc201bc02d1eb204fc195803706e211841a8835e806f00ec18d8053064e13d41ec87890e861c2c01d831b006e090c7498e5f04be01ea01dc29106e2114c1a582b908fa00ec03d42b988a60d2c2268f650f4a1d0c749861900f63c6c125429180723d4212fc161057908260378afa83c713d427981e30efa08241b38b44841313cc3238e63095e2d2459f41e389e61c043d68f65095e191c5af405184122bea016c1e3027e00b459b83c90f322d9a016c1e31eb213d4279802d00b22cd41e48b45154201441d7877d0ef61c043d6878307b22d3c066825f088e113422e879516be0fa45b1425f9eca097c5af40cd89e62b743d5878e80b30f0c59a402d83c63d6414883c3078e2a5415c8465089a11745678b31166601640168b2d09ea033457d405987ea1e4c02c862085730a441e18f5903c6191c27984af0f4e1e6c7b2825f16610a467ac81e30c8e13cc1488b2b057212bc3d3879b1eca097c59f42b99eb2111c232844d08ba2b4459f8b4101fe366c28b8d610486342c4ec42918c8e13cc731877d0f5a12bc232844d000e) (ReplayFast.packedGroup 6 0x942f684791ace00040098309092e01e2001c0010026009400185ed0012011c23c8d67003a002c184802b092e2c740c48d948017004c023802508f217b46b3800b003603fc50c80288057004c01284790bda359c023800109ea020403f8e030612125c5868aeb060a2cea00ec1cb1b29002e07f80471b2a00740b9817f013a1c9c09d81b6801301ec210807b0006004c012800b1516040456f802d09a211c40158008805b01ec20b800301a608b2015c5a70efe0f52005c00115a20f1c03d40038002000c03d8ad1078e000c56e80031516048456b844b0056002c0a48acc8017009427884f30ff21dac3cd842b005e03c45648703057e014a001c0030026011c01284f509e213cc5af844b1c9e3944404876b0eee1e6c2158429005e002c078850f1622197468a838b1d3a058c2c08b4e805713cc22584b109e213cc3d387ad0f361dc42148509073d000e001802b03fe0e3a015c001078e00160ff8afc8007004c01284f109e608141b18a9b089639443b5879b085600bc0788a9104da3a740228702800300040038003153608145af4003800e00ac37e876b000a004c012800306be0d8c01b87f900f6116c07f860b0695000e01b802d007600e4003800515ba14dc0014037800e00142318037019a2a8201cc007000a048401586fd0ed600e429b80d3073d00e600380388077001c002812100561bf43b58025088e11c41cf853700732b7455080cf16c500b6012802d00250016002801306e22cd4731877b0f0605ec01c8ef1152900e60028051166900b602389f08013004c569810315b1000e00981031712000a002c01300920094000800507920aa418d4005804a152c00080130e263354223847515ae00dc54d40018002004c0128009088e11242278005007600bc016871303562cca004c00100121e743bc803900121e743bc8085079200aa042c0090f3a1de4731835e80771e743bc8001004a1c4c01cce631669002600084f509e213cc07a802f085610a400480f10a1a17841da877d0f5a13cc257803900762b3c03d8ac915ba0f243258a8b159a39e4029c1f9158100ee012848106e22c2c3c380451d3900e6009826d000b004c0128ebb159d000627a84f109e6112c000842b08520014044400189ea13cc3ce87010ef21dc41d683af0a0a0002016c013004a0cc407e834a802700ec0658053002600b401c84f509e213cc2258085085610a4044c0090a1212ec1d74085805a032c029803b0896004c01c84f509e61e7438087790ee22c4c1d6403b8196014c0128355007602fc27c8085011200b456b8463019a2d7a065c02506aa00ec05f84f9010a022427a83f5078e032c56b8a9b02862562065c35500760fd405f802d09ea112c08284dd149d014e0128355007602fc27c80850112004c016803915a22cfc23180531689021625f808504dd02fe05f803b06aa13d42798417149e08b40658a50817f0224069802c80770224016803b017e034e231845b15b102fe00980bf01a61ddc3b58629005902fe01d8089005a004c2788b4d15a602fc0b384d90f761dc4122403b820a137c26e84d1011200b4009811701a603943bb876b1bae00ec2318ac48077004c01680e506aa00e401285fb0d8a1b0427a803b149e2984113841b14b9045e08284dd06aa13d405f8417149d04161aa84f509e2105c52940bf811200b42318ad281130d5420b8025011211fc27a84f30a6600c4528408981120d5427a84f1082e294c05f84f509e21f3c52940bf824a05344a64089817e02240128043808635e409240bf81120d540128479017e032e27a84f1015a0fd4529803184ae1b2c01840ad893a08bc24f408986aa105c08680ad004a11fc3438089017e164427a8137080a17a45498265044a27744f284ad126d02261aa80bf0f72022427c84f7019602141fb82588197009404485910f720c8c2fd86c109ea067c0cc86bd09c2137c5278995146a296419b8668817f04741aa40ad86aa00943c38e9d008a02b4701800f082e02241f385910a2a06d46f240ad804a0d543c38e9d008a380c00785ef017e359c32080ad004a1e1c2f783551d3a011405f89111acd02fe71c8417017d011601284f509e213cc23f84791c7233e402240bf89ea13c42798cf914f902b61f3804304ed00c636480ca805b004c01680bf006202b427a84f1024e041452940ad959e13d42788127132a294c0b38b3309ba293c08b80ac806300c408ec4f509e6105c528410589c205640e58190817f02fc01840f796d22cfa05fc0bf01cf07f41028b02819f117c01b40bf87922a84049c1ff151d011620b8a7c806300b41b8807b00620114009834b02ce009427a84f1017e024c4d140bf80260d2c0b3802509e213cc0938093134d0116012847b00f61934008804506c62da418d85c7099620aa018c07b004a00c41a580bf06c62da418d8d35105502fe05f802480631344699402d804a00c401683c31ae502b627a8a1480f31c4c59540318e260dc2016c007079a1c4c012402b9cc60a5c5504013804a00b455380130e262aba009c07900622ac40158013156e02b41cb802d154e0cb401284f509e213cc728876b0eee1e6c68c842908562aac287800b1d3a05f41c58e3919f22acc1fa8a7c80f300c455880ad005a2a9c196802509e60f1c55d8a890ff21dc43d684af0c860a04174402b805a)) (q (ReplayFast.packedGroup 6 0x13fc69a898b0d3219e40718332802b001c0b28d4b001a1bd41bc801d069a009c01481af003200540ea40298dea352c1bc833d1c8200541088efc804f07bc186833c802b1bd46a58379003a0d3c00a834d000e009c19e83210da60c4c14181eb0d6a16a477e830f036211c423d810b056e029c02640278c9e0d3c1a683790dea0c540ae82e3106a13bc77e401d9a960de400686f503be007469a802703aa005469a8d4b06f21bd40ef8ce703a600d40d781b1018202e40ab80bd067a35342d484e5032200e4014843b014100e60038049079900d601a806300ae3bf201acd35066607ac11e851d1a9a16a4272821c804f1bd40068d4b06f2007469a8ce703a605d419e8321046203440f58d4d004e16a4714811f04e9009e6a583790dea003400e81751c820cf200ec1df03a60d6409e801d03aa16ec092823919c1007632780090c1e185438b40198b761cf4199857f047900560f380d112260b1a006c6f5001a07341c1803b05ee001c16f8147004e017c03180151c4d003600389bb0dea007401d82f70086074470e8d4b05da339c00d8007079a00e4790815703d606dc02b80a3001a00642dd8677033600d4188807509ba038a01cc5130a3a072423d80388087098c6c681e705bd00ee0038ed8806b07fc17040278666076c0f2401d9a7a001c76c82f7003a181c115851b05be079c0ab803b032d00766e085d10036007c0e3854901d1004e37b8dc10036107c1b6893e8003004c089892d002600044ba801d004e268200ec01303a20a1a000c013125a007420f84ad132e15bc4d0800112e90076072898d006a3b2c00986e5125a0bcc1bb87630fc21d943c688d5024e2654058848f1076267419d80450b4a17341f88da31d8207142b5855f0ac20eac57080771c321dec3bc89870f061444333801c806b004c4968dd3134225d4013c001095a265a009c99f002620e420f80351b82235420f8f4f12fa02bc4ba8a0703a226344a5892d03821bcc07289a1014a009c3ae84ef0e9e010c17a824e808725d4106820f13120d6c6ee40358a5206b2009c99f125a03944ce8043131a0d7437381c305de0a243b087650eba1c843a287150eb626cc46a806b008a105c0938d0913321344098814b0952265c27484dd134204e44cd866300a2014c4be80af0e46001c5c580d5002600d40a8823280a7337402d83d303ba12e410584930b7e002a028c06b02661da40ce897d1bde12f2022c8d5133a1b9c072899506760362021c92d03a2010c4d08c8d132e129c4c080e505d601144cc8d3d081626cc46a828500d60e344ca8cf50e221c34390878b0a5603b47604045925a074402189a1191a12a44cb4027800226640728dc1140e107c4a586f711aa06e40e884d109ba26344cd835d0dc20d0413f866315b61d743af85850fda1c7c2fd85dd0baa168c2c4899e800300044ce8dc1100a252c46a898d09a2137413f86e10682266c3af86630fda1a242fd8e55133e2ed44c04001824e26542c38001131a009c4964001824e26542d286df01ca010c6898f39133e23544cd85cd0176198c3f083ab000238644c340278b4a161c07281c30682009c4e088d50816100426884dd15b6266a021c9750dbe161c028804510021f8402189b311a901461a38980808b161c36f80451c3a1344345899b09ba265c3028980808b23c4715404381ca17341c68994807b0e8c356403b84fa36aa01cc2d90b5100de010845f17e500ce03780de8047021c011402f8dda1ac2012c6a91c3a001c0b280250c2e0c02012c00700661b542f7802f004a0f441e6816507f600dc01c82c112060b3a01cc0dd1ca500de15f85f91aea3bcc2504033805e1a7c34a8009000e059416180dd048d00be012869f0d4e1a542f78615005e3d0c729830b000e00ca017c6a70d3e18540eb85ef0d520094273872d0e2e00bc08c8007079a35d416f40338536006468d8ef30b96075c1e6831d0a620b744068582804b1aa434f86a71b3e0092017c109145205140558442804b1aa40128d351c3a0d4a015c9ff125a205c5f74025804a004430e802505260d3c30b856f07920bec0b24025869e0c2c181883d1a6a19f4015822b172e009475b804b11c22ff45d18be70ada284c3a3816a804b0d3c01283c9049100ae01285ef05361a7c0f483c902c900962f7829b0a961a7c2f781d7025e34d441e830b172e25d42a58713004a17bc228834f0d521a7c34a832503ae1fc40158f43019215bc155402b8e5a271447289d7139e10342eb8c9f02ce2fd2012c34f061620f434f8695064a17bc0eb81dd053e0b2c29880091a42168c11587170e5a2e5c4e288e5136e26b44eb89cf04a21034145400180020b2200ec00103ed004e000872e801700043e240098d3e1a541714005864207aa001c44b19150006001800101ce2a82001c001000600140a18092800b000c0048463007a13cc74b80e080030d541e38001000a2d12004c0030002004c012800916560b6c02483c90c3a2a5c23a80f6801300cc1b883c7152a081402c40038002000c004807b01862b3a004c0030012004c0bf80250e2600aa004c00300260094278800b010201f403f873d0312062c00484c90e262ba458d822913a9002e0058013004a00740158e5b005b0f0c27e402b86e203ec009401d8016004c01281890316068c09480428017000403c80248013) (q (ReplayFast.packedGroup 6 0x3c11b800906f2049475b8300806b003c11b8b9717b200a407c804b04221cf4092826b0542111c23c8edb0ed61e6c018c17100de009c1218bb717863a847418bbe805f193c1bc83008013003c5cb82370672099c00482d0805b0b5c06d402981163a72013c00713ed009625489d2804334d400a82e90442315440e812a8027039400980251a6a05e40c7801b030600842468007079a0194000c0011c6600a2010c013004a063c00d80210015004e0098025031e009a009c025031e006c02480130015007600e8eee8057007477d4025814e00762108d3d13660c0411a400d801a0bf2005c02d004a001c00f801d136628f448b82ef0016102c3eb802a80170394005841f082e01cc52e402b81ca00aa016c01f00d602d448b4025804a00b420f800a805b0094205800f0bb100960128a5f003e29742558a5b005a049c527402d818e367448b40258dee18ac52e8a5f0df61bb451e8025003e1d8c3f084ab14b629740728127149e16942d689f4803b074400e402b80e204945b94021804200dc64a4025804a007a001c003190d00a602e8212801b003417c40279c3a096a00dc18b1c66062c00d40258dce0a2200fc94703b224d200ecd2b0019006e70e83008033098416281b6802b049469a83be8027111c30e846a80230a945b9400b800e06f2000c00100163bf400f8e2c8017000400983c7002211e400540118002004c1e3801108fe002a008ccf91c3a0bec0008015002233e470e801b05aa03943c382788023006400881270039004e27e847f1a7a3894009401f88fe0f1c005401d8a160f8a00ac47b005900060008019015a13ac26881f3081600742fd8a070022049c00f4001804a007470c89ef042e281c00c812708f211c424c8e1d09fa13fc77e840b0d92005469b80690052000465c819300823bec13d4025893e128c23880d6803b1084003801c8037006c27e400b8bf60064008812700161bec70e8d3d1a26201468f84d10816007e0008f45003e00945108a1d1436241405489b6804b03940888025068a009c5378a591242053c015402781ca009c0a7828d0dbe247452a802b816209c2013ca6b1236294c04a8222804b275c4ed89d50dbe0d24146401f816e24d2005c00b1c6a092200dc0ad07861212005c0131296002a009c01305a6207c4ff401389a2006403680010bf60044009801f0222006a00fc0e5141a288414a8a1a80170064158806d000217ec0728011024e002c4d988a91dfa18d420581a7094612841d58425103e0b4c00985af020e007c3b28185148e290402a8a0c803f1694000872b0f1a0fcc760819d040e1d54482400b803201b400085fb002227fc009800b00370d6c06d401381ca25544b2827312bd002e15880e5091e111c0888013141a002c51040199a6a374c0538c8d034e312c013801909d2252c30b801b024e351c6e9801f1a6a0092014c9ff01ca025c088895512c623141f68958804b386417d89ff000203940128069012e044401540259c320bec072811b0055006e01384e90052121464681a7189600640078dd30036186c336802f004a048c0d28d470dda34d424a82e30af60bc2014cc8d034e312c01380190ade13a41e184750159009e0728c8d034e10d42748d471a6a0044093873d07ca009c313802908f21c4c30b89ff05f609e2014cc8d034e312c6e9801b09d21bb400786ad07461532013cc8d034e312c6e9801b0ade13a4376800f19f207b423c854d0d59007e64681a71896351c00c8617003d005616a82fb0029007e4ff8301002900666e9801b09d21bb4007803d11d1002e17981bf0ebe1fb43b2875b0e561b9432181bb091e111c1a18019029e134c4d4855d02de36e42ff868b001610942fd85fd021a043c1e9808f090e122421684f70f3e1e0c1ec8d9d0eba1d643b2801b07860e8c1d2849f02be0234409812d041a086c10c8e7302aa27ca00cc34305e606fc3b187e10eca1e3438a86e5037600442478a6b024e294c2d28019081610843f385cf1236157c2eb8cf5087a3b040488abf0f420f6a00cc011024e294c53582f3037e1d943c687150376006448d816919ea3b0403483ab003b07d41e64019802229ac1a182f3037e1d7c3f6840109a2006471589d4803300443008a1a8017111c2478d3d0ade0ac400880130bfa0bcc0df875f0fda1d943ad872b0eba0d744d4816f1b7217fc331868b021e10b43cf878307b20504322838107de002a009c161148a29d42f88de30eca1d7c395875b0fda29b412684d302de26a42ae8663021e178c4a187f480231374018400f8b0a03cc00d8235003e152400788df014e004c15d841701de0cfc2808607055a1bb4171801d002234340338e99003213a409a8d4b02b608fc31b81b3018a026c0e740118036181c2a482ad0dda0b8c0538e1d09fe06940d48011004e09a40ca83dd01d5009e35382f104060262008c0a70a9235fc6c28011032a01841784013801e004c3b984fa802703cc11a801f001e104c2a4801b004e34341e7813900ce00643038b6f055a09a468580b305ce35fa007c0f3046a007c2a486551296281c20f88ef04563a640e58013014e0abc35584e91afe003c399823f11c1009e0278ae2803b18d400c86411059006608a8138802b03945f7400d800e26ec37a8d4b046a0de40138015000e003440284ff1a1a00640fd89f68033) (ReplayFast.packedGroup 4 0x2350006002c002800703fa07fc004800102a5002e001800900020014003823b04020a9c0014009801607f40ff800880170014003800b04760814008400b800a159a004c005000e1712002c00702ca003415f82de800726dc0078003000a12dc03f801d000a000c25b802b008e01bc013801f048200b2002c2350026000e0078007006608145ec40018002049424082df000e11e404f81868003006c000800308f211fc71a8e1d05f633e471a828e8007006c69a800f05d219440728e33039636f42708713031a25146c4800b003e000c004812b000a00a401240099a6a0ba432780e519f2127425087870786069c002812b0005001607285f51a6a0ba4328816d041a00240c68021000a1e1c011831904aa3d0a002c009031a08340b680211a6a05dc00a85a9063e1b4c0b6821f002e098400c8004802f094c16f40099a6a38cc1744001801e00a45cb8237001234d40c0800102da286417480150afe19443278329043e020c4678b9f05ca0c5c02587d511f100060078237001206040c68bd90052120423c802f002e001c2408d35000100be135803f088e03843b5879b046e06341508031172d00260078009000e00ca004c00f00121b2c327823704ca00bc27f4009806a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20090 : (runProg 6 (evenMask 217) (s20090,get4 s20090 0) p20090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z5510 u90 90),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R Z2024 u111 111),Z7096,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2978⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,Z5826,Z1197,Z1197⟩,⟨Z2182,(R (R Z7509 u88 88) u116 116),Z2182,Z2182⟩,Z3195⟩,⟨⟨(R u65 Z446 65),Z4812,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6375 u88 88),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u112 (R Z2504 u111 111) 112),Z3324⟩,⟨⟨Z709,(R (R (R Z5106 u38 38) u90 90) u102 102),Z709,Z709⟩,⟨Z1655,(R Z6793 u88 88),Z1655,Z1655⟩,(R u113 Z2745 113),Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z7296,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,(R Z3014 u90 90)⟩,⟨⟨(R Z294 u86 86),(R (R Z4612 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R Z6019 u116 116),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7549 u88 88) u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3217⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4875 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,Z6507,Z1497,Z1497⟩,(R u113 Z2532 113),Z3434⟩,⟨⟨(R u15 Z739 15),(R (R Z5164 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),(R Z6882 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2805 u86 86) u102 102),Z3703⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4184,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1094 18),(R (R Z5720 u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2133,(R Z7359 u116 116),Z2133,Z2133⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4737 u76 76) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,Z6107,Z1370,Z1370⟩,⟨Z2327,Z7671,Z2327,Z2327⟩,(R u63 Z3239 63)⟩,⟨⟨(R u44 Z569 44),(R Z4963 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1515,Z6587,Z1515,Z1515⟩,(R u49 Z2549 49),Z3495⟩,⟨⟨(R u15 Z763 15),(R Z5356 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z6952 u88 88),Z1817,Z1817⟩,Z2870,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4334 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R (R Z5801 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2150 44),Z7442,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3125 63)⟩,⟨⟨Z392,(R Z4787 u86 86),Z392,Z392⟩,⟨Z1401,(R Z6238 u88 88),Z1401,Z1401⟩,(R u112 Z2378 112),(R u63 Z3268 63)⟩,⟨⟨Z671,(R (R (R Z5026 u38 38) u76 76) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6667,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2658,Z3616⟩,⟨⟨Z960,(R Z5392 u86 86),Z960,Z960⟩,⟨Z1917,Z7062,Z1917,Z1917⟩,Z2912,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z989 20),(R Z5521 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2029 u111 111),Z7117,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2989⟩,⟨⟨(R u65 Z238 65),(R (R Z4520 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1201 20),Z5955,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2186 u108 108),(R Z7515 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3200⟩,⟨⟨(R u65 Z452 65),(R Z4823 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6402,Z1471,Z1471⟩,(R u49 Z2511 49),Z3378⟩,⟨⟨Z714,(R (R Z5129 u38 38) u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6803 u88 88) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2774 u38 38),Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4116 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1081 18),Z5606,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2104,(R Z7309 u88 88),Z2104,Z2104⟩,Z3018⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4626,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1298,Z6043,Z1298,Z1298⟩,⟨(R u44 Z2246 44),(R Z7562 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3222⟩,⟨⟨(R Z510 u90 90),Z4902,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1502,Z6527,Z1502,Z1502⟩,(R u113 Z2536 113),Z3455⟩,⟨⟨(R u79 Z744 79),(R (R Z5313 u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u102 102),(R Z6929 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2834 127),Z3726⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4262 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5726,Z1129,Z1129⟩,⟨(R u44 Z2137 44),(R Z7385 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u44 Z3087 44)⟩,⟨⟨Z356,(R Z4748 u76 76),Z356,Z356⟩,⟨Z1381,Z6119,Z1381,Z1381⟩,⟨(R Z2343 u111 111),(R Z7730 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u44 Z585 44),(R (R Z4976 u76 76) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1519,Z6599,Z1519,Z1519⟩,(R u113 Z2573 113),Z3524⟩,⟨⟨(R u79 Z787 79),(R Z5370 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1857 100),(R Z6957 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2878,Z3774⟩⟩,⟨⟨⟨Z141,(R Z4374 u90 90),Z141,Z141⟩,⟨Z1185,(R (R Z5806 u38 38) u102 102),Z1185,Z1185⟩,⟨Z2154,(R Z7491 u88 88),Z2154,Z2154⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z402 u88 88),(R Z4793 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1407,Z6311,Z1407,Z1407⟩,(R u112 Z2386 112),(R u127 Z3291 127)⟩,⟨⟨Z690,(R Z5030 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6707 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2705 49),Z3620⟩,⟨⟨(R Z966 u84 84),(R Z5402 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),Z7071,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2940 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u17 17),(R Z5539 u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z7133,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z2994⟩,⟨⟨Z249,(R (R Z4592 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1260 u17 17),Z5979,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2191 44),(R Z7520 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3208⟩,⟨⟨Z471,Z4853,Z471,Z471⟩,⟨Z1481,(R Z6439 u116 116),Z1481,Z1481⟩,(R u49 (R Z2524 u17 17) 49),Z3394⟩,⟨⟨Z719,Z5145,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6815 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2779 u38 38),Z3690⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4136 u90 90),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1085,(R (R Z5654 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2109,(R (R Z7317 u88 88) u116 116),Z2109,Z2109⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z309 15),Z4668,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1305 18),Z6067,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7566 u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,Z3227⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,Z6547,Z1506,Z1506⟩,(R u113 Z2540 113),Z3462⟩,⟨⟨(R u79 Z751 79),(R Z5325 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z6935,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2846 127),Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5790 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2141,(R Z7396 u116 116),Z2141,Z2141⟩,Z3110⟩,⟨⟨Z369,(R Z4754 u90 90),Z369,Z369⟩,⟨Z1393,Z6135,Z1393,Z1393⟩,⟨Z2348,(R Z7852 u116 116),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),(R Z4988 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z6623,Z1542,Z1542⟩,(R u49 Z2597 49),Z3553⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6989 u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2888,Z3799⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4396 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1189 20),(R (R Z5814 u38 38) u102 102),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2168,(R Z7500 u88 88),Z2168,Z2168⟩,(R u127 Z3154 127)⟩,⟨⟨Z406,(R Z4798 u86 86),Z406,Z406⟩,⟨(R u20 Z1412 20),Z6343,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3295 127)⟩,⟨⟨Z695,(R Z5076 u86 86),Z695,Z695⟩,⟨Z1628,Z6729,Z1628,Z1628⟩,(R u113 Z2727 113),Z3637⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R Z5418 u90 90),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2001,(R Z7084 u88 88),Z2001,Z2001⟩,(R u113 Z2952 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4058 u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1065,Z1065⟩,⟨(R u100 Z2063 100),(R Z7160 u116 116),(R u100 Z2063 100),(R u100 Z2063 100)⟩,Z3005⟩,⟨⟨(R Z270 u38 38),(R (R Z4600 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),Z6003,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2231,(R Z7529 u88 88),Z2231,Z2231⟩,Z3213⟩,⟨⟨Z483,(R (R Z4870 u38 38) u102 102),Z483,Z483⟩,⟨Z1491,Z6490,Z1491,Z1491⟩,(R u113 Z2528 113),Z3418⟩,⟨⟨(R u15 Z730 15),(R (R Z5159 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6828,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2801 u86 86),Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4154 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1089 18),(R (R Z5679 u38 38) u102 102),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2115,Z7336,Z2115,Z2115⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z334 79),Z4732,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z6087,Z1341,Z1341⟩,⟨Z2316,Z7617,Z2316,Z2316⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z4945 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1511,Z6567,Z1511,Z1511⟩,(R u49 (R u18 Z2545 18) 49),Z3467⟩,⟨⟨Z758,(R (R Z5333 u86 86) u90 90),Z758,Z758⟩,⟨(R u100 Z1797 100),(R Z6947 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2852 127),Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4302 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,(R (R Z5795 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2146,(R (R Z7408 u88 88) u116 116),Z2146,Z2146⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z378,Z4765,Z378,Z378⟩,⟨Z1397,Z6155,Z1397,Z1397⟩,(R (R Z2370 u38 38) u48 48),(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6647,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u113 Z2635 113),Z3589⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R Z1894 u38 38),(R Z7034 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2908 u88 88) u116 116),Z3814⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4420 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1193 20),Z5818,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2172,(R Z7504 u88 88),Z2172,Z2172⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6359 u88 88),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u112 Z2495 112),(R u127 Z3299 127)⟩,⟨⟨Z705,(R Z5085 u86 86),Z705,Z705⟩,⟨Z1644,(R Z6765 u88 88),Z1644,Z1644⟩,(R u113 Z2738 113),Z3644⟩,⟨⟨(R u20 Z980 20),Z5461,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2007,(R Z7091 u88 88),Z2007,Z2007⟩,(R u113 Z2958 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z2025 u111 111),Z7100,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2981⟩,⟨⟨(R u65 Z232 65),(R (R Z4478 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,Z5827,Z1198,Z1198⟩,⟨(R Z2183 u108 108),(R Z7510 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3196⟩,⟨⟨(R u65 Z447 65),(R Z4813 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z6391 u88 88) u116 116),Z1447,Z1447⟩,(R u112 (R (R Z2505 u108 108) u111 111) 112),Z3326⟩,⟨⟨Z711,(R Z5109 u90 90),Z711,Z711⟩,⟨(R Z1656 u88 88),(R Z6794 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2750,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4096 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1077 18),(R Z5569 u90 90),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u100 Z2075 100),(R Z7304 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z3015 u90 90)⟩,⟨⟨(R Z295 u102 102),(R (R Z4616 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u18 Z1293 18),Z6023,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7550 u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3218⟩,⟨⟨(R Z507 u76 76),Z4886,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,Z6511,Z1499,Z1499⟩,(R u113 Z2533 113),Z3451⟩,⟨⟨(R u15 Z741 15),Z5167,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1752 100),(R Z6887 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2806,Z3704⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1095 18),(R (R Z5722 u38 38) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2134,Z7361,Z2134,Z2134⟩,Z3071⟩,⟨⟨(R u79 Z344 79),(R Z4738 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z6111,Z1371,Z1371⟩,⟨Z2329,(R Z7685 u116 116),Z2329,Z2329⟩,(R u63 Z3242 63)⟩,⟨⟨(R u44 Z580 44),(R (R Z4966 u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1516,(R Z6590 u116 116),Z1516,Z1516⟩,(R u49 (R u18 Z2550 18) 49),Z3496⟩,⟨⟨(R u15 Z764 15),(R Z5360 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1845 100),(R Z6953 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2871,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4336 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5802 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2151 44),Z7472,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z394,(R Z4788 u86 86),Z394,Z394⟩,⟨(R u20 Z1402 20),Z6242,(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2380,(R u63 Z3269 63)⟩,⟨⟨Z676,(R (R (R Z5027 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6691 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u20 Z2665 20),Z3617⟩,⟨⟨Z961,(R Z5394 u86 86),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z7065 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2920 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z995 20),(R Z5529 u90 90),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2030,(R Z7125 u116 116),Z2030,Z2030⟩,Z2990⟩,⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1202,Z5959,Z1202,Z1202⟩,⟨Z2187,(R Z7516 u88 88),Z2187,Z2187⟩,Z3201⟩,⟨⟨Z455,Z4836,Z455,Z455⟩,⟨Z1478,Z6411,Z1478,Z1478⟩,(R u49 Z2514 49),Z3380⟩,⟨⟨Z715,Z5135,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6804 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2776 u38 38),Z3680⟩⟩,⟨⟨⟨Z35,(R Z4126 u86 86),Z35,Z35⟩,⟨(R u18 Z1082 18),(R (R Z5618 u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2105,(R Z7310 u88 88),Z2105,Z2105⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4630,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u18 Z1299 18),Z6051,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2252 44),(R Z7563 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3223⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4905 u76 76) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1503,Z6535,Z1503,Z1503⟩,(R u113 Z2537 113),Z3456⟩,⟨⟨(R u79 Z745 79),(R Z5316 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z6930,Z1765,Z1765⟩,(R u127 Z2837 127),Z3727⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4264 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,Z5740,Z1141,Z1141⟩,⟨(R u44 Z2138 44),Z7387,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u44 Z3091 44)⟩,⟨⟨Z359,(R Z4749 u76 76),Z359,Z359⟩,⟨Z1382,Z6122,Z1382,Z1382⟩,⟨(R Z2344 u111 111),Z7758,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨Z586,(R (R Z4977 u76 76) u90 90),Z586,Z586⟩,⟨Z1520,Z6603,Z1520,Z1520⟩,(R u113 Z2575 113),Z3527⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5371 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6958 u88 88),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2881,Z3793⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4378 u90 90),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1186,(R (R Z5808 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2155,(R Z7494 u88 88),Z2155,Z2155⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z403 u88 88),(R Z4794 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u20 Z1408 20),Z6315,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u112 Z2387 112),(R u127 Z3292 127)⟩,⟨⟨Z691,(R Z5031 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6715,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2706 49),Z3632⟩,⟨⟨(R Z967 u84 84),(R Z5405 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z7080,Z1923,Z1923⟩,(R u113 Z2943 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u17 17),(R Z5540 u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z2055 u36 36) u48 48),Z7136,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z2997⟩,⟨⟨Z250,(R (R Z4594 u38 38) u102 102),Z250,Z250⟩,⟨Z1273,Z5982,Z1273,Z1273⟩,⟨(R u44 Z2192 44),(R Z7524 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3209⟩,⟨⟨Z472,Z4856,Z472,Z472⟩,⟨Z1482,Z6458,Z1482,Z1482⟩,(R u113 Z2525 113),Z3395⟩,⟨⟨Z720,Z5147,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6817,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2781,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,Z5660,Z1086,Z1086⟩,⟨Z2110,Z7321,Z2110,Z2110⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z320 15),Z4672,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1306 18),Z6071,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z7567,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,Z3228⟩,⟨⟨(R u15 Z531 15),(R (R Z4941 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,Z6555,Z1508,Z1508⟩,Z2541,Z3463⟩,⟨⟨(R u79 Z752 79),(R (R Z5328 u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z6939,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2847 127),Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R (R Z5791 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2142,(R Z7399 u88 88),Z2142,Z2142⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z372,Z4757,Z372,Z372⟩,⟨Z1394,Z6139,Z1394,Z1394⟩,Z2358,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R Z4989 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6631,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u113 Z2632 113),Z3561⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z6990,Z1871,Z1871⟩,Z2899,Z3810⟩⟩,⟨⟨⟨Z194,(R Z4400 u90 90),Z194,Z194⟩,⟨Z1190,(R (R Z5815 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2169,(R Z7501 u88 88),Z2169,Z2169⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z414 1),(R Z4799 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z6353 u88 88),Z1413,Z1413⟩,(R u63 (R u15 Z2420 15) 63),(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z702,(R Z5077 u86 86),Z702,Z702⟩,⟨Z1629,(R Z6734 u88 88),Z1629,Z1629⟩,(R u113 Z2731 113),Z3639⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z5445 u38 38) u102 102),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2002,(R Z7085 u88 88),Z2002,Z2002⟩,(R u113 Z2953 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4060 u76 76) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1069,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1069,Z1069⟩,⟨(R u112 Z2064 112),Z7162,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3008⟩,⟨⟨(R Z272 u38 38),(R (R Z4602 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1285 u90 90),Z6007,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2235,(R Z7530 u88 88),Z2235,Z2235⟩,Z3214⟩,⟨⟨Z484,(R (R Z4871 u38 38) u102 102),Z484,Z484⟩,⟨Z1494,Z6495,Z1494,Z1494⟩,(R u113 Z2529 113),Z3420⟩,⟨⟨(R u15 Z731 15),(R (R Z5160 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6836 u116 116),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R Z2802 u86 86) u102 102),Z3697⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4155 u38 38) u102 102),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1090,(R (R Z5717 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2116,(R Z7340 u116 116),Z2116,Z2116⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z335 79),(R Z4733 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R Z6091 u116 116),Z1362,Z1362⟩,⟨Z2318,Z7642,Z2318,Z2318⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z4949 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,Z6571,Z1512,Z1512⟩,(R u49 Z2546 49),Z3488⟩,⟨⟨(R u15 Z759 15),(R (R Z5337 u86 86) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R Z6948 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2855,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4308 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R (R Z5796 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),(R Z7409 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨Z380,(R Z4784 u86 86),Z380,Z380⟩,⟨Z1398,(R Z6158 u116 116),Z1398,Z1398⟩,(R Z2371 u48 48),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6659,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u113 Z2636 113),Z3613⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1896 u38 38),Z7036,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2909 u88 88),Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4434 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1194 20),Z5822,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2179,(R Z7505 u88 88),Z2179,Z2179⟩,Z3175⟩,⟨⟨(R u65 Z437 65),Z4807,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6363 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z706,(R Z5087 u86 86),Z706,Z706⟩,⟨Z1645,(R Z6776 u116 116),Z1645,Z1645⟩,(R u113 Z2739 113),Z3645⟩,⟨⟨(R u20 (R u18 Z981 18) 20),Z5462,(R u20 (R u18 Z981 18) 20),(R u20 (R u18 Z981 18) 20)⟩,⟨Z2009,(R (R Z7092 u88 88) u116 116),Z2009,Z2009⟩,Z2965,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z5518 u90 90),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z2027 u111 111),Z7106,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2984⟩,⟨⟨(R u65 Z233 65),Z4510,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1199 20),Z5830,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2184 u108 108),(R Z7511 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3198⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z6395 u88 88),Z1452,Z1452⟩,(R u49 Z2509 49),Z3372⟩,⟨⟨Z712,(R Z5112 u90 90),Z712,Z712⟩,⟨(R Z1657 u88 88),(R Z6795 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2753,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4098 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1078,(R Z5571 u90 90),Z1078,Z1078⟩,⟨Z2083,(R Z7307 u88 88),Z2083,Z2083⟩,(R Z3016 u90 90)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4618 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u18 Z1296 18),Z6027,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2241 u111 111),(R Z7551 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3220⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4891,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1500,Z6519,Z1500,Z1500⟩,(R u113 Z2534 113),Z3452⟩,⟨⟨(R u79 Z742 79),Z5175,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1753 100),Z6899,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2814 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4258 u86 86) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5723 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2135,(R Z7374 u116 116),Z2135,Z2135⟩,(R u44 Z3074 44)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z6115 u88 88),Z1375,Z1375⟩,⟨Z2330,Z7687,Z2330,Z2330⟩,(R u63 Z3244 63)⟩,⟨⟨(R u44 Z581 44),(R (R Z4968 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1517,(R Z6591 u116 116),Z1517,Z1517⟩,(R u49 (R u18 Z2551 18) 49),Z3510⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),(R Z6955 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2872,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4370 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1183 20),(R (R Z5804 u38 38) u102 102),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u44 Z2152 44),(R Z7489 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,Z6246,Z1404,Z1404⟩,Z2381,(R u63 Z3271 63)⟩,⟨⟨Z688,(R (R (R Z5028 u38 38) u76 76) u102 102),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6695,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2668 u36 36),Z3618⟩,⟨⟨(R Z964 u84 84),(R Z5395 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u102 102),Z7067,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2921 49),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1023,Z1023⟩,⟨Z2040,Z7127,Z2040,Z2040⟩,Z2991⟩,⟨⟨Z244,Z4550,Z244,Z244⟩,⟨Z1236,(R Z5974 u88 88),Z1236,Z1236⟩,⟨(R Z2188 u108 108),(R Z7518 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3202⟩,⟨⟨Z459,(R (R Z4850 u38 38) u102 102),Z459,Z459⟩,⟨Z1479,Z6415,Z1479,Z1479⟩,(R u49 Z2515 49),Z3392⟩,⟨⟨Z716,(R (R Z5139 u38 38) u102 102),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6805 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2777 u38 38),Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4128 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1083 18),(R (R Z5619 u38 38) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2107,(R Z7313 u88 88),Z2107,Z2107⟩,(R u63 Z3025 63)⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R u18 Z1302 18),Z6055,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2258 44),(R (R Z7564 u88 88) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3224⟩,⟨⟨Z512,(R (R (R Z4912 u38 38) u76 76) u102 102),Z512,Z512⟩,⟨Z1504,Z6539,Z1504,Z1504⟩,(R u113 Z2538 113),Z3458⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R Z6932 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2840 127),Z3729⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4266 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1142,Z5751,Z1142,Z1142⟩,⟨(R u44 Z2139 44),(R Z7392 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3093⟩,⟨⟨Z365,(R Z4752 u86 86),Z365,Z365⟩,⟨Z1390,Z6123,Z1390,Z1390⟩,⟨(R Z2345 u111 111),(R Z7766 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z621 15),(R Z4980 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z6615,Z1529,Z1529⟩,(R (R Z2593 u82 82) u116 116),Z3531⟩,⟨⟨(R u79 Z792 79),(R Z5372 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6980,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2883,Z3794⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1187 20),(R (R Z5809 u38 38) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2156,(R (R Z7498 u88 88) u116 116),Z2156,Z2156⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z404 u88 88),(R Z4796 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1410,Z6323,Z1410,Z1410⟩,(R u112 Z2390 112),(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z692,(R Z5054 u76 76),Z692,Z692⟩,⟨Z1606,(R Z6717 u88 88),Z1606,Z1606⟩,(R u49 Z2707 49),Z3633⟩,⟨⟨Z969,(R Z5415 u86 86),Z969,Z969⟩,⟨Z1977,(R Z7082 u88 88),Z1977,Z1977⟩,(R u113 Z2946 113),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1063,Z1063⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z7157,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3002⟩,⟨⟨Z261,(R (R Z4596 u38 38) u102 102),Z261,Z261⟩,⟨Z1274,Z5991,Z1274,Z1274⟩,⟨Z2229,(R Z7527 u88 88),Z2229,Z2229⟩,Z3210⟩,⟨⟨Z475,Z4857,Z475,Z475⟩,⟨Z1483,Z6470,Z1483,Z1483⟩,(R u113 Z2526 113),Z3397⟩,⟨⟨Z722,(R (R Z5157 u38 38) u102 102),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6818,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2790,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1087 18),(R (R Z5672 u38 38) u102 102),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z2112,(R Z7329 u116 116),Z2112,Z2112⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z328 79),Z4686,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1308 18),Z6075,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2295,Z7577,Z2295,Z2295⟩,Z3229⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R Z6559 u116 116),Z1509,Z1509⟩,(R u49 Z2543 49),Z3464⟩,⟨⟨(R u79 Z754 79),(R (R Z5329 u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z6944,Z1791,Z1791⟩,(R u127 Z2849 127),Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4292 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1168,(R (R Z5793 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2144,(R Z7400 u88 88),Z2144,Z2144⟩,(R Z3119 u116 116)⟩,⟨⟨Z374,(R (R Z4759 u38 38) u102 102),Z374,Z374⟩,⟨Z1395,Z6143,Z1395,Z1395⟩,Z2367,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6639,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u113 Z2633 113),Z3564⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z6999,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2906 u116 116),Z3811⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4412 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R (R Z5816 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2170,(R Z7502 u88 88),Z2170,Z2170⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),Z4802,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1414 20),(R Z6354 u88 88),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3297 127)⟩,⟨⟨Z703,(R (R (R Z5079 u38 38) u86 86) u102 102),Z703,Z703⟩,⟨Z1630,Z6736,Z1630,Z1630⟩,(R u113 Z2732 113),Z3641⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R (R Z5455 u38 38) u102 102),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2004,(R Z7088 u88 88),Z2004,Z2004⟩,(R u113 Z2955 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4068 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u112 Z2065 112),(R Z7171 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3012⟩,⟨⟨Z275,(R (R Z4604 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1286 u90 90),Z6015,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7545 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3215⟩,⟨⟨Z492,(R (R Z4873 u38 38) u102 102),Z492,Z492⟩,⟨Z1495,Z6499,Z1495,Z1495⟩,(R u113 Z2530 113),Z3432⟩,⟨⟨(R u15 Z732 15),(R (R Z5162 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6866 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R Z2803 u86 86) u102 102),Z3699⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4156 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5718 u38 38) u102 102),Z1091,Z1091⟩,⟨Z2121,(R Z7350 u116 116),Z2121,Z2121⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4735 u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z6095,Z1366,Z1366⟩,⟨Z2319,(R Z7649 u116 116),Z2319,Z2319⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z4950 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,Z6575,Z1513,Z1513⟩,(R u49 Z2547 49),Z3491⟩,⟨⟨(R u15 Z760 15),(R Z5349 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z6949 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2859,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4310 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R (R Z5799 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),Z7412,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z383,(R (R Z4785 u86 86) u90 90),Z383,Z383⟩,⟨(R u20 Z1399 20),(R Z6159 u116 116),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u112 Z2375 112),(R u63 Z3265 63)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6662 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2645 u116 116),Z3614⟩,⟨⟨Z917,(R Z5390 u86 86),Z917,Z917⟩,⟨Z1897,(R Z7054 u88 88),Z1897,Z1897⟩,(R (R Z2910 u88 88) u116 116),Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4436 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1195 20),Z5823,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2180,(R Z7506 u88 88),Z2180,Z2180⟩,Z3177⟩,⟨⟨(R u65 Z440 65),Z4810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6367 u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u112 (R (R Z2502 u108 108) u111 111) 112),Z3318⟩,⟨⟨Z707,(R (R Z5093 u38 38) u102 102),Z707,Z707⟩,⟨(R Z1653 u88 88),(R Z6779 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2743 113),Z3647⟩,⟨⟨(R u20 (R u18 Z982 18) 20),(R (R Z5478 u38 38) u102 102),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨Z2015,(R Z7093 u88 88),Z2015,Z2015⟩,Z2966,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z988 20),(R Z5519 u90 90),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z2028 u111 111),Z7107,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2986⟩,⟨⟨(R u65 Z237 65),(R (R Z4518 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1200 20),Z5831,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2185 u108 108),(R Z7512 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3199⟩,⟨⟨(R u65 Z450 65),(R Z4819 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,(R Z6399 u88 88),Z1464,Z1464⟩,(R u49 Z2510 49),Z3375⟩,⟨⟨Z713,(R (R Z5118 u38 38) u102 102),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6799 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2768,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4100 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R (R Z5599 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2084,(R Z7308 u88 88),Z2084,Z2084⟩,(R Z3017 u90 90)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4620 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u18 Z1297 18),Z6031,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2245 44),(R Z7556 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3221⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4901,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1501,(R Z6523 u116 116),Z1501,Z1501⟩,(R u113 Z2535 113),Z3454⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1754 100),(R Z6918 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u63 Z2815 63),Z3725⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4260 u86 86) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,(R (R Z5724 u38 38) u102 102),Z1100,Z1100⟩,⟨Z2136,(R Z7380 u116 116),Z2136,Z2136⟩,(R u44 Z3085 44)⟩,⟨⟨Z353,(R Z4744 u76 76),Z353,Z353⟩,⟨Z1376,Z6118,Z1376,Z1376⟩,⟨(R Z2342 u111 111),Z7722,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u44 Z583 44),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1518,Z6595,Z1518,Z1518⟩,(R u113 Z2572 113),Z3517⟩,⟨⟨(R u79 Z786 79),(R Z5366 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1851 100),(R (R Z6956 u88 88) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2875,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4372 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R (R Z5805 u38 38) u102 102),Z1184,Z1184⟩,⟨Z2153,(R Z7490 u88 88),Z2153,Z2153⟩,(R u63 Z3136 63)⟩,⟨⟨Z401,(R Z4792 u86 86),Z401,Z401⟩,⟨Z1406,Z6290,Z1406,Z1406⟩,Z2384,(R u63 Z3273 63)⟩,⟨⟨Z689,(R Z5029 u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6703 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2700,Z3619⟩,⟨⟨(R Z965 u84 84),(R Z5400 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1920 u102 102),(R Z7068 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2932 49),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5536 u90 90),Z1025,Z1025⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z7131,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,Z2992⟩,⟨⟨Z247,(R (R Z4590 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1259 u17 17),(R Z5975 u88 88),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2189,(R (R Z7519 u88 88) u116 116),Z2189,Z2189⟩,Z3203⟩,⟨⟨Z460,Z4852,Z460,Z460⟩,⟨Z1480,Z6423,Z1480,Z1480⟩,(R u49 Z2518 49),Z3393⟩,⟨⟨Z717,Z5142,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6806,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2778 u38 38),Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4134 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z5650,Z1084,Z1084⟩,⟨Z2108,(R Z7314 u88 88),Z2108,Z2108⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z308 15),Z4656,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1303 18),Z6063,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7565 u88 88) u116 116),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3226⟩,⟨⟨(R u15 Z518 15),(R Z4918 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1505,Z6543,Z1505,Z1505⟩,(R u113 Z2539 113),Z3460⟩,⟨⟨(R u79 Z748 79),(R Z5324 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z6934,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2841 127),Z3730⟩⟩,⟨⟨⟨Z88,(R Z4270 u86 86),Z88,Z88⟩,⟨Z1153,(R (R Z5789 u38 38) u102 102),Z1153,Z1153⟩,⟨(R u44 Z2140 44),(R Z7395 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3101⟩,⟨⟨Z366,Z4753,Z366,Z366⟩,⟨Z1392,Z6131,Z1392,Z1392⟩,⟨(R Z2347 u111 111),(R Z7841 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z6619 u116 116),Z1530,Z1530⟩,Z2594,Z3536⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6981,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,Z2884,Z3797⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1188 20),(R (R Z5810 u38 38) u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2167,(R Z7499 u88 88),Z2167,Z2167⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z405 u88 88),(R Z4797 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u20 Z1411 20),(R Z6339 u116 116),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R Z2399 u102 102),(R u127 Z3294 127)⟩,⟨⟨Z694,(R (R Z5074 u86 86) u90 90),Z694,Z694⟩,⟨Z1627,(R Z6728 u116 116),Z1627,Z1627⟩,(R u49 Z2719 49),Z3635⟩,⟨⟨(R u20 (R u18 Z971 18) 20),(R Z5416 u86 86),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z1993,(R Z7083 u88 88),Z1993,Z1993⟩,(R u113 Z2947 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1064,Z1064⟩,⟨(R u112 (R u100 Z2061 100) 112),Z7159,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,Z3003⟩,⟨⟨Z268,(R (R Z4598 u38 38) u102 102),Z268,Z268⟩,⟨(R Z1282 u90 90),Z5995,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,(R (R Z7528 u88 88) u116 116),Z2230,Z2230⟩,Z3212⟩,⟨⟨Z478,(R (R Z4869 u38 38) u102 102),Z478,Z478⟩,⟨Z1490,(R Z6482 u116 116),Z1490,Z1490⟩,(R u113 Z2527 113),Z3399⟩,⟨⟨Z723,(R (R Z5158 u38 38) u102 102),Z723,Z723⟩,⟨Z1712,(R Z6826 u116 116),Z1712,Z1712⟩,(R Z2800 u102 102),Z3694⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4146,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1088 18),(R (R Z5674 u38 38) u102 102),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2113,Z7331,Z2113,Z2113⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z331 79),Z4688,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1311,Z6079,Z1311,Z1311⟩,⟨Z2300,Z7587,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4944 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6563,Z1510,Z1510⟩,(R u49 Z2544 49),Z3465⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u100 Z1796 100),(R Z6946 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2850 127),Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4294 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,(R (R Z5794 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2145,(R Z7404 u88 88),Z2145,Z2145⟩,(R Z3120 u108 108)⟩,⟨⟨Z377,Z4761,Z377,Z377⟩,⟨(R u20 Z1396 20),Z6147,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R Z2369 u38 38) u48 48),(R u127 Z3259 127)⟩,⟨⟨(R u79 Z647 79),(R Z5010 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u90 90),(R Z6643 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 Z2634 113),Z3572⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z7020,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2907 u88 88) u116 116),Z3813⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4418 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,Z5817,Z1192,Z1192⟩,⟨Z2171,(R Z7503 u88 88),Z2171,Z2171⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4804 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z6355 u88 88),Z1427,Z1427⟩,(R u112 Z2494 112),(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z704,(R Z5081 u86 86),Z704,Z704⟩,⟨Z1631,(R Z6745 u116 116),Z1631,Z1631⟩,(R u113 Z2733 113),Z3642⟩,⟨⟨(R u20 Z977 20),Z5458,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2006,(R Z7089 u88 88),Z2006,Z2006⟩,(R u113 Z2956 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z7293 u88 88),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,(R Z3013 u90 90)⟩,⟨⟨Z284,(R (R Z4610 u38 38) u102 102),Z284,Z284⟩,⟨Z1287,(R Z6018 u116 116),Z1287,Z1287⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7548 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3216⟩,⟨⟨Z503,(R (R Z4874 u38 38) u102 102),Z503,Z503⟩,⟨Z1496,Z6503,Z1496,Z1496⟩,(R u113 Z2531 113),Z3433⟩,⟨⟨(R u15 Z734 15),(R (R Z5163 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R Z6881 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2804 u86 86) u102 102),Z3701⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4168,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1093 18),(R (R Z5719 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2125,Z7356,Z2125,Z2125⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z341 79),(R Z4736 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z6106,Z1369,Z1369⟩,⟨Z2326,(R Z7670 u116 116),Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1514,Z6579,Z1514,Z1514⟩,(R u49 (R u18 Z2548 18) 49),Z3493⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R Z6951 u88 88),Z1808,Z1808⟩,Z2865,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4314 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R (R Z5800 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2149 44),(R Z7441 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3124⟩,⟨⟨Z390,(R Z4786 u86 86),Z390,Z390⟩,⟨Z1400,Z6163,Z1400,Z1400⟩,(R u112 Z2377 112),(R u63 Z3266 63)⟩,⟨⟨Z669,(R (R (R Z5024 u38 38) u76 76) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6663 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2652,Z3615⟩,⟨⟨(R u20 Z922 20),(R Z5391 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1911,Z7058,Z1911,Z1911⟩,(R (R Z2911 u88 88) u116 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1196,Z5825,Z1196,Z1196⟩,⟨Z2181,(R Z7508 u88 88),Z2181,Z2181⟩,Z3194⟩,⟨⟨(R u65 Z441 65),Z4811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6374 u88 88),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u112 (R (R Z2503 u108 108) u111 111) 112),Z3320⟩,⟨⟨Z708,(R Z5104 u90 90),Z708,Z708⟩,⟨(R Z1654 u88 88),Z6791,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨(R u20 (R u18 Z983 18) 20),Z5496,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨Z2016,(R Z7094 u88 88),Z2016,Z2016⟩,Z2977,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20090 ok20090)
