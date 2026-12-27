import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32432 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 120960775323736) (lf 90117)) (node (lf 100617059360903) (lf 16912449603) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137682628) (lf 105561170018368) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846250155) (lf 8117477194329896861704) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3309929) (lf 1098999263142838332) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 105562780467216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 105012487356424) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 115458653700116) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 85769960718364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 909820589593149482) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 1098976173398310948) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121506572230805) (lf 1008913530592428078) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 11543412780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 990906273606893648) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 936842186350624810) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3260747) (lf 936846584397135922) (lf 1597579)) (node (lf 57728185999397) (lf 119859854393428) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 15033172052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 11408850956) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3277173) (lf 9003074065242245660740) (lf 1171471)) (node (lf 102816619585683) (lf 963849490866536464) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 1044909887320743944) (lf 135804250415303) (lf 135804250415303)) (node (lf 16913441010) (lf 8560117993903508357140) (lf 16913441010) (lf 16913441010))) (node (node (lf 10134659209) (lf 1008913529384468508) (lf 10134659209) (lf 10134659209)) (node (lf 12416639145) (lf 100066832859176) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 14093639762) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1044942872669356068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 107214598504502) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1135001672419835948) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 1062977062656868447) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 111063023042616) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 7748515317645549535288) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 119857707155546) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132506252353743) (lf 16107110512) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 101159096745996) (lf 16175194287) (lf 16175194287))) (node (node (lf 44532435656717) (lf 3359103) (lf 9002983999846767853648) (lf 44532435656717)) (node (lf 3422855189) (lf 756690504942682140) (lf 3422855189) (lf 3422855189)) (node (lf 1549304248956297302) (lf 127550328922124) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440295513) (lf 8707836061681529323540) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 828750302433935496) (lf 981891932425502760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 11275272232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 1044936275599810616) (lf 123709890961617) (lf 123709890961617)) (node (lf 115457138689183988937637950) (lf 765703200144965670) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1008913531397734458) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 123157516910646) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 828737101985251336) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 16375513148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 9003002001051137835064) (lf 13356032135)) (node (lf 33538124898317) (lf 702640712344371216) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089988771729391762) (lf 1135020364117508174) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192074449) (lf 1044953867785797644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570453523) (lf 10939924496) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 1564708) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 13153894436) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 981879287706239020) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 819749698234925100) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 936857586962661446) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 9002839861568947552294) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 7896134307331279798330) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582760) (lf 101164197019656) (lf 131957033582760) (lf 131957033582760)) (node (lf 3424565) (lf 134153707094086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 127558113624156) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 981897979403911246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806795) (lf 8855446067257749012544) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930605) (lf 9932275724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3244397) (lf 9002902928456405270596) (lf 11476885643)) (node (lf 131403384971431) (lf 9298023783451228373008) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 74773166325768) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 129752305074196) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 864780749122306076) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 6862963506918730334248) (lf 4362543159) (lf 4362543159)) (node (lf 12839492372788973043740) (lf 12348809272) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 972878680487821348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 12215148598) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272032) (lf 131952938975276) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852630117) (lf 972892974609006674) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 9003001993354556440618) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3490127) (lf 1044932977064640562) (lf 1089541)) (node (lf 101716168335497) (lf 13087211604) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 12348489740) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 3449251) (lf 9002956972751445442630) (lf 9731956875)) (node (lf 837769598262853778) (lf 1134986279256752144) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 105014769303564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 1044916484390223892) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 1135014318951071772) (lf 14563860617) (lf 14563860617)) (node (lf 33539064487979) (lf 102265856147496) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 14765514844) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 1044949469739221028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 878307492936286266) (lf 1564833) (lf 1564833)) (node (lf 1459212463387459588) (lf 11677630510) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274535) (lf 828737101985054728) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 127555697705016) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 9002902921859335503928) (lf 2617319431)) (node (lf 102815948431499) (lf 1080987068958376032) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174948497) (lf 981897974504915022) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 1098979471933243404) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 9002984000946279481426) (lf 10035389081661512712200)) (node (lf 4094107669) (lf 774704903452196892) (lf 4094107669) (lf 4094107669)) (node (lf 51133398278219) (lf 9932890132) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 801731996492808228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 972878685320429704) (lf 92369916461096) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311931) (lf 1134999473396285480) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709622460577) (lf 118753631862844) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105567) (lf 108862791794726) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 107214866939962) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 100063611879478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 909801896485879816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 115461874925636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188959098322862084) (lf 3375457) (lf 945863679390810172) (lf 1188959098322862084)) (node (lf 59927477723173) (lf 92368640737296) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972369477) (lf 131949449314388) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419314385) (lf 801722100888141844) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161191059) (lf 107212048072720) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 108858027065380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 14093533220) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1080958479508570156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 8043618180232095678508) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 9002893904764476096550) (lf 8658034753) (lf 8658034753))) (node (node (lf 3020234789) (lf 1335380) (lf 3020234789) (lf 3020234789)) (node (lf 15906513099) (lf 9298140900131284402234) (lf 15906513099) (lf 15906513099)) (node (lf 7315742795) (lf 114358336749576) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 129755928952906) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 134155988795496) (lf 1335429)) (node (lf 1384489) (lf 1080977171206242382) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 117661569302606) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590572) (lf 4026826764) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 3285391) (lf 9002947964452679057476) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 119856431841296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 9127583752) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560090972305744085012) (lf 2007157) (lf 2007157))) (node (node (lf 1237127) (lf 927831143905607708) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 774711500521963560) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 13154115652) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1098979471933243428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 107214598209590) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 1008900880974118956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 1098993765584617535) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 114361155321906) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 9003056040948131495986) (lf 4630585349)) (node (lf 101166412513416) (lf 1008923977362178134) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192721) (lf 138552827412566) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167084) (lf 13556596748) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 3187075) (lf 9002947967751213940810) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9298140877041540218896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 6375833612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 8117450179329202356244) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563942549) (lf 878301994170105896) (lf 14563942549) (lf 14563942549)) (node (lf 94905178124558541550665754) (lf 864783495485456424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 15839256684) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 1062964968028782628) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 927848738104918074) (lf 1826971) (lf 1826971)) (node (lf 15369543813) (lf 138550143057966) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 1044909887320064008) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 13288128572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 7748569360841078079544) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 131952335061104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026200147) (lf 8043744299713359953998) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946281) (lf 945863679390810124) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936836693155233928) (lf 734172510832263184) (lf 9003074076237361938520) (lf 936836693155233928)) (node (lf 7852204053) (lf 783712102706954268) (lf 7852204053) (lf 7852204053)) (node (lf 67626072694859) (lf 909808494965243924) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1098969576328445988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107144219) (lf 837764099630121004) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 1134999473396580392) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005191840) (lf 909834883244310596) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 120957419880486) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 13087801408) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 8043645209526441345082) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044840) (lf 1098953083654012936) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 129755526299716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 1098987168514752572) (lf 9731907719)) (node (lf 1417386) (lf 6862963493724590800912) (lf 1417386) (lf 1417386)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837136) (lf 1098959680723779604) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 10469965852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 118753631862820) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 15838576676) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1135014320024813612) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 105564659515436) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 945866978798223434) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 114360618450986) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628540203047) (lf 14631329882) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771269) (lf 117660629778496) (lf 14832771269) (lf 14832771269)) (node (lf 7181262891) (lf 127552476479496) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 120960238452816) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 7674674294856513683506) (lf 1335431)) (node (lf 31338833174537) (lf 1135020368882270286) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 13825409102) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 127550328438796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 8117540277710028996676) (lf 9887652990688889487364)) (node (lf 1466419) (lf 138548129792016) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 936823495659749384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566549) (lf 7674674278363839266836) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 774711502937882664) (lf 8120639529) (lf 8120639529)) (node (lf 15101304989) (lf 13556768842) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 120952453562404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 1008906383028650038) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9298140892434703007788) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1098997064119550015) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 129754318340146) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 990893079265771576) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271053890756624) (lf 138553095848026) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7449731119) (lf 15570108428) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3416479) (lf 9002983996548232970314) (lf 13892968591)) (node (lf 7852204083) (lf 6346436651858344083484) (lf 7852204083) (lf 7852204083)) (node (lf 66526963769431) (lf 114355585286156) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 7969939277134040809492) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458889) (lf 11275624488) (lf 12416458889) (lf 12416458889)) (node (lf 855786745484361882) (lf 117659019165736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106389051217826615441096736) (lf 860288695843356722) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007735) (lf 1062977062656868388) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 864791192066850870) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 747672307484622856) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 14496235580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 9002956965054864048184) (lf 11208351879)) (node (lf 1417261) (lf 138549404860536) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323209296) (lf 1098992666072973324) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 114359947894920) (lf 878301992559493136) (lf 114359947894920) (lf 114359947894920)) (node (lf 7852040213) (lf 102265050841116) (lf 7852040213) (lf 7852040213)) (node (lf 138003542139091) (lf 972858889748545556) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 972870983906312228) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 13087637548) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 783720901215895596) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 990899676537126980) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 801731997163995174) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15101075617) (lf 1008911880586788928) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 12482936890) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582820) (lf 8560036922513145774088) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359023) (lf 118760544075846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342585993) (lf 3228003) (lf 990910671452045372) (lf 11342585993)) (node (lf 1933485) (lf 8264916043329066860560) (lf 1933485) (lf 1933485)) (node (lf 51133264076869) (lf 9298240000213807661152) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 9932603412) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946329107) (lf 756694358065217564) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 8043708243428550230044) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 129749620613156) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 882803388063301668) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 927848737299611694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8855301941074556616748) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1062960569982378058) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 129753781469226) (lf 17248952513) (lf 17248952513))) (node (node (lf 100617059377319) (lf 15033983072) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298791108) (lf 12885884992) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726059) (lf 828737102253850632) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 118761349382226) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 127557845188696) (lf 90119)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137731780) (lf 1135012667535818816) (lf 129757137731780) (lf 129757137731780)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3342697) (lf 1099005860212703292) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 864770298930003984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610133) (lf 74773166129160) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 118757188632596) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1134992876326518812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 936853737262678058) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 101159096746020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 1080971124630487086) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 117659287601196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 1044949469739343952) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 972870983906459690) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3342667) (lf 945853783786094642) (lf 1335443)) (node (lf 57727112224777) (lf 123158389325908) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 16107044948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 93462515236876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154255887) (lf 3252619) (lf 9002947965552190685254) (lf 3154255887)) (node (lf 133603213631667) (lf 981863889644453904) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 1062924286098661384) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443654372) (lf 9002839851673342902292) (lf 16443654372) (lf 16443654372))) (node (node (lf 12416376981) (lf 1080971123422527516) (lf 12416376981) (lf 12416376981)) (node (lf 12953526441) (lf 819747496795750440) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 14497079384) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 1062957271447273508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 666607512983797768) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 114361557975096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 7969876246530466807864) (lf 13221666949)) (node (lf 102816082665643) (lf 1135026963804553306) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178595473) (lf 138554572243056) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 882806686598234124) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 8560280156475442823248) (lf 10035172900632860393480)) (node (lf 7852154917) (lf 756690507358601244) (lf 7852154917) (lf 7852154917)) (node (lf 15101272279) (lf 129749620613132) (lf 15101272279) (lf 15101272279)) (node (lf 66528440295481) (lf 9002983966861419020308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972865490509791368) (lf 1008898686447255592) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362575931) (lf 138549740404776) (lf 4362575931) (lf 4362575931)) (node (lf 123709890961569) (lf 1098983324787834936) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105595) (lf 101166210285606) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1080966176089964602) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 131953610063926) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 74770817515528) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 6346436645261274316816) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 981902372551442516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303419347177) (lf 1098997064119549964) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9298023790048298139676) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 778276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 13288128548) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 981891932693938220) (lf 12550627467) (lf 12550627467)) (node (lf 4094009373) (lf 7084387488397454164012) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 936857580520210502) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 882796790993616934) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 102262635135034) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033566376) (lf 9127297032) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359031) (lf 114362765934666) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 129757136912476) (lf 1106053)) (node (lf 8486285992611741450374) (lf 981897981551394894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 9298167925027583557696) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408036) (lf 294924) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3260781) (lf 8117477227315245695044) (lf 13624369291)) (node (lf 131403384971407) (lf 113259361976336) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 860280996443275272) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 134150351650836) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175943) (lf 878307490923020316) (lf 3691175943) (lf 3691175943)) (node (lf 3825655849) (lf 7084324435803647606824) (lf 3825655849) (lf 3825655849)) (node (lf 15101305051) (lf 1564732) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 990893079265738788) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120957017759898) (lf 13087719478) (lf 120957017759898) (lf 120957017759898)) (node (lf 140750441922744) (lf 11543707692) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 990907373118521426) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 101167015591986) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3178833) (lf 1098976173398392882) (lf 872488965)) (node (lf 128105521160359) (lf 138551552344148) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 123159664394326) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 491532) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3473785) (lf 9002983994349209714758) (lf 9731956871)) (node (lf 1089973376620322978) (lf 8265105194513416765456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 93464864047116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1098959680723976212) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139159) (lf 774711505823563816) (lf 14564139159) (lf 14564139159)) (node (lf 32439015923739) (lf 105564391079976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 14764728412) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 1062963868517138468) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 12483584058) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 117659421818926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 882780298318807048) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 129754720993336) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 7969903268128231079992) (lf 4764803079)) (node (lf 129204227498123) (lf 123158389522528) (lf 129204227498123) (lf 129204227498123)) (node (lf 132506252353681) (lf 1008919572671791182) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040714415) (lf 114354578489356) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059465) (lf 1597475) (lf 9003002015344788996178) (lf 114908697059465)) (node (lf 7852236857) (lf 8043555121041219354652) (lf 7852236857) (lf 7852236857)) (node (lf 67626206978131) (lf 81370236289044) (lf 67626206978131) (lf 67626206978131)) (node (lf 66527500640313) (lf 828753594659684388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878685320413320) (lf 1135014319756378152) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4094124077) (lf 8855446054063609479208) (lf 4094124077) (lf 4094124077)) (node (lf 141302345375905) (lf 120952655151164) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105535) (lf 111061815083046) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 1135009371618508858) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1135007169977974838) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 936823494652755976) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424553) (lf 118760409858116) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 972885277557686332) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 756683907872915472) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610195) (lf 138546787582036) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445818464107210014928) (lf 882786895388770324) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 963859940119330832) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 119857237147676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 14496235556) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 94568939716652) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 8264979109117012951084) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1098987168514752575) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 9003056034351061729318) (lf 8657969249) (lf 8657969249))) (node (node (lf 88255274378863047984037892) (lf 1597524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 9298167921729048674362) (lf 14832722117) (lf 14832722117)) (node (lf 7315742763) (lf 115457848393736) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 134153975529546) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 134156257230956) (lf 1597573)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 119860592590926) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358828) (lf 107756703219724) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559941) (lf 3375473) (lf 7969939303522319876164) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 123154966773776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 105012487749640) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 9002812830075578630164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1499287) (lf 927848736091652124) (lf 1499287) (lf 1499287)) (node (lf 66524279136297) (lf 7895981175048344272936) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 13289119814) (lf 14832853149) (lf 14832853149)) (node (lf 114852565098911132447113276) (lf 107756703416356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270359) (lf 963877534855512118) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 94566053740588) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 990910671653404760) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 118759201898546) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 882806686598266936) (lf 1409392645)) (node (lf 127555698237606) (lf 1080981569252753494) (lf 127555698237606) (lf 127555698237606)) (node (lf 1513271053890756686) (lf 123159932829786) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 13959299084) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3219847) (lf 8117513259410799607882) (lf 13892706443)) (node (lf 4094107699) (lf 1008885489422041104) (lf 4094107699) (lf 4094107699)) (node (lf 1777753) (lf 107758515421196) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 9002893894868871446548) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416360585) (lf 837761900606865448) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550600218) (lf 9298023796645367906344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 15838576735) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 1062968266563715108) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 102265520816186) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 95665565368366) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 666607514057605128) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 13556596796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 9002947957855609290808) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 131954482544752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 8265105228598277226574) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 972885277557686284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358941237384) (lf 756694357259911184) (lf 9003056064037875679324) (lf 114358941237384)) (node (lf 4093943829) (lf 100066027552796) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 936853735786283028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643491687329514818043960) (lf 11408850980) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 878304193461829676) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 7084333445201925619756) (lf 68723570860077) (lf 68723570860077)) (node (lf 9445746397716005126304) (lf 936856481008582724) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2023615) (lf 127554489745446) (lf 2023615) (lf 2023615))) (node (node (lf 1843361) (lf 927848738507571264) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 8265006138411358617658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860028456) (lf 91268592222216) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375405) (lf 134153572876356) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 972888576092618812) (lf 11342520455)) (node (lf 15839109290) (lf 7084324422609508073488) (lf 15839109290) (lf 15839109290)) (node (lf 64327135158341) (lf 9298167937122211463254) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 91269397528596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 138548935098396) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 120952655151140) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 16375513124) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 878301994572759086) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 864785692092792876) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 972888576562495562) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 118758665027626) (lf 17249050849) (lf 17249050849))) (node (node (lf 88858040197222780681601030) (lf 15033172003) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513093) (lf 119859653066816) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 127557308317776) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 8560118010396182773810) (lf 1597575)) (node (lf 57728185999399) (lf 117653516222499) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 138552290541646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484331) (lf 134148203511820) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 9002983993249698086980) (lf 9887652997286160605194)) (node (lf 3959873587) (lf 927820693713305616) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 945830694914506760) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 7748461254658811691028) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 9297933724652820332584) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 13959299135) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 127550328635428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778267) (lf 1008913531129298998) (lf 778267) (lf 778267)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1044956066809110620) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 134152364916786) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 1044936275599523896) (lf 4630683653)) (node (lf 127555698237576) (lf 1008926176385433690) (lf 127555698237576) (lf 127555698237576)) (node (lf 15101206735) (lf 131956428636256) (lf 15101206735) (lf 15101206735)) (node (lf 16175194347) (lf 15838576652) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 9003002010946742485066) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 6715371533333206204444) (lf 4094058533) (lf 4094058533)) (node (lf 66526963769429) (lf 115455096930316) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942537) (lf 13087604776) (lf 14563942537) (lf 14563942537)) (node (lf 1126004372998078634) (lf 119858042454056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537184) (lf 882803389875388466) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 1099005860212703268) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 981886984287633466) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 765686706262540296) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 14764703804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 8117540271112959230008) (lf 13355835527)) (node (lf 33538124898341) (lf 138551552344184) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 1008919574282502222) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132188991568) (lf 972892974139195404) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966112292) (lf 8264979100320919928860) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 121510733439131) (lf 990873288258060308) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 11945787428) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 94568939421740) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 7084369473998944649260) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 1044942872669577284) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 9002812839971183280166) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 117660227125306) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 9002758780282980319240) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 120959567364166) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756683911430455428) (lf 3260771) (lf 1044953867785797692) (lf 756683911430455428)) (node (lf 1433647) (lf 774698308798349328) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 1135030259722158176) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 107762072190996) (lf 7718199347) (lf 7718199347))) (node (node (lf 5704425491) (lf 878294296783290396) (lf 5704425491) (lf 5704425491)) (node (lf 135801968418983) (lf 8265069172313467502620) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 12819152934) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 936846584397053988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 107214061338670) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 864785694508711980) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 945870283775557712) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 134151828045866) (lf 17248821441) (lf 17248821441))) (node (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239354052) (lf 138551351017536) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 120960372670546) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 129756868477016) (lf 155655)) (node (lf 127005875298439) (lf 113262784577614) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 9003056017858387312648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3178861) (lf 7969885260326791331908) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 8265006115321614434320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 666607518017028104) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 120956211920916) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 837759151358033948) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 12819251250) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366077) (lf 882806686598234148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971467575444) (lf 837769597188259894) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705568800) (lf 119858310889516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1062963868517261392) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 1098971775351881770) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3359055) (lf 972875381952970802) (lf 1597587)) (node (lf 57728185999369) (lf 131948912214051) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 983124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 972870983906312204) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3375481) (lf 7969939304621831503942) (lf 5301739535)) (node (lf 133602945163411) (lf 1008885487811330064) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 81370235961356) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908754148) (lf 882786895388966932) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14563860629) (lf 107212853674012) (lf 14563860629) (lf 14563860629)) (node (lf 105565532897448) (lf 8264961092519480180776) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 14496292952) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 1098986069003108388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 864786791604420654) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 74769206706184) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 118759604551736) (lf 3490065) (lf 3490065)))) (node (node (node (lf 107762072748165) (lf 3408215) (lf 9002893914660080746552) (lf 107762072748165)) (node (lf 96218878664843) (lf 1135026965952036954) (lf 96218878664843) (lf 96218878664843)) (node (lf 16175079633) (lf 16912449656) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 972878680487821324) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 3408255) (lf 9003074071839315427408) (lf 10035389081661512728588)) (node (lf 7852154901) (lf 9297915703657241051164) (lf 7852154901) (lf 7852154901)) (node (lf 15034163414) (lf 81370236092436) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077785) (lf 9003001981259928535060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972878685320429716) (lf 1008913530189774888) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738222026797) (lf 981877083783987240) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 107758515421244) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105591) (lf 11140562982) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1080971125435793466) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 12214796342) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 882780298319003656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 111063828348996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3342685) (lf 9003056044246666379320) (lf 1122313)) (node (lf 59926403964941) (lf 6715371526736136437776) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 1008923970718318676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507057856721) (lf 1099005860212703244) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 113260167282716) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 105015708942372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 13556596772) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698111115) (lf 1008900885470511148) (lf 14698111115) (lf 14698111115)) (node (lf 8389107757) (lf 102266124582956) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1044926379994873894) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 1135009369000935482) (lf 14027415749) (lf 14027415749)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 118760812511306) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 134155183489116) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1008919577168183374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1135012667536113728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144620) (lf 97859890610188) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3309933) (lf 9002920942854914785348) (lf 13624500363)) (node (lf 131403384938639) (lf 9664364560) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 9127321608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 801722101559345172) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 94569274638376) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 778300) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 1044936275599491108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120956816408724) (lf 927841589735833654) (lf 120956816408724) (lf 120956816408724)) (node (lf 1153027620231119008) (lf 138550008840236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 1044950569250971730) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 11945869362) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 9002983983354093436978) (lf 1409359877)) (node (lf 128104447402121) (lf 981902377450422358) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 131955757547606) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676909) (lf 13153894412) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745239183) (lf 3506553) (lf 9003002008747719229510) (lf 11745239183)) (node (lf 1089971177395601554) (lf 963849493148254224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 1564684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 7748515297854340235284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 878296496611885096) (lf 10805747849) (lf 10805747849)) (node (lf 67623924949035) (lf 864783493069537320) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 15570821224) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 1098992666072973348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 13087752250) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 123156980039726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 891787497707765768) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 134152767569976) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 8560199078488010473528) (lf 2617434119)) (node (lf 102816082649227) (lf 1135030262339436640) (lf 102816082649227) (lf 102816082649227)) (node (lf 1080987069898670224) (lf 1080977167783460942) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 118753161871372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 117660831105059) (lf 8560280160873489334360) (lf 114909770817673)) (node (lf 3825508373) (lf 8264916049926136627228) (lf 3825508373) (lf 3825508373)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 91263491948580) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1008898683561574440) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005191888) (lf 891820491177246788) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2056439) (lf 114360350015526) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 1135014320964337722) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 105565599039546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282160193960349040680) (lf 990866690986508296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 120959433146436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292462395396) (lf 3440993) (lf 990899676335603772) (lf 1188972292462395396)) (node (lf 59927477723149) (lf 756683910288834576) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 8265123247394833252438) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 936830091722522644) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 114355585286180) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 14764703780) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 107213927415852) (lf 51129237069837) (lf 51129237069837)) (node (lf 516155) (lf 837764096744439852) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 936859785985917002) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 101166478721066) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 113262583201856) (lf 15906463941) (lf 15906463941)) (node (lf 7449960523) (lf 118756383326216) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 115462680232016) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 828760191998033970) (lf 1138823)) (node (lf 22542605918217) (lf 113262784872526) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 123159127523406) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 114354578292748) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3441009) (lf 8117513256112264724548) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 131951059927056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 891787499385962504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 828743699323617300) (lf 8389599349) (lf 8389599349))) (node (node (lf 1761431) (lf 89620667334684) (lf 1761431) (lf 1761431)) (node (lf 4362543145) (lf 8264916056523206393896) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 13288333382) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792886373586534460) (lf 114354578489380) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778273) (lf 981884785264377910) (lf 778273) (lf 778273)) (node (lf 565315) (lf 1135001672419541036) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1044953867785855064) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 120958225186866) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 936849882932019256) (lf 2483134469)) (node (lf 127554691580040) (lf 1080981571400237142) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513262256791076880) (lf 131956025983066) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211023) (lf 14496235532) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3375485) (lf 9002956974950468698186) (lf 11745222791)) (node (lf 3825623077) (lf 9298167898639304491024) (lf 3825623077) (lf 3825623077)) (node (lf 53332287348821) (lf 108858027065356) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 7969903248337021779988) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563844233) (lf 878304193193394216) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 113260972589096) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 16376127604) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056879) (lf 1098997064119549988) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 107214866645050) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 13959299132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 7969939296925250109496) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 1135039058432458864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 963883578008715342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 1098986069003108364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114359947894926) (lf 774708755769425936) (lf 9003074078436385194076) (lf 114359947894926)) (node (lf 7852236837) (lf 819740899725983772) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357895706) (lf 936830092729516052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 93462515236900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 864785697394393132) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397715736690848) (lf 945863680263340100) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1958111) (lf 129753513033766) (lf 1958111) (lf 1958111))) (node (node (lf 12953329809) (lf 107215269298240) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 864793391090106426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404841) (lf 6789149491433807593480) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391789) (lf 111063962566726) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 972892974139195452) (lf 9731907717)) (node (lf 15839109290) (lf 94567664025616) (lf 15839109290) (lf 15839109290)) (node (lf 46734814781461) (lf 1008926171352268890) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597586640) (lf 97866467393556) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 927827290783072284) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 127556167467044) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 828760191729549348) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 11678277678) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 8043645201829859950636) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 120957688315946) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611409) (lf 123158187999296) (lf 15906611409) (lf 15906611409)) (node (lf 16846266603) (lf 134149546344456) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 129756331606096) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 8707691962986127622194) (lf 1204363)) (node (lf 57727112241161) (lf 117658683621460) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 14362001492) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726061) (lf 11140382732) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 9003002007648207601732) (lf 9887652997285959254020)) (node (lf 3691405331) (lf 8265069165716397735952) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415315) (lf 972852292678778888) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754148) (lf 7969822183543728963604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642887) (lf 981874339434151964) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719529) (lf 95668786282536) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 13960208464) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 134148203708452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 1080963977066709046) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 9298167914032467279916) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1062970465587028060) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 12348522552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 1098979471933276216) (lf 4630814725)) (node (lf 1400875) (lf 1080983768276009050) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 15033368672) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 16375513100) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3506557) (lf 9003074068540780544074) (lf 1187857)) (node (lf 4094058517) (lf 7084306414808068325404) (lf 4094058517) (lf 4094058517)) (node (lf 12691900407449987498068) (lf 118753631862796) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139169) (lf 92369916166184) (lf 14564139169) (lf 14564139169)) (node (lf 1126004372998078618) (lf 123156577386536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095471648) (lf 909828286174543928) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 1099008059235991588) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 981891933633462330) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 113261912113206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9127100424) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 15570108476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 9002983986652628320312) (lf 11208417415)) (node (lf 24741897609229) (lf 7084252365015470014480) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507192107241) (lf 990907372917112844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 878304191582781456) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950966112276) (lf 105563585773596) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 138003407855819) (lf 1044916484390510612) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 12348489764) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 107213927120940) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 100067101294636) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 1062957271447494724) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 828753594928267302) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 12483231802) (lf 15772377291) (lf 15772377291)) (node (lf 1080992019110461608) (lf 93467615510536) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277107) (lf 127556637229126) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3178857) (lf 1062968266563715132) (lf 1138699)) (node (lf 25841409253391) (lf 9297933711458680799248) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076821) (lf 127556167467103) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 108861583835156) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 774708756574732316) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 1008892084881096732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 12819185706) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 972875381952888868) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 963877534318641198) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 9298023798844391161900) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 945870277333106768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563658807279808) (lf 801734196187250730) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 100616656707719) (lf 1597560) (lf 100616656707719) (lf 100616656707719)) (node (lf 129756332376260) (lf 1008911876090396736) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040943787) (lf 1044909887320457224) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 127557442535506) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 134154915053656) (lf 155659)) (node (lf 6715398561535624495238) (lf 963883583041880142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 9298140903429819285568) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 81366276538380) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3195245) (lf 8117459212916736180292) (lf 13624270987)) (node (lf 96218744414351) (lf 8855301925681393827856) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 105012487553032) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 127553281785876) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 878304192388087836) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 6715389554328785485864) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 12819300408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 936849882931986468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990879889489084564) (lf 878304194132918326) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 123156845821996) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258149) (lf 1098992666072973375) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 8117540263416377835562) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 990889780730888242) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 131954482479188) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092016033906830) (lf 16912449620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 11945787404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3424633) (lf 8117513257211776352326) (lf 5301985295)) (node (lf 133603213598867) (lf 79172890951696) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 6375637004) (lf 135804116066455) (lf 135804116066455)) (node (lf 16913440996) (lf 972858889278554132) (lf 16913440996) (lf 16913440996))) (node (node (lf 12416376969) (lf 1134996726765027356) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 819747499211669544) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 14967046232) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 1062958370958917668) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319055) (lf 864793393975787578) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139394) (lf 113261375242286) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274567) (lf 9126903816) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 120958627840056) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8560181064089500958776) (lf 1105927)) (node (lf 129204361732267) (lf 1080987066810892384) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206673) (lf 963883575726997582) (lf 15101206673) (lf 15101206673)) (node (lf 16040911055) (lf 1044936275599491084) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 8117540285406610391122) (lf 10035389081661512728584)) (node (lf 4094107685) (lf 94568469331996) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 12819005460) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 11140382756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878684649324680) (lf 1080971124227833896) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738222026781) (lf 92367030485032) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345441489) (lf 111057050353724) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105583) (lf 107763280150566) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 102265521111098) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 138550679928886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 891787497707962376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 114362363281476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 9003074058645175894072) (lf 22541129293831)) (node (lf 33538124849165) (lf 7084306408210998558736) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133264076883) (lf 1135030259721961556) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303419347153) (lf 9932406804) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 89619862028304) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 10469670940) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 107758515421220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 13959299108) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1008913530458210348) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 837764094328520748) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1044943972181205062) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 1098969576328626214) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 688163) (lf 1466531) (lf 1466531)) (node (lf 14832771275) (lf 981886981401952314) (lf 14832771275) (lf 14832771275)) (node (lf 8255283307) (lf 111059801817096) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 120959835799626) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 129757942218856) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 13825114190) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314407980) (lf 101158828146700) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 909820593553129611) (lf 3342701) (lf 8560226106682844512324) (lf 909820593553129611)) (node (lf 855780147877691534) (lf 117657408552976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 12818907144) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 7969795161945964691476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237139) (lf 13087506460) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 7600833269868454576168) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 13154902084) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 1062950674377408548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120957017759892) (lf 927848737836482614) (lf 120957017759892) (lf 120957017759892)) (node (lf 140750441922720) (lf 981879282807242796) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 1062964968028889170) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 107764085456946) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 9003001997752602951730) (lf 2483101701)) (node (lf 128105521160329) (lf 981902379597906006) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 14362280022) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484269) (lf 13288128524) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892722831) (lf 3539321) (lf 9003074066341757288518) (lf 13892722831)) (node (lf 1089973376418857106) (lf 8265123208911926280208) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 778252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458901) (lf 819747502097350696) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550665770) (lf 8265006128515753967656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 15570108511) (lf 1827031) (lf 1827031)) (node (lf 1153060609204256988) (lf 990907372917112868) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564827) (lf 927843788759089210) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 11677925422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 990866690986311688) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 13153894460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3227993) (lf 9002920936257845018680) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 1135030264486920288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 113257751412814) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 936856480001851404) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 119859854393379) (lf 9003002018643323879512) (lf 87970662170760)) (node (lf 7852204069) (lf 9297933718055750565916) (lf 7852204069) (lf 7852204069)) (node (lf 51133398212635) (lf 891794096455729172) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 1044926379994693668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 878301994438541356) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 1080956277599633448) (lf 8389107771) (lf 8389107771)) (node (lf 8302034753247350751392) (lf 891820484734795844) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056431) (lf 118758396592166) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 12886237248) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 864793388674187322) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 1044909887320260616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 127556503011396) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292932182020) (lf 3473761) (lf 1098986069003108412) (lf 1188972292932182020)) (node (lf 11068532865973856059404) (lf 6715389541134645952528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045651) (lf 981902374564741206) (lf 64327672045651) (lf 64327672045651)) (node (lf 1085498367919587536) (lf 972858889278357524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 115455096930340) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 15570108452) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1135001675037114412) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 9297996777246626889772) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 936859779543466058) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 11408998442) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724216359) (lf 14631067738) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 12885590080) (lf 15906611403) (lf 15906611403)) (node (lf 8255266891) (lf 120955406614536) (lf 8255266891) (lf 8255266891)) (node (lf 3391803) (lf 118761215164496) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7231952437086679138354) (lf 1204359)) (node (lf 57727112241189) (lf 1135020366734786638) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858267791) (lf 131955220676686) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177963) (lf 118753161674764) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9002956971651933814852) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 9664659472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 909801897895477256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131093) (lf 7231952420594004721684) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 107212853379100) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 8855211866882985787432) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 13557555274) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 118753161871396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 581699) (lf 8265123224305089069100) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1062968266563772504) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 127555295051826) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 972878680487854136) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1135024764781297750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271052884099088) (lf 14630715482) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584210991) (lf 14764703756) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3391869) (lf 8117540281008563880010) (lf 13892706439)) (node (lf 3825623061) (lf 9298239956233342550032) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 111057050353676) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 9002947938064399990804) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139157) (lf 864783498371137576) (lf 14564139157) (lf 14564139157)) (node (lf 138001260109995) (lf 11274977320) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537232) (lf 16375513183) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056863) (lf 1098999263142838308) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 963872585778118714) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 864791189650931766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 14093533244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 8117513249515194957880) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 1135039060579942512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 9298122896727891165262) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 945870276460675084) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936836693155233928) (lf 819744752043212816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852236821) (lf 7084387479601361141788) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 936842186350477348) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361555) (lf 11544059948) (lf 10537361555) (lf 10537361555)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 972885278027612228) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 134151559610406) (lf 1958079) (lf 1958079))) (node (node (lf 15100813457) (lf 981891934036115520) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 9298023806540972556346) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388457) (lf 747672308961034248) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 114362497499206) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11342520453) (lf 3162467) (lf 1098993765584617532) (lf 11342520453)) (node (lf 15839109290) (lf 774698306382430224) (lf 15839109290) (lf 15839109290)) (node (lf 64327135158293) (lf 1080987063925211232) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255348851) (lf 101165002326036) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7896134290838605381660) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 127550328922148) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 97860561813540) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 13087653934) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 8265006130714777223212) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 127554758180906) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906611397) (lf 131954281152576) (lf 15906611397) (lf 15906611397)) (node (lf 15906726091) (lf 9002812823478508863496) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 134154378182736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 9002839868166017318962) (lf 1335435)) (node (lf 31338833158153) (lf 117660831105108) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 14630469716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 828753594659684364) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605188) (lf 3195253) (lf 8707908145663846449220) (lf 9887652997286160605188)) (node (lf 92487031319406406267060242) (lf 9298086833846011674640) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441748119) (lf 990866691188293640) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754148) (lf 8117396136133673811988) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 7084369471799921393704) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 13959422032) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 972885277557686308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778263) (lf 1080971125167358006) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 1080958476622889004) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1098999263142838335) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 107764488110136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 7674728341350577111096) (lf 10000343173)) (node (lf 32438747504683) (lf 1080983770423492698) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448465) (lf 138553498501216) (lf 14027448465) (lf 14027448465)) (node (lf 16175194319) (lf 828760191729549324) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 3539325) (lf 9002956978249003581520) (lf 44531361882121)) (node (lf 7852236851) (lf 92369446043676) (lf 7852236851) (lf 7852236851)) (node (lf 1549291054346977364) (lf 120952655151116) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1112522164304265398) (lf 8117540251321749930004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14564139145) (lf 107213658685480) (lf 14564139145) (lf 14564139145)) (node (lf 1126004372998013082) (lf 131952670539816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106390194929471083827036192) (lf 1044940129259290680) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974959) (lf 93469628776486) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 1008908582051905594) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 12214501430) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 801715503818375176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 15838576700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 8560280143281303289912) (lf 13355901063)) (node (lf 59926403964965) (lf 85771570872336) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380672499858) (lf 9298239990318203011150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192107217) (lf 1098993765584617484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950965997588) (lf 864776895999770652) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 120410684874907) (lf 1062930883168428052) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 491556) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 963864889196724268) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 819749695819005996) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 8560118003799113007142) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 138550948364346) (lf 14698504331) (lf 14698504331)) (node (lf 128108541542568) (lf 97865662087176) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375413) (lf 129755660517446) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 1098997064119550012) (lf 2885787659)) (node (lf 61026049810471) (lf 783705505637187600) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 129755190755423) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 114359142055956) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 878296495806578716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1080949679992766492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 891817740988891178) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 1044932977064558628) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736230924) (lf 981891932828155950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 113261241024556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 990906280049344592) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 828755793951522858) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 16912449571) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137731786) (lf 1080969471202066496) (lf 129757137731786) (lf 129757137731786)) (node (lf 16846250187) (lf 9002893888271801679880) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 134154512400466) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p32432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11cc75751e79d72122c8494461874611828f2c4fd2381478e1bc80ad221d47860b280a90371477e3b3852723b6113c4298855118622e443488450f46064c24b51dd8b2a177a3dac8050f6947060e291c0a3b70554373844f09a54766377833a8a7f148c29f43b380820eca8ebc52f0a5613128eac5b30bbd474e31e863b0af947461bb811305f9473e43688a79152229a8e6c523037e13f429d51cb8b66176a8e4cec5213a11d486544618d1a11828e3c7710c4e1c9a8e2ceab20ee11d483751c39fa63a2c23a8ffe88c303cc23051c18a461dbc29d915b070546fe1d086030af90cf61ba833ca37b068c0d58140a37703a423151b9a36a46de02a820ca36b16ec2db8758a367090c19d51b1838e0502136c26d1c1546be1d180e908c146b6377833ca2a31dc48a8438d8eea0e328d5c3a308c146a603688810f2b219c3ca51a7839e0522848c113060542361cf85b1078d4226844908d080e424243fc1e30b6608223ecc87f0fb146960518284a347072428e919e867f0dd419f51a186ea1bbc19f519f82b6062a8cec603011a09528cdc75d0d2a1c3a14ac379052946661b981cb0711465e2c285cea32b0a448c9c6490c8a15f21d4c3950751104e1f18413080546466f080bf1c51463e08a84ac97a300dc1d74879834606ac0a1424186ea19fc341833a83bf077c0418240875f162c1d7480f90ce203a3e8c1a3035605223d6c7f70f591f3e2de8bd08f9303f40bc47a3897614ea3c5c3730ef607641c646b18862070c3b585230c6e0dc4051832710d221bc46188990f6e1f6446087a3112e462414280c5018e195c32c823d0b52012403f802b0bd6160412087d10f9e219c451878b10f21f24004855f03ea042435881a10e82053436c833ea31b1dec8c5c1d9071d462631b837101460a0a8c3c0ad01a946163ba838ea30718dc3048656a3031d8c1c0517f8a461dac218853ca2fb07541c7517b872a162c1d5455580fe222206cc77b0aa9034e06c81a701a5155629581d90aa903460e780af01a142868bd85910b1a42828bdcf230b123c920a5cee1042a3d1a0a3c147034a052a177c36f05dd45e601883ab00d245de3c88808a2b30dac8ac517580620eaa152c2f317a1045e0138117054a0c028b9c52f21ee009c0ab81b8a2e3230c3ec516f9cce0854739516d90d645ae45c87b0a2d304540a4482590fe20928b3c6eb0dd215f2105c1e304152f460f18bd087230dcc1c851658b2e176a8b1c6ed0a2a1caa8b0c6370cb1457e31b81ef0509108e29880b90845457629181c522b214f48adc80110e321cc4385159838a0e128abc11303a20c7c0a451558dce0554198515386ea1bdc8a8c63b0eb1453e29683750df21d628a6c68d01e60ab28a5c0ad22930754067418f8cfa1a8a0c6c18d0346063a898c55f226218428a3d02100d645163df879191661e428a1c6410ce14506025806ca27f1bbc3ac513d8ee21c9289dd1250f8144e61119020911300ac05f80988f0f1e1c444860ca26f1dfc40351358ace15841e351338abe44c644288b110ed44be329912d8bd21832895c1d1028944a61d58611224f202c892c8a31111448e35e811f0601206e40d88b1100d448640d88b10f7907ae01b81df04ba164c0f5511f825a04840dc511d8b1e00ec24583aea2371a2c37c82aea2331af408f84aca22f206c4588798a22b10f4889c63f0ce144460d381a5052a1d44181510f8c820a52309c6ed09cd183e29585548ab3184c2ac860e8ceb04bc09181b88cdf19bc3a38674a21b17a4308510b8afa193433f8758a213156c2e640e381ca038c0dc44238c96108a883c37905251cbe298864b084d1cb639687430e5d43b60f390eca20b14c4211481990ce206243fc8c31125204e458881a8eff1dfc409487d902622c443e47cd91621f3240ac815103920f608a81b88f131e2441e47838f0621fa2aec5cf0aba1a6a3eec7890fb920563c18814a207184440d88b1110944063af8658851f0de414747c791621f1a87fc39d076543f60748104a1f721bc87cc8990f4543de08c811d004d045e08d8117004d043e088810f004d0e3e1b9838ea1eb028c06350f38ce216543394bd180c208325dcc52d087a0f5c2114b278fda230c45a438386d60e0a353c0e70559030e04a80c28d431a9c2b286a0963f2c7c18b8309062a2c9a58fcb1f17720c2c5984b1f861a0c6458f4b7584ca3b4a5b5c26b1c792da65ba835706862da45b584ef16cd2dd68788bd106962dd42778b7697a32f4c2778bd0a1e32dcc1a58bcea1df2a9c55284b9154143b60738683055943ae0d281ab031543a60e3811302911d263a48747073e0e8421350e583c6006c2b7820ea1bb069c0d6818a9e17418416a8f0aa043076c0f5501f83c615b4151820ea033407c87290dc9df7406481082b3058e3bea810d021056a3c52872d0e51e3a0ad4815501fa03e0b2c15982c71e01437e86f82cb058e3bca873c74b0e86056c19e50e585720b3c77b50e39dbe0b0c7c650dda03e4372870c0e7004e15e4157501fa03e0afc16a8ef4a03f3c4415d901ea1bf3b7416a8faca1bb3c0c80a82c3207940d67df86531f79406680c8f07057640d286dc05900ba06e275dc3210226051a703c46908f23aea6d1d0db1b4600ac0178e069b47436c6d980351b45436e01680330072369286cc26304d23b4a86bc1c50701) (ReplayFast.packedGroup 6 0x49ee0898300a4f31dec0ec926ea4ef0e0c91d80c4a4e718dc93952758486441a939d23f24e3227432b526f86460e4245fc7b5117d49b60aa86e7066549ae12b8274a4d3069c0d98142a4cf073c06a526580aa082a931d1370775498690283b6a4b7111492d525f8b66082a92ed23b0705496e28b925983a6154a92bc1cd0a36154a92ac5170aa546e60e691b8a4a716c420f525182ba13a2927c15109f2493636f84d4a4970f5c2745249a27618428b6c1bf22d9491e1ed808ea44f0f5c21148b38dc222cc31b823f112645c43f692270505491605780d4a48704fc1c8524182ce1be4274465b8ea212ba32ac65b0e6a195291fc1bd247b1db41c1523b8f4a200291cc76f070548de0b98e86a2db45fc8b6817aa46b02b490c52338ede0e0c918d15b076d477e05291dea45f165c2ef522d912e196244ec803113948ae0eb84470aa548a644d853ea443071c910522783320cca912c05300f5488e09f860ea443111c8dc521f82a21b7c22784d2a43b18d432c521b876e226e438889aa433190488352178c96441a90ac6390509484e2cc85b10bbd48462458db4a41f3ab48e1520d8f122032905c6df09a548260d98148a40f14ec902c71123c3228443551dfa1f6031a8edc21d1ddd46e628c8552a3671eec43451a583960e42029c05100a606e28cac5950bb5460e0d088768f4f031432b87a71139460631f866aa2f3029406351759dc2163c779515d8ec213fc29d515188e639ea894c6292285444644b8656a1c3190414850d781e61a3415750919be6162c6f248c98016005c08246b186ea1ac2209c3a10825045e1bb8116918f0e54894455d8b061572149c1e30525231635691de91870ddc84848c186f2465245cc1e3237122de1ca91788f471d9c3d148b38ebe460a458c36b22b9030e0dd80c29153079c87048a38a5a478244cc52523b521ce375915084db09a4136486786e2469242cc379236520161b59180875f0e541d74555872a45d229ec2650aa90f560d49110870b0dac1c2428386e20a0a1e8c39907a90ef60e090f4876f148c29e4397872e0eda178c397077907d61b782f083bb07740fa41f383ba07ca0fbc1dd03ed0a161b8828485030dc4140432f87320f42176c36f05d90bae1b782ea853f0db419741e183c20a7a22ac36b21ad0e061b5838086ff0dac1bf437d86d60df21d5c39507550e9e1ca83a687370e6c22a43b9872e0ee21ddc3970775114e1cd845289ab149426a440d8a5210323dbc8050f6d200e40288028feb20143fa47eb900a1faa3d3c8050f4d068643981a08f6721cc3d9482990e620a23fbc87310b11e9643987a480131fdc00447c58fee1f123cfc7f70f3d1e5e3fb879690c7219c431483390ce20ca3cec8670f39225e44c8896904f226441347d791321f5a420c8a910811f8645487e0908f22a442348a1917222da42ac8b910a920fe45c883e8fdf22e43f747d591721f523ddc8c30f751e36461878c90a7230c42948439186210a3f6c8c30fd91f8e46187e291232244450486191222182428c89110a1217e451885e905f228c417481f9146207a3cdc8a30f352136459884c905b22cc41647b991621ee241bc8b1106d1d06464874090f723143a04877918e1d023ddc8c10e81157e43d855e8f7321dc2af41a18f7206823dbc7bb03411e363db81a080131e3400447858f0a00223c0c78100111ec60df85230a7a21ac45c87b1029e05e445b86e10e1e21a446187ed058a0cc61b6833086670db419944d38a4a134a24ac5270929125e29384968933149c24c440f8a52103a1e7c399079d0f4e1cc83d2879b0e641e6453b8a4614ea29bc5230a6d14e629185389c0f120470351e9838a47a28ecc37523b10ece1ce83b28c2714b4309438d86e60e328dbc1e3236d463e297918ea37f07948df51ad86ea46b28ddc3a323750a962de82a4a2ff070c8bf51598ede45620efc5f103bd44761ca911ca26b015c89a511b83ce446a8aac36d22a9443e1bc910ea407166487f429186f20a4214bc379052d109e2988426849f0794127425383ca094a128c1e504a1138e29684e287c70e841f146a783ce1a9a210c5310841107e298841e884b14c421242ff86ee0bfa181c37706050c161bb830488bb0e8c22e434186ea0d0219dc37506750ce61ba8338841b078c106420983c60822107c1e3041d09560f282548553079c15442ad83ce0ab2232c3a308c9117e1d1845e840f078c10343c9873e0f22258c52f096112be29784ae895b14bc25642fd86ee0bf2180c37706010ac60f382b08557079c15542af83ce0aba12bc1e504ad0f1e1cf83c687870e7c1e143c5873e0f12231c3a308c512a629784a8895714bc255438b86e60e2a1c4c373071115462958550977318fc5dc44eb8a5a13aa273c52d09cd139629684e489d314b4274454f8a56153a2a6c52b0a99154e2958552a33b07948ce52018396461288cc52f223145360f3914ca2470ddc89151ff8b2e1a7a8fec6410ce5035e06b8059041547ee782848b1e210a4e103820d0b6e0a4a8fccef30e063bb28fbc03b075947d62b6869e8f9722a43e5484990e621223f3c8a90fcd47ce320866ca3e3056c0c251ef83960e3a8f6c1d1071d47ae05a80b1004d0eb61ca83aca3d3148c3b7853aa3cf3a147dd81711c6d3ab68f3846b090611fc75651e5868e47928f3d1e708ee)) (q (ReplayFast.packedGroup 6 0x50362b9869ea8171a048d754098096501e9fa83aaa80b0ddc1b98324a8070b0c682540186ea0ddc1bc93ff85560aa42b693fd802e083a9fdc07f01314fe63c185cca7ef180c0468256a7eb20443cb806c9aff17c41974d7b880e35fc2648d7a99a735fc0b98cd2a7e702fc68e5145a28a40829f8c37706f24fbe2de8061041d4fb62b58015041d4dae040936b01394fae3de87c30f82204c3ce9125065e0264217860ca7d34bd40bc53df81024f7a1cbc5a7072d4f9e24d93e580ae0f229f1c0830be20f4a9f0c08101394f7e3e1879d01394f76340869ca7b7010c90153d986ea0de495653d7889203529eac68305554f4e96e809ca7a301fc04e53cf80864aaa9e6c68126094f2e39186a0a7931c8c35253c78b4e012c17853c5893646ba33dc49b0b620f22070c67b01c20e6a9e1c04321fd4f062cf83b2a77f16641d953bd8d0246ea9ddc37706f24ee602a8206a76f18dc32b539f88824e7a9dac35b10094ece1b686e10f754ec60d381ad03094ebe1a7835b17994eb63b69277838249da545d3ad151630542178a92951710c42158a8aa75b2a5460b842d18754a5601e83a7252a40829d5c56d078e4e9a9d4c1e503c60a429d3c45b09611a1e34586868e231b843884f079d32414c16c8f06a637009c8f5931aa74b1ddc0eb844b0aa54e8e0e981150aa21d1425753a183ae112c9cfc7770c1d4e760d584eaa73704540a153998e8a1d44336533589e21b7c3b081bf25720d9c99a53978392062a9cac1d1071145de024803100da45dc1d4539382ce1be427353378ec24cda9c8c0a90156009a0abc15902ae4b9603a92e4a71f074c92ac77324a948ee91d8384a71b053c3708330a717145c9c5532583b24c929c5c773271318bc39553878ec213c41db5385839a1542979c1c3085a4bca9c1c21f1ddd4e062c983aca6ff478438a537d9bc23ea41118edc98cf13e427b8c66a6f710ac57753798d5e07d2567ce3904d63bba565cacb173213cc5674acb89e213fc565521d8b9248729bbceeb200a09ac71a53758c121c529b9c11f09614dc636f926096d73bcc5b59012a6df1ab436840ed81e203b40dc536d8316467c0ac8254a6d713e41e9536986ea056c0dc536782b60cfa9b2ca97188210bc60c536382ba0f7427446f78e861bcc37b90f30af94d8632580b908494d6e54b935b18814d7e12e8ce0a48f05640599246a6bb3b7c715825d1edd49b61a2823f24d94d6e2188c3ca6b3176411b5357a67a406291cc23f068a1b9c0aa923906661fbc3fd53558bf2094a94dc1c524711f5e288929a8fa708fc1a2826f0fa61f5c8b887ff05061cd41c15353987a2a5c2168c18a6a3056c8d6534f8d061a8a9a6c51b039a467a449c15109ee1f222f1c7bb112517862f085610bc54d2e05281bb085a4d2695c90fba1f60312974c15b25d14bc63b581c325e14d1e05a820105294d162cd869ea65f192c9975343851e06cc18252b38dbe1c42358d2b30d61446e3a6911b0601209e413886ea6830bf435b82aea67f0a6c8aa533d81ce0aa299dc11f095d4ce608a84aea66f14ec99ad1e10e1d49863b09260a66747ac14a533187460e84272532f81720a52996c423233a485a995c3df02ca13a2991c3d726454ca608686b323054c9e0b081b8a64b1dec2a953238e861d1c990c4e9263f06b48824be78dc21b7c5f3531d863a0e4498bc7450e8e4c5a902c8bf02f5444630484310ec245fc902886f0e7644423d8c4ff0f614c6e1229106a63306b4274531583f20a44147875126294c5e0fc8295262b06cc18153138b7a01841e452178172485a988c099261f1e7c408530d8f062022985c59721fd4c2601f8053004d4c1e2dc83c8a60b165c351524b8dda492a981d16b02f5143e0ae850f031548ce0e29232a60302a406a52ff8ac615cc35152fd838e062a97dc85510d54be618f878aa5ef0e0c0bd92f58f662002979c0a501894bc631a80a50f4d495e3b99256a2531ddc89452ef8ef247b2976c63f254d4bae3bc917ca5d3090c8d052b1829e4ac2973c15702b2009a958c35525614b960388026a30b07548c248939126195a971c15b23414b862cf86a2a59718dc051886910de45c487c889723124b2c06252df8e8a1d3439552dd8f3e223a96dc7730dde1caa96cc23f1edd4b5e35a87588d0f1a1c3ac52d58c5209e2969d0ff08014b463bc838ea59f18e414152cd8396467a965c2650cad4b263c187bea58f18bc13c52c5900221c429f52c38dee0cfa960c6ed0a1a1caa95fc0a30c6e1e9a95ec24324ea06b48d052bb86c21d8c1c152b989fe1d841db52b78eea47b295ad1ed04861d0c3a3833f035a49d2959c86f112e43e44349171014618dc8b08867043a031a958c6e106654abe3bb8552a55b17e412852ab8b3e43fa41ec52f107946e63bb91b8a5531d8c95252a78ef219ca952c3830e224a8e45087faa543040c0808026a53f08fc199529d898645a294dc6ed02ba492a914d2290cad4a668f59106a40b1dac902917ea52f0f2c206522b8ee6145c9154645851e0a543228254a52b1f144085293a1f614fa948c1b302814a3e0e98550a4b71dc492d528d814e103a8b6c4ff22d94a2e3bc926ea5131be4275526f83a249ba8b6c1bf086202548bf916d10de066487c80c4a50f188c2be528580f2034a941c6290cdd4a0603c927f839e033a93ec4312465) (ReplayFast.packedGroup 6 0x45e2bc8116918f162c463453989de14e2a34c58928d1530e01b83aaa8531d74a1453d580564f529b8c4f126e14a562c99294a76f18dc9db4acf959e403a9bac75f26e94bc621792f0a4e71db493948b386a622ca462c4b911891ec61a787b091734eec45c549b8b5a526aa46c0ef291952260df9488992700d464951f78b0a47da89fc375227d530601b83aca97f162c886512f8b0244ba633c4f318cd45b61b4916ca4fb070c93e521f89ee487a3d1c5230f45457e1b8915ea61b164c98654938ef20e42a12c11b292544e60179138a74f044ca124d61807a35829d1c6b5274d4e3626193a2a7170d549c653638dde4e2a95dc51326c54ae60de92ba8a1f0734287529d837e4ae2925c51124952f460e9929c872b0e545e844558ede1152a41c43b290552f60d181ad01a952ee2c28554a97312041d654b78b1e0eb2a5ac0e3020952ce1ed80b308414cee35e933aa963165c8ea54af8b5a16bc3ac5429897650a2a56c6af05dd209e1db8827081d52ae6198a91085a304aa54c15d09cd529e0e6854ea94b15bc2b385d8a93f1bc4a4f54a380be0f12a50c1ab034a061aa4fc15d08ae144c27353ab802e04649d5549d8bf60f8aa4dc5f30b2a15f2a4cc51308c5525e2da83c6a92b016c0dc549383fa0c0aa48d37d270708949c1548f9fde37b405f8e349a7f00a410b82131a7d323e0148215191d52360d881af29171a1c15745318a6202bc0dc548989e614eaa3dc4b928f5521e42f883a85bb0a6c16e54858c8615f2a41c50b07ae520699185530346069c274947f8e9e4412458c76f116151f6052842f0c6a103a0ecc1d90ef61542993c7470e9e1c92296c1cf11464b9429693268a7312d444c92fb0a7151ee3b3936ea8f321d44019158873720dc1cd54778d0636aaa3ac6830d3d20669b588190f8551ce0738104a8e3002c87f546f85e61a9aa36c017055951ae11491b6a61b00f41d55197a61a465aa34c7030d35519e1798206a8cb101ca245451a8a22022a31c407110a204c97b51398b0e44e2a30c5872041517e2fc8254a8bb07143b7838522b647a2a2dcaf109e630f2a2cc00f21fd4a4e21680a503864a4c06344cf8ada0f0a266c4cf099a460aa2bc04328ab167487f54538bf218c2a28c7830b95513e341944d81ce0abaa25c2f321d9512602785ab07751e163c2881f25ed511e8e786d4a88b206c1d754438ada0ab2232c57308c95106046860307c54b3e05392cea87f1894226543d837e226c1db484d909a20223cdcc2b085a30423c9c4490ce501a603480970f361e4aa1dc76d0c6a0704217922da45a0e12a1cc76b086245fc44dc89b0cb150de3b6837ea45b48b43ff5435838a1dbc36f84f106b64ed4a19d2a30e1d50c6074845ea85f015c1e2542d8ec21c529c2c7730a364e1219fc6f902ce0cfa952c7630dbe4a9267dc5e90b1633ea8dcc445237150ae0f18232a853148c27d86930f46509e8e786d0a6f74dec572513f8ee244faa12c3210605508e98685cca8330bcc80f82ac8fdf1fbc19853eb810217a49f554018d8a12f29fdc6ed09c54fce129856b04154fc62028436a7ab02fc04f4099810202629c0c13d025606e29b9c15d09d54bde04092f6a6d7169c02583baa5ef17a41974c818b4e3202881c2f30419439637787268b9f169c2e74dab85e60ab26bdc6bd26e535b604085e922060cba6b0c035005e36aa6a6c4d7237534b601e93809a534aec3c687f89a2f06f497b4d138bd61842681c803115d33fe3b4838499f70eb4893860c99a70dd41bb93d499530dd41bb933c992709ac8104c8b810213241e9402980523414a008cfa990f44ec3064c8180965092014ccfb27e232040148d129903321c6708cfb0422088ca134029990e322c640802919c2161c81087bd0f861f043df88130f3a44943c18cd319163204649802919c2321c2c38cad1a3a0f941f88d17195234a2669c5a70ca61732654d10d0bd24daa645cd31195a06dc64983f307da0fdc640802919c2321c2c38cfb27e20ddc1bc90e503c606bc64593bb00aa0104108820f204215ac3de87c310261e74654808f004e33f403f93d119fe35846b68cd30be203a41e98d7b065d33fe03f8cfb27e2344ca118d169953324c1fb8c8100520dd41bc825700fa027469481771a15322e64983f3190200a46708c870b0e0dd41bc8c8f04464fcc81087c30f3a4fec04c8c8b00fa5062645cc8100523384643858719f64fc46548cff1916340c0258223017e451a649cc8100523384643858719f64fc4649822320421f0c3ca880f1a5a45046a64c9380523384643858719f650a4810821105764eec64954298052338464385870f86203c1d58d0ea84f4eec64754238be2101c1974c81a8463382014ccfb19c200f4014837706f2320402a820f0ac243fc6874c8199c200bc01a8c80a84b101c1dd4d2d99c200bc1d54c87990e34b23ccc4070be21e64409832e902b2054197542399f60964a0a8cfd04ba32b2a10c6812355507e0da81a90291321e1bb8cfb06f216cc107800b2406343c67d837706f221fc1168c8f19c2164c1bb8cfb06f221fc1168c870b66083c0238211280d321e01e8031190d507613c941b84e250662fc8256a82f40843e1880f075550561ba837706f24fb612893ed049d504e07382b0a76f4edc3ec8866a8230c3c5e453c98b364f22a07c56d0411))) (q (q (ReplayFast.packedGroup 6 0x36f28edd5fd23b63b1aafec223042a3d4aafdcdf1044236f2afcc80710260f4aafbd1c308ee122c7e455f58446085c6e94dd7abea37f46e182171bad57d6afa8f1b043a3b32afac21504463d92af9cded1e9e57c610a8eeaabdf172468150359f6a40d45c455ed8b5a46528f2c4b7185525266f68eeb0446400a49ec4c5126f045425848f9927a250c4a484bb127a250c49b88f923ca24caaf5cb41167a12e459c55e996822cdc25d8b3cabcf043c0a4406f80de1552af2c26b249156d634695b481a310fc0684db7807236daaf1c58b21415786773826b1c653de67bc95e0979b577456e8b7106a22f327bcd0d91ef2096c77855e19ede3efc12f8edeabbf1dac44d55ddabba0d741a38b64abbb2b1c1a28ad8aaaf555c0a04d038ed2340c1c255db847e4b3aaecc4c913e1575e3b68384abab3f2ca0b8eeaaba738e43638e3caba31db432b5151a2a23a02ae7cfa520061b1c80352298ed648a2ae6c1c50ede14fc8ad929aab970f5c2105561a3b255848d644958d5a1252ae4c6df02a213e426955c780ee08eaa6bc59b28e91fd63b384b929ae51ea3f5c6e10e811f963f294ac8e830db4357830d05361d043f587f52b8b52b4ae1c19706614cde34984bb09f64cdaae0c42d17d9340e68186d2ab7f340ca7b55bd83ca09c2958d0d71af5013e02781dc974f10b45d347efa7ee09d23f2c7ef0fc92c9e59392b097ab0d6c1a78bd491071eb444155bb86ce2faa9b7c6950eba070418b93b521ab340c9b750d189860512862d0d1218a150486a4bbb861a2eea74ace95202a0b0478155b9838a14faadbc23b046601cc10754478ece1ab425c9446ab6b03cc23155b3a71e1a82ad8d58709610e0635783110701505e2c99416ab5f074c30755838cba560a8a2d14500d956b622483fcab5703cc6bd408f8492023aad4c30104520c12ad3c0892b3d56963518724ab471a0c15655a1815e1082604c7670ed230221c0c7690701451e0179146ab3f17f412b559d89e613f460f559b83ae183aaccc5972a91565e2cc9548ab2b16d41e154e1834a5382ac9d425022d1b5eaa086d6ab23079413a558f862e2f12ac6cbf117f212dc5f7558b89722fc2ac1c5952a91534e1ad94d28eab1d5c3a787550e8e560aac4c00b0209561e02d83c6a9d75334a755585811206e2ac1d1b5041d560662084b9185955fe214938eaafb0abc182557b835a0d02abcc6c7219d557e0d2955e964f2c9c3885577820e0c12a6dc52329b65222a99c6950ece54caabac3a327262912322c015016a19129a1c1e503c6079c9a1557386b2224aab8c95912ae15f2ab7c829100153a62da94e8aadb00641e3556b80f2044c19091a6aad311143075557aaae051a04fc5c1013d559e0e1842d0a7d544e18b9512aacb06f41b088051a06551aab1c56d0ae6193217fd4970961046e18082ff0236082aab0c16304a5557e0d980d4aabb1124069555b86b22dc2aacc6250e4922fe28088beaaaf04542625555829e0d343e455538be618c2aa8d1cf0da554cea99853aaa9f22d4387554d8a4e487c36f887b90aa21eaaa5c5ad0bb555262d685d8a90b191ca4255478eba1a4c368554597062e2c25b8b80aa87539ca668bd0823b12b4254811d078d55061d1839f095154fe0f383a30d1a15f298ec31d263a07e41ea553d970e10ac5bf54278d2e509a4b3c96512ce15f204fc311013d3bf61628efc8e6707940f194d48daf43dc25746d38dae1ccc369553b82ba061a52ec1bf14b954e628884e8891b1a6407e848caa6f1a5c34a8b48aa6b10a429b553390da21ac45388a10da21ce48cd551d895e54742545527810a094a45fc70f117e05e2928c8a711421a54a9340d7a4ca035a28ac51524a154c63b3853eaa5f1884a96c4450cdd54ae08f8304a6ff1d9c34a937eaa53043424b537586c64dd29bfc4ff253a0d9c9bf53758d2a4dd2a93c70d0e721b42a16c8a1285954963b084fb0a75548e285854caa43074ca8fc60f07ea1542a6fc4ff06c2537aa8ec11908c51e460d583048f031e443c0551b89d2138c0b091aaaa330d5c96252318ede48c422a55178ed614faa8ac7570eaa1d4418283350371544e1ac94deaa23059c0af8462aa1f047c181550d8b3e1002a0bc03d282d488e0e99222aa170d84402550990aa1fea902c1d7088e0352890c151240a4aca0bfd12107a505f60be819102fd4dd627f929d23c24dd23d8c7610f61541e1e380b5051d541686b8304aa071444392550180c2082aa7fc74724dd0e061c08d030da953f63579428a9f7017c25183c88f1f1e3c03554f9853652b2a7bc75d0d2a1b42a7ac6951ad953cea718b6106122deaa78c22f0bc153be19185e0a9db449c1d748c78062231aa75c13f024e12ba962c1c5258953a620a8061078d539e2619338a9cb00b46e254e3861a0c5c5ad54e18366033aa6fd1e922b61152962c76f258a1152a6ec1d50721536e37391b2a88f511c29f53a783f24e9a04fc6af0da9026e04f80010135536602b908ca9af473c29f54d5815a0a3aa69c695062e40f25b7c2890c992d8e5b1835b06862dba5b1cb63069e2df2a68c1a3035a033aa67c1c9030901be01888110f2e01baa66c057078d532ea1183aaa9930c843534b3396660da455e54c78bd2231aa62c5410a3d51b60e480cea6370bcca3691028def4ea498d45fb8e9e1bda209c5fb0825) (ReplayFast.packedGroup 6 0x12cc454818c8e9310ecb318519039a154c3a3910507b61d2421283c90ae24a840c6566b8a3207340c3828d098659aab3acf79171a59545c29675170159c61ff945507f5598e28c90dc97572eacb1fd63f188a1a64612563f8d2e1a546134bab8d42401c8068fd308f2309c5d58c24915304dc45455959f4e3eac3818fac915308c42f091db1151534e0ec93a7826e1e2a94ccf79161948868ed823516192ce659c8b36851b146486e9671253204dc3c581250986073428c828d03ca040c9d383790a564da40dc81592cf24884324935900c6080499e82790c5e1a8480c5359a6260a543259594a44305742b3857917b61a8c3179220a533073428c828d03ca59c49d3852b03b215449c2874721ba4a648758148a5330a541bc812326d206e40ae96630c924d1c0fd8324851b09c414652219406534c4fe4649820604041bc91eb03720564950428dace24a6409b878b0986040c08093a70a3246e40e6852b2c7e1d1c3249221051a078c2b493590bba133e8ed8938851b040408181372c7e485c3a787470ea204941bc828d26d206e414781592cfa4a8426781fb2c8b2c7c7b68edd2c8a59fe12d8f9cacfb159c2bc965f2cf71a8c394428da3d60a34a52823923b624eab1fd3a9220e47aca52823b2c7e24ea94cd6710206040428c91b9039a15449c287472cbe4ea494c564596e22e2c5c48b0d14ea59145bf5679a33a09542b185f925a559de21d9360aceb13d480653a786f20734295967102424e9c0ac80b103714e9e0e685192ce204d42a784470aa21d1c3a2938502060404b39801b00f6467c9d386a102664d5ab39d3a9004e47ac02a8294ace314640c6566f9d0e404416c8eeeacdb2d1c34c8b50ac77078c14b4bdb87420e7420048a9ac762d0a267c103099e078c10092a0899f0c14454944d099e018a5d5d58d062e0dfc3fc966d18222a3c5ed8bab0a5218e49d986c1287630b2b36c5270d5a12dc6078bd9175218e49d9566b839a14642a78447087615443a587430e8a20f4a73918f2b0e016c2b680bb265646eab34c34f06b62f3ab31c6a114064ebc4f8966313d559960e0838297ab143c0c681370d422f5462296652ccf2fec1a18bdeaccb2fec61383170d2e40f25eac6a12cca2f5461b8c252cc71a64b3156658d42534e9d794d30d2a2fbc5f9966389ea4202b30c4f5089e432ab2fc3a1073a15d42b386310801597691d80c4acb7044c0a056598876108ab2bc1c11a054d660f185710ad24d62b2acb8b17021a4c5c656538ada1a8ab28c5970bb215b4982564f8b365034318564d8cfa4c12b0ac2310b661762afec56d0bb143c6878835706862d9aafad6152bfa57d2ab6c5712ad9592e92e8b7106b62e3292ec35706ca2fea064d25d0191255e4ab8959004d2ce659c8b4114d22cac5a184b726dd59262b69586ac1358247e6900d09163a12b23c4871f9159162e4943aac8715842b58630ac8301ec028805708494eb621793acac433ea4b108edcac7f4df4b1ec31506322fe2b1dcb39168229a49b78b2aac730f2402d9104ac6f015c03d55ef863657bab1acfcd1ff611d4742562d8c5e1cb2890c1bb06d2025489047e5ac5a09520c8c19303221f92ae1c7fd0ff21f9c3f695c305dd541608f933b22324e8ca8256338e9e1d0c338563182260c12b17c5d50bae459a938c76d24e20dfab16c089031558ae2d885dcac5308ac2f0543d8ed650f2b13c17302ee39e291bd2371c71587e1cf961eac4b2ca455f834716553dde71c825d1eed52e601694b8ac2f1614a6155e38b16530a91cc1c52471231627788c496df17f45b74f398b263ce2a87c6072bc530263b28c08a51b18e494653ab8d6a4eaa649c58d192514563768514aa031af4a8753a38b7a540208cc11927454aee37a92ba899b149426651e5ac2e479461e84b5185d577eaef95169ea73d4c1098eeeac47588c189831b1769588e5e2830f17f157b632e95ecac43085c7a1561f8b6a15f2b0ecf61042e3c42b0dd5cf0d921b2c8085619842e3d528f2d61709764792b0bcc21184a12e460e5615abea436623f84811d15388e3e587fc9c2328d451f844f144d2dd686c8b751c22097c7114b7584d62dd2b09c057292d584609381b88c9b16b4326560f9dd6400c10b8f4eabef46741fd51c380aa416242fc50310be202a7c0c25d1f014546afb91512385583671c82171c39582eb028fbcac13582474584851cf5582624484871fa5581e7738ff3042e3d32b02cedf042e3d12591c3111645580e05680ceac0316dc104521b8ed6486c32b4b6f8b6e2dba765cecb1bc154f6a9e8b88a2eb2dc44588b869f072c2c58c8311160d3b3e8078df304463bc2751d4e1234d3a6e59a8b3d08562cfa74bd4e1028539365958b0d06ba2afa44ec89d24792c965978b2506222d326fdc485075937669148bf4913b2274ae84d7f810635fa6eace4d1e2e09747c14dd3858a3bca6e7ce971d4611cc74d4b5b86360c4c5ad4dc1843e374a6dccecf1baa373c6dc821b1b8137566ea8221042637626eacdd51bf53b3e76582250432087c7674ecba2ea3b2c10e8f0ca2eb088c10a8f5e9e73162c2c28f38a13f161c2c68593213d41662db820a9bab085c6ea4591a2ea16442c98fd2a0834104245847520b141068228477208157fe3298df2abfb401c2458e82abeb3f4c7e584831cf5476e8ed8df12bea)) (q (ReplayFast.packedGroup 6 0x20d468c8d2519f234bc7978ca319dd34be01e920d1a4133e62928527093631f41eb8c2898fb14a42938c108b4301f469b85650afe168463e8037106a48341d588070efe204c1cb84bf19de33a46758cf109ae126c22e4ca3ad461e2464dc80d074d31f62d08ca6909b142c63248358a4e148c23f86c5074e213425e45a180fa17042d08caf0afe00f41d58807102612fc1f78d18897f14a4292969c80fb34dc2b2807d1a5e165463e8807097e204c67c8ca319120f3401e8835192e326c26b91bb05b2321267cc809105a14a42918d33086a02fc653880710260f342bf8031241a159416c8cbb194a353465b4cc99976329465a93c5197931f62bf85551946322401e917a897f203443084bf1946327c2428c7e897f201c3bf85650afe14a42938031241a12fc23f84850916364c6c58cdb278a5a4c6b244bf901a21846998c7f1a5501f669b857f00fa201c98683a7223a11fc662813519e101f641b807d08e65a8a03ec07d10260f342b2857f18fa04d466483a7097e2032664c47f090a332225fc86110a2149c29184bf18fe33266c98d891a9a35ca63ecc7d19c531fe29285232d3d31f616c8cc880fb15fc67c803d241a4c3440388130efe31f42ca8d8f2d4e01f416c8cde80fb31fc2b485670a521494290803f01d2009c03e83cf2d4a35e2b53c5290a4e011c02b83b91ad131f667c930d100e1dfc294852705b2337463e804700ae0ee46b34c7d8afe00f49068d8d01d200fc63e930d100e204c2b485670a521494290802700fa0f3c6bb96a58116021c88f520d88e6483267cccf919ed48361d6920d2d471494293867908a533e62ca8cf8ad4314a429184352a1a0e9aa43c5250a4e19e423796a1290e114ab50c5250a461c0c2378502906b149429384730cf220d41d7569f8e06140a41ad20d08a50f3629485250bd20f32035c06b0f2e20d21cbc5290a4e0e5ab4ec081079d5a6e0b98504ad330f3c409885cad2f03a401356958eee1532b49c04b0771597e29485232cbd58b628e962cad231dd41c5568f89b6118c22f86b526715a3603891a6a87b17a41e953f78c6a13f4215943ca46307149185287a7ee441230cc619250d5a1e0309686ad17074c2a756898eee18fc2a981a70849436e86d820ead0f16f41e356858586377ab41c6b9095d598e320910f2cc60a42b40c56b0ac6177ab3ed67d14561a5c52d567d8d321a5451446898d121a143ac566b8d6a1d6434484b09e5f12142398f2eacc702c412a565fa61a54342195645a11a16c4ac38061221d58862d9820c887310e4a86c82f101554162228672a91b19fc33e8758a85708ac8ea50d583821da486a838482f706ec1b4809502f54ebe36f84f50e154d360e0924586be0e0a90ac1c1068a0e0a053c0a7242948ee31c81ef10cd45862ca85d88ef718d4217865685df070417741d783ae1dec1c8515f8132445c97b42efa476031a14ec29d05dd3d4e220863f1a871ddc33947eb8ed61faa3ecc5c90eca028c8b087d922bd2ce639f86588fd7070c218853e8887110c92244a5894a017c1e4450f8ac2159408e951d08c6005c1e3428d8a3246e40e6852b051a598c287811509864e34b35936903b215442a79385073e06bc0ae81590eb61d1421d84ad2ada350c59c83211ea622a408193bd2376159487f87eb22161a5c34c8c44a217401c80684791fa51fae6138c0f175230945ec8bbf275e14a431c87ea9ea70e7c02b807722e52ce65e880771671350e0e685190a1e130c2a8874503b214acb31811526d24e34902828d2a0a0c945e88145020658da3a4d6211ea6088410d8ec68dd717dc1f1450f8e92598c902828d039a14648dc852b0a1e4e143b9934d0dd606325eac5b90eb12eaea5785d88dd704d409281370dd606e41bb933d19c2341415a8d068dd748040ae81590dd618bc31581af049e2eac394874d0e9e52341809675047659125d5c62b0c361c5c351967d0ada15ec33e910a8dd71cac39686eb0dd20f8ca8686a28a1f2f543a2918d237214646a1965f0e92598c902828d0a1e5a040ad8159049e06340818133167201ec02a88c32c892ce603992e70ae215a42ec942a8a1f4634b319205051a073428c91b90a56143c0ad9369030e044c088812317562ce4b3ad6150bc159c62d98230967308ec10391db16712eae2b0820f04621784b42450f9a861d2414681cd0a32143c0c5818d02b2040c12786a12ce22eac1f99674975746e428c8bd50e92463428781cd031605640c681032ce2151cb319205051a2eaab38d67107c6158c2fb9679a1fe100a5ead18d0a32598c0e6852b0aa22f540ad9369024a061a6a1cd4324d71dec8f74d438a3207348cf87492cc6481414691b90a5649ac6a1855111521d2cb3c81232d0606e2b3cc1cd1152040c8748149022259e487f85610b3256dc1079685a3b61a8458f8fad2cdb54dcb364d43a4d614640e6919f2cc614ac3509685030e040409b812503720ddc01482a903da08c469ccb1f19ca350c1618d38ad0b14640e6919f051a5a0e0ac941ca83702fc71e526b8a3207348cf9663051a5a040ac926b28361fbc200526b808243fc2ce856324d55a060e6852b030e447c09a874b0aa159e60e6855117571d6c5d59667a75e599a92bd007057e3e4a454c879030d1d26b319205039a14648dc843b264a154c92b854f0e8e1094989874900ae) (q (ReplayFast.packedGroup 6 0x318e21483f918c606cc5264c6388520ee441d83f9095a1d344458a4d87ae4412445c1ad083613aa41dc4ab095206cc3a884248a431dcc28b854c87f313041dc8d370a4a10a41fc85210a990fe626085171a6e14941fc45218ee60fe21dcc5250a4614841dc883b106a34da418c41f08421d440d984b08773222c29083b90002149c2918c6318e20e8c63a8c7f18e629344184c7f91160ee42148c7f0a22318263fc52118e2149c291849b185531d629385230852441420f81ad0936492c6394c7191160ee42908c630852316c2918511187d31be2148c5b0a4e148c2888c7298c734dc41d86930a42148c61e4c61883e10843a7931898b7138c272874f263d312e0b392889117148441d8d370a4614a434b8c5a909b1444271483b8a42148c610483188ae5212415d48318ad14862618d370a42142c292852718de145c631869318e11486261882b077210a4a408429098601f40008d370a52149c62385290a4e315429088310d2620ec62b46f18de21bd42be48398c7e44121dcc3b900fa000469b85290a4e20e41eb884d111620c4623488b8a52149c426883907ae0ee462a84290a46314c0008d370a4220ec62b8693188d213641c83d70772000469b85290a4210a4426888b189620ec627869918c1312e426883907ae14a42918c5a9117213441c83d7077201f40008d370a5220c4627484d9072148c29483d7098634dc34b8c4a907749543b986ed035255645d54839886620aa41ac69718e920ce05784249063366c24284891ab64f0c66e482f8eee4962415c5270a4a10a469b8c6f18c61494291852718da1a4c9c78c708773149429383b9185214a429385230a160f5c62945cb8f8a324a260c5250a4630ca1dcc3b90867149429184c318650fe660f8c390d2630da1dccd370a52148c285851107ae312c34c8c5c876316bc35a857c80fb01f469b83b907f2344203ec07d077234dc00083b307d610cc329858301360ec467544338b06320c2e58ca680fb01f421983b91a6e160c00083b3106a327a219c3b90ca634dc2c180010a52148c26085cb086620c44308c7f091243fc0218cc48983000469b84c109120ecc64244c19a6e0ee43298703290e20ac1da84c10966000463f8861111615641d98c8905b209ac419407d9a6e0ee41fc8d591a6e0ee41fc94871aaa01f43468d3b0586339a415cd3707720fe432985290a4620ac4178d4e90570ee43298d370b0600042948523076610cc415877f072e32542e58ce8905f0e5c40b882f086520d62e58cf2898334dc1dc86531a4a14a429184331062214436285270a4613021fcc5830afe20d4415882d0efe20241cb911d074e45ec2aa847319390ee669b8583077220e46ae88351b2e0fe4242848b08e6367466f8d8f1076126c6b483970efe201c1d58037198520ee07485270a46117c2858c2a87f3160c6ae88351b2e149c2918429074e201c3bf8837072e5a8c6b48d8f0936353442683f890730ee441c883b1a21327601b8832907734dc65a8d18907320e41dc8d370b0620ec65283a7100e1dfc1cb8d151a6e32bc2c196a1017e32442c183a7100e20dcb518c9d1a4132961dc8d10993b1494293849b285e0f5c631483b87de34442c18485091632fc66d80370756202441681351075212e2428d92907334941dc8d370b0620d468843b980020ee469983f707da20e465e8d73097e20744168cbb0766327241cc0011a6e20e4652882b1026350425f8cbf0912212a6a0cd7509124f0c6684ca5800220e41d98d37107612244258cbb1909212e9e18ca4907732fc65d8c9e9073000469b83b310965a8c41c883b105a207c6578cbb097e325a425ccaf0766149c6a084bf1ae2325c65d882b0efe4f1c4258d5e9a830ecc410881d10c220b465d8c9f07661494291850502e632169e18c84997714a42918cba999305cc410884f90c21412425c49b18390ee669983f707da000469b85290a460ee423d8cbf1aea12fc40e882d086a02fc1d98c9e8773000469b85290a460ee4425884f102620bc21a8caf097e02fc1d98c96997702fc21a4cb58b06328e6578ca1806e12fc443c81b075520ce65d8cc9196a320c2b6883287a314a429280830be20f42440c7732b3520ce9f38cbc8b97088c32985290a4610cc4168833110e22042e985cd0d2a156c305409b8a52148c1e68433105a2072000c001013616642ce8ca1085219bc32985ca9943167469945cb8a5214942918c171876520c61a43b98a4e148ca0043b18a52148c329826b086620b44198887110218342ac855b0d2a172a04dc0011a6e166467b8cc1006a16746d0826b0a52149429385230762328c0b58d2f1b361c0c283885d10ca1dfc3cf87c5013a4f5404d8c930006328405e8211077258dc6b34d2f8a4a148c28985191865328e66080351b4209ac294842919460fac6bb915f05b202fc1678cdd194204cc6a04ca39982368429485251b360ffca438d8d19462b941eb8aea994705cc87e8cdc98fb1a646b645a18bd64922000c0011a2101f629485230ca6521c2198d55105620c43bf8861072e31fc6a7848908f633349e28d56800334dc03e85a100010fe61fc83d718f915fe29485230ca610ca000c5650afe14a429288351a5e201c3bf8813072e328c25f83cf0002483467182d9199135362928527185134be98683a7090a33ca651cd150afe) (ReplayFast.packedGroup 6 0x39c67808e71057e39a2780c2bd05ae3c02a06d32f292e0a52a00c75909ba4f9a9fcc59b213d4f9e3448462a7af19c433993d58b6247729d6c5b90d7a4f927afc1ef1ebd4e7609f960ea63f0c7c8e8408f82c6023a98cc42b1669350e26180d88897112c6a1471186921c42930c4ff037e4982988c43f285d4c3e1fa8274a5f718fcb0945f589fe542c1b0942d0ff517ce2f985f50eb14b5e2cd93dc9d1f3b0c73782c31d1d4b2e16782c720fd4ac6316861d0af94a8e28f86eaa52f1d141c8509fa32615f42fc9106964f1d8427f8b269e7303cc88c4f238d02118a790d09f1e723c8c2c08f20a5131efc2ad93f8a1cb1dd48724eb19d6611ec7584e5b97fa396c2398e62a41b17e4906525180760eaa925c0370b0a16a4a654a679e1a1b147884a6594ce0c4453252438e8a1d44339520da8be09440428294a3eb3fdc7f7847f1f8d46560568294a2f71894338512b838654c2855c625214b1dc48f9426d84da3bc41338e3aa10b1af4a955041a32e52ea815c4112d0d3cbe2b685650bb13aae3bf936a9d1b0b0c16a82d91d193a4e74982c105a640aa749ceab05763a4a6e7c1f90529370625b86d49b4313f445840c983820d7404a80c89b2f0c8c9ca43c18c7e0f042124d95a562448a6c7c5632819363624294c08b4316848104d898ae6118a6b4c1d124851dee4008829085e18d405292970ffe225c3bd860707fd359e14d90149abb14bc96b4d5b8ada15942ef42eb815a07260e493d6853f11642584291853621b443487e70fda0cc414f8197047a0bac0f682909a9b1ddc31484450ce13516217889c9a8302b49024d3b83964b423f2d0eb21ba071c9b487e4967300fcb4b483f8eca1ff43ff88a7112e2ce436a448f8a76123c41f886a9a4b1d8c0a884f91a2d348605293ac9a330edc97d84d49a2b086410e86d499ef1de41c54ccb885a4a72661d687267532f6b21919499771de4a6e4cb5ac0221fc3394ca78ac247d2652c34f02a5327e12780852b09327610982151bc132566e08f42991318dc44dc76b0fd610c444d4c858ed61fac21892ca990741046e74c7fab6a35ea63ac75123860c0a04bd30f012d1bae1fd86eb08052ff6234847f1cbd06460c890848bb715bc2b385da965f15c42b485da950f15ac2b185d8916f0794b1d48838a32529a402d2e703091fc6019817101391f8e2c68c8719251f7e2d485cc8f5700fca5a8181223d1e1e18781ef1e851d06b138e0902ea38aa386c0bf116d0bb6988855485bb124c9e3419f8ec60c5c40287fd24a21fea0c8d0ab08e642920a9c30d05361abc370875d0d2a1f8c3ef88a5116a0b7416d94f70d9e1c3c386803908fa16040c887f127160cc414f819b02a617ac12f87410ca203fc3c387aa83231a54370875d05360c343f188b50e1a181c38784ed0d5e229436785810b821f7c16e94f708fa12cc16d803901ee570c0c888050f420b843f382ed295a085c2d4819d020e067c08487410c6619444418b2f150e2ff4191912a950f07640e9968b0aa2050c214877700ca01e40638a86965f2cbc0ec83251697074c0a2488388fa13fc07f88830b992cbe5a58b2f18e71de43364191861a0a6c0c847e38fc61fb4ae24c71a74602e4b434c6f8fd6456caeb485589ea2262422c855108901f68e98672800310a403e95b3000131b62d883c282c305940b04c65822a318e0e3814298b7352c6a28487199501f603e8c558a520ee62918c1480fb0ee403e800108524c8c526c71f0d41222e11685e0877301f41dc84c0907707541c4482b8b2e17621dcc773077120763b886a08c874a8c1c1457f883e222c88243e18de215f41f084e88a9f520c60f407d885201f492c83b90a2e01f22a6c3112ac90fe633f8681295101f600086a10a4a148c293807d18da000421485110a4a148c2938c6d0dda0f5ca8d868118b501f61fc85250a4630cc03e81a70852130c30743f980fa06b492583b98d42000203ec3b90852293403e83b907f2126c00084290832316c219c5110d410fe621495ca877310cc03e409b8d02463a03ec07d0a4a148c21495af186501f62148a4d00fa0f5c04d407d800210a41dc86810ea25504321864700fa15f204dc0010b3e165c1fc854d1aa2356c329809a8a9b15341e68d7719d6194cb2f454d9026201c40e882d0afe4c3467b43f98002166c69943b98ea220ec256841918e101f6291948313e9000621483b907f2318ca9183f918c6142c000842907720fe46318c750e8634dc294854f034613a46328c0e800310a41dc83f918c615343a28c7500fa000469b852921fe142c00580430a9e0694257908d18de303a2a6cc6307f214a4293854d290631522a6cc6307f20ee469b85290a4e10a46398c7f0d2620ac2a6860f0a1a069c5268c56905734dc63f869318c60fe429485270ee620aa63fc5290a4e311c63acc6329060fe2639cc6307f20ee421487472a4531be6ca848319b905860b0802698cb319423f847b08d6356426b8d5498cb355c23984851b12135c6c94c638a52148c60a83f90772000469b85230852318c1d18c6508ae27d4610948518de0efc2be83e1220a06b49258c3f0d2630f2637d485083e10941f081b32d0615f2632c5270a4630aa631c3f907ae149c2918c6307f234dc637869918c931c60d581b328fe13aa631c3f9077210a441d8c630ea21d3c20c939d0959))))) (q (q (q (ReplayFast.packedGroup 6 0x7544d489e3121654ac4e980210aea0e741d089db0f6210a421589df246a095431483fc8fd3241c4948ca5120507560ea928b064601e4a52823a83ab1fa4056829503aa006c2b7820d063e0e2248dd55917b624a247dc36706c625c23f4c1d50e8e0e3a3e4c291230a27423dac3630f91176e14889d10ade466418f80ad22fa51b48cc874728d60a52148c9d1125a1ed43f4891b11f6238c27683a10746176c28c8923256a466490091ef060e1d0c3a39373052224966cb894a85230a446528d9712690a465298a4b13922f9c8bf834f0521248e2bc82e1004a0ab4491920112e225b465290e712a5248e28e85670af215d431886a504da59f47e045db80360b842b78211041a159c2bc8025055a248c8cc85db23b604cc900869f1d1a3a4a491c5670af21474352967d1de523ee48d8d97256e24a447d89230af2159c49285db0d3e172434a901092370b8448d8d3b251623ea48dc01b0ade0844106910f034e4b423f4c7b513a224b447184ed0fd2246c498919885f30be41064931928e251418f85790ace26941b283230d3e2684498869503d23c724a3d2b524d634ec4a78947063e267a4a7c31f1335251e8bf886b11420c7c4d2898713421b841a7919a928b0c7c4a7491baa5615e4012839f0746244c48181d11af64c7418f9493123623ec491842f128a4ad415788ae928b248c49484ed0ace15d41cf83a311fe18c41b281e90c1244447938f311e56248424985411e651fa63ba920112060744a4047b593a224b4ab28945256a238ca9587b5014a28644d887e9194a28523dac945256a238c27687b50fd306ec2bc8025055e1fa445789a1134a261c3ae86e106aa54c44c848af83a20c7c089929706011fa601283a1074605340a8814f137a261c275831f0226446a3dad52b0fd24ad41d083a30f6a05340a8814f137a13ac3a191ec8fd30e7c1d185230a4e14a45078a07098654ea3dac2e1256a06eca95801b0ade1ed443a88af0fd2041c0868947136a295c1068b26936b46341aa81531496332c50a4947873e0e8c4e689c913720c3435794f7096612aa3f4c36f0f1a06843d787e90fe6251c4e683670f9226d24a3c94714b60c34a7c494785364e2a3dac36f256a06eca9587b50f6e041c086894700360b842b7820d0ace004c00d856f00f6177c8ed893f2aaa24d2593c01b0ace15bc009894b00f6177c8ed4959873e0e8c26184aa928f295c4ac839f074649e493789471461295e1cf83a31472251c9374959873e0e8c945926f164e1d1425887b11371251e3a284b0928b2564471952b231a251c52b95851289295e04a89e52696280a4a3d28b128d293e1d083a3135a312c4f8494791c602540dd84ed2a56159c2ba8631128e295c71d86091432029421780c521f221bc8bf9279149d295e04a8a1314ae46349a58a48928f238c2b385750c6202544a38e0b1c7618240f4894a928f56144a35565a56e2742930c99b1af628c246cc8d91af623b2496c8e313a249844965371a6e2292c3b58a52a6e31d943b38a48a663072c1c652619b2e47bc3a381cb0712006c2b790dd052a0c7c106492d925a27425edd5d1149d2c9e2168431142525064818d7b123524b648795c507420e741fd842917b655940dd8b27129624b431489470ebe4ad449a86e106aa053ca98893e925b252c30383a1074624b48c68369128a4dc493089410db2138a593c3a1073a0fec5ed9565003615bc0098b270cca01ec8ed948704192c9eae283a1073a0fec2148bdb0c0e54ac2b385750c624ad48c69331037609c411e8b26a6630e841d1933109c6068c3a1838e964f589c593961314ae1ec44e256138c6a584a593c9b114320d545935627949e55641b38fbaac27486c27f95d189e62912ae5cf95201a0b0c7764e279c7a389c1618e0aab8b2f6c31283a1073a0feca95918d089956ce31a9228ab0b02540f48e0aaacb0e741d084012b0a4a2c2b385752ac95616ac2931d256a566c5ed8629133e271452b8ca514a5566e3178bdaab0b54ac327839d07420fec93c844caacb18c43ba926eaab3556427c84ff1475556649084f1123d553eaa7850109fe288aaa7c91709f62482a9dc115095554c607e8699117d21361d083a30dda2132a95c64b073e0e8405c8426aa171cac3a7866ca4730e741d190c7a18e426423990cea29318fc20f4a2b8e9a24f2514c15d26610cc648b8299aa164bf40ae8a2102b626d48a488e903860a644ea920114560d3ca954299a5fa45244748bdb031a0574510815b136a053491c82990c5e28aa14cc76f136a1b9c2bc8567004215d41cf83a312ba095490a83450ff21fb41988299267e26446bd8a1f14521a8c25c9019026e375291cc1c5069254aa8a4d23912ba063497e815d1442056c0d6839d074210041fd862f085228ac27889b5229227541a49232a29345240999198a4734bf40ae8a2102b626d42b380210aea0e741d0825904aa48e44ea92eb080248043185239873a0e840e2876f068a48e44bd9235144e0e0c3ff889708020fec3038429087e574431a8a048e5f02e439750e7a1ce47baa95c39d074210041fd860708524dc2a91c9911af6287aa85c28d144552b636f921f0eba1a4c429954ea9531f3c99754a796160c5c58c5499838e4da2a43c1d10ef2520618f8390a8ff071ca9d542d86924cda780d499030d39c673882d51d25) (ReplayFast.packedGroup 6 0x27f41cf83a30a710e0e7278e591cad0a661ce83a10a2e0fea04fc9fd13420a643b8838314761d9c1c981df12c6189c26988f10386195c214853f10da229c04f86c28caf134c51d86fd0cae1b0e97789d08caf268449888f089a7189c269409f93fa28ec3b389a1073e0e8c49e84c50ea235ec336809f132d134e1ce83a12b590e4e3b3839d074218944858a0b072656b447843939342559c434887522e2200c90a81d52bb625fa1c1c29913f227ac312839d07420e0c28e84008707243c27781bf134227f432b8e16853327ec9b886fd06da27f44d08393053228844678a3b14b6148c1c18a0b2a560a444bf88f10c6e070c21887eb190a322443492290b86171c3dd86e30dca44c21c1c52314b60db44d0863509a61eec37186e50706247c0df84fd239a195e435916b2aa90e0e2158635119e1bf452b89a12b7221d4401886f112e07141c98383245219641a285c30b8e44c2269c42b134221a48e695b914ae247a14cc29913f11146227952885334dc44fe89a108a2238c14882990c6a18dc5028979118a13bc0ea898f0622517214cd37113fa0e7c1d184d3053214e635686af2a450a661b689a129b6245c28e829889a74dc422888e309a610ac373852506da27f44d088c509de14dc43487bb0d520e7c1d1893d2a8227b2269c2910dce14941b689fd1342281446284ef131e1abc3dd94db10d2244c29b8429124511460aa86e70a4a0db44fe89a1038610c43f5886908a21ab429c84d288a326843f588690a4a27f41cf83a308a2287c6bd89910d5e134e3dd86350c6e274c502445193421fac43488530862070c29286fd09de346426984510f6e233432b86af0f7618d431b8a072a5625f232bc9a10fd621bc44b88690862070c1c98ec10f76195ca1c86ab0bd2171c361913118de32140ea89728f6f26843f5887510d2070c1cf83a31d6a3b043dd86a90962041c3db80a3014a3ae2760c6350c6e3ae64c7952b12e53ad64d087eb10d2070c35787bb0c6e25dc0ea831118dd260e31a863913053ab6188915894b70e7c1d186ad0d5e296a43ec87d0b9d1ac64d08393038632143584ea7804a004c0824e8d838e061272cc4731cb13896a3c95b89a8326841ce83a11c4a25dc6428d4113f538964d0912b10ea200c3b3827b03aa485494d835d1c49394e471842d0862279448589fa9c4b2684012801b0042004c4878977135a0c5ca8c92e912ad385e3b394889a8b1dd4a6e4d418c4a1002642c1c31909345e18f939499970d6c18b845493bf0e841d187bb27661b7c4ef4c879eda59fc76e4c738ec24d348ad956697cf0e7c1d186ad0d5e49825edc5270a4a28ba148c39f07420a424c7c39f0746263c6bd8a0691b30e7c1d188d8964f312c4e649358ece26841cf83a30da251ec357893492e70e7c1d189731af625f24a0c39f07461ab4357894094b728bc6bd899694af48044e84a538c6a3512525cedd282e3e7a51ac1ab028928560de92a493c70dac1b881d51301277e51d8c4b1381276e3b6865893af18d431b8a0f2a5626024d0c9a113d612dc4fe49a1934227b24ead07708d241ba4e9d52b12f527269f49664937328d497588ec934312cc4d049b58c6e284a4d4d16b0ff60df24d2c6df0ec61c3a4d0c39f074654ea4aec0951a2d25660ef895904ce096c712495983be385c1308ed891ff3bac7b9825d1c6906c60d8875891f7396c729480b9dd6084c7a747cd90364bda198c15b0671077e775839d03be41ac986880b224a1f3419883a320ea0e84839839d20d615e40128567002604143528ea70dfa11d4a5f895d0c5e41f2198c3a320ea0e7483585790ace05ac352851d20f211b419847cda0fe24ec16782d9206e04cc75341df9dd626840ef82c705aa0b4c4d2930d101644943e682d305aa15e40128567002604143528ec28f9b009400983a10dfa04147618eb50e4652fc76041df93423bac2bc8567004215d42b783a1058e0b4c4d2930d100e1f344ac88ff11f60d341ac884d03aa27444b1825303b2259c27990b703be3e1a4acc39d074210043178959121d269649d839d208604cc75749a19dd624ec1d089a513420b1c169904b02663ad24d2c93b07460b1c169905502663ae24d0ceeb13420b1c16a82d3127615e42b3851d0d4a3b0c099905c934328a4aec893b058e0b4c82d81331d7d25c6017858d190e40824acc367140524ee7758ded073e24ec1d189591f4a08c44b88d7b13da0e8c7fc8579004a0ad47c982af064e293c22789ea92e3006c2b7898b041e0c240ea49599bda24ec4ac896d9f260aec7dc49598af2009419082ac9277159c49d8eeb2be2088c7a791d52005253e2c585548b57164c810404f8b56013a4a5c39d07463ab484d8ec308ea43224a3c74d0e4d25162e0866c9263070c3b789310a7e21d4401886f21f225141ce83a11406189c1fe4945920e24c43b789452cca2794010857504a64bcc012801b0042004c7b8826112ad251650187710c4a450a49ac9a51af628e2498c429085a241c4f2492d93a24a2c31289d10ace15bc2ef8c7292472134010839d0a3a1baa485c43d120d0ede0e190fb076d241e1cf83a122911f260e184312435176e08a8958852310fcad041d58522176c3e481d512160e8c1d089071896275c0a889e30dbe248c4ed876106ce06fca9889d4920f241c491cd410521241e14885db0f92)) (q (ReplayFast.packedGroup 6 0x26841d083a3139a312c52284ef06da21b44538935062e0c6449289d0852327ac4fe86e3052227e44f58069013e27f44d08767140613ec268836d10d622849d78a4e89a3027c52789a113fa01a44f584fb06da21ac450886d114e1d9c26882910af2159c34e86df0e1e14dc26989ea8a6f26840ef82691e69134e4fe89a1073e0e841d1893d098a1aa43a287511af6551c213898b060e0c440d3839113a1134614889eb00d2027c4fe89a107420e8c50c89b1141e1d74625852309f60db4505886d10d221ac43886df108e229c42988a1275e13444c786ad089e125c0cb920a89a31d744d0836f0d5e1b3443b95470ca20c1c1888a1319ee2742148c29108762792148c5db13d601a42bc85670d3a027c4fe83a31406126434990be80d327ac2688537052201a404f851f098e293a268c70b052201a432b84290af2159c34e809f073e0e841d190a9080e134428f8c4b138226c448395a10d8513464fe8a030eba0e7c38585790ace1a741d190a90cae101c6c880690852027c1d085db149e279448789ed083e1ab4319954c852359f403485790ace1a7438884d107460a4486544d1813e0e841d1891b2a9e2c9a148c42909a6195c2bc85670d3a13442038711134211b491c839f07420e8c14884c48e2315e42b3869d013e0e8c2ed870b1406293cb3089ec8e171b8c4fe44d1873e0e8c268848508e6429a268c39f074642a423690ac852320c44f240698e1659f42bc85670d3a01a407b83a3073a4542034c4d3073e15e42b3869d07460a4485489a1219205ac32b8ebd1cbe020401b81351c0602fc02580688523144c28c86570af2159c34e89fd09a21e04227829089a314642768429073a0e7c1d084071ad60ff4838860709a2291451d842d085623c451f92eb0c5227441af896289a31024268844f140600044d0839f07461d749d788bd116a21c43dd86af17ce10b421591e911b2274497589b91af6267a269c4d30e16144cb3e85790ace1a741ce83a3212e134c38583a108520e7c8448781089e1464148c29112162792148c9e508520e7c1d083a3052220c4476871114611e06214839f07420e8c50585190522242c4188a3b11e21c462188e108e1710a4372c39d07420fea269c657085215e42b3869d13fa0e741cf83a10746134c372870b0e221a4c494957509ee4254843844f080e28e44188a188e230e741d1909d212e132448f85012ae91c2e2bc85670d3a027c4fe839d139a26f434984f521391b962bc85670d3a027c4fe839d073e0e841d18c4b18c227344d886932111134e2bc85670d3a27f41ce83a309a6425c371c6931405134e21485790ace1a7404f839d073e0e841d184d3211214dc28f8c4b13622704148890b0d87237421889c48a6f027c29b44d3813e27f41d083a30d2627346258a450a3e113c26946578af2159c34e83a12cfa3faa29bc5db093327b42278a4e87070e741d083a3211642cc23990ba86db1d9c29b42b193420e8485890bb0a8242e20c9c579004a0ab49a84155873a0e8c1c141538e2247848f4409f813e0a340aa409f8cae27f40a989170d2615e42b3809f0d3a00941ce8013074604141a791c482ab195c0a9809f064e27f42bc802502aa248448b853b13a20abc45787e882ab195c0aa8a290562288c51d84f503250ac60aa8a290cae27f41588a2109e212646528990856328a44fe86570eba1b842bc8567013e1a7419389a1004a00842ba839d07421a4c27d853b093207541588257205e3e24194870f117a0fec438953482ab27ac276851302aa27f432b839f0746064c1b686a9126d0db627686c30a461a4c3ae86e106da26841ce83a110ee1eec43888b50a6e1c2c214860707f91b0e29d89d103aa13b43ae89a1073e0e841d186330d861b8c4188427085206cc29b84b110da1d144539547060e4692371c983136a25e2361c53b1a76274229dc6e1038a50b20c9c65713fa1264652899a82ab126432b89fd134205540c98a3117ce28ec4cd839388a2211442a41938cae27f424c81550dc632944c9415597b627f432b875d0dc20db44d083931446288450f89910f0205545028193100221dc31c897b03aa0d24361449993fa195c3ae86e106da26841cf83a31af62f6c37283931446288450f81550f0228140c987f3100221dc31c897b03aa0d2422a831b06660c1c49f823d2629064e43888490fee14ec29b924d0326101c24c4781934254ac148890b12f623a451387eb0c6e46ca372c39f074635ec5ed89fd0cae1d7437085790ace027c34e836d07421a4c3728a3117ce28ec42a844f0fee42d485488770816275c507890b14911b9632b89fd0d260e7c1d18d7b05c21d7437086e3145e05543728353266e1c3c0e288b503aa1fb494f89728dcb268426281de8dc72f6c32b89fd069e231435686930eba1b8499b870f0386071445a88f103aa4ecc148897f0c72282a361c31108a9195e04f8a028a7335ec26244d38bb628e20a9c09f1406054c28089ea82a70d544fe875d0dc2027c19389a10af2009426983932cfa0abc38781531176264445386d1062e22bc4e844d38af2159c04f869d073a0e8c8a8816b1d4d027e426809e85331e04036409f93d6027c14c89f109a627f429c844509ee176c373852506da27ec4f687650c6a1ab443d88988a73027c146890e89a7279414c843b013d0a6614c809e8727) (q (ReplayFast.packedGroup 6 0x25d40f181e521c21fa2422c4bb2a491fce35483048fd71d8c9a647e992ea0e4c39987e90fd61d0447a842d14211fae2b485710422078c2ee96068fd325d4399821105fe078c5238741165e581a3dbc0a505dd1d0617f897507261edc3a088f28f6f0bfc4ba8393086210bc50647b591be236c1a388d08f0349f491987418856239238ac34912a11c4e38988fd068e2542389c34506ba2412388c95513c20d4c4d3470b92d227741a289c28df3079c0f28339067606b43a788b688a3070452943938172192c45b42ff851a25d49d481e503c60a3c0d381ad0e9e1d1c997857b0046007c2bb82ff07c6142c2738551098646aa17fc9750e6623844ba93a90e8e07940f1828f034e0e4c3a781ad0aa212cc27487512686079c1a082ff121a262435989ef13d226ac22884f7108a226217fc9752752078c99781e521c20a3c0d38751268615a4008874707261d3c0d690ff003206cc2a8857b004613a423182ff0966079c1a08633143a246451684f70e161004317895f012a38da1c9c9750e664ea40f1932f03ca438414781a70ea24d0c0f381ad0e9e0d040d987470c6615ec01180190df212cc2a092550a16118c17f870b11ee235c46d88ef11ce0e4c475470b8e161c444808905123a24541c989268e231c444dd89851366270c4e5836f0d661d7caa647118ad215dc0f2871104e218c2388c1e51ef256444b0896f129a256c1c9c6b307251c2e50e8a37136e24645198a2d0dbe0d543af814f037654c217fc75105fd1be6307857b0ad215dc2b881e507ea3de4ac895708dcb112494246e39f02392a361c1e526b91ac627c89a48caf15ec2b486a28bb718bc139436d82ce0db22bcc013039e034c98092e48a73172429c45758e2a1cc4389456f8b6608b48db456789364c4a29cc1c5085618d414845378cbe199ca4644d3987e2bb427c8c3289a34eb446144998c8231d2233c5930b0a3bba205c04100f50dfe3b1943306fd0e8e8718fc0874311fc2359094873f11ec23c8467212d0e763a091e6870706fc0de81bb15090db60f381e50df20d020a4c013036602cc05b814916720512158c35b06b22c0a148c76d2459077e0e18431257d07563b78e24832704d411d41918d6611420aac4270899027e64e8c9480d31d3c394402586d6054469440218d2e0c5c86a401b8062501a009c01b0026243c4d089fd032227e404f8a4f1c2e21d44018069073e0e8c01081df098a46146bd89d11d5a262a010c9a113fa06444fc809f149e385c435916b037e27ac27b81510f69006e0098069013e468c4d64013832226841cf83a30026006c0ef84c51af601a404f851d2b36064c4a9401b832201a44fe89f911c6394c28e8d408027243c0c880691342004c26281df003618949bb401b934224ec03281df03224dc400d952b03aa2a2c06488e2803700844d081df04b215d412989591ba9004e03485790ace0e7c1d1811509621d143a6829100260fd41b6401385620a440c88579073a0e7c1d083a310622a2c1c183fd2792009400d8021002627ac4718957012a05521c1c0690c5e0e7c1d1811509621d343a280690af2159c1b6c6a30e4d0ac6148839f07460454258874d0ea21d143548d7b00d2189433880690c4a10a4158892d00d21c9c2768691128a06f44fe8769032226842bc85670aea15bc36688ad10e20db44cd896706ba0e02158c0690af2159c35191c685230e7c1d1811509621d343a280690af2159c37282910c4a5692148c2b105221b0a158c09f13590a460c8844d2a5610a49b889fd134227e447188cb13f625dc3588e168323176c0c8809f093227aa0c8c069013e009400d802100260e8c915851713d6293c47189ad051a4d8c487895709ee025472e406994061b0c4fe82910a521d7436f89a10af2159c34e806913d61a4c1c184f50dc614dc9d788b503220ac420587bb0d5e195c26890cf0a72262a268c9fd052214a43ae86df134215e42b3869d00d227ac349838309ea1b8c29b93af116a0644158840b0f761abc3568657218a0fd486085390bb6264a1c1c53713d627f4349875d09a20a4429480690af2159c34e809f073e0e841d189c113c62f9c6258a3b09ea4ebc26988b513be102c1c190b107ea42f229bc53713d613d436145378a6e195e36186df0cad1b0e04f8a4e8caf195c4d085790ace1a7403489eb13fa1a4c37182b105220644205875d0a521c3c45a86c30f751b8e6cc8d9f0a82361a361c9eb00d215e42b3869d13fa2684012839d00260e8c14681051282252c8e480fd0a823ada0c8c9a1073a0e7c1d18191215a1504851465793d627f4349875d09a20a44294809f13420e841d189c113c62f9c6258a3b0dbe1c3c45d88b5114e277caa3863913020c5c0ea453793d627f434985790ace1a7429b86570d860d6c4e846c389a20e8c4fe8be713c61d74148852913d626841cf837b03a207544c0863913be2294aa3830707221d1449e46578af2159c34e89eb13fa1a4c29b8539004a0d6c4e8878b026e0ab473845398a720d6c97c89d08a730e7c1d1853889a742b485183f5215d13464d089fd00d227ac26884fb06da21d4401886d114e59f404f8579004a0e841d18ccb13a2134c1568651130e312c4cb933521ce240a328c6af061a551a269c9a113fa01a44f584d109f60db443a88031996345c4e844d1acfa27ac034809f13fa) (ReplayFast.packedGroup 6 0x534ade827d06620bfc131828302a214940dd81e703ca00648ec814f098e079c0f181070046253417e830706fa20043d9957312b5008e083857b004604344af81d30986118c9cf956d095509f60a6833105fe098cade801904fa0a0c4b0862506750a0e0dd825f0146079404a8b750fa509f600c81e703ca47640d0c6c312a1053e12f80a306e21e340d087f90fb6599439a87690506271c11f896a829b0cc417f801904c61dcc17282e9029a28f4376850d0cae1ca20a6c1e703c6421412f81bb014600640f291d906e215ec011876d247a1fe46869171231209f43c6814d029e26ec28691ab0c2509f612f863703ce078c1b88107060a1aa43dd827d0683079c0f2801923b226aa174c1e703c60b9412f833105fe06ec051801903ca47641b8852502a20ba431b876d247a20043fc81a1020e0c1435487bb0dce26aa174c2e92cca1da452842e983ce079400c91d91386097c3fc87ed24da56f44b442e584be0cc417f81bb0146098c0f381e5003247641b881e3068e14940a882e91386267452886e70ed20c4435796651002570c0d082e51e890ba60a88525098e097c0dd80a303ce079400c91d906e215ec01186370eda48f440087f9034245c44338341081a261417482e50f76409c26584632045103612f8637247a1fe48b8886723121fb43b6852501460dc48aa82e713110d1e19882ff04c600641a38d0d0a2e097c0dd82ff247a1fe48b891890eda18dc00c82630ee6079c0f291d906e2103452089bb132a1abc11f87bb12c21b649c4440d8032098c3b9857b0ad21bb4b3d434780321dcc4ce8a51147a1da418886af0dda1434b3287290ffa1a4445386d109664a3a1a0c51700310cee3b992c0866356f40f381e5003247644d3834112a90bfe14d82ff068e0d4420642ff83ce079400c91d90536269cade871285374634131427f84e618bc00c427d865a1332131c263003218bcac882638662079c0f2801923b2097c0f1833b12a223f44b2814f037e0bfc2668f45065a09fc13e829b129a098c95b895485ff079c0f2801923b20bfa131c52304be0dc40f381e30ede4a6c40087f90342098c3dd433b83ce079400c91d905fe1b0a198c019256e0cc419d440f86420bf219dc1e703ca00648ec95bd067625521b6d18500310cc612c81e703ca00648ec82ff06610d061a886c286771c4c7b7433183ca3dba00cc5db06760d0412c801903ce07941af83690e220cc4484433b868200640f381e513c20cec1a2835d13960cc4493433b8682097c2bd81e70ad2079419d89cb047e3df476a82c30d3e3e1219dc1e51ede1be4183801913c2097c0f381e50672056c49381bd06fa1fe41b68a430a4a103c4d1833b0db20dc40f18a590ed21abc3dd827f1e891be61a0825f003227840f381e50e1608fc4e5836d0672103c0ad8a43029a268c4938525037a0c2437c880106f91c2e0f381e303ca3d047be8f7f05c647444d144558686115237cc25f06e2079c0f181e5061240547ae8f7f05ca09f40d042e98ff245c440083710146070443382e903411ace40192b888ab0c246b343418032079c0f284552b7a25bc2ed834106c20ce40ad88fc8bb715ec2b485db0d3e3f022edc1e721c513360f38f8c88ab0064206d5bd12a90e4e40f8d7e86831c544aa42698bba582a131c6a92aed00660f381e52b7a365c206892b00320cec3a18262803356f4206825f0032365c49581ef03ce078c4a8826905363d6200cc5690aee006497595bd0c620d041c9440d8ad215dc00c92eb2b7a18c4206440f83ce078c0f2833b06721d343c8440d83ca3de21c9c1e51ef2253200ccd9700310d060f381e3263d098e12f857b03ce15a40f1896f03a20e444b5869f063e1a544a681ef1eb63d9c15d8ed08033004400c807b0ad215c449c85df04c50ca62bd85690aee15c4ab84327842a378a12fc97503c60794a6a825e85ff0bfc4a8836312090bfe1a5834d11f909a6134834f06ca2542134c96f0696272a131c1e323b5097e4ba839305fe097c424844c84bf25d442a825f0e661d0437c842d109223d212fc8550fd225d413181e703c6079439993a921c20a3c46986330e8e1d3c47a81ad068249bc46d81e511be0714ade88d5068a3dc4773825f1139098e3f4897503ce078c0f293a9051e1d443a781ad26860d041318933125e0a6c7c8426392ea098c4e794ff2751098e42a80bd0a4625d41c981e303ca1dbc131832706521e0494d826927520a3c3a8863301424d0c426898c8653098c0f381e51f220ca47b84327864e0dec0f286f9109210341a4870b0bb62952206c0a50386078c0f293a9051e1d44319874f035a06cc9a1899d081a0c44528440d8ede0dac22a9231258a200427684b31052103c20683b5079612bc2748a33147a1acc08684cc84c725d442a826303ce078c0f293a921c20a3c3a7957b13851be61c981e303ca438450842638ede0e4c0f3826324664a6c13489af06da282427984f112224d4450b426989da1dea131c3930df226bc13195bd12a1098e0f2887725e2098c1348ed690ef079413082671dad215617f8975072628343f489431092291c31a852903ce078c0f2873327520a3c47987410ea21d1c3a780a1035a4d0c1a08999137e213493789d8909b0dbc0f381e303ca1db40e08f911ee23d3419582e7865a0b9417391829093078c0f290e08fd3)))) (q (q (ReplayFast.packedGroup 6 0x265e0458087123d26565f6842f17ed202e4058fa4920f18ec48349938d0e0ab24c8c8c30b5e177a2ffc5ff07c5138627081b0931f29a42168b3492b70c3c0f7895a931b5704540498b9532306c2168c3e93131bc427449878bd20e642c48679226644b24c2c4450bc1260e7758e8305823e4a4c0c40722bd25fe16982d51d1525f6af581e912e925ee74782d9058240b2424cb8b171a2e0c5b88849170d0f7e1ef84e492f33b741648e6692ef0b1c15a8f8c92eb2e2c5c184b9170d25ce27f84f115d525be0b1815f004d25ae22488d492d318fcaa544a7894e4c1a4b3c1c700e2055c0dc80a90e26061a4b2c1a72521258e1bb8113037125861bc8115038e192441e814100ee1e424afc1cf015a06e24adc2271c464562419cb3f14d22cf4419931892b30ec436b4957a37e17e41fe45518b2a58aa286c7730a1a15424aac7730a2e15424a9c1d3022a434202ec05d00b206e24a8c0f30d1a36aa176c03105d924261bc8377121200a24a6c1e91ddd252e3778728928b09b47ce4943811206e24a0cef3127f40441118df492771a74465867d0cfe19843348758919757f434e452b8a56232a2dac52b0b69237e29588de917714ac45d45d18a56174229bc52b0a6d17ce29585f2926f14aca0049358a564f9a499c52b293124c62959380925f14ac64f47e58a561f923d5c52b0f5524b6295966a925714aca4549298a562eaa324c52b0c911a262958688924f14aca4649258a56436a491c52b2449248629594b4923f14ac88f491d8a5652ba48dc52b227d1a1e2958686923314ac9b440ed8a5603b2385c52b0e15014e295805290e714ac43949178a5646d245cc52b1171245629591528ceb14ac33a40e38a56038a3acc52b0eb106e629581b892274e0cafd4911837a0d644d48022886f071ca50814486370c6c25d945c80d7101c025806b086d243e29588cb078d1a1629581e30e2e1c7430d91b50af90c162b68685060a56a4932490d8ab60cba485c055045a497a484cbc103de2eb2483c6170ce124161359416920700fc08249018062502247ec5972855119623283e291ef0bcc99e48f5a8b630da176c0bf05d923ce25c8c308a57475c2958d2691e30c6ca0847a78b2e356c351452f814a18d430487a68a5714ac29791e49093071425c86ad109123be5ca84f1171d23b627d84ef173123ae55184fb156123a600a807a91cf071444e48e5897647322edcd3f0bb5238e38887f291c3185c310857c91bf022409c961091bb4e8c99d48db8b5a1664a3883c690fb4f1c112887c91b3165ca3a48d7812a4d2246ac77122f5234e7078e49058638fa468c6ed2a05233e7458e750586399a466d16b02f5232e02f9494918b13e489048c1812a49da45dc70b030d22de046860304a522be0e391bd03092266157901890f702dc013487786ba48ca42ac1c3266d21369d184232d0d174e2b885690bbd018e2b885b30b62018c01345d18afa21cc2ec45578ba6155c2e845b58b6a2f52424c3172b7e4ed2009c013213d207e00993f8900b004c95847f380264cca3f4c01316710f8600983e08de3004c37843b180260ec20b0c01302c11f4e009880480fb004c03e47b5802659ca3c8c01325cd1e06009962e8c93004c3244619802618623bdc0132bcd1d0600994848a5b004c29647358026526a399c01325c9055e00981568def004c37b471580264e42389c01325411c4600991928bf7004c2fd470b80264c2237cc01323a51b9e00988c08d87004c8b946b18026459a087c013021d1aa600990f6804f004c013457d802615f232bc7030ab1184e6e98eda8c171d1430745db805233d410d8ce48b571d3c33941b1835e06c20a9c76302a515ee1b086b08a730c6c29c43a188f60e822bbc63713b5133601b83a8853b0d84692410982120a72265c0652921041e2bd8106813f15ec04f440f807a16aa206c76f2b710f066478ce086fb02dc1e0436d8c82373a1a3c6ed2a710d062c78d8c86630444b46432d8382575a195c4412d110ca60008cd485ff000468f42e98002354a173c00119310b960008d8284ff00046c0427d800233b2134c0011971098e0008d8484bf00046b74219800235f20efc0011ac5045e009827b04be47aa086c3072c35041e35b9592813f1adc08b4023837a55ca00fc09f1d8e3b7410c8dbc8033162c30540118032008c28e81070ee218948b18569003e15dc008810d07c610f4b3c410d820e00643128262820f0d040ef8023020e09fcade826905ca09f44aa894d021a259494d87f90fda4e5c0ae933f12c10436086810685cb008c28e801884d309a414dc1e703c6008c00c851d21d6103a134d5bd04fa077c2b481e30ae209a4495427f86da041e01180192402079413f810685073edc2368fae820f077c266827d0682097c1b881e703c6079446a896912aa028c31b81c10eda48f47b78f451a1a1fe4195832d0f1a0b9c3dd81070fe6253213ec34103be097c0f292d883bf56f40ef832884c7008c00c851d0ad2004496941df8682097c11f81e503be099c71041df83ca3b4a0d0c0af2209053e710825b1c1505363b581de8047053401195bd0d8623f20a6c1e703ca00648ec8023120a098c3b9834323162422011d5bd0046079c0f2801923b20a6c0a688d50f6a1b0a0a6c263021b48ac00c402384c6463417f81e703ca00648ec95bd0342) (ReplayFast.packedGroup 6 0x478c6c18d5b0ba626443a8863d0c7e1be42cb8d8719761e1e46187869b0f072409f813329d64e844ba8d859dd63a0c16c9006932336149d0813f132206dc9024d858392361465d8d8713220ddc1878d06932332ec8f181c90f0e04a41088d830ba6356c03a8071039e264418182fd0b2a1ea406581b9157a03bc1574d879b0a202c6c180711b0e423410896810ba607244ba89b10e8a0ec422490f29b0f073c2214d85a5d607246c18849027e08440e78443024e2454a7591dd08921ea26c1c1c91b061d4431e863f0e9204fca75939d274225d26c1c749027e112c0e48d632c1d1e1e5ae8b550f0e2dc26c0ce67042e39ca554c15d155135f61ac8ac69adf06f41c24d6b8ece1a5caa888e49acf249c9824d6397022e1c25d8b8a9abb10a40ea4d538e9e1caa554c1af0362056c5544d3f971a0d845634d319a6234fc78d821f1bf934fe11082251b8534c681d8f03044637e25e7cbcf1e063b3410d8f1a979f34fc11082131ec92b163a68ac496c303b4231415f82be1cca4d8c4b313612d6e4b1808b0e650c3e5ad8b7b061e2d8255ec3751a612aee5b895cd170d245e014891693af2dc49628b8691bb2e345b88ac7053a2e12416c8dd21091b9627a8b9685d72f3c1a88ade8393557455d81c925d649720e4c26d0c4a09b40a786e504b211240e489d71579072612c814f04da17e40e48449297a193c7de85ab05d63ec44168faf07da0fdc9d28fbb09d2134a416c5a71dbe38ac01a81e9139d0bae12c814f04da17e40e484490dca193c05e92fb14323ef47da8edf05d63ebc1f683f7109a3eecb058d4085d74c342f888091e8a20b49f8968683930baca9381c892e7081c150802689a7134c4b98af309e630e26a0cb43167a13fc55f4d3f9eba085c81d4d3192de26fa694c0110316063401f8790812f00dc04b84cc9a4f2d0c1af8b2a9a4b11849074d1f89fe2b9a68cc761240d244e489937c8d7324b4b41857c8b7f1ae42df4d1784263daa686c641238533f6779825d1ef533d6b068e0a99ab0dd40dc4abda3c6335255dc62504d920565618abb06222af221cc439298517c601e85a9042e273a041c5f10106101c40a946499db51c484640e3821e009c071814499cb18041284cd5ad02549c9334ccb9656573459e4cc39656075459e4cad995a34c41358ce099732c7c7d24c9f9986421264ecedf1f7a088c6f147b581120954129815f0c821ed264cc7710e4d325673c82d91f81096e12d8f70829f4d740a7826704c23b4a4eec25927b22772647cf9d1c52099c76e426d84da3b7c715826b1f7d3226b41820e93bb33f49af8cac935327744d482cf1d6d31d62fb9104823b04740d9910498df281c1804c07940e49ea602c91d23b92e6609a8b9881eb1a1c07a4be788ae52725edc3fd0806142ca204bd58396524a5d5c77703a655a2302c6050af92e6609b8230971f2c9c1184b838112095236ac7650da92dd62c785932a1e3cf259cc5971667249c34f4b2f94163b12593c5b312492c0e79c9122922b16c4b4146f386ea1d6448a86f2836b1d4c0da84ae958b18141d84ab18be618c2554c5f30df52a8e3b8866c8a6f166c29b86a4950b18ac30d8a0694b7249c9a24a59a2464c4a52bc6892355295609e8137030d294e1ed910494a32fec34a8bf8949f06a40db80ce8b571d0c2d54a498ac22492523ce610d8e398a522c52b0791290e02e82069483510c1e34a3f85ee1d6251ed3fd05591536357854c947350540d38a389477546c22e4a39aa4e15ac4924a37940e1d624f0c01513c128ce59f8b4316822afc9ba8b3c94632cac9628b3c945f03641fa81d8945b245c10646f38de615f24f0c00b13c128a66ae86b90af9289e3ae88c492f73a3c4bd8efd1e69288e2b98254944329845418aa529be2aa242ac1c310aa1ce4a144a1f89ea301250ec4ef09f6301a475c8eb09de13c45544a198eee541250bc1d11241284e8ce84009423135ca204a0f9c8a1b1472340f58d1203d2506c48b09124262505c481090611f484e4a099d3e418423b9056940f1aec35b857c940b05842744a038eca1d9c61d49fd8bf215f24e3c5a7138d27ee044945e93f32ed41868bf8894f1e04395405f80be129a4f8c085017527a64f489f121061b2483d49f18d8e1b2c83f49ef9842567457349ed812a2b724f5c125026206e24f4d03d20761b1481b49e5a9a2533a17cc5bb05f1278e0f680290d0e0bec2f9857c93c3005c3da4189835a069c0c449d193c2274456e49e186be0d7457949df93be0d7c1ae8b0293bf300c1b48ade93bb26a473649db80ae5a1ca06443596660d741af8ac4875314d423c84352a1a0ea24ecc1c71079275e2ca85b3045a177a4e0c61f0ee214dc38b89c093a71c7449349d186d22fea4e7c585299527369aa88df810a237a4e5c139024e06e24e3c5852846530a4e2c43d0785270e17993ee9383245c2be49bf827604a40dc49bd8f2206e24d3c0e7004d1c2638187091f81184e4d386129377167c9ee49b98d621c924dbc2cd05a23bca4dac6f10bfd268e4d18a74936757847fa49b1a67225d24d7c1a9036e03524d6c5d511c126ae37884e28f531d143a8867087370e6c3d449a9859a0b4479649a393462dfa4d3c2d91d25268e2168b8693434fac649499f8b1a44b489d9020933b1aa4255499b90a212f24ccc26b0bd21f8a0bfc5e902fd)) (q (ReplayFast.packedGroup 6 0x2c645898a630972523a7becb41061a2c827bdc1a7241129965328a6c948b16c45224b179226007c2d991dd162e3cae1368d629c1f383c6d44f07a1be3c1c7958fc09c1f391c1118e0e9e67249c3514b179e663e92587cb15162e2c3c55c93f716213db648e857c878754041e194a30b720c0a7b2c64b01720a5a7aeca931eb702545764f59a7860ff20b4c01502d201727a8c00d21fd3d3e6f98dbd04d6369a7a0c5850b16418a79ec33502d139262038c1493372034362899a941f283c7244f398b524102799cded043e3baa32ac6090ca93cc631b92289e5b4b2c78b82cb1e693cae1678ede9e133c2481b82d520b93c9e5e282ae9e0f437c7ce4c778e82107a604d5d7070a302463b4ab7956e2fec1b38adc965f2cbc5054e578ae6395a5e9cbf90b922fda55bc35b06b22bca54fcbd3069e302a158c2b117dd10ae55b842b156a10bc62e442b885610c454f4efd885656ca728c46b1ca12b2623f846b20d1277e4ef8b9516e60d845644e179c2e3c6a76ac71d0e2e28da6fec1ab1bf931e676a8fa898bf079c3c84ab7956e31e42168c5e85af0b5c7334ed9a52a3b725e2c0eb17893b563298faa9d9b507419a82709d8b2c345c585c917113a867508f0d0582406a761c59b0be61c5c31845ff8e321bb42ff84009d5f39ec2368e8099ab0a4ca6a42abab461a0c077c0ef01d633541554d919d5e3642760d23720110b1673b8fad058a3e2a75ec2d31d7907de2d481f69d7b0b047c64eb99dbe3ade94a8fae9d6b3b7473b82c11f151a963528eb1aac6249a57ecaff14c210c457e4d259a4a25ea6c4cd8907c539c612c8e7089af135c22f4e4f9c9e00ec01b8e089d5f26dc7338ea9859e3a2a16bc2d71de5325610b8f56919f325476f46b9a6aa053a221c443119d196e32d86b89a7f34fc5b84ea7834e109a51bc377146d3a7ea5493609c9700f472549578ad6158c4ab46bb8d764992749c4fd09f62bca419c42910653a46b0c8ef09d1f44dca244e71916e3de2508c3fd1422100a736c46d2191398e7d68e7709163e7a730c59d0765397e9bd8aec9cbb442c72e8fcb090a400272ec47f08f63f3272ccf512012085c7764e578aca18c2712ce251f9d043608695cf1f521b147d64e538e821092727ce2d006639ea133ce391dde099c7de4e4b806e382a26ec4dd09b20fea722d3470ded38fe2e48fa89c4b3d1c10b8ee085274eec02a93b9015a0a4a711ceeb1c6a099c7dc4e179c2e0b4c15d8e909c2f40a41608ea89c233a1c77782c11f2d380e2c294510759186635b86bb0c324e626fec1a503091a16315868491830d74460448d8a021232683c1132af9008625b80208293069c0a44025837a0092009c0110025207e008881e8fa700443e94649838e1922506c483141928e61438a38935b00444d643058d1a0c123f9d3a90fe51b9e00886e68427084c6834df9837e45721efc16507bd257e1bc895e92971dd44a548e58ece23926eac4452251238600888e08c3f187c30a8dd3802215f248bc1ed122d373e2939328939306ec4e440258a4a00926e1c3672a6137063b2921c92bb0d744ae4d9989ee52b22fac1bf0be91f8e13587e29b2b03c4b4748a9838e22a26c8ce771dba0b647d64d8da246080ca9f4d879dc23f441358e2c9b07399c744826b1c112cbe23c8b2e9417360c5058eb09b07426484d84891d5d020e7718ee51d8e3b9c0418ed291e339ec77082c11f1d18160088604862723c45db831318012cbe23f8b2e92af15cc4ab49a993523c1a6bec7772b5d23a600688e89a1b00443898e8c98df31bc0f182fc93f327e4184958e965b1a242564b23968e2c8c5964cbb8b1a451a125c24b04e92f763138278978b03bc0dc46139a822cf49188b2a82af055c30982788133026496e912c842700a41098ce09453004438a49d7957e2d0c1b08b2a9323045499c87530d7105f697a817c9213242459e4973ab3e00543aa496b97f212ec5f7490b8d5212b2302c6f90c0907be5958ba303de2ed23d8cc4515e21ec45ee4849975e07bc5e247b58112095a3c9c6ad1b811e1e6f78f51042a3bb2309c62902ad11265b883171715055e224928502ad174e1ad8b1a819b033406581b888972dc46be89d6839328a43ac415782ae0724586444381ee184a0cfc35b033d0c9e76f83271e89055e224815701a50be65c381d516e1055e0e7821100e201d422582f923c607242218cbb02ae1d443c344438422112c2e98d5b039e110c0ab87510c7a1be42cb8d8682af25ac0ab444b82ae1dc41088d831a1a1e4a0abc07500e2073c108899102ae0be648596812c4248d405687b512c5055e17c821113224eec0f1807500e236340898d99089648d4056895f011214b455e815702d2517c07793990601112e2248d8d1322078c17c821124ca15ac2b08c071a1a112c0e7807100ea364465d81c924ce08440f180a912e636544244d9f86320c545bd4d999b1a044c17c821113224eec0f1807500e2073c6cc9235015a257c04480e29b3308444c881cf00ea363408982f9028a078c93285610ad6301c073871512c61124a5e4d8d84222644686844b039e01c46c882f919760724106830f1b1a16ec09489b11f490be60e48991024e363409f93a1290e01c410882f9039e364499c88489b23110cb434d8d84224eec03a8071041a081c2b592350f6a257a4c8c2110392) (q (ReplayFast.packedGroup 6 0x3bb480482231bdd1d4e8c78753176d2f9638a927e960309049a24adb95b60b5470282151ed52b6e16a8223042e376a10ecb0117ca0afc56d8ec9043a3bfa67bcf1b1e2e1b1478e4c73a746081cb008059084d30365348b3f08622cf243dc0b310f516fe3a085be80d31d1c0344bc9ac620c922dfc3bf0b7d2c066eb8be5160112de57884b715d12c8e31b92708287060c0a14ab996562d0c1ad8ab88307060c0c081b895ff0b4c16a8eb286ff22c44b5434986920dfa57acbc916451a2e99e86a70d164d9a530caff15be29842288af498072a64621842f18352f9615d82d51bee088c81845f1984e2b9c27c8c1e87431a248d7439f873e0e821a1d66918060d0c5f2439f873e303424285f0981b0e7c736909a97d30d0c5f44a9f953e0d6c1a18bea981713c460f4bc9979211e423d906e979341fc242906a960b071c5824bbba2320c925dbc115095a2c2e3a28b0a8743431c1d0909d08d2432a591d079210211fc8364a1f943e302a0aac3e902a92c2e3a6875103910cfe19f95b4960b06348cf944c95fb113437544eb95fa13aa19fc33f21ad2c066e88f3b043a3b4256dcdd1057e36fa56ac62f0d410d3e582834f15b52b4692b907f204a0b0c78b49078e9a1d443a981c881df03bc15647d99eca1f3c397461998462a342188c208be311bc84944eb96022bfc56a8ad114c21f6456042259b4a089470c4201840213aa28dcd9f294d13ae089864923610d4638991b084730d441b48bde846f02d438941f18de213aa037c06f03e208e467b8619120d07c62f8862503e217c4998806f164601bc2f887712a1607c42f8806f2662146c6dc8237128a05f43378b0b162a12cc6ae4b2384723dfa40ac815062e0c245e445f183e201bc32786a1046e58fc2f88bd5166117c682290651ec217c47884a6580620124a0349cf97763032483c06f139d20565db830d18010c4e1898b228c33186458f41f199ee07c403782391661184e576842d15c907c603782390c2601bc3b88625273247cc0f8461980221864461461380de08e467b88150c5219bc9cc8429088a230c58f8ecb13ae184a40ac06f047233dc00888150eee1114a978907139e390c58f481580de004453286210c2e390c03789cf00de08e467b81570c9e36e440a8e1d1c5a38e42f88e0a94cb08e40be84b319ee055c3379399087a230c6398b1f1d9520561878a65012a2052732c6c90d96399246bc1c311ad3d764f692331eb918263048b0c9eff4e644618b1e98e72cac5a18b3d14d22c346398b349e834aeca4f857c9e1313147d24f05952e0c5c540492d822a24b2781cfab1f3e3b744828e289db312cc70f406f80de199413c806f19ee199476c801f046209b4a534ef98d621c9a76cc06f0cca007c11889451619391e29581b9121e02cc0134e459c563ed405f8de2894f1dc42534e43940e230a037c23119ee390c58f801f1dba3e8c7cf8de12322164c0374e4391861adc2d788e10f51387e5958b4116422d0c55f854d166d1566a768558928702144a1430b86320c2c5e44d3f81ce24aa4e8c9d11a7d0e060e08380894f00442534e098f0244f249bc49d126d349e37c86708ba7349c2e98b0a93db27b45404601866e18025b2cac706aa2d921d7cfc11f7e1c0c7dd401980320eba6d4ce09017e39fa4e7cecb0c9e36a44e74be780222f9c37c4da99f3e3d0c9258fa8939f273c7234cb9931a2fd24e7cda91c8600c470f85a91c8e273c721461f93a61c5c2da861e8033449c00c4b2d8c0602344da81c883e3230c765864f163a2c847cf8de11e863ea40f88f41006201248d485cc95673b647cf4915922a15f41d88b2c955709e40be44b5a1de12d455584b7156531be3208e4498db3be415c8f2496a341fc835847320e92d3e80b8f05058641125a6c6410fe52cc6b1e8b2b062e2d02592ca8d184210b46074b178bd225c2556d63918d912d625d84b515590f0e81994171e0505f61e1817d12262c320b4c01702d12c4e82686c5209d0c3e1878f8282fb17840be84451afa05f2561c10d16812ae65348b2b166a114459f4a6d87ee5a52304ca69012a2afa300c6010df510d659f860916850f0e0be878b0fa23dec0e98963163e323a188d687078505f69ca8b1702fa2c545858b19086a469c0898115062110d658b817d16324e545858b1514c629b421a8ab894db2c5c0be8b19272a2c2ca0f8f7b0fa227645898021162110d658882eb897613f4a89417d9d464e54a0f8f7b162e1f447c4817d272a3e047bf8b1705d6044c21a8b4f0b364d3c30d8c6e85d74e547bf8b1705d62d3c21ac17d0c4a3e02175c01102fa4e547c0941f162e051c3e8871d0e2e166c39190ed067a186c04d95eb1f4a40047dc8b25102a13f41ae82ea813704540e4865b0ea2026cb0f417da72a2c5c0be91a70226045465c417da72a3e047bf941f1ef62c5c0a380f70fa205f487489d9163e57ac3508f0882fb10d40be89e90b364f7434e867d231e57ac7dc417d886a2d345618a6d16622d4404a84ff02fa4a6a7c6cf2d1e112d3e0868b4d14da2d1c5988ac3169e13f41ae927c80bf017c213498f931e2cf27c4d0e913b232e2726ce4d19953e1e08a933b2d0608327c2c5b1084d32e6af58cb886232c1c589831109723e927bfc5e1162e055c7c091dd0cca16bc2d893392bd6388c7bf4f81962e09b45864f7f962a) (ReplayFast.packedGroup 6 0x93c0ab833f0bc2073c06780ab0152244c05681bf26aa4fcca808b0d12263df44a241bf839e093c0ab833f0bc2033c48980af2532181c48984b3037d093e0ab833f0bc2073c06780ad015602a458a93f323b6549c2b985630d4615ac9aa824f0bfa02bc2599587163243947e44b1981a610a47264b1582ae0cfc2f0814f060e0cfc06984290966112c51cc1571d8a0c1c0e7831f1a322b1c8ed8b15162235ac58c433f839e033c0568157067e549c2b585630bb208ec0e780cf067e02b4a93856b02ae158c2ec8321147208d219fc0d3088e41a40e780cf0156131405780ad29a2293c11d8231211a2c9c891833f1af541a6191830701a610a4259814f089515365c08b5d16e22e2c563854d17193bf65958abf166e244459d4b7596ea428229ccbef184230946118539181d10d621a81bf957e2cfc59a8b3d037e3bf2633cbf72b9a30ea5cbc1ed0052596c8de89249597319c5658b96a0c7540426250618ac2594a758d4f305f1034635081570b3603447584a2381120cd45118f26a08b241c2584fc982ae02f44198a329eef2b64aad8ac6946728cc5864b65961a0d8c55f4ad986ae0d8c56e4ad7822a05121a9d1ad06a51b8e371945286a7178458f8ea11d2a2b5c762423996ca08e4579835315b12d965b28b8c9e7b1d2449c4ec385fa0c042dd80d6985330a459e4465846a078c5f240f181e2119226fc74d0e863b0a232c08b09be1192703c37712c62f147034a31963e28c275ec6cb2af139d6179887e9c0f022479e46f5a726467412a86f509c534661b994d12296290a652cc2903aa2f4a614cc3d0b9230ea0b1c07902c50a4e03c8e5902c74ee48db829312be15ac5c1415f82c6057a5cad26925012d9e47a84b915d213cc6144b5f8b364d3c9e586a3130623c43408e0696933f1c8228fee88cf119c77085871f9d2d1e7bb8eee968b0aec73a41f983f24cba538ce791d7a3b7a4c9cfc91325054e53e8a7314f2054c5384b1b890a11b47ff4a6b96be2e4c5ca8ca516cd289e5138a6a8a7729c453c8a7314fa14ec53d4a2795822d1c5a48a2716892c261b48d18960f2c2458d8b07194a2c62822c4811cfd31ee34b8c7aa02f4114161901698a7148c293852918a5417e7f98ee704423e8a82ec3f320b718a45645059922e083a82bcee71f6a0b4c73f4ffb9f5e39e42438fba9d0b3a147f84f379ff611cc8064f198c5240b24f8c28713e134c61fa83e909c90f0e69883c29e173c2c78c82cb058e3cda5ebcbd7208640641ba8686a0ab313c553842f18d1270630a89c0a09f13c4827452f8ebe14ba5ebd3571b212cbe2598b2e96c72f5c5b14f158ec64912656c9dd195928e60d68a388bfb17f478a49a783ce269a4fec1e513f92b163a88ac496b7073c5ad49cda7b227324e0c1e31381278e0f389e29277165c49d504f86be4702297c42f0a5d373e1b78dce9b1b3634a804d6b897635aa50bc373142d4136966818b02b2517a083c10703fe2012825d2410dda4caca2f50439b221a9c80c504180d2554a5f1cbb317c631ac4598c688027590c72b8012a07b1e440c54ad786c657741a58ad697af0d5c1a5836517ad2b36566836306b22dda566cacd06ae2b82371c5f92ac24ab2130d1d90bf255820f8c49d03e1096e130825b0dc540eea8a8f269e2b0a2ca934ed78642596a70ac5f92a4d0afe15f8eda8d6f07e4a8042619c2a3b5c1308f14823715b435b811a9e333c6416790809d573aac40349078e8a241a52ec1c314b93c2e7859038a06f204c1e74b139626412a3abd06120b61b1482f421d843a375a2a9c41f08421d1c2a941b7836e1d5c882503387ee2b22818c055081540be54580b723b63032816c62f15920fdc552818d156e233a639c7cf0e5e31ca813c22b04520c842118eb3204d02de21193a3016d40a643d87412209409e20f842100b21d527b8cddd1c4202fc7b84e859bde02fc71b44779ff63a1423b900c954b515c56446f783f61bda475c8eb15493e4e7de86c51f812676074899c95932b24a788f92a04b36ac2b69102a047151c3be501b90f61092752cea505b241ba7c9cac9027e3e4a80ac4751f8d3f261ba82a89f13308c7c48b3694a7009c43d8a529f272b24317825902661a84b1f95f50dce40446118f898b9230923d5c7ab03090a3e14793ee9f0705a4105428fa42e0a3a05ad359016a02e41e24f1d83f61922147c28f2d0e1584a834ac98c5e2b2412c85950bb215b49a285e104223c727abcef31eae08546fa4553834e154a7c0c3b12671232e2ca88ca9eff1c5c38e89289ed73ed47fb82d51dcd3d9625d8c26955f2a5c25d8a8c8def0a2437b4aa5955e2a921a7c34f069a56ea7b0c1bf0a7d2abe55a84f5155d3ce65a18b41167a4dfc55f4ac98c5e1a8431782592c7e3f4c779893f282d275656489d49e3b58fc3734e6d8d8a39b23dac18b233e1ed278dcfc91fa611bc7e64f17ac6a11c4b2345a7806200ec6d942f18096169c24882f09817302c6134f119dc23f3c1118de49dff0bcc9ff4ecb857a3af476d4eb18e3a3ac43514ec985aa4a547e94eb3846a0c849f740b78842107c05b90588dcf3bcca0b8fd2851f485cb4386e72c920a3a736cfbd1bc63ebc79c8f449c3b3b9ca0b8fc69c3307e411a4e059aba367a6fbd2c517dd376eb1f8fc09b7f3b9c7f982231bd136e608b91069b3f3bb4a0b8fcc9abb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x479475084351d3905be4fc8f431f5207bc6d583591f3902b60b780ad0196499a0b7c0cb297a033403c815702de049c0998075019602bc0e7853103720cfc15086a111024f045a4953d1cbe2d7c07e8d8285430cfcafa8c7f1d8a59ba0b7c0cd114605ba0dfc1ad037d075e59b8bef17523e24610895b177d06fead3928682cf1634af28c92819b034c065c15701960334072c0790bc1033e8309164819702bc0658d23019a01e406785db088e57a2067c0cd00f2501406540cd949e032e0ab80cf00f2178406780cb00ea033405781cf01ca04540b340e5819e4c4406780cb00ea033405781cf01ca044c0b3c9210289039606780cb00ea073c49080cd019e032c07280af039e051403c8d910556055c6c881ab0d4235141a940e5819e032c03c8075015e033419881cf037e045441e84611f0e4ce4a9d814501ca1d2435a8463142e059a0dfc0cd015e073c06780cb00ea24840a2811300f20cc4008939504e2038c1228249277210a40ab8447037e479447c9624837f2f3caf48a3082c72b1c5c48b5524e62dc20afc7730e4d035e72d8e50819f03340578ea2819b02bc0e780cd019e4efc2cc93c31d2d033e06680af039e033c0658133024e0ecc0dc843f088e15942b4859f226a2c3c0af8f272a7603468f2897a819f03340e780d10542010c06b80cf015a31fa06bc42901ae03442238a39060e075a068c1bf019b035c0ab85e101a2049c06680cb02de035c214816285272eec1e44163824e055c0b1831f0022463495b852d02be147c26982931465058e0938133060e055c008852d02be2f3429c816305e615e47628e168af309b44fd814e8a73582c77e40d182ae035c2f080d088c34e346ca953a889716d41e4443997de22c4610433f97020cfc59b443581fa36aa068c16f01ae073ca7094d10a62034422381cf063e34648ed8157147257a421a40d1888e53840e794d10a62055c057816f01ae033c054895f060e10a40eb843926aa03441fa88ff1cba14e4af44439959e4ddc7c484392bd10a7e61089ef053d10e66d58c291b422f4a189cc7120050a860e780af1d2d0a7e4588bee81af0a7c0e780792c0602bcab594d1172a4f6c06b93c2853f111c21481cf00f2580c1918307019e02a40b781d70d7209b20ebcd63089505be0ab830e81af292411a40d5a39e1b52057c733039e461c4d7829f015e1ccc0e780d50152557c0698135162a2d6c25981570bc211842dd853303ae035c0b78ec30542079c2bc416f82ae178406980bd27720c4cb118f9f1f5239dc7148f430b0a10e46d58bd3091605bcaf7884881af073c1d987490ac2035a2ddc15716b6178439980d32abe2c5426285bb0e9111860ab8b5b0bc21ccc58a905e853f1ccc0e7955f297a14c45ad8939117211840578733039e0354054955f162a2d6c259857913b60a7c0eb922b1c3e3b0c150c2a128390a7eaaf8157017a13144198abd0ea20a7a4edc8b90e66073c06a80d3026a2d6ca17958709362cdc8309150917302bc39980d3114701d4a2a827888c32d6c49c80af16b61ccc0698135162a22e44ed955f1146075c2618cd5039e3b0c2308b31164d33560578b5b162a1ccc06981351172276c451922b03ae3b62451c733015e15e40ab8b5b01a6073c06a8135114602a4aaf8b15098a16ec8318abd08b224f459387451ad22c7a55ed2c72545276e0ab85e104b23e2484792951e5122e69e089a891471784a179587093639fc7f985611fda3e241d990148e67055c5ad85e108522c5405781cf087e111c262811511720ddc8318311224635ec0f18b8f01e6228c399891304f2181c3178f38917302bc5ad8b15087e111c26288b902ae17844ed807100ea032c9dc8749157923e62f08b1f11f12af659e8b41166a2afc59f8b3712722c842918a0311ca18d455e86af10d221d4594880327663ab45a192b71655276e5ad84b302ae276c59e8b41157e2cdc5908a0311ca1abc7be9426862717847c483131f51276e5ad8b1502ae178448948b9822a073c1bc9603015a004429689db171e3354122873301da12c43a2874d0ea222e48ca4e99810250f258ac13f162937deb1f90109b572afc57885c915dd31c66528cc2978b0bcca078daa96c337dc6104b5b815e01e40ab8b5b047608c42d9916104f12d6e03c8b1581a6055c05781bf061f2b2413c41bf87e609e2057c0af037e0c3c09a813f271e20ee3508d908e2b39e47db84751f5d02be0df830f025204fc26280af0b7701e403a81cf03c616ec056871518e24ee4ad58ec28b7701e49dd81e300e214b441d820d0f9e15b42dd8b0f096120ee03c93bb03c6073c8918b8f178a2d6c42640af837e04fc41d8157037e01e42f0813f0e9212cc5b080af162931fea2a90ff1ef2158ca934b61861e499a593ce99207e11d48284b0f839e14b45b048f9994a3ea2187c1bf00f2055c2f081bf019648140df813f00f223e4587837327760c3a587c43f161d0c3e0ab8ec520c60c3c7d44b0f837e055c03c88f91d8a1314094813f161e03340658c7e961f055c3a48b0e91f306fc09f883b087e2c9a0b3c0790a5a059c47c4b27837e04a465680cd098a032c09f807902ae2c9c63fc1e32d0e057c2968163171f31fc8914b27827e12cc3a48b1496332e3c11d4435a56e10d258ace9b1c990cfe6128c230b922532127c9d11bb506fe0698447098a) (ReplayFast.packedGroup 6 0x1b662ca80d70352197433180110baa17dc2be8689124e0fb433283ef073e1b645db823e8db323fc5c044dd961612a206bc62901ad08e60d381b30289035e3328157047235f41c681a90c2e279431289d30cc619742ca801123aa356c9eb8b33132246ac11f88e9071a1b64008860709ba1bec90780d70266202c30446fb97022a346138c2115ce070c27f8b0889bb1d3455481c70e163a3211ccd5b11c216cc0ab89d30cca4f540d489e50e9a198c32e8239229e1374a8e823e89bb523c4ed423f9afa479211cc8e10b66055c30b86650c4a06a4331865d0df64834b3184dd167208e4289839f047d08e611c814f0e9508fe5ec8b81151a2ea411f8f7093a7199453689d293cb198c60249d382ae4efc33289d3291e16548ea89dbabe629a24e9c5950022185c9ea8f8123c906a633286630352183c6918629195a358a08ec5b1155a047448a49b9a0c20f1a4d7c5e123aa01ba4cac0712c6d25ee0388a9692cf015403d494f8446012c29848898f3a22223e6c7cd129d022e04589be92c3072422548cf864a35ec86b908485af233c4bf82d692bf0e344c9495b8b2e23ec8ff4947831e1d6249cc465279e58b2484c0af154523f63a2894691f71c7c38c89271ed922ceb198c9885432bfc150489d80920854298487fac0221fc33647d98ad6158c97f89b88ad310eca2044a59e362c6c79b4451862235ea1efc03527be14e21bcc035005e369a10ecb7f16e229d42288b8883b34f4496e8d1280bf06cc02f416382c60fa403886210b3a15a444e8a2f089a1cbc05c862b07ea0de40ec859b0b2a15942b0821d094a0f7ca8881d103710f7e191864b063e1f64639920c843b0e7c10e83df0dea485a10ec0b90c0e087418f81d101dd087622188c902660c7c191820d043a289c58840d781ae23ea44ec59b0b3a076431583f513a22bd42ca8fc11f723ef43628c2489d7053c1ce8ac682c71674038856903b218842cd859502c6227418f83232bea0fd451784eb1f123b0244ec1630c56166c0ec87eb93a2233a0b1c0710ad20764310859b0b2a15942b0842902c604cc18f832304121a9c8ed86558c12389a0b1c59b0b2a181c31589d11f723e4c71584cf02c513a625784ab0e8a1d3427489348ad3166c783429794ce1b2c3648f3a83b301c40ec829707ea04cc0c641d983b20a5c31583f50b3616542b28569046a0634b25946f074510e621c8c0b184115a60ec82970c5616542ce964b0b3615a47e08fbd1f7223e4b028e6c8ad3166c315964b0745076631083f50ac6072c2b481d9089a4db490b45698ad218842ca8429046a48048ed83f5167e2c745868b43259a22cc59445698c420a5c1f48a2f089a0c8c8ab8c72852f166c2ca83f5052e16740868e5d17250a5e2cd85950c421674214865526620fd49668297021a39745f142978caa0fd43f592cd0ad210dc47e801500a20154a2f82970e8e46923f5c5951171195631586210b3a166c2ca85690ac2181c1fa83e91172043472e8429154e31ac6008c690fd607041af889d0ffe11443198637112e313c5d986550e5e02e44f08f8912c24f9247ec1210c9123e62b28561263522e611d817c91471c8c52d46158ee2165c38b86150cba274c7b648818b2e1d643c08b3290934cbcb2244418882444a419c1231bf91d2e7228a748e732654540473383da4cba384c44123011c1e25c912a8e0b30eca2e8bf68dab3e7c76e8fa71f5a121494a46cf9fa64a5477946bb8e8e354a35cc015001a01ee038807a8c03180409985da8c0304ccaea95f311fa401c77582d51f71176e4a495d48b7701cc3e845a9a3ca12cc5d54539806a4082298c02f228914b60f2810f04aa094c08b8932899f2a5c04a8af088cb14740c64461971229d42188b86886b303c2178a8c871b003c00b807a86a7189c56440bb80a202ea19fcf971bbe088c76d433198462fbc607845115190c2e7058da7044638e206bcbfd01ae395217ec0e713250bd628e872c84c327441308bcc855743ac8cf892e85433a9478941ef8ac2159451e41dd97ea0d7457641d78b3a2b220e7c653171106be34986e681cb0bd451181b8819f0d1cb218988819b57d42a0960881971c1c3849012815b402c382900c81571a1c3008758815316242c0901080eb16a40ee407182ae02b403880ab00ea032c0548133026a033c69185db0d424e14af440cb80ea01c41ba837701564cf41b980a9026634e2055c071035e533c05640a9949e01c203cc713028901c60ab80710bc201d6056807928da02a405594d11a1901c60e780cb00f201d405680710242040406680e512cd01c603880ca839f032c099807180ea01c405681cf0fa5032e0eb80ad019604040818be503c6133a0ebc0ad01960404081846481cb078c79e40cd9452060a065c9e5015902be3a3874f0e4d02b6066807900ca032c0e780af015a1d2c3078d2302ae57a4014837706f20dcc48488490976075a056c0ad02ae0394066416f8e721b3a056c1cf0196461c06680ad02de07bc9e08d9082df033403c8157015a01d4057812128e60a849dc874902de3df43c595e91f4907be06680ad00f202bc0e7814502264ee408a81b302ae032c0f780d923ca0aac692838d0d410aae59b830b166e2ea47c48f5f177d0a8617e86bb24f507be6c880af039e051408989f9022a01e403280cb02ae1a84155888103ae)) (q (ReplayFast.packedGroup 6 0x350c0128c23161e10d206ec28d15ce10a49c78c2701ba4ae45f740dd962a00940bd8c230a9e03720bdc7fb114220043fb87b30ff210a4038800102a21b7c27c924d2b9205ec1e5842320aa1d7406e8a2517fe31341b583610af6102495987bb0d56261a06ec071086900960128b14809b0dac1b88ba4804b10a49c7828d00e2309c5d48ae7184a279c61180a30c6e06ec3ae8435085e520c2f88c1f02a21b7c58d8bef004a0ac491f829d254a272440087f9012603743fb9171249a219c0268784963710a4612875d1a8630746e792f9177d2c560388a8c961f02d4b3b4b0b806a16340ec4a399d8a36ac04a86091472133a584cac92c9d2bfe0388a8a95a316342c3900e95534f0c2b293c48f0b0e64040878484272aa41098ad11a69084e9e7821295a333846549402959f416c13a4acb80e2113255ed05b04f12ab60398077004d084e1098aa9998e2aa46698d3505b23382554cd0505823382109c213195a3384a0b8d0e94db1a049e24a678e321c7c48b4a638eda35ba485ce3b017e3fd2483c90712152976a0d8ff6949f17245a14a498806100421e9440947b06f467f4a0d941628345978487219d28e62e48a9481df035c2f040e581ca03ba519cf9d1e0e3b7c4bb82cd289e39e24f0c637050905be398816e91f7129c2eb88fb13c128c634181e70b2e174434f43bb80960eea4b3c04112cd28ae2be86b10be61caa50ec017001e01ea0b3c58d02cd27c63178a1c894f00a425344418eee110208ec7510239017e3a8805e92e70a244b9462380b227c20ebc62303ad28a60e2807114b91eae3d5818a944f07945964a1fa2b230220e5c1cb209924de49b8a568cb7167c79945ff8e2e17fa0dac1b50cb52876288904a942f287450f49fb8c7e2f9a30fc7710c3d27a62d88aac93c3004477c49dd8b363b524dac07114c518162be83dd0c0926b6188933a932319cc0148670921b250c12948c58022071c81e470d9ab647fa176c70d00060bb2451c04321f91fc64c891e48a5f2c340dd852f0ebe2c3459a916d118a2cf4a418b3a8f1f1d943af8c448ecf4f6495686ef123a4582379c9e9099e3902367cc711f511a7625080b48cbb585411d4647a03e15f40ff82ac850345c4140460f9ce20ff22dcc4ad095616e41e3454d831a277a0bfc17f0c8e49a488241b7836e1d9c3b48bf4836f30f43b78bf883432fd42188bf6804b307c6138bef004a2b9a0bfc17f0c8e44140d981a7035a107c1df81a1036e183c2a68923007e185e26281448c1f4184323841f077e05fc09f813323ca36120bfc561076605fc1fe44ebac7e1b3a0bfc5610c8e107c2de910503420ecc0bf905b034e495405981ad0b6206dc2b685610d3a15c46c8870b04660e320bfc6470342107c882842309d6069c2d8856b0ac2185c9cf80d90c1e1dcc318817f156e3de481a46178ada158409f81350d4636422a6c5bd0b6208ca275c6470ad622dca93910482ff09e42d885bd02fe191c2b584eb220a549c2b083fd07663de491044eb84f216c4337841b02fe191c88288b70b6216f47bc84eb2442100c2b083b289d70fac28c84612c0e38720bfd32f0b7a4d82003c0330fe205c400380fe82cf0204649817f0bd209ac1ef84f902cd0eee040802b017e0eec3c744938b0e194c88487e28763278403d4377892630721bac3e70e5d0dce2c3889c84ab0ad47cd41538466245cadb40f5831a13aa014c0d701ea054c01481ed1731054e32e8663121a1974331815301ae03d445181b1826e406207ac15307ee09544d6815307de19743328663002206c488281b7035a06cc07a887a8363189431480d709660dd48dc81b106e60ddc4ee854c86eb18a43328157036227744d18d1c8363198c32e89ad124e285a0a9c0d702a600540088665003a003432e8a53211a26b44fd866303621a2451589fb0362185c2ca865d0cc6035c00881c9098906c6312862906ea0dcc5b18d0a82a7054c4fd85d50b2a1974332866301ae004430b8625135a13141d886f300160df487f83fb254626d40d84a178d0e110a0a9c6170c5227ec2ea85950cca035c00884c51e82054c005837d21fe1baa379c62902a700440a987130319095603b804482a700442ea85950afa27ec32e866301ae054c37884c5076206c622b81b109cd054e00885d50b2a27ec06b865d0cc613141d886f304aa189433189fb01ae49bc25986650c0e055c0a78ac71596054c742813509d527ee332866324b1278e89189e32a0127960c68ac6921b1a1c4d643bb90261dfc0258407121a0eea1d7d5491f0a1762065d3ef191102b61d780cb0159162e7a28de30092378c7df8faf0b16006a1e0c4ad17761d148f64213878204cc10949dba67247924e9d01b0dd523b67768e3704d6402a372c8ed0dca2e724c9c57d101707fc721474b8b3618547bf46fb8b2a590c2ec46d9ab32165c34086f88d171ddc8fe45fd871a0ab22fdc08127a512a6816827888bb0044385877a817701c47bd808501750ce60ad868b0671108620f85fd084105860b08462835301c4231845d23760e349cd411d8e8a0bdc4c940d78c5217ec06b81a90cca198c32e8595002226b430b86890db22c2c08e84a88db3197433181a901ae26b449386870b522b422fdc0d70baa06a433286630cba165400885f70afa1a2436c919d116e02342fd81c9016a4d841f786f507c5) (ReplayFast.packedGroup 6 0x6f40dd8a72925f18ac28b859f0e5924b623b847109123ffa495c63f07ae10f499049298d221cb2109c2131455249e10989ca924b084c518445d842611723a5c2130e95248e10989968117084c04549218426250a48fc213128d2476109896089d3084c27449158426256a30ac2130c29137610984dc9103084c44042ab84260aaa225c2130895243e1098a228157084c05541438426050a486c21316311eae10987aa91f7084c7c143a184260e820c1c2130305239e109893691c7084c69f48df842624b245dc213122921ce1098d668c3f084c30f483d8426391a3d6c213144d196e109865a8137084c04d47998426295a3c2c213148905a610981688ec3084c55844df8426137a29bc2130a6d072610981c881c7084c07147598426296a3a4c21313d51c4610989be8e17084c51646c38426290a360c21313811aae10989d880bb084c02e46a5842624ea344c213121d14ae109852a8b6b084c2da46878426237a342c2131175174610985d08be7084c2f94675842624d2335c21312611916109892e8bfb084c49545f1842624a22f7c2130d1117b610989268b43084c492454f8426248a27cc213124113ce109883c899b084c48f449584262472249c2130d0d03b610980ec88fb084c385446784261b0a223c2130ce910d610987588373084c0dc44218eee1114285925888172a345c0809515cd102610987710dda2472132c48704c90f4e2c685a0866b0cd45c443a79cce39f47438db515a2253a1a2c1b32b61095e109894304ad0cd604a8aee85ef084c342428b807e51ca12ecbd31655085e3bc899083ef084c4a180e2839f084c0e389bc82f70ed424a40e584261a9205ec2130baa00a4008877110e623ea04ec26d073a279204bc09701a637a404e817b0d4258fc6fa409d812e00046f44097817a309c04b809d02d637cc0728c2109fe37bc1f883e70a3e37946d38de7098e133404085e92bf1039604b80bd184e10a4223843b151a303c0dd917921f21ffc95c918d17dd02f66d380970dfa02f46f780e5162905ee6108a8d164a10c461180ff8c4a1dc488940bd812e05dc6f1409d812e05ac30383f307ea0fa46f28def1b4e379c266817302ee201c6da8813013a30844f784ff09e6309c9f189f11bb9027622384450876534c1984097812e0fcc04e8de4812f2b9c1468df315ce10a461080bd1bde0fc41f385130a3a37948488da71bce307c61383a70102201c04b881303864bdc8ef9386817b308405e84f11e9e309c9638b80817b2b9c05e8c270a1203fc4308de52122326a05ecdf30dfa1c0c3508df4813b2b9c2148c91191a0fd41f48def1b4e379c01b84cd0102201c408880d012e204c3cf8861017a02740bd8c210386073c28483d3079e1d842ad85ed0bde10148bc9293089a1e8432786650f7637c43608e02839f30846d383e91bce02041fa8def0c0e10a426384f10992309c6f5943f24021894ada840517de308c9a8832f17b217b41a288e681ff0fcc49c8df31b4e36f41358b8081cb0fc41f383f51bca369c6f38df3006e0254a63408387d65a2a03fd4d71c21001e20480051dde0b4cb054005800a053c03f840919ea07dc712846700660eb4408879f0f5a001cb02407f881233d4019800501fe476c0e78e5902e601fc7bc8e910b02076438193c101c901fe67a8409039e39640b991db008208444ca800501fe01fc01983f32c0e0fb4041825d042e4f447a487991e95073e1fb83f1000a09d47488f792c0e19bc0e741f78812476c3a4813f2c1e120c24080e52782389207fcf3f042e3b4a072cef3192a4042002c00523b61d24029c13305ad0016109821123b61d2446f84092c16001476580e5042604e403882791d9a535c029840b06a50396109868311be049c09c8253125e03946c7833500a24adc6868f7681b701044ca4005ac16102476580db0aca08448ed8749000a01c407f831f0bf903fe0938139064a0bdc07f8a4d04261d6438c86a081ff084c145903a81b7084c00287490422004406d868328ea1c4495b871f0e3228fc19240dbac163b2c2044005a3b61d2409f960f0812396423e960b02ea09ec67a80330842389423394c1100e20443e387ad0f3e03fc00382d31d96001406d82671d8e1a0c15682e103ed10868ed82110e9204e403880110082167c1c687f311c61d443a38683071e2f22204d1db0e9204cc6c08e86873724643224371838e1f4a1b5c39b01fd0b26977832485672c14a3942b1a6c222dc210429d89264b246494265890a3a2a0a0c3df081e4a543de84f7206d0376109890c809b0b1c15982c91cd100960398140800310a49c78c2702f603740e98429004a4abc28584ed00e200046ea8a8d17de013460f400183a610a401292af0a16307c0bd80dd03a610a401292af09da35f42618777271e0a34038836b13be0004132804d8ec60132132c0dd17dd01360a8895d1701000636f804d000210a45538a7f154229dc541875d0d5a06f495c829d255220043fc82650c0e1fdc8b887bb249e4b3c31983cb15360ac4335436b88520374026817b03a6009495784ed1afa130c3278071000209646a6863306e22a9c54181bd06d50dc600081bb17de30941b5c75d0dbe0d8495c92a910021fe43fd87f70f76228492795c90d5a1aac2bd8a1b130d0ac64f4914882f70a3457340dda5de0096038842901ba))) (q (q (ReplayFast.packedGroup 6 0x2bec04a8071153905de038819505fe11341eb81df158e05dc0ed41df85fe113400483a507ae100431780f1268a4b5c33f84e283b7019c00483a5195e351c73c8c5b09b2352a0bbc067195e05c40bb8cda832b065403382ff03370fd40c641959a5e065400483a50a4a148c20083d7186506560ca85250a4614a462c806705fe0f9ca3f41958a4a148c2948c5902ba00241d280f10a2a144c0ca84e480cf03c403386a0832b4b5c200406781e2019c34091af0432076c0ef8009074a14a429186ed0a2210042cd871d0c3600440e48741182905e6355810310f5019e0ef821900120e94078806727f6138c200867f2689019e10c81df1896144c03382190a2213b40ed80f705fe32bc07886910e7a14a40cd81950e6e148c13181790f5e1ecc3f688bd0e1e31745f5843f06662ad411e8095261e2e72131c2190a2614440ed8523069d086626081db81e214a4292852703a608640ed8c510986255435041db81e2074c0ed8681235e130c28686a083b7077c10c80f70a16312c14693fb09c6076c3a684c3231d086621d82fe83bf0bfc10c843b03bd076e07886910e7a14a40cd81950e6e149c6238af718ae076c5f041df8432077c07885290a4e098c4dc938d1821098e14688c88433086462a425fad0e35ea10cc3d70981077e1f382fe83b70d5445f41cd8d060aca07cccdf1b3a13646bc408b8b361c7430d8717123900261e6808b199a32bc0e6800901f23562004c0090a5214940ed843b0a16304a0edc1cd0a46022c1e68ccd15da03f461041cd9a5e00241e685290a4a076c0e6818702ba077a0edc3cd0a4a148ca3f8c32811700241e680f10a52149429385230b3e022c0ed84ed07ca08646198c15185627d41fc815d07c21d040c383bf1d4d086604581cd030e0574294852503bf10ec60941db879a00241f8808b02d632bc66d8cf300660fcc1f28d9d1aea09ac25f911727c1022e65783f10116019c0b98d2a81170fc41f283f30a52336c66f8cd100ce05d42808cc50b1a1772004c3cd195e0ba4194808b001209fc07cc17300cf14a4292852315ca2bb4a418aea80130ca401980f10a520fac1fb825f04c60e6404084bf10461e7c3e293c104fa0b9c0ed826b19264f848af80f900ce0022045c16b195e0ca4697827f01e24f04173821910ba21943bf88130f8a022c1d081df04c609f41e88c9305ca0844909421981e2149429185070a0a1bf423889bb04310f3668893cf01e10eb62c283ac83d751141e640f1995e0bfc07881758a52148c610843b181d03c625e8d370a5203c40ba852b03d635641f28cf3103235d2295c175097a34dc29583f1106a0f9c6a848358a52339c40cc58904d631f2295c58908fe0f9c6508d7282eb05d42958d370a82148c40c851118f520662928523106914ae0788d2a82eb1a6469b40f19a6e12f42c485290e061214237848902ea03c46aa83e519de17746b8417588f6121438185890a52355c1f28cf10bba35ca078c4bd1a6e1c0c27685890a5214ac0788175198a0f9440c41758a520f949e18565278a33a42ee8d5e81e305d46a780f1080114ae38185891a220f94294852b198a206666885dd84d635b2295d3db19c614a41358d6d1aee04d464b881907a1136604085290a4a5a6428144bd82ea34ca078c49b08220f1462980f10a9214aa1e8c26b22710e861f684bf04bd09a62f783a12376127426c843482eb266c68881751a6e163c65141eb88fe212a0bac1751336217c4c38d37196e097c6a88cd103d60fd46ba41eb86821214403877f03d6357c0458c97026604d425e41eb90a233ac2428341100e20dcb518d7110221f1437e803704be09a40b18d73132e35dc33285b10bba514c10881eb1a0109a69e2849b0ada271472b41759336217c69b85250a4609a40ba83d11aa2122c42749978a4e148c4cb43d19a6e261c42f899b02ea0f442c18269137a27241e8858302ea26f44df82688a071494291969a82eb09a429285231966122c1fa911d197e2034430850502ea32c21e8c269139627046598cb71982165433283f5223a32fc403880d102621841e8850319561bf4a2949c19396149429189c11aa2213e1fa911d1aea213c40649cb8916272624483f51ab127064df858f103526fe292852307ea12fc6648d58909f05cc427426984d2097c174858f137b122c40d499b90be34dc1f9859d04d2097c4cd83f704fd266e2928523097e208443093c306521224b4d485f87d20bfa428c5250a460d04242885e903712fc40d94c0897b149c291858f006e0eb4403880d1026214425f8d3d1ae61b2425e4397a26e0e5a4cbc99b296d261e69b82ff19c641741678d088a0714942918502811714a42939692810f021c0454983875e50fa1e4c3c9083613ca4b0c32d2ade51f24adc1c12cb920f60088117048a20f24a3c011020604840e74079838e00440d98051016601e24a1c01100ee01cc0e7483d821e06e20a1c1150022071c63181430202040c0c0805b10f620f42dc856d237524ee2769324800b170400249398ee221ca49bc74b258e4f3c2cc872504da4d3c6b189828e9700443a5492f8b1a492481047258e4a24bc28b8773271e0fcc35186bb0bd924d677590051c6a40040b38fe4925b08c40be447788ee24b4740846f1d151c9649785170ee64e3c1f993c321fe1c94993800f0dde17f42214931958e) (ReplayFast.packedGroup 6 0x4d84913842328560184a7d83eb135200444fc919106a212cc2698a0914410d1601493db22261dc4220863f2c6609a41ff88390afe4ec428f426984f222da123c481045e08b609a8d9083072d745c5838116e104c62588417068904961668ea8803700a400d827904da175c9a7928b27b650ac10881250f5249ec5c594e3149504963308124803704c4b4393db0bae50ac116802904222dd47818183048e006c6f28f4f282d006e025801b1b0e14c2123c2cf1fc1060e7708dbd12023b8a092c237079204c4b43928b024a12cc2eb942b005217540ab8011085219a42a08269098a0f9c49e904508a22b14311818304da3ac412388c9041d0f260989687046e4a2c9ed85d7285600a42ea8403085219a43308445080212cc00884c511be1eb42be82751ef20f745c78eb0826308dc9ed85d7285600a42ea84e3090e049409881ad03061362098c441026200441e444e389c606b45dc44e3802217542eb86f10052110431f823702621d2402e80b9041e131435e84350cd20f5c7ac43c98e92017405980b90e26083c26284d9171e0f2420044d9888244543b8851e89830f744d54237805209b4260822d25de175ca158f7b0fa24f6c01482111e062e2c10894e312c6074c11b44c1805209e225fc1d312c512f621e8838894f017435489a7004e06e489180e90b4202e42dc42c1903a444a00cce4f11e200641604487887a100a240c7a7090e00a424084a7088a1ea2253c777002222043309258890f120428b86a089031a84b2685d50022165c3b885d111021a0497d893c88e324e4350443fab322a1c79789148873163c6fd43f986b22dca1f0c61314bd0f161748007166d082e48b820a87834794aea42f5a82e3bc20e6c0110df102f676284611fe50216232851d258e040c0e380bd010a4804146816b039a4d440c5815d05ea4bfc9b642f584da1bf417a8b691f7e3b7c7158b0b1edd0d4e0918121024a05f205ec1c7010a1c8c05e92c724020a340c690eb0316467c0ae83250a360d4c7d38b691f390d4e9de8723026e0f0421f42f59dda3eec15d8f94817b021417a859b031e021417a8723031a10e497183e10b361c5c38e92c70022480414680bd0d020fe423883c506a511c68c7843f92ea0e5a05ec08505ea1c5c38e84350be61c8c2cd80110afa1cd42db80bc8873021417a8723258e17e43f243e1810a0bd439192c721d6437419281c703710f363418188878b18542f843b98246192205ec0bd04650b067cc8ef105823a22004c0090bc50e86004878c873300243dd4397a0022da47dc4353826e064a17ac51d031a147435d92c70202040c17a8123010a4bfc1a78f79026e04cc28e81cd038e0a341a98745031605749de918f12ea25b4775435390e6196c6b185da869f071c490852c85eb040c28e8085118a01cc11d84a72ca106265388ecb168a399a05ec235024e04cc0c48943046902be05788fd017902160428f06830f071c0c394a1035a250c8de40bd817a2422042c08508c9081602493f4810b021417a41cf8206073a042c51d28ae0d4c102808504220a340e38123026e24cc0c58579046f358caea4085810a081628e90dc810b0b5c783808505ea4b1c90081c7024604dc0c18919040a04cc8788b11074623dc1934205a8ae3972042c2f5258e0b5c19282050022053c2fc8085046e549a192c15b0af1081610282d7258e13341a74205840a14740344205a58e0b5c17a81c70c3618ac9008325040a1c849b6814e840b040c0808011146e281c28e86e90dde1ac4683820511890e5634b84bb200d0d7e37788e286ab17ec886434f8e9205f2199c05d04190ca63128a8a85ff044c0e742e99e2e3abcb1a42e7965e282c50682651d7d046e320811b2c0201ba172cc87168e1b1c67e95d2856701c453c427f9346055ca9e427d87063d7443b8bfb15024a7446b886b03324c0a131cc3f15262bb45fa8b870ec623040cc895c8433086461f8aed0a02308210cce931a3e309a0f5c5b9078906562348fb682ef0d7c65c4175964a10e207cc5970bda15f2078ca59051d033e01782152041019e2cb934e8013033c17f83e7001205d417f4009801203e4033848708ea364c6c581eb1aca03c40ca8d9a81e30024033848708ea362c9e680f080cf03e4033800919b633642368cd703d6333c0ca817719b907ae67c80ce832b00242c28caf006e0e5c1d5417781e2019c0048cdb08da4f3466b40f980ce0024240847919b5033e067806705fe32bc00480f10a4a148c07c8d7519a205cc243850510c220348fb83951aee08646bc40f9819e019c17f8caf001200dc07884bf104221840bb81eb01f2065410cc66503bf1d2c4654195801232bc40d858500ce366c2818cdc82ef32bc25f8813100e019c0048177032a33742c28ca0832b033c17f8009074a06540784177819e0bfc00483a501e2121c0bb8d9b032b1a943a5840082ef00242c29250819f033c2858177019e0bfc2948525087631220bbc177019e0bfc29485250876146457c417785fe033c2a08067001232bc0bb8cd1097e204c1fa88072bc6337a0bbc009195e05c42408d48819f14942918c33019e144435080f0819f033c29482ff087a0ee2067c009074a03c40bb8259032a0f5c20080110b36137c06784e3035a1a043a084272c9e076e2cd871d0c3616d42be419582ee065465785290a46)) (q (ReplayFast.packedGroup 6 0x2643c087710e4e4bfc04d40998d420264afa825909d502664e8858a805f00bc04c85a9003608dc118802926ee4f6c3004099805e006c11785a91dd63e941638fb8805f006c11b85d700520844008864f005e4014775858d26ee02644b8860d1bda223c11787c51f4a103c1678fcb279e401a04cc5e50bd217ac7f28f73011a026411893c30c01026601f8959120e015c3f4402f805e02640578015211a02cc25e40f9825a07da057c099005e006c2eb80290baa004407c80e9278602bc08c9588815f00a4057908c82333d043898057023103e62ea802f013203e400d85d7005200442568745222a53641e3800b002e43fcac48f410233050c20040f9835606940d984bd0d11026608a8029003600bc25584af0d6a175c9e18211279a10048dd85112c7e2dac373402f803608dc0148099109239c4017801b046e212401482688133006c2eb80110132180c7c0409980523de4017c2751ac500b636c8470803700bc00d802d005211c43308402805f006c014811911da175401485d7003600bc09e81830cd219840088e09013209942218125092615f407c8011098210f42228157251605d20c1c02d0052006c201413d8052004400d8e09005e3bc477984850e06309a08cc64f0052091c0178119027a36f47788ef30062195c8938438827b046400d8eec823300bc1089295013200b400d960881f30044079953f0c760e02017c02d005200bc7e8409980360f245cc402f805a3b841238de5005e163400d8fcd0052175410880110c9e361c2018971204219a433085e50f8203e489286571fa501ae0178db6803700b4014821100361ddc22085412286145c350860f17b609d45c08b8b035e2e3200dc4c5005a091c2eb80290baa0044035863f087a44541be96330ee2006c09b813d0132147c0c183d907b601142be8a5308ce106c08c4183805a00a403580af887a0ff204cc43d0c7e0f5c2bf849b2291006e016802900d644543b884c5022a091c037801b236225945dc851e80d7131401685d700521754008806b064211448918311171e115c26d953f0de21814057895680d700b4123806b01321a940c1806f003636420c1c06b01321a9406fc13705ad026604c806b01be04dc08ec6a105ad037e014802d0f52131408a82470bae01bc00d9687236224f428f93dd08b2115c15682c4815f00442ea85d70de219a433083e703e210d204cd28b13f101ae3b884c5022a00a42ea8011015e01ac3d489910db22494258968717320622035c661127100b62eb802d087a3d440c1402d805a091c108864f01be01ac04c83e5023a37346d789991c01047601488ed0422193c7f385e912e23bb204cc06b005a091c6f78247005a01ac01480df0bae33b44768e8504223bb47ed858d0096451a035c0df27b6091c2eb80290422193c1f883eb21fe002c846806b013209b408e80bf1fc62c5c773411d9c622c5c70540999bce17a46d387e31b7901ae1238da300520844327806b1e9e04742f480991b8e1f8c6d6411d848e379a04cc99f1b4a26046e5406b848e368c108864f00d63b8c7178fd504d6163404c406b809601ac7728e3104d632ea035c5e900d638cc3f18ee681bf00b49ed82470bae00a4108864f023a07641f883eb21fe368c005908d1be63f7c06f8ff483b300a4016900a823b402c1f8890b1be5037e0358fe8805b00a400884ed0bae175401683ff09b2047487f800d001e36241ee84210afa115c262402d83b20b041a28445002217542eb84ed0cd219841a883e5135600a4016848905b2004427686911c1213142698ee9092205ac33c80df06d50d46a2c8380868b07641a284ed27b6175c2ea8011023a43fc6d4800f0cd219841c0411d89da175c01490ff00160034243811d0f52060c271411d8bae43fc007800b0052004427682c10d2238249ed85d507ca111421e89ab211a134c49e8187023a110a160c1d9068a13b49ed85d721fe002c00782c106a21382271c671211a1ddc49e42c189da175c01485d5042200443278b6b1de629743348661088a10f41c084c5211a045482285e512e20b020ecc247005237cc327824709c6369c9ed802904223d3c6fa865703b2223c2e58db283b3193c1238da702e600a47a793db1b46122438185890cae0764446879d10c64f8428482d91b92131c6dd83e509b25102271c4ed26160d4400584e1890e11c226cc3db03050d161a285d721fe002c00684d90e8a19a43bb8183211a24f226cc4ed068a175c87f800b090e00a42ea815700224454338908d07ca11144d584c511d6237c3518e08890f1d443a386610c7e525c92c893c868b13b49ed85d700521754008835121fe3824006800f068a121c1c0866107fe27ec24ed2590989121e27685d70052175400886690eee0ffc26284d307ba115c2be438191ce1e6433a8989093a13821a8c5d721fe003c2ea801128424f74340849d0ee2084a1a2c4ed02ae46e4a3f88ea85833a2480982d91de1060e01491130ee2110431f93db048e175c0c193dd098a126c8a4842507ae0fac0d689652b6a295426995ca830700a488987710ef258cc9ed8247096617540ab85c105820d1490b82751ef229d41a88321030627449b38b628307055c8898779030629d21a8c231172e071c4e88e44858300a416043458052444c3b8877908824f6c12385d70baa055c1a2932f03f2) (q (ReplayFast.packedGroup 6 0x472a1d6c0192ca10dfe1bf8e7f026e0a0a1cbd6910d410dfe07b905686cb0b042d885af194e1c9449e436393664a52141cfa31dce0b1c7da42618d223f1c7f791f5075a1b148cb42418b62090a006d2b704c20fa4397843b0e3a1c8c315861b002200341b1867d0d02090449e93fb09ba0a0a1b1c62b0d450986042871d0e2e18ac30d840500220ac495b82610afa0bdc7298c77092a06b41f691a1179a3ebc7d88e2b1f7a3d14747961684c34d8495b82b10e4619f4340824104c2154c6308831050724f48f2839684c31a0c34080850e460fb41308fbb1c560a0c205434b82aa1092165c5ed05ed094610c8a8d18422fbc93e8c2283930724977963f0d423f04314964a83bb391454c8a5f15262a0454b86950be90726552964f1cae04dcb4580711ed611840e48edf074607a435383211819072609b81332c960d8c1a5836522ae2f7c57986a721cd06d614a8e8507fd02f6315861b0e36004439081c9146e0fd41f785170a2218943178071036a57b405e81dd098a479471141dd971e2134a8041b58c56186c38d80110e42072451b83f50a2e1444312862f00e206d439182cb06fe2e3c891961f054609440ee437f8e4606d4038862f0c4a145c1fa81c9002218ac30d871b0e4228dc1658a85284a112c1bf81dd83ba053c230437f856219345b78232859707e454581dd9f6a0b2c7fb41c9ad2227e40dac62f00e21c8c390841f0c360044315851d07ea0fbc28b86250e3613b43039691036a12cc2628705039218cc7ce8acd28ba1f2454041b580223e946b191e5022a07243a981b52c3e1a343798d6304c207742118a8b06fd119e514838315c1107e390871b083d11062ca8242883f16541c9441b810a592a0fbcef105863e6205dc0550766158401983f100823e944a28121025a02ec13a8d632a8a10ecb43938c8177078c49081f7035a0a1c05d843b094e47921c8c39122c10ffe29d8a7687bb165c1eac5b3048500ee01e85a6807300ec01c94e4879315ac2b18242878f52848d843b187e609e49ed83f307e202721c9c49504850e46b3885e0870309e404e437d8922502a0f5c41703d50dd631f964086ab1ddc384400384d6000a19bc4df0e3a17b40ed4255859e095217dc59504750a5637288ef1721090e2ef80190bb107962cc959724a617620d3c969083d04964b78b8281a3006406886690249034600c864101a2069c01f83b0834f006406b8aaa81a3069c121814703ca08e4887856f2246258c0e980d084870064320859723aa08e414a41a78032190424981a7048605f47bd814724ea504a121c0190c82055c4af41a78c8200640ab82430762044c1c6803f028a069c1ea921905f610d419b85fc848700640be80d70c820d54121827286ab238c0a341738b1a09ac1ef403380664f047d640338d220fcc4a283e507e63eb473b803305b23c3a019c3f11f5a162473b8e291f4e3e8401981730e060d521b5c967000d0d460388a74868b00442b0856b10150a76111829c858320ac00c922e857f32042038393102d09a616a82be841308240034265806e00c401e8da4849740cc9924003817e163429c91470f86000c4444247aa0207fc4f1423789163f3a10dc4b302c507c600c866e83cb068c51a41d9a8c644ba0d7d61d20c9069610d8ed082eb2cfc5a18a69157e182429740ef8ee64a3a006c00d0bf24d5404495270e9205d407785f904a21bbc0d7400d82ea0fd400641758cca05d2006d355002a00340f285f904a21bbc45b8a0501de0214044801d2a4e0fcc0d787110476244c0d241afa6aa003400e80150bf209440f28163117201ec11981530c8e301a0d2cd911e46060e1ce82e9158105d62ca85f92a4e22dc03887670ee6260a077d3550bf2549c044844701de1c7416b40ef8bf2549c9aa80890cd6058c0778927088e3aec12886ef002a41640a1813d0be103be03885f904a24d54044801d002a549c33586ef010a0cf481280ef000e18245b28e2a82874d5404485f92a4e08cc49382348283164c0408140827b006411a41258022356c7838119a3fe165c3b886151a4d02be74f8206813701c4606409983a20e443ba883a805f0dd4226402d803208ea014d497211a19b2013d64b16c1006e737848b1e69006600d8019004e4f6c6c289370d41009e0138019003600a400882111d063f2c01795f508ea00b47fc402f9dd64ddc94a402780362eac01740198bae006c00c8bab004e071c8f293db07664e6a013c099004e1dc4014801b00322eac8f287a91322444c46d93388133009c3b880290036175c00c8bab002219848f283f1022a1f6445d4027803600645d5802707e200a413c802f0139009e00c8027013200a400d85d7175617548f293db21fe045475d926900160f1c35087a9177212b428f84d3229a572a04cc5d70765009e00c85d7076600649ed8029003600645d5802707e21ea44ed40278036009c0d288790052175c00c85a926721d443d490ff07ca003c274402780362eac9cd91e48033006c5d585d70baa006c01480110c9e479408a8099045e01cc03b802f004e026c1e385b927564ce47c080f30f52179405786fd00321a8cafa40af8d4a364204dd1150e8a1dc48c793dd1b21009e0088027015e4bec04d94cc815f00447c0824b1e55026e008843d14a502668f2928b0bae006c0148011042200bc0a38c650456) (ReplayFast.packedGroup 6 0x595414a9080815b083c13c820f011e0c8c09181330202040c14681c700e2004404286a104b602b4027842b10f6111c48c815d037e3de40da425b811e048c0808103038e004408b83b900c60e6a107c08f010a07220e7c6a104ea3de44ba82952caa433a047d395011d06ae61f8c3909de309a0bcc5a10b76083a088c9cf06120c5c5e5410f88221002071d313022a038a047c08f001208ea071c10102060044030968710f6073a047c135051a02140398011128e0404081887b011e0c4499d91e51f4a1a84796408f8d4258fc4fc8fac80c7004478e400980c601c40088101020621ec14680191516002402740638012018c00c81010206111c0e3874908ba13cc3c2828d00e252cc244402f802221ec244400980c6071c03880110202040c1468019089a21ec4b181b9021e491c0468009011e111c0bc87850e92044407189732332133404292030422062c1fa96670b15002603180190202040c14681c700e200440d58009089a05e443d8785088e1eac4b1802f1219002604281ab00320a34038825b08c2002212dc1010206480c1468071002209dc2ca8e5707de514c8148a8b04b509de08081031ef20ff44ab808d0a5906ae97e8063810a06b40d5894302b6056408192030032071c008806306861dec191830f16c5018e0ae815b03020a347dd806305720a52031c15d0206480c0c0815b02b20404031840104ee104c3f786f70fe5018e0d681ab1286040c080815900c611021a1c15d02b6060400c828d026e4e5454f834309b213bc50b84fb17d1136609b96511e1512c6008815513a5037e1ac8357158d027604e8665060e12cc06f842904da10fe97782f881bf111404ec0df1e5e0a4404e91fe85231d2c37d409d80220a4409b843f01390a46b1485e100e21cb42a0826d089a4cbc19184b3060e17042148085158e13641488b7b16a612c431b869100e21cb449885412bbe2dda148ca63037a20fc148863716b113660428ac70bc210a42e0830709662e7c1918b7903aa06f45cd8d030a8224a2258c085158e10a43698765107e22b44558a6310e2225c7b086590c6e2d4c8c68b5684d309a487143c58aca12c2165c71d059501e603c8f7a804b0444012429b85360f12100c5710401130681380b680d700f4035420d835a08321a2c321068912f613880f4895b14cc5b344819d6608ea22fc37b143d0f16190899285a3095480b423f896608fa15cc2590af10adeac08c3a840315842df41e383c60802106c1a3121d06be15c82d11cd106960d784ad044206920c1ce8b1f360adc1624051826a04fc0288d908117117c64140518116014435087230e3a4962045c283011601441068071000e30341bf408b8b3618949ee808b07de083409a84810789022e02893c127960fea028c20d026a01c4474808b00a2060c88783f50c524d5407a418380e20e341418135041a4f040c1859b00e20044226808b00ae01440aa87410d020fd41418135041a0f169e083c4811704d409f808b0a8e199c38e80990ef9022e0388011098212f4317800d082a022a25ec4bd07ea0a0c09f8135041a166c9e093dd2c9e004412c838b0c3a390c00382e9163e2aca260c4bd00e20e341418135041a4f04226818389860a34a1083f5000e060a25ec6250a6d0836260859b00aa04fc10684bd26891306317859b00aa04fc9a2820d83c615b4258820c897b015409a87170e3a1c2c48b80110e46166c09f84b113fa03d2258c5730d06301a22ac8d304aa115470d44ad9a2e3cea255ca7b061a29ba0ccc8d7253a0664466886a86bb189c551426f86ba025413744a7a08e1b1482442bf9c6238e415f8e2e893702dc00344958b3e4d3a166c2cd058e39e2244c44d0911034e069827889132a2c02740d3891209e401f804301a611e40698595007e00b4b3a40d3808600fc12c8493122608ec30386290c5e034c1fa8e0500e200fc11d8913092a040c6a044958f1610ec55c40d3807e00240698c0d0f162cc2249c91314951226021905a88f73034976898e88f316544d7445585723832213d2ef29dd09961328d611b8a00ac70943d987b2109a225c681147510ce0e087630c86269220fc3f720b50fae9d1960108490d8e1b18fb887bf01c423043db87e6013a1b1cf9d0d963ef2141c4810bc1098673c8e95059a0adc77b40e380e2038c22683db084d079e5958b2108aa2ca2027d057001310cc24483eb07be3b9c7e3929513660d8c7f88fc707be3b9c244837f1a5a20243c1880d112200f41f58ff31fde346c303804f1fee098436285a30b4a15742ab87010dfe0022027cee7009e3e4415d8fb4809f0a0c2cd83df1dce3f1c24483eb252a09647f98d2d10121e0c40387c70b0e079c341944b21da3d3417087df009e193c7eb869f09be076a1b1c48907d60d8c9e58f6a87d736fc099905e86c73f1c1ef83631dcd0f7e1bf8fef07be3f1c8fa847908d23fc420f8fec87bf0dfc7f783df1fe211ec22543df89263fb424483eb20be0f7a249c37f1fde11ac22543eb87d604cc6f443eb89123fcc773837f1fde088c9e78ff708f611ac7f88fed07bf0fac7f183f71dce12247f98587114638cc4d9816b07bd12267b584878b2e418412144758b621102219c43308974f3c7fb44339dce0b547da441f88664ef202dc49b2862136c33d805b0e91102e160870d1e4610242f043ff91f2))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c78889491aba0ea429a8f5a82eb01c482d84290a42395c44182910c0e05d413f81332d1600049e4810284ff220c82d802f0a4209fa148c5e101ae01440ee42418b320902144cc6724e23762012c009038e009445780770fa509f600488a883d73ddc0f5426393a20864131917504fa22c456e427f93a232720eec1dd0c4a0472047d2a5209e023a103c6250d424bbc55b8dda83bb18a4038813701ae00249778f7703ba07ae7158c9d0c1107760ee865f0cce0024977832105fa18947bb87590745041646484f9020a03a40f541dd8c4a04dc6be92ef00122adc303830700e2077202cc20700b20faa13bc551034d00be977802e846f3cbc23a8c7683cb18bc008800d08320cda0bfc00d082a0cda017c071256e05fc0179643272a0c8c2f08009063e28bc244819b041105fe9ca823720b60fdc1f6905d00e228bc24481e500e20c8c18f81c902fe082211bd39500e228bc303964304ae0c8c18f848904120fa4639800702e9082611b8e9f041109c69d187cf2626363488c426780e2122212dc04f021a4d6a12bc0d70df5092609d89211559077e00c81de848b0024481423788f6013a112c009086d066627f8198837b57fc6f84191837a24ec0c841bd846e06f46188bfb188a01c40108a98837b08dc03884f5037a563425b8361044a2a3c61786930865089690f86b310b506f603881bd14be2b74578936f15d106f60de921f044a214c5fc88b50d3215ea11bc4c329ce1d14ad74225956e36620dec1510dbe2fc43b181bd1b85064603880d91a8612cc11286df03222a3c6178ae903761d740cbc1511b8506462278191032e054457886ad092e210c97c88a50ca22b4a0c8c44f2416215c4238191046e4be45694237889e482c42b884109190896579963f0d4203f49d38e8a8443158c2b985f718ed0176139805c841f083c13c805c841f18a402e41e797ba0176183815700ba035c13681e7041e1dc488a89a31ac610fa107c1e7041e017406b826d0442358c7dc4221a5de27420f3cbab00bb02742e0805d0c4a079c459405d826e0172107c08500120172105c00918c5079e2cb81e704161dc410787190725083e3b886bb10e5082e8ff80191ab5079e03f86250d4101fe03f8ac90b360a449a781b99f7a3e5c15d8eee80ff0fdc0dc81e7279e48dc03f862f010a099c563407fa79e01fa0f3c2c10e96329a0dcd00908ea3f6c1f9804f277e37bc2cd942b07da1e1c7f383bb1c6d06564ea8b5082c33ee40ca8fae81db06e40768160839f10a46068375131d03e601f812101f106fe6d9848b1ba106d62d78440835f0894110821f1b61063607380090209062e2cd89dd0c61060e37083488303435c64f4169858a060c16781ae82bb05a410541598fa23dec25f4155a5725424927409381260a6208bc009115d040eb0491510bc2045c0818e8b01fa36ac22185132b69040e34b8699188a110cb04810322a1045e80882371d0d040e28895b482030a345fa40e3931e07a44d140ad803a2672047c1c11525018e0038ac280bb062446c82d6805f00240e392d1031a40cc8cc4009838e040c031800925a202b4a2a8ac92331002603180090c5202b2004c10102060a34038802f015a040ca2a808f01c6018c0048101051a071c038805d02aa20f4122828902ba12c202ec0630012071c02e8270811f055400480630202040c14681c700e2023c41e824502ba09e45a6932f28aa2bf2047c1c700c6002413c805d8bf21ed2004c08f00c600240808103038e01c40c080ad0a9e01740aa85f9107a095c4198113003e4cf40f3405d838e0024081818100c60404008805d0e2609c441e892102261b0a056c27900c5023e0ad808f00c6071c056818a811f46640ad806300120404081828d038e01c400880850d42045ca2a854f08f2244cb36815504921c4c22e805d011d05561388062822f018c13980850d42018c0ad80090202040c14681c700220924389847d08ba017400f966d011f3eb48318b1e80c700240808103038e01c4008835300c6023c042811702b624cc350887b272a05547bc89210c4611f400f8b412a6e2daa0aac6a12caa146c7d6413da682230a08bc00906a6071c0808103027a06e408b8645010a023c031939516c63e747bc851a827b023c9ca815d030202140478009051a2d8c09e851b052a40e209ec085011e018c00483530202040c7bc834f0ae6363c44c408f80c609b40428137051a1a84b2a8d63200d018e031800906a6040408185f9069d018e0a7808f00c60c7c19c831f026600249778085197a593cb2a8941160d018e0478307029e0404081828d0022018c223887b21ba13b413f917480c702140c0815b02ba2d8c031408f838e0e240a780090a3602147ce8b63160259547d64009811e021400483230d42592c6ed4009811e0024056c41f04f1018e35081b48013023c19181c7010a04f40ac80090d42467c1558b631ef259547e04009811e018c09e8159010a02b4099813700120a34038816321ba554c240815482b3096c09ec08f010a1a8403183230951018e04281c7031601c40e3828d011e04dc1908323015a06fc13c815d02b60564047812302660c8409b800902060a34008813d2732018c9f793ed0dae073a0dfc43d287e18a41f98537233e062c5b1832515ea29aa056c08f015a06fc31281c8837f02b4004866e836b) (ReplayFast.packedGroup 6 0x45403b8245015a03a4082860b231d01b600491b0808f1cc439d8658804f00241b84015802a011c099802700fe01dc1b8405f8bf222dca938838802b011c03f80150022005c5564027840e009a029c77707ee4962023c1dd004d00c600488a2804f011c1f6803100a601fc0ef80270469014e02380310b360eca023c03100e200440708ac909be011c2448b09001a076c09983cc808f011c07080710062122458481e5004f009c070807109821222023c07f0062077c11a4031815e01c4816802701c200c42ce83ed008e2a2c230842307ee41040a78e152209011e013804e80630384038848900a601c40708027015e40b4027846100fe0844018822b0b22017c7d78de314ca3d12018c071004e0384057902d009e1184202807f0422017c7e08faf1f7a378ca5d8031100e08143bf8f4526d63ec413489c312a2108c05c9217008e0834335405f95b2021492e404787de0e7c30c4027804e04fc03f802701c201c42268229265e08bc82e840507d20fcc1fa81430422011c0a78d62808f3f2c71a8fe520023bac47f8140804f038403883e907e6113482e807f0422009c1158595013a4cbc12b861b075e11d40da81b32a4e12bc0a783c0804f02bc01340458dea0594698402781c201c482e844d01c610141f483f307ea01fc0138df51bde379c6d381250102201c40983cf099237ac11a8dbd12a25a12013c07101c24174022844d01c60fa41f983f508520c1c02380b9265e1cbc00981630966159c2528026808f01140708071089a10141f4905d08520c1c30381271026011c7188d7f2c9638840bf821b28a5011e03880e120ba011472b9643089a038c1f483f307ea10a403f8211060e181c0158139025620443cb964b02fe12cc72e81630efa1d8402f832122ee01b435f8f45008e032a0bfcc6702fe2c8c31b8bf51502070c144417f974607545d6412780e2038482e844d01c60fcc1fa8807024e04ac09cc3f320ba0114b258fae825752ec80883412011049e71c94bb1c590116070807120ba113420283f3015e01140428f7701e904966fa8def0682379207acfbd1bc63ebc7d88eab2975011603f823501c201c422684170c36417407180af07d20fcc1fa842900220c1c030808501ea485c4f88127026e19ac0228124824f397414f40f5890201fa071c071002205fcb2740e180e2038456a80f50876038c3928517231a0a34070859b02061a8c340860705d20e745c08adf06ae298207ad38f01c7593c070c0e10b3a1c941fb83f3264a3c64a29945701e9038603f832301c24e3c070851702065824070851715921dcc14680e30876181c1984103826e03ba071c1750e510386564828d049d03362b681ff040102be191807f81c602bc0e980e10a2e49543928955130a0fa42618137019a1c5c225807f05d23e22071c1030d42038a081c127015e038465e828d02060fd41f9812b145e04dc066c0cd1f1259ba095c9d11f5e3eec7e08fbd090a3e22081c12701c2395c0578103009e04ac0004103824e02bc070828d07ee093c517813706fe040c000412ba4b25a2c0e487430986582423b83ed1475049e070964e81c70384057902d15920fcc12540e1815e11143bb922303b903765b88b8d254a2e1205bcadd15e64a9457540af815e02dc82e804e816f037407180b7015e01c4008804f09120fd41f983e918e60bcc09392170c9617e40c580e11cba3e240dc40e181ba02bc027807101c60fa424481270e5e4c4c2488c73242e17e4008864b03160bcc1f983f5016e01442b38265094a04ac7888d5d067e250421c8807106e03847748deb04463ff2095c4b301c601c424480dd015e013c1f48c73024e485c2fc80110c96062c17983f5060e330c0e58654824f038c038848901ba02bc02783e918e602dc09384b302562cfc59e8a69163a3214586412b89660c1c18f82f9194a2532093c0af009e01c407180b701ba12241f48c7305e607b41838607005e20b40db8127062625f415b84b51dde4edc2e48bae824f57ac66140dd81c602dc0388607024e0fd4226905d265e001c59f80dd025627340a78b0c825709f459e8a69163a18240a640dd816e001c05783070966330c093807101c6113499783f523da0e1c06e81370979037682e85f902560372093c0af009d038e9778629015e01c40ee8133009e1894183819b04c502de05785e10cca013a057c071015e075c0ee813f0c4a10a405b83ef03924bbc1f682910d420b9c2a6812701c633dc9a9412787de18940e4807103ba4bbc35081390c7e59040058d290fd502de0578291085201c41839243016e263c003884d03d647f43bc8cb903ba04fc8188127095e0fec276823f1fb23f94a2e8e4883d702bc0eb81eb139a07720f5c071016e075c0a789a2816f10a414880af0c4a075c03883070c7e02dc953800716822cdc2e98b43167a215453440af852210a40388a8b181a126c03881d708c22a2c148842907da02bc09f81eb0ac209dc5458429063e082213bc42903ae0a440388a8b08c230341f680af027e07ac315964b193907ae1f683ef0bee01c431881e504ee02140f54277929657dc0a741d783ae10a4038905b0c520fb45458c0d016e09dc0034175979a1bbc4e840afa0b610a4148817500e230345458461000e101405b83ef015e09f413f40af951610a40998055015e0bcc0c4427f84ca)) (q (ReplayFast.packedGroup 6 0x1f44fc8113018a2304036831715e103160db8bf917e22fd425c81c30a7e21bc87c80c7018a019403689ec80a7014c598402d9662003c016842903e100b6061809f036e27e403e8b310032003c183802d17f22fc45fa84b9038614fc9cc8869118645c40f680a7003a2fb2016c0c3014627e45988019001e0c1c2249399118607b40168065077a09cc3d0823d0501030e0ab8f04816f00648f9409f9662023e00c8087801e54b203ecb3113f20c1ca8081ff0d7a1adc00c8157010e01f45fc8ba317ea0074046ca812a0207b44c68bed135a029c25987db10e244aa043c00f06aa550a03ec06f00fa0c1c0168b3080fb0c1c4fc8b31009e01f421e89ac80fb54040278077002201f40ff81fd0d6e448c007813b010e03b421e8450810f12cc027811f0d7a06b4098830501e6118c5568249010e09d47bc834713a22aea03ed50103fe07f408f86bd0d6e448c00481c700da01dc4a1804f18be04c418280f31e0101e6007866e80df2cc4038806f00a60c5c9ad406faafe01c41468ab7062e2a5c6228af103824ae440087b3051a2bc4000806f112630da037c0710842520c9b240538852003c0f8404d801e006485240258ee610ec92c401d801e10f40f8400d80e20032007c04d0852003c00e914907de005401280d7009a10a400e800f0c7e10947a98079229218a4339877107964a9c0ab860707ae134c0cd80b71c6d0076012804d085235f4012801501ae0134314815706524d4c017801d06c50096314808d00a612cc0128051011e01bc977804d0852003c31289d1105e01f420280f480fb01340ab801507c2268c4c5898f19724ae440088711bf22a4c04a812a80df0134214800f07de4524047801500a60094028806f011a188400885ab0186027c3bb868b0a16286403e8cb502ba0a8c08d409f809a055c00a809e818702340268429001e0fbc8a4802500a2055c00a8543013d023e00a84b301862f5404740c3802a009402880c180120f1a02bc00928fd00960128056811f46e4312804d0852003c0ab860709da0fbc28991492956268c4c58cb9003a023a012c0150049015e0468621009a10a400880570eee030495781a3018616ac03e84e708ae1272061c057009a10a4060805307f60f2c007832b0c4a00543c589d102ae1bac0cd80871c890306312804d002a015c3c589d102ae181c276850b018602dc06040cd8376070456e40c394be2a0454c8a15152103063c589d11c55015e046804d0852003c31284b302ae181c02b84ed07de45241f089a313160da49458cb907063c548e088010ff6305454987a50faa029404a80c3057e09ba02bc157009a030431f83e10c4a262c4d1836900ad03060268429042e014c026842907f6084404686250966055c30380c107ae0f844c58cb926a60e0c0cf40c1801e193c26980cc816f274406080b7012a0372066cfcd1c6e40244e38fda80a70134214800f07da4524730808d02ae005411d8053013f244c4c7408d8c420134214800f02ae005400c866300a202341f683f7034e475400f9259131d023600c8621002a26ba02fc43d009d013602783f5009a00543128225009a199c94792ef0c52017a026c015009a0144314804f07ea05043338625088a35a402fc9d100af08647dd404d87b600547838015009e199c32f806f0bda1b049a2401d811a262a007c00f0032015a007c05f00a2007400a9687062201bca2a800b001e29040264057803a0054b438232803b189402f8011002a18fc0668051003204e42de843d0b5618a447093130942159c02b807714a61a8400e868f013e0a9c99693ee8273033402f805100320722066c0cd003204e2066c475002a03349d1806f0b3a4f0c1f6843d12ca20e2066c05f002a1a7405a932f09460efc3e78301087a4a0c99682a311c1017e00a81570c52017c0be9637007e4bec066861f1b21033600a883a811b05dc4d1405f802a023418880cd087a017a066d313037d017e00a808d0622035c31481f900be0044066911922462c0c34681490afa17dc41c81ad25860aba0a4c01516064464008859b05f605245568d91124620e2046c629037e16f4989968727de0a3c05c85f9087a20e4996808d087a035c92185ab231e004400a862111c254fc22d833d155a1f420e4c015046506fe00a80d70465018e1198062837310a40dc872506520fb40df80110b3a08da0dfc1b90e4a0fb42ce8015076610a411d902e83731674a2b804d002a51d46c8404d802a01349e781af802a4062026c261009a39dc16982bd1de9066e52f8a8115320554548414f80860632057c64106ba02bc8ea414ba3ca3c2200dc01b0296398cafa8215027e37920a5c01b042a07b473195f5027e48447ab401b829e006c09f819b03da052c779801b027e066c0f6848b22dd053e8fd8e768037053c00d8f1e833706fc6e2418b802a0e42083c015020d061e2cc83d482ff08ec5a0416581a6269a0a7d0d91cd6120c79240ed893e1a3407641438f6230f20a0c009030d04e600a823a825706bc707412782ce2c4a092c699200d03861938eb880bb0eb402e4039807239aa02ec0e100ba0a0c008859705820f242f08d5b135e16b448a8015194e1024524405d8506165c2f089af002a0172071c6370eca196201ac035134103869558365001e102a065c5b3048602be2ca8278815b1664121407f8986) (q (ReplayFast.packedGroup 6 0x1af400d84b4804f0dec013404d816e044c026830700db015c036404d822602dc038876f038a14cc027838503aa200425988710416019402684b50f6e10f4050404d816e0754038876f009a22c427884ed001214cc00c804f011e51fc21e8c12816f14cc1bd801916620864458404d809a2a62047c1150ede12cc1bd8b311162023c3db806504160862047c071155d007600c837b166207041c28771001e2cf400e8bad23e65914068933b059100763fc9171100220a4946923b076a4cec5e0401b809a006c214801d011d028660c8c150e0e3042047c01906f62cc48f281d5187a30ac0108c20803b111400dc07901fe070400c837b16620e143fe88a7011e007400c837b166203fc2e0804f0ee2003c0ab9353131e2c9400d8c1509760c6c277965718261a44468401b81fe055c02781c100320dec59883850ff21ff4453808f164a263c08a8d5b22e21dc4007842d11aa1d44320863d039a04c416080ad2476029c4688bc103da006c28781370605023e2e0804f02ae496c9a98b250f261e6a026c1c106f600645988c45070a2004438804d011e10f42228c1b187e3d94ab3408f8142023c57940a1809e003c0ab91b90a26262c9919114811f31142108c3f11ca309a026c1c100320dec5988385100221c46228c39009a30fc04787a3184d023e61c81ab009b46e4222804f038200641bd8b31070a1ff44238c45000235f425984c31862113c0bd8190803b130c6be4019811e0dec0138019001e055c08f804d0cde02dc2148777003a09e4131401d801e047c05b8777003219bc214804d011e0dec013801d188a30fc7b281d4803b003c08f80b70eee1d0c00c866f0852023c1bd802702ae007454b8c3d018e22c427880a509da30dc4958c18803b003c08f80b70eee1d6c047837b004e055c06281c1070a1ff43f380c701420674052910f06da07b49bc801d1779031e047800f023e02dc3ad837b004e07041c288010f4a1ddc00c866f0852031c032826d0256003c08f80b70eee00643378429011e0dec013827905f104c65d38bac818b1bf4062412b8966002463291e4823f003c13c808f06f6047c20d808f02ae003c0958f7914ea07041bd8027171633fc3fc917116aa028c00c82110c9e3ef476f85871c5614e43df87830b9a1f7c2d18284823f003c0958f79011e0dec7bb8edf0032023c1bd8f771f7a084432785871c5614e43df811f0f064424098412b811e0dec00c82110c9e04ac7bb8fbd1dbe161c715811f19264a24098c64f0fc504ae0b5808f06f60214b258edf011e0decb2588b7042238ac08f81731f65047e0078fbe8203055c214844504c503360e181010199023e0478157023e4a2c5408bf5038629445fd8bf9004e2fbc35094fd1f5a0c845da4129887a2fb208fd28b001e07c4222800f00322a8c31f8bed0c66055c5408085019a2b740f88429009a2e8c0518bf9004e08443278bf5036e25ac5f786971ad603f427e848f076e271c413407f984631040958aef02522fdc03f82eb187501fe0958aef02522fdc0388a9503a6310408f8c23002203f418b80211cee24446168c3517a2142c01f807f132a4e32095cc41023e308c038828d0012071c54a8c3b2aae280c25d80652526305c09581291876308c38284fb09de310c3eb8c3482573104094831717ed04a69ca811f82522bbc1838c2300e20a3454a8c3b038604ac18f8c41178653f408f412b82522bbc1468c3b060e2fdc8ac880110e2047c0388a95051a30ec0e18c23108a3102094c12906b20d9c5fb92b7188504a60b5801500e22a5471582790669047e0428c4280b331cc1f480588237003cb3b834a81f74f041fe40f981f204cc02a822914e20b5c8818a67194d03e67de8de3297620443e283d11dbd03d600781b881e703a412240ed967a2cac6a089d72465037600880f880af015c039801100ee1e440e380090309015e02b81c70012021c06e92ef163e044c891861681bb00240e3815723e20e341578d5b02ae0e340e38009010e003c86b82a9022604f40a2866f087a097c262405780ae1474004883a80af003c0ab805701ba013c0ab838d11d20024043898f08ca03b44c593bf20624f040d2869526a5015e0ab838d11d210f40048033038e0044007868500ae10040ad83e30ae60abc75a40ed838e002400791f108ca015c20083e30ae60abc6c7816881bb100c31f80412c81022e9778026810f03b406e8445009e055c0438019071a35f409a805d011503b604784451afa1ddc094878b001e2c7c24c867081bb010487f85992a5d022e210800112a6022a06bc49110f9027e34b81c1060e33fc3fd88a10ffa229c3f0832105c227dc4f98b3d06b6027c8cd8575030605bc36e86db0b0217142e4855f0f721f7444280d703d2183206bc2df05b603ec0f0409f86b60c1c276821900ae027a062ca9715262a64546835b038a12ec27d9532818701c45408bfb10aa2adcb338009038e47c204fc09f184213d4619409f8d2a2154a1a8c1e80a702145fd402d80a627e4013853300e200b203ed32f091100b60fc8488804f27e4183800f1662009c016805397460c5c5d7402d80324c5c8f940278186027c0db89f9022601f45988157060e028c0168053018a070446080d700ca01cc03b90f521f221bc0138af115d22bb425c840c81af030c04f81b7005a014c051830702ae) (ReplayFast.packedGroup 6 0x590c01b95870172007420b841d002a00bc3be80ed0b36022a009c037002200340078015008a08ccb438051005e1df400980610b3600ea009c0150466003ca748163002603b2030c00f0c62554c63a40518022003400a8051026a364402cc00f2c9d014600a823b008b00dc008800d001e395cb21801504ce007403e9217016a192c009881f00b21af4891803b00a2159c489809b009e0fd402280ab2046078c0e88e0680770044007801502c6022a00ec011006e003400a93a3003a05f426880b2803b0044006800f006e4e8c003809b009e0fd400a8051018200745a14037802200340078e572c86005401b806108522b2c1fa808121ba060401d874702c6469425980511226174c665408180c2005401b83f502810186008800d001e0054133804f056205ec04083de806f02f4007806104ce00440068015006e013c158817b010318c42cd80f0806f003c13380cb080a004400683f507d203d48048e371fce3f6c7e680810b0a00dc1d588070efe204c9b58d7f065e37bc7ba85e528a6094ca93816301121c4207ac00d043101860088ac70022003c1ef8b89001a181c5c68351170e099c0e184ff0196486c31b8b54801b01840078015001a3cbc22081b508ea560c0ef85b304ce06040d983032085003600a80610466003478340f185ca060a05ec04d07b500363158011001e005417b82cb0d06099c325800d0dc603c2030c00f0bc2018400a807f017a013c0c185c906323ea205ec061001e17840088085002a02f47d48e39063204ec5c540bd801e00441f4807f00c2005405e8267010a181c61485c902ae25ec71b814d11ea2ebc4f8921680c3003c2f08011010a005404d8b41025238a471c86cb2d22393202cc7cf00b100460308015072e0042030c0151e0d004600880610c5a18bc350800f002a08b432e40ed802a08cc0d193ee80c301842148b31001e178400884b3002a1b3a030c00f0bc20054027809b2c7a01fc71f81828023004400780610bc218bc059c00f0166001c04d802f002a013c1fa822501d902ce00787cf04ce0166065805880c318b400a8061046611d41e4813903be00bcac180110c5e003c3be80150296061440a8125022101861088011001e0054317802f0efa018408380cb01661d3caa4815281671874007862f005e1df4008806104b200540c08f7b07660614aea40618c3a5a1c98980610b7a04ac05985ef01e902ce32587548023003c00a819f04ce1874316862f01fe03f408f81652b8e0a6ca12801102e20a8c059810d02b6060c0a14165801e18b400a861d023e03fc3178267033e0594a3a81a7821a244c5a04165802a18b430e82710196003c8e180550d7206040b282388347005411982472625067e0078441068a1782083c00f04cd032e32580b9020d01ae007887e8077374c06583d8807300ec03580388337193c00d805f05910666a0c8efe83230bd47e8411b9b6a39cc1b98e8680e301c439c410780e2046a008c011020d01f6038807c830b00443f8418380e24d6a0c0c071069505ee008822082ef0044556417180220f120b7c071039d058603884aa82bb01c41284119802204620adc01105fd055e0388a3882930044109413d80e2087209dc071099d04e60088f80826301c4601412b80221d4a094c0710c11047e0088e4281ff004460340fd8022281a07ac011100903460389640819700443a040c780e24d92062c07114ed030e0388a7c816f01c453d40af80e22a02053c071153102860388a88813f27440ba872a811f2d0c55f8501166d02369e78032811701c412d406d82c23ae202fc01900fd014e329807e809b01c407a4029a0ce0b0c80e40278852006e0278445003500760388a69157e2cf40cc8b0c8037022c00d801d1a76014c00e8d3b00362fe45fa86fd00510076977801b17ea2b7400e90f910de06dc036401d80be009c188801b15ba01c45408bf517da4bcc04a8b7108ce007400c81b717f20134a808451171e023422c8bef174631bc06980af1cee2fec0b88854809b006c56e806d10d245c443688a717f20064595800f2b162fc435687f5288e34542e080a717464294528402780362b740388a8117ea017c5f692f3012a2dc423381b700362fb456e807115020064595804f004e2e8c31c804d0cc2001c0f688670fb621c4036c96b1ec1013600d800f009a079c551404d80522fe2013c01b17f219049a380270053030c5f740278c822fe400c800f0ee22a8c95e80290b82511c06588cf17e100760388a81009e45e4094401b809e1114013801b00e22a4c61e801d00da30fa00ec01b18421dc400d804d00e22a4c0e08c3d004e0c1c5768a3d10021e9405087fd0fc20d641bd81b700322cf40108697122203f46158c3305be1af43768223086a595c31f84b3003a3052026c07100360a345498027187a013437e806d813e3082026c28d010a30fa013c04d00320dec0478b310ed2009c00d804f00e2230c03681ed038233fc40087f90f4a45c42228b3d15da028402f8c15014a029c4608bad0406132c5c38019058202bc7d68695187d02868bc804f087a3052047c01b009e111461e406d888a2a4a026c11300d9009e00c837b16621af402784450295006e01381d5116213b4026800f0036021435d84b30ee2013c48d84350dda12b488c843d0301006e3b7802703aa013437e853300e2)))) (q (q (ReplayFast.packedGroup 6 0x1b41fc80891dd211a47704089925e505c2f48fc4810f00547908007252a379444e8f468103253c16e8ee880e73f3c7708de5129e3f0a035c01504d9014ea0b8e2c8083003c029403b801e014c7774031801e04c2008c03b00ca00444db806b021a00ec0208e61011a2d040398031024204b404089211ef209d45c54081934e4062018c03b00ca0044754803080d708b401d40579f520b3c808403b817a009c018803b0c0e000c6c8404d8ca6009a018c00f0062013c0268eee8063015c7778edd1de61b1c040808300623ba40358eea8107244c0bf406b88d63b743638679017a009ca34889f0f061c0c2c1808d1682173c1198e0b1dc640ac0358ee4806300c46c840819dde3b7477986c70b0602047748d911dba4f0c55481350aca3b8c6de80d7235d02060078eef07e23bb4779846f1b22064c7c440799bea1c0c6f7407580ca088c0bf406b8cf217a42648c8b104222443c488610d36114c25c969e80a309b413c807901be2b1c1b382d71e0e01ac09b808100a205d403a815f07f20e545664081958e0d9c95b8b8c80f3002416b407581be2b1c5bd834d06ce2db48728ba080d738f471582d51c1501a600794f11b2101360268053004d018e00785e080bf003c565405b801e099a022c045004e013c9ed805d16ea000c7058dbd1de63b8405f8555100e204420183fd0efe1e7c29e8b151da611cc77480e900b6135c5088ee309221014b4940598ab6498a028c0a116fa0254571404384d20e8c15d8f9a8007000c3488043029e06c2021c043000609b416781370925010e007800304da0b3c09b805927b6292a001c0270086000c6fa80511fa6241410f81371f59016610885e080a337d49ed9011127e0a7402783e507e23fac0b3900c800704dc9e7800f00ba244c11d8b3f004e0144027800303790146013805d122601444828de480a3009c02e891304da0de4482802719261f0489287c30f2a1ef4409858d00a23f142f4817302ce3a64308816b1f9a131c37e94c480a301747e78f9f0f8e45047e1902b08220c447a390ed009201d41718f8e808709b41bc80270b1a369c71e805d061640843e1880f279e15547164027804e3eac77882c71f7d009e0138df30266006a013c0592026006c0288043004e3bc202cc05900a301440328ecf04da064202cd3cf003501460288fab1de20b3c243901280a309b400780511fa23bc498688110f8a121c5ba9013081e033c10881f707fe3d52028d3db0035009e161818d1f31006e7788e8905a63efa00cc14f2031003e00c800f004e01e200cc0191ab6003c00d842900c60164783400f801e10a403c800f085200646ad82c900c6410a007c0190592003c02780510cd219841c58279163e017c5eb806500ba05f2028c0190592003c02892ef163e251403492d5161901a685580070ee200640354051a5aa013c00c82c925de014458f810080a3014408b405787e23bb2028c05100ad017e6f0805f010e178202fcde10bc21984334843d29b2020400689450066392c034805e81030f2402e8597030a3e92034c033074a37847d68e6308fe04d47d2405f9f5619843278cfb0ab23e8423883e72b2900ce0088f9e80272e245bf842f06a100466f08081002201a4027808b00264efc7308c7900bd004e019801301b63e94020808323ca0454257875101a22bfa009c0db0026398407d40139f4a4efc05484a7052e004c589840704d653d4044408b9bc20204045808d84224efc1b5408b96824efc0468fa8806b163401a4069809e022c9df80ab00d23c32055d3bf1cc2194c337807e811b194c02f408ba7824efc83290530ca64f0402093bf00be01fc4b38087034a05ba044c5e9277e4194329826b0fc6076410880db209101a609a808880674efc03c40119bc200cc09a8de1010201a49df8233277e02347d283f107ca022c5a082970026049c008408ba77e01a4003408985b239da040cde11cc23eaa012c025005d01de44d95170e7e0352037c1c10199009628b802480d30fcc05d4063823201e2030c46906ed0166107807880a3083c03c8429033500de01780370876003201bc04f002a0144350803700c2000455b800f02b900de00a963f00c658fc007807f0f1e00bc3038bfb015e0684066948317e64ebc45e87b3051a2adc4498adc805f00bc0078037018e2bfc000869700b21a84007801500e2018e0378fac805f003c01b802f15fd0186146800c80b30034abf8037806e005402c94d71e0d0166006804f006e007400a85410ee601646c8806906be1ca202cc0370d06166c35140518f160032022c00f031500de0d7801d0b36003401b8547001e0054303818f0f160114042862f1eee49ec09e89f9191d01162cd800f002a593c9a280e50cfe2164b338a32806f005477d401d806e00740d7403b8476069a01bc6a10e4603bc006401d803a00dc156856d2b4600542208063001a007401b82ad0ada005422082a903a600ec11d817902ee01dc1268db90e8e547a01dd1b70fa20cca01bc0e701d600545a5800c805f00543c5401d801a00bc4419521002a00dc2a2801d02b100deb45802faa4200542a58159051a0076089828b0289004e5078e65148d00463ab8ebd21a61b24866400d8022003c0069643088200dc0098011001e0034b219587017200bc00a801d00b208ec00a822c805f004c008800f001a) (ReplayFast.packedGroup 6 0x84450e8063000e015403d803f01324094708401b82660c7c95b946b194e0b5a009c1d11dae000c8ab400f9f1a000c6c8400d888645348a8400180c608440198021002600a40158015001a4f6c9df801b07620364027800f06a200045b8888329062b1c5c288dd02aa02fc01a8dbc8067004c015808b009e004c014802b002a00341f283f100c6090405682110b5e26c449a4029830e4efc009800d1259004e2cc93bf012a004600a8278801b01749ed82d6800704d401b8029026e244c11d8013005600449e78d9f00060084146808e800700340014011805600dc01481370022004c48986d50066505c3738de50d8e01d201bc033005204dc76e80371de61b1c0414037805204dc489823b00263bb46de8033279e3b84a5d8b37100e11b43bf8ee901d229b4a1082f11dc500ce09a802900563bbc09b891300ae4f3ca0b8fce802704d400980330a8200a401b803a802700cc2a0804f006e004a01dc0031ddd00ce0068029026a016c202803300760104027891300d500ce09a802707ce0fc40018ee51b7a3b843e68e0a80534f6c02e8029026a011c022800d00b60f9c0138405000616441328ee51dc2382c44392f68053008c9ed8027007a0174015805b080a04d40198029000609947718dbd1dda3b84779804b087201644634033a7b6009c02e807923f204dc0199594808f150409a8044807b04d4013805d27b6008409b80012b2a01e48fc8033843e00ac37387031b3d00c6015828d1662022c6b182f8805300340148402805f00bc5fa80af006210c404b403197f202bc0e18b2b0632020403f896b00ed00be0408063004200045f7828d15ba140403f875f015e01bc017803100662fca018c50b290601c4861402f804200045f78bf90d26020403f875f015e2cac214843b17da00c46e083b5112a00bc4538bf12b1a1ab436640338dbe065a018c63528fa2094880402f8986074c08a84af271a54ec35a850b035100b65a782d118d900a6087805e804b095401440218a2e00849c787250c5e0cec1398569080100869c78021271e1dcc396872b0d764b7c96d90610dd205242cf80250876284c88380b10bfd00963b9872b25b6339439686e925be41840a4859f004a084414686fd0056463404f8edf1ede3ebc013803d07a500969c78773051a03bc2a48063005a00ac1c7851b004a1cb419d872b25b6027c83086e91f3a3b7c47d92e1027e040c7fd8086805b1dcc01786ef25b600b4394402f80c60a348c68bcd005601cc7de402d8b3600bc325891e805709b4011c00d006e008621d802e800300b45fd8001062e3112000c02d17f600ac61f828d15e6029c03f832d10021ecc000802d17f6029c03f832d0ffe225c40087f7005630fc1468af3004250ec2bb804718362ec4a41965918720f2c613815109ee1352010cc4500fe17240168bfb014e0cb43fe87e100461db40158c3f051a2bcc55b8031004230c2018c4c317a2254c7d2806501ee1b1401980c9282e0b7a010c021184d008e03f802d17f61db40158c3f051a2bcc50080a713fe0c1c19687fd0fce3114011804f006201842e48bc70d5e2adc084843b183625843db8d210096024404940318046013c0168bfb014e01fc183802b187e50ec21d8c1a804700b45fd80a700fe0c1c19688010f6600ac61f828d15e6000601894830002008c61c406180fe0c845278c44805b01fc0308b43005a109c62285c90d4237da030c02b24f230fa016c02b0f1630fa015cc4500563d94016402b988a2f1c1868bc7188a029c03f8431038600ac2e48f6500ed00ae62286af00fe1dac05384310a662d0c0508bb100562fec02d807d242e02e40fd81d106460184895886d114e58fc3684061896623cc8b480dd15ad00ae0508bb1188a1abc03f80a70862070c299806103aa1ff43fc88f30fce0454015819d014a07d43998c1a8057029c03f843103aa12cc458836f0ed6070c50089ff05de256c032802b04162bcc048816d02120e840858298814331147b2807f0c6e1abc1b7876b014e10c40e18a0113fe44ac03b8c851e6221b443485c30b8e229c1cc86d10bce19dc898402d814e01fc2188c45225621d4401886922e2070c016915900ee2fec2e085c916860c7498e8bb1014602844f0402d988a0c6418380a700fe10c4622912b10de225c4349171168600b405189e10152038a016cbb1263a00b2054c5c1014307b41194041807608ea01bc00d271e00da01dc015004e013c01d8015004e013c02081371d0e0b4c7de404d8422018a00cd3cf0031004e026807e801f003c0094071801e01c203fc00f00fd01f6007807c8137003c5c44097801e2fda04ac00f2ce9022e00783de8113003c7974081801e0972039c00f1d8901ae007809a80c3003c22f4053801e222a004d3cf026601ac243826501120024705830b00a5002624380151e420024099813700e6009c46495e3100e2044300877f0f8a018404080971b7a11a4a308deb0422001c7c3940a81030f44771808106fa4f1a030ceef1fba505c10880071f0e502c0308ffc8113121c00a8f21026601ac0138089009e010471c8df105da3f3a044c487026e00240998123025e01ac00a810501a6488498996872056105c27984010112136c9de4089801201ac0698ac7002a009c09b813304ca232435090610dfa1c7c8f683e70c02022410882928113)) (q (ReplayFast.packedGroup 5 0x9600a8d62804700544da401f802a031200ec0150185006e00a82b28033005405b4017970e00560118278800300044bc401180023bba007c0011dd500360008edc80170004779400780023b7a002c02b01162aea000c00f0002001c002800b1226007ca589018801700ac005800f282e0042005c00f00320032000c005001e08ec000823104220f740054011800e3e3c15a8f9e8017001c0b48003003a002a007c007001a0024021400d800e0622005c00708aa0094482802c800f001c24a8007029e0b5a003c0050056003c00a800d0012121c0058211000e327415282d3074d002e01580170016003c00a800d090e001470c914d00123c840028039005640843e1880f00220b4c7438db5297639ea008c02b0e2a3ae2006c00d00c60042006c011001e0054005827b042208ac006800300a2009c8a681950035009e190800e801b2dd40158005007225fc15090211bc639e43de87c305b21f1c4078f67297201240f98d8505c200340174011800a004464e82d512810046008802b002f2c3455e800e8023003c00a802b001600141088e19229a0044001805100d9004600680288017003c00a80110016009c2c68031090e005a018c00f002a009c2c68011001600c4004801780a2005a018c02b000a005c169811a802f00ac0028de3113a3d12008c011001e005c2438e75003700ac002801b05aa3f4c7ab9294803700ac00280e0802f00440078015004e1634015801701ce00245e280310035005e0158011001e001416b808728ce005ca3b403185aa001456d92950061006e0028de31bae4a5400d4011801e005400282110022002c11a8487004e014471589051f5d002e4a882f303de4d3c8a880e7031a002c0cc40319bfe22747b440118062003c0088089299100c600780110012000c0158211000a08d44a88ec900d900be015805d00534a5415040118056084494a801105a639ea008c02b1d6d003e002802b0052003c001817d003a09e2007c0050022003c0a34029800a08ec0338f06801f12cc02e800e803722747b14011800a0b3473b82d307850016014801b279e006c01480f30012000c008802b000a01b44bb82bb1f150046008802980524f0400d402980560014a0b8e7b05a63eba00dc2d702663c1a008c03f03190016108801b00aa0044002802f00f600fc18a8e7705a63e7200dc04d000d004600d801100aa0844014868702664fcc1438927041a0622014c133060e0844002802f005602340328acf013600c406f94370ffa1f2c00d81ed044e170400a80271f5e38ac07c8380803704cc003848700d100160f482110052001402a807300f6034c00d80988053) (q (ReplayFast.packedGroup 3 0x7404280291ad6007a001c02b000a0004011801906320032000c0010056001400c83230006003c019800c80070004937877500060472002c02b000e0012004c6950022002400540118dfa0b5c3868010800f01fc0158013002a005c218804f006a001a00bc02b002d005600080030131004e6cb8000801f0004191800f24de1d1400988c3001a014c3658010800f009c00840018002008414680068003000400a4007956e001a00ac02b000b009400740018056000418384b3005e00b2000c0030966000400a8004806b005404e4033802a0582018c0152ca900be00a808a805b005417c4029802a2b1a013c01500e5) (ReplayFast.packedGroup 1 0x2600040158063004e1a84018901080030084002802b00fe006c00c80010046172418c80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32432 : (runProg 6 (evenMask 217) (s32432,get4 s32432 0) p32432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h94 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32432 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R Z7557 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z960,(R (R Z4587 u36 36) u100 100),Z960,Z960⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z5736 u106 106) u124 124),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u113 Z2744 113),Z6859,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7729 u94 94),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R (R Z4849 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2151,(R Z5954 u70 70),Z2151,Z2151⟩,⟨(R u113 Z2946 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4138,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1390,(R (R Z5176 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2367,Z6319,Z2367,Z2367⟩,⟨Z3189,(R Z7226 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z704,Z4356,Z704,Z704⟩,⟨Z1629,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z6639,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z7437 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7581 u94 94),(R u65 Z30 65)⟩,⟨Z985,(R Z4656 u106 106),Z985,Z985⟩,⟨Z2025,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2025,Z2025⟩,⟨(R u102 Z2791 102),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z300,Z3847,Z7768,Z300⟩,⟨Z1273,(R Z4883 u106 106),Z1273,Z1273⟩,⟨Z2223,Z6019,Z2223,Z2223⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7115,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4176,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1428 76),(R (R Z5237 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2401,(R (R Z6379 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3217,(R Z7254 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),(R Z4464 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5417 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),Z6703,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R (R Z7504 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7646,(R u65 Z65 65)⟩,⟨Z1048,(R Z4702 u124 124),Z1048,Z1048⟩,⟨Z2064,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2064,Z2064⟩,⟨(R u127 Z2841 127),(R (R Z6971 u70 70) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z368,Z3880,Z7826,Z368⟩,⟨(R u26 Z1296 26),(R Z5066 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6091 u70 70),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3079,Z7165,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z612 76),Z4236,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1499,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1499,Z1499⟩,⟨Z2491,Z6483,Z2491,Z2491⟩,⟨(R u63 Z3247 63),(R Z7296 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4500,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z5613 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2647,(R Z6752 u82 82),Z2647,Z2647⟩,⟨Z3491,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,Z7684,(R u65 Z130 65)⟩,⟨Z1084,(R Z4761 u106 106),Z1084,Z1084⟩,⟨(R Z2133 u106 106),(R Z5837 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2891,(R Z7028 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4010 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨Z2340,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4294,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5350 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6574,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7342,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4550,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6794 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3566,(R (R Z7538 u24 24) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7561 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z965,Z4630,Z965,Z965⟩,⟨Z1980,Z5747,Z1980,Z1980⟩,⟨Z2768,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7740,(R u65 Z237 65)⟩,⟨Z1168,Z4858,Z1168,Z1168⟩,⟨Z2155,(R Z5963 u82 82),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4146,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1395 26),Z5196,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2373 u38 38),(R (R Z6355 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3197,(R Z7233 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4430 u36 36) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5379 u36 36) u100 100),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2546 49),Z6655,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7485,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7585 u94 94),Z35⟩,⟨Z1004,(R (R Z4668 u106 106) u124 124),Z1004,Z1004⟩,⟨Z2030,(R (R Z5774 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u102 Z2795 102),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7786,(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z4888 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2236,(R Z6042 u70 70),Z2236,Z2236⟩,⟨Z3018,(R Z7125 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z600 76),Z4188,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1452,(R (R Z5248 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6386 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),(R Z7275 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5466 u36 36) u100 100) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6719 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R (R Z7509 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7659,(R u1 Z91 1)⟩,⟨Z1057,Z4712,Z1057,Z1057⟩,⟨(R u102 Z2072 102),(R Z5818 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2850 127),(R Z6981 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3886,Z7836,(R Z379 u24 24)⟩,⟨(R u26 Z1300 26),(R Z5081 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2300,(R (R Z6115 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3087,(R Z7175 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z616 76),(R Z4246 u124 124),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1504,(R Z5297 u106 106),Z1504,Z1504⟩,⟨Z2498,(R Z6515 u94 94),Z2498,Z2498⟩,⟨(R u127 Z3251 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4508 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5636 u106 106) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R Z6756 u82 82),Z2665,Z2665⟩,⟨Z3501,(R (R Z7525 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3758,(R Z7691 u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨Z1094,(R (R Z4774 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2138,(R (R Z5850 u106 106) u124 124),Z2138,Z2138⟩,⟨Z2902,(R Z7040 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,(R (R Z5151 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2345,(R Z6199 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4302,Z669,Z669⟩,⟨Z1520,Z5358,Z1520,Z1520⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7361,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1953 102),Z5701,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2706 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R (R Z7544 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7565 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z970,Z4638,Z970,Z970⟩,⟨Z2004,(R (R Z5762 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2778 u38 38),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,Z3823,Z7753,Z249⟩,⟨(R Z1177 u88 88),(R (R Z4863 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R (R Z5975 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4158,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R Z5201 u106 106),Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R (R Z6363 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z7237 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R Z4444 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R Z5399 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),Z6669,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R (R Z7494 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,Z7631,(R u1 Z39 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4680,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2050,(R (R Z5778 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2801,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7802,(R u79 Z340 79)⟩,⟨Z1287,Z4897,Z1287,Z1287⟩,⟨Z2241,(R (R Z6059 u70 70) u94 94),Z2241,Z2241⟩,⟨(R u63 Z3031 63),Z7133,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4204,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1470,(R Z5266 u124 124),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7281 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1757 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R Z6728 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z7667,(R u65 Z115 65)⟩,⟨Z1071,(R Z4722 u124 124),Z1071,Z1071⟩,⟨Z2089,Z5823,Z2089,Z2089⟩,⟨Z2860,(R Z6995 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R Z401 u70 70),Z3978,Z7848,(R Z401 u70 70)⟩,⟨(R u26 Z1304 26),(R Z5095 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2312,Z6139,Z2312,Z2312⟩,⟨Z3094,(R Z7187 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z622 15),Z4266,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R Z5312 u124 124),Z1508,Z1508⟩,⟨Z2503,Z6539,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4516 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),Z5658,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2672 u36 36),(R Z6763 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,(R (R Z7529 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R Z7704 u94 94),(R u76 Z172 76)⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),Z4787,(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨(R Z2909 u88 88),(R Z7052 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1366,Z1366⟩,⟨Z2351,(R Z6215 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4312,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5363 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6607,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z935,(R (R Z4572 u36 36) u100 100),Z935,Z935⟩,⟨(R u102 Z1961 102),(R (R Z5711 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2719 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R (R Z7548 u24 24) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7571,(R u65 Z26 65)⟩,⟨Z978,Z4648,Z978,Z978⟩,⟨Z2015,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2015,Z2015⟩,⟨Z2783,(R (R Z6914 u70 70) u82 82),Z2783,Z2783⟩⟩,⟨⟨(R Z270 u38 38),Z3830,Z7759,(R Z270 u38 38)⟩,⟨Z1235,(R (R Z4867 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2214,Z6003,Z2214,Z2214⟩,⟨(R u26 Z2984 26),Z7111,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1409 26),(R Z5206 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2389 102),(R (R Z6371 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3209,(R (R Z7244 u82 82) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6685,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R (R Z7499 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z7639 u94 94),(R u1 Z43 1)⟩,⟨(R Z1021 u88 88),Z4692,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5782 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,Z7811,(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5057,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2248,(R Z6075 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3061 127),Z7158,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4214 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1494 u94 94),(R (R Z5271 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2476,Z6402,Z2476,Z2476⟩,⟨(R u63 Z3237 63),(R Z7290 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R Z5606 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6748 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7677,(R u65 Z126 65)⟩,⟨Z1076,(R Z4730 u124 124),Z1076,Z1076⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R Z2884 u24 24),(R Z7021 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4000,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1308 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2327,Z6151,Z2327,Z2327⟩,⟨Z3124,(R Z7197 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4276 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z5325 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),Z6555,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z7321 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4538,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6776,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3536,(R (R Z7534 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3769,(R Z7723 u94 94),(R u76 Z184 76)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),Z4795,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2147,Z5870,Z2147,Z2147⟩,⟨(R u49 Z2920 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z465 26),Z4122,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1376,Z5167,Z1376,Z1376⟩,⟨Z2358,(R Z6227 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7217 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4340,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5370,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6623,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z948,(R (R Z4576 u36 36) u100 100),Z948,Z948⟩,⟨(R u102 Z1971 102),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2733 113),(R Z6818 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R (R Z7552 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7558 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z961,(R (R Z4588 u36 36) u100 100),Z961,Z961⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5737 u106 106),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R Z7731 u94 94),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4852 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2152,(R Z5955 u70 70),Z2152,Z2152⟩,⟨(R u113 Z2947 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4140,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1392,(R Z5177 u106 106),Z1392,Z1392⟩,⟨(R Z2369 u38 38),Z6322,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3194,(R (R Z7227 u82 82) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z710,Z4360,Z710,Z710⟩,⟨(R Z1630 u24 24),(R (R Z5376 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z6643,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7439 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7582 u94 94),(R u65 Z31 65)⟩,⟨Z986,(R Z4660 u106 106),Z986,Z986⟩,⟨Z2027,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2027,Z2027⟩,⟨Z2792,(R (R Z6935 u70 70) u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7781,(R u15 Z308 15)⟩,⟨Z1274,(R Z4884 u106 106),Z1274,Z1274⟩,⟨Z2224,Z6023,Z2224,Z2224⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7117,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4180,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1437 76),(R Z5240 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6382 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,(R Z7255 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5454 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6713 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R Z7505 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7647,(R u65 Z70 65)⟩,⟨Z1051,Z4706,Z1051,Z1051⟩,⟨Z2066,(R (R Z5787 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u127 Z2846 127),(R Z6972 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3881,Z7827,(R Z374 u24 24)⟩,⟨(R u26 Z1297 26),(R Z5071 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u76 Z2275 76),(R Z6095 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3080,Z7166,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z613 76),Z4238,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u26 Z1501 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2493,Z6490,Z2493,Z2493⟩,⟨(R u127 Z3248 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4502,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R (R Z5614 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2652,(R (R Z6753 u82 82) u94 94),Z2652,Z2652⟩,⟨Z3495,(R (R Z7522 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3747,Z7685,Z139⟩,⟨Z1085,Z4768,Z1085,Z1085⟩,⟨(R Z2134 u106 106),(R Z5838 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2896,(R Z7030 u70 70),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4012 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5147,Z1343,Z1343⟩,⟨Z2342,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4296,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1517 26),Z5352,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2526 113),Z6575,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7343 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4552,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R (R Z5691 u106 106) u124 124),Z1923,Z1923⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3572,(R (R Z7539 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7562 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z966,Z4632,Z966,Z966⟩,⟨Z1989,Z5749,Z1989,Z1989⟩,⟨(R Z2774 u38 38),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3814,Z7744,(R u65 Z238 65)⟩,⟨Z1171,(R (R Z4860 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2156,Z5970,Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4148,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1396 26),Z5197,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2376 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3198,(R Z7234 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4432 u36 36) u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z5380 u36 36) u100 100) u124 124),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2547 49),Z6659,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z7489 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7587 u94 94),(R u1 Z36 1)⟩,⟨Z1005,(R Z4672 u106 106),Z1005,Z1005⟩,⟨Z2038,(R (R Z5775 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u102 Z2796 102),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,Z7790,(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),Z4890,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2237,(R Z6043 u70 70),Z2237,Z2237⟩,⟨(R u63 Z3023 63),(R Z7127 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4190,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1464,(R (R Z5258 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6387 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u94 94),(R Z7276 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4474 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5467 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6721 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R (R Z7510 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7662,(R u1 Z92 1)⟩,⟨Z1059,(R Z4716 u124 124),Z1059,Z1059⟩,⟨Z2076,(R Z5819 u106 106),Z2076,Z2076⟩,⟨(R u127 Z2852 127),(R (R Z6985 u70 70) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z386,(R (R Z3934 u36 36) u100 100),Z7839,Z386⟩,⟨(R u26 Z1301 26),Z5083,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2301,(R Z6127 u94 94),Z2301,Z2301⟩,⟨Z3091,(R Z7176 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z617 76),Z4252,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u26 Z1505 26),Z5307,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2500,(R Z6519 u94 94),Z2500,Z2500⟩,⟨(R u127 Z3252 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4510,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z5652 u124 124),Z1871,Z1871⟩,⟨(R Z2668 u36 36),(R Z6757 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3510,(R (R Z7526 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R Z7692 u94 94),(R Z164 u36 36)⟩,⟨Z1095,(R Z4777 u106 106),Z1095,Z1095⟩,⟨Z2139,(R (R Z5852 u106 106) u124 124),Z2139,Z2139⟩,⟨Z2906,(R Z7043 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5152 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R Z4306 u124 124),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5359,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6597,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7396,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z887,(R (R (R Z4564 u36 36) u100 100) u106 106),Z887,Z887⟩,⟨(R u102 Z1955 102),Z5704,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2707 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R Z7545 u24 24) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7566 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z972,Z4640,Z972,Z972⟩,⟨Z2006,(R (R Z5763 u36 36) u100 100),Z2006,Z2006⟩,⟨(R Z2779 u38 38),(R (R Z6907 u70 70) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z258,Z3826,Z7754,Z258⟩,⟨(R Z1179 u88 88),(R (R Z4864 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,(R Z5986 u94 94),Z2191,Z2191⟩,⟨Z2977,Z7106,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4160,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,Z5202,Z1403,Z1403⟩,⟨(R u102 Z2383 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3202,(R (R Z7238 u82 82) u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z727 15),Z4448,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R (R Z5401 u106 106) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6675,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3353,(R (R Z7496 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R Z7633 u94 94),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4682,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5779 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2806,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3868,Z7804,(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),(R Z4899 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2242,(R Z6063 u70 70),Z2242,Z2242⟩,⟨(R u63 Z3037 63),Z7136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4206,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1471,Z5267,Z1471,Z1471⟩,⟨Z2454,(R (R Z6395 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z7285 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4486 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5492 u106 106) u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),(R Z6731 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7672,(R u65 Z116 65)⟩,⟨Z1072,(R Z4724 u124 124),Z1072,Z1072⟩,⟨Z2104,Z5824,Z2104,Z2104⟩,⟨Z2871,(R Z6996 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3982,Z7850,(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1305 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,Z6142,Z2318,Z2318⟩,⟨Z3095,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z630 15),Z4268,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1509,Z5316,Z1509,Z1509⟩,⟨Z2504,Z6543,Z2504,Z2504⟩,⟨(R u127 Z3259 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4524,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u38 38),Z5659,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2673 u36 36),(R (R Z6765 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3527,(R (R Z7530 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3763,(R Z7707 u94 94),(R u76 Z175 76)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4788,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2144,Z5859,Z2144,Z2144⟩,⟨(R Z2910 u88 88),(R (R Z7054 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5156 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2352,(R Z6219 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4320,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5366 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z938,(R (R Z4573 u36 36) u100 100),Z938,Z938⟩,⟨(R u102 Z1962 102),(R (R Z5712 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2727 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R (R Z7549 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,Z7575,(R u65 Z27 65)⟩,⟨Z979,(R Z4649 u106 106),Z979,Z979⟩,⟨Z2016,(R (R Z5767 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u102 Z2787 102),(R (R Z6916 u70 70) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3831,Z7762,(R Z271 u38 38)⟩,⟨(R u26 Z1236 26),(R Z4876 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2217,Z6007,Z2217,Z2217⟩,⟨Z2986,Z7112,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨Z2390,(R (R Z6373 u24 24) u88 88),Z2390,Z2390⟩,⟨Z3211,(R (R Z7245 u82 82) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z734 15),Z4456,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6691,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R (R Z7500 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7640 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4696,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z2058 102),(R (R Z5783 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3876,Z7814,Z349⟩,⟨(R u26 Z1293 26),Z5060,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2254,(R Z6079 u70 70),Z2254,Z2254⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4216 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1495 u94 94),(R (R Z5272 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2477,Z6411,Z2477,Z2477⟩,⟨(R u63 Z3238 63),(R Z7291 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4494,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6749 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,Z7678,(R u65 Z127 65)⟩,⟨Z1081,(R Z4732 u124 124),Z1081,Z1081⟩,⟨Z2125,(R Z5833 u124 124),Z2125,Z2125⟩,⟨(R Z2885 u24 24),(R Z7022 u70 70),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨(R u26 Z1310 26),Z5134,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2328,Z6155,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4286 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),Z5341,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2514 49),Z6559,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7331,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4540,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z5666 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2695 u124 124),Z6778,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3542,(R (R Z7535 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3771,(R Z7724 u94 94),(R Z190 u100 100)⟩,⟨Z1129,(R Z4797 u124 124),Z1129,Z1129⟩,⟨Z2148,(R Z5871 u124 124),Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z469 26),Z4124,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1382,Z5168,Z1382,Z1382⟩,⟨Z2360,(R (R Z6238 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3175,(R Z7220 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4344 u106 106),Z695,Z695⟩,⟨Z1606,(R Z5371 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6630,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z949,(R (R Z4580 u36 36) u100 100),Z949,Z949⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5716 u36 36) u100 100),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2738 113),Z6826,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7553 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7559 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z963,(R Z4624 u106 106),Z963,Z963⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2750,Z6882,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3810,Z7736,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z4855,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,Z5959,Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4142,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨(R Z2370 u38 38),(R (R Z6350 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3195,(R Z7228 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4422,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z5377 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),Z6647,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R Z7443 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7583 u94 94),(R u65 Z32 65)⟩,⟨Z990,(R Z4661 u106 106),Z990,Z990⟩,⟨Z2028,(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),Z2028,Z2028⟩,⟨(R u102 Z2793 102),(R Z6941 u70 70),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,Z7782,(R u15 Z309 15)⟩,⟨Z1277,(R Z4885 u106 106),Z1277,Z1277⟩,⟨Z2230,(R Z6031 u70 70),Z2230,Z2230⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7118 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4184 u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5243,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6383 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R Z7256 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5457 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R Z7507 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3718,Z7651,(R (R Z87 u70 70) u82 82)⟩,⟨Z1052,Z4708,Z1052,Z1052⟩,⟨(R u102 Z2070 102),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2847 127),(R Z6977 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3882,Z7832,(R Z377 u24 24)⟩,⟨(R u26 Z1298 26),Z5072,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z6103 u82 82),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3085,Z7169,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z614 76),Z4240,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1502,(R Z5293 u106 106),Z1502,Z1502⟩,⟨Z2496,(R Z6495 u94 94),Z2496,Z2496⟩,⟨(R u127 Z3249 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4504,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,(R Z6754 u82 82),Z2656,Z2656⟩,⟨Z3496,(R (R Z7523 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3749,Z7686,Z141⟩,⟨Z1086,Z4771,Z1086,Z1086⟩,⟨Z2135,(R Z5839 u106 106),Z2135,Z2135⟩,⟨Z2897,(R Z7035 u70 70),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z437 65),Z4018,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5149 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2343,(R Z6186 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3139 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4298,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1518 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7350 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4560 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),(R Z5692 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2700,(R (R Z6796 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3574,(R (R Z7541 u24 24) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7563 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z967,Z4634,Z967,Z967⟩,⟨Z2001,(R Z5752 u124 124),Z2001,Z2001⟩,⟨(R Z2776 u38 38),(R (R Z6904 u70 70) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,Z7747,(R u65 Z239 65)⟩,⟨Z1174,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1174,Z1174⟩,⟨Z2159,(R (R Z5973 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u113 Z2958 113),(R Z7096 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4150 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1398 26),(R (R Z5198 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2377,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2377,Z2377⟩,⟨Z3199,(R Z7235 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4438,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5381 u36 36) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2548 49),Z6663,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z7626,(R u1 Z37 1)⟩,⟨Z1006,Z4674,Z1006,Z1006⟩,⟨Z2039,(R (R Z5776 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2798 102),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3863,Z7793,(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R Z4892 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2238,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z7131,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4192,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1465,(R Z5261 u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6390 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u94 94),(R Z7277 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4476 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),(R (R Z5469 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6722 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,(R (R Z7511 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,Z7664,(R u1 Z102 1)⟩,⟨Z1063,Z4718,Z1063,Z1063⟩,⟨(R Z2081 u100 100),(R Z5820 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,(R (R Z6987 u70 70) u94 94),Z2855,Z2855⟩⟩,⟨⟨Z397,Z3950,Z7843,Z397⟩,⟨(R u26 Z1302 26),Z5084,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨Z3092,(R (R Z7177 u82 82) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z618,Z4262,Z618,Z618⟩,⟨(R u26 Z1506 26),(R Z5308 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2501,Z6534,Z2501,Z2501⟩,⟨(R u127 Z3253 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4512,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R (R Z5653 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2670 u36 36),(R Z6760 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,(R (R Z7527 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3760,(R Z7693 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z1096,(R Z4782 u124 124),Z1096,Z1096⟩,⟨Z2141,Z5853,Z2141,Z2141⟩,⟨(R Z2907 u88 88),(R Z7046 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5153 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2348,(R Z6207 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,(R Z4308 u124 124),Z680,Z680⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5361 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6602,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,(R (R Z4568 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z1956 102),(R (R Z5709 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2712 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3589,(R (R Z7546 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7567 u94 94),(R u65 Z24 65)⟩,⟨Z973,(R Z4644 u124 124),Z973,Z973⟩,⟨Z2009,(R (R Z5764 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2781,(R (R Z6910 u70 70) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z261,Z3828,Z7755,Z261⟩,⟨(R Z1180 u88 88),(R (R Z4865 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2210,Z5995,Z2210,Z2210⟩,⟨(R u26 Z2978 26),(R Z7107 u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4162 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1405 26),Z5204,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2384,(R (R Z6367 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3203,(R (R Z7241 u82 82) u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z730 15),Z4450,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z6679,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R (R Z7497 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7636 u94 94),(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4684,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5780 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,Z7807,(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z4900,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2243,(R Z6067 u70 70),Z2243,Z2243⟩,⟨(R u127 Z3056 127),Z7147,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4208,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1490,(R (R Z5269 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2465,(R (R Z6398 u24 24) u88 88),Z2465,Z2465⟩,⟨(R u63 Z3234 63),(R Z7286 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4488 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R (R Z5598 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7673,(R u65 Z117 65)⟩,⟨Z1074,Z4726,Z1074,Z1074⟩,⟨Z2107,(R Z5826 u124 124),Z2107,Z2107⟩,⟨(R Z2882 u24 24),(R Z7000 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3986,Z7851,(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1306 26),(R Z5120 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2319,Z6143,Z2319,Z2319⟩,⟨Z3096,(R (R Z7191 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),Z4270,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z5317 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2505,Z6547,Z2505,Z2505⟩,⟨(R u127 Z3260 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4528 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z5661 u124 124),Z1897,Z1897⟩,⟨Z2680,Z6767,Z2680,Z2680⟩,⟨Z3528,(R (R Z7531 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R Z7718 u94 94),(R u76 Z178 76)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z4789 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2145,(R Z5864 u124 124),Z2145,Z2145⟩,⟨(R Z2911 u88 88),(R (R Z7082 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,⟨Z1370,(R Z5165 u106 106),Z1370,Z1370⟩,⟨Z2354,(R Z6222 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R Z7215 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,(R (R Z4330 u36 36) u100 100),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5368,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z941,(R (R Z4574 u36 36) u100 100),Z941,Z941⟩,⟨(R u102 Z1964 102),(R (R Z5713 u36 36) u100 100),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2731 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3596,(R (R Z7550 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,Z7576,(R u65 Z28 65)⟩,⟨Z980,(R Z4650 u106 106),Z980,Z980⟩,⟨Z2022,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2022,Z2022⟩,⟨(R u102 Z2789 102),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,Z7765,(R Z272 u38 38)⟩,⟨(R u26 Z1238 26),Z4879,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2218,Z6011,Z2218,Z2218⟩,⟨(R (R Z3012 u106 106) u124 124),Z7113,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1425,(R (R Z5212 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u102 Z2394 102),(R (R Z6374 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R (R Z7247 u82 82) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z4458,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5414,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6695,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7642 u94 94),(R u1 Z45 1)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨(R u102 Z2059 102),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3878,Z7817,Z353⟩,⟨(R u26 Z1294 26),Z5062,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2263 u36 36),(R Z6083 u70 70),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4226 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1496 u94 94),(R (R Z5273 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2478,Z6463,Z2478,Z2478⟩,⟨(R u63 Z3239 63),(R Z7292 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4496,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R (R Z5609 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,Z7681,(R u65 Z128 65)⟩,⟨Z1082,Z4757,Z1082,Z1082⟩,⟨(R Z2130 u106 106),Z5834,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2886,(R Z7023 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),Z4004,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1311 26),(R (R Z5138 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2338,Z6159,Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4288 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,(R (R Z5342 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u49 Z2515 49),Z6563,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7332 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4542,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2696 u100 100),(R (R Z6779 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3559,(R (R Z7536 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3793,(R Z7725 u94 94),Z194⟩,⟨Z1141,Z4798,Z1141,Z1141⟩,⟨Z2149,Z5943,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4126,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1388,(R Z5174 u106 106),Z1388,Z1388⟩,⟨Z2361,(R (R Z6294 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3177,(R Z7222 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z696,Z4348,Z696,Z696⟩,⟨(R Z1627 u24 24),Z5372,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z6631,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u124 124),(R Z7412 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z951,(R (R (R Z4584 u36 36) u100 100) u124 124),Z951,Z951⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5734 u106 106),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2739 113),(R Z6836 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z7554 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z7560 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z964,Z4628,Z964,Z964⟩,⟨Z1978,Z5746,Z1978,Z1978⟩,⟨Z2753,(R (R Z6884 u70 70) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7737,(R u65 Z233 65)⟩,⟨Z1167,Z4856,Z1167,Z1167⟩,⟨Z2154,(R Z5962 u82 82),Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,⟨Z1394,Z5195,Z1394,Z1394⟩,⟨(R Z2372 u38 38),(R (R Z6354 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3196,(R Z7231 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z719 u70 70),Z4424,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1651,(R (R Z5378 u36 36) u100 100),Z1651,Z1651⟩,⟨(R u49 Z2545 49),Z6649,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3322,Z7479,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7584 u94 94),(R u65 Z34 65)⟩,⟨(R Z995 u24 24),(R Z4664 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2029,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2029,Z2029⟩,⟨Z2794,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u15 Z320 15),Z3860,Z7783,(R u15 Z320 15)⟩,⟨Z1280,(R (R Z4887 u106 106) u124 124),Z1280,Z1280⟩,⟨Z2235,(R (R Z6035 u70 70) u82 82),Z2235,Z2235⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7123 u94 94),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4186,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1447,(R Z5245 u124 124),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6384 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u94 94),(R Z7263 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4470,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5465 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7508 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7657,Z88⟩,⟨Z1053,Z4710,Z1053,Z1053⟩,⟨(R u102 Z2071 102),(R Z5817 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2849 127),(R Z6979 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3885,Z7833,(R Z378 u24 24)⟩,⟨(R u26 Z1299 26),(R (R Z5078 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,(R (R Z6114 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3086,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z615 76),Z4244,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1503,(R (R Z5296 u106 106) u124 124),Z1503,Z1503⟩,⟨Z2497,(R Z6503 u94 94),Z2497,Z2497⟩,⟨(R u127 Z3250 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4506 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z5616 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z6755 u82 82),Z2658,Z2658⟩,⟨Z3498,(R (R Z7524 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3756,Z7687,Z147⟩,⟨Z1093,Z4773,Z1093,Z1093⟩,⟨Z2137,(R Z5849 u106 106),Z2137,Z2137⟩,⟨Z2899,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z440 65),(R Z4022 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1356,Z1356⟩,⟨Z2344,(R Z6195 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4300,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z5356 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2528 113),Z6591,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z7352 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1952 102),(R Z5700 u124 124),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2705 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R (R Z7542 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7564 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨Z2002,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2002,Z2002⟩,⟨(R Z2777 u38 38),(R (R Z6905 u70 70) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z244 u70 70),Z3817,Z7751,(R Z244 u70 70)⟩,⟨(R Z1176 u88 88),(R (R Z4862 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2162,(R (R Z5974 u24 24) u88 88),Z2162,Z2162⟩,⟨Z2961,Z7102,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4152 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,Z5200,Z1399,Z1399⟩,⟨Z2378,(R (R Z6362 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3200,(R Z7236 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4440,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5398 u106 106),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),Z6667,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R (R Z7491 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7629,(R u1 Z38 1)⟩,⟨Z1016,Z4676,Z1016,Z1016⟩,⟨Z2040,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2040,Z2040⟩,⟨(R u102 Z2799 102),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,Z7796,(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),Z4894,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2240,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z7132,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4202,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1469,Z5264,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6391 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7279 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4482,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6727 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3727,Z7666,(R u1 Z104 1)⟩,⟨Z1070,Z4720,Z1070,Z1070⟩,⟨Z2084,(R (R Z5821 u106 106) u124 124),Z2084,Z2084⟩,⟨Z2859,(R Z6994 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3954,Z7845,(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1303 26),Z5087,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2304,Z6135,Z2304,Z2304⟩,⟨Z3093,(R Z7185 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),Z4264,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),(R Z5310 u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2502,Z6535,Z2502,Z2502⟩,⟨(R u127 Z3254 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4514 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5656 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2671 u36 36),(R Z6761 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,(R (R Z7528 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3761,(R Z7696 u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1100 u24 24),Z4786,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2142,(R Z5855 u124 124),Z2142,Z2142⟩,⟨(R Z2908 u88 88),(R Z7048 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5154 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2349,(R Z6211 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3154 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4310,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5362,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6603,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z922,(R (R Z4570 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z1958 102),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2717 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3591,(R (R Z7547 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7568,(R u65 Z25 65)⟩,⟨Z974,Z4646,Z974,Z974⟩,⟨Z2010,(R (R Z5765 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u102 Z2782 102),(R (R Z6912 u70 70) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3829,Z7758,(R Z269 u38 38)⟩,⟨Z1181,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1181,Z1181⟩,⟨Z2212,Z5999,Z2212,Z2212⟩,⟨(R u26 Z2981 26),Z7108,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1407 26),Z5205,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2388 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,(R (R Z7243 u82 82) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5408,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z6683,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R (R Z7498 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z7638 u94 94),(R u1 Z42 1)⟩,⟨(R Z1020 u82 82),Z4690,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5781 u36 36) u100 100) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,Z7808,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),Z4902,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R Z6071 u70 70),Z2245,Z2245⟩,⟨(R u127 Z3057 127),Z7157,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4210,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1491,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1491,Z1491⟩,⟨Z2475,(R (R Z6399 u24 24) u88 88),Z2475,Z2475⟩,⟨(R u63 Z3235 63),(R Z7289 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4490,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5601 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7674,(R u65 Z118 65)⟩,⟨Z1075,Z4728,Z1075,Z1075⟩,⟨Z2121,Z5827,Z2121,Z2121⟩,⟨(R Z2883 u24 24),(R Z7016 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3998,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1307 26),Z5127,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨Z3097,(R Z7195 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4274 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1511 26),Z5323,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2509 49),Z6551,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4536,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),Z5662,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2686,(R Z6768 u94 94),Z2686,Z2686⟩,⟨Z3531,(R (R Z7532 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3765,(R Z7722 u94 94),(R u76 Z181 76)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z4792 u106 106),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2146,(R Z5869 u124 124),Z2146,Z2146⟩,⟨(R u49 Z2917 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,⟨Z1371,Z5166,Z1371,Z1371⟩,⟨Z2355,(R Z6223 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,(R (R Z4332 u36 36) u100 100),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5369,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z943,(R (R Z4575 u36 36) u100 100),Z943,Z943⟩,⟨(R u102 Z1967 102),(R (R Z5714 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2732 113),Z6817,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R (R Z7551 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,Z7577,(R u65 Z29 65)⟩,⟨Z984,(R Z4652 u106 106),Z984,Z984⟩,⟨Z2024,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2024,Z2024⟩,⟨Z2790,(R Z6920 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R Z273 u38 38),Z3843,Z7766,(R Z273 u38 38)⟩,⟨Z1261,Z4882,Z1261,Z1261⟩,⟨Z2219,Z6015,Z2219,Z2219⟩,⟨(R (R Z3013 u90 90) u124 124),Z7114,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),Z5236,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2397 u106 106),(R (R Z6375 u24 24) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3215,(R Z7252 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z737 15),Z4460,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5415 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6697,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z7502 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7645,(R u65 Z63 65)⟩,⟨Z1025,Z4700,Z1025,Z1025⟩,⟨(R u102 Z2060 102),(R (R Z5785 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2840 127),(R Z6959 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3879,Z7822,Z366⟩,⟨(R u26 Z1295 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6087 u70 70),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3068 u124 124),Z7163,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4228 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1497 u94 94),(R (R Z5274 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2479,Z6482,Z2479,Z2479⟩,⟨(R u63 Z3241 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4498,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1808,Z1808⟩,⟨Z2645,(R Z6751 u82 82),Z2645,Z2645⟩,⟨Z3489,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7682,(R u65 Z129 65)⟩,⟨Z1083,(R (R Z4758 u36 36) u100 100),Z1083,Z1083⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2888,(R Z7026 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1314 26),(R Z5141 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2339,Z6163,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4290,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R Z5345 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7340,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4544,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6793 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3563,(R (R Z7537 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R Z7726 u94 94),(R u1 Z200 1)⟩,⟨Z1142,(R Z4806 u106 106),Z1142,Z1142⟩,⟨Z2150,Z5947,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4128,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,(R Z5175 u106 106),Z1389,Z1389⟩,⟨Z2364,Z6314,Z2364,Z2364⟩,⟨Z3183,(R Z7224 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z697,Z4352,Z697,Z697⟩,⟨(R Z1628 u24 24),(R (R Z5374 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6638,Z2541,Z2541⟩,⟨Z3318,(R Z7423 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z952,(R (R Z4585 u36 36) u100 100),Z952,Z952⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z5735 u106 106),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u113 Z2743 113),Z6847,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R (R Z7556 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32432 ok32432)
