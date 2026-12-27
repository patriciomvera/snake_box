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
private def s26462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 9298086833846011674640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981902380672499858) (lf 114355585286156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 8117540251321749930004) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 13087604776) (lf 13624270987) (lf 13624270987)) (node (lf 7852204083) (lf 102265856147496) (lf 7852204083) (lf 7852204083)) (node (lf 8191345281055680184474) (lf 13289119814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072827) (lf 127554758180906) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 102265520816186) (lf 1237015) (lf 1237015)) (node (lf 12953428125) (lf 9298023804341949300790) (lf 12953428125) (lf 12953428125)) (node (lf 1925349) (lf 1004421478118785104) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 7674728341350577111096) (lf 3178765) (lf 3178765))) (node (node (lf 14832345237) (lf 131952334995540) (lf 14832345237) (lf 14832345237)) (node (lf 13893197963) (lf 1080977167783460942) (lf 13893197963) (lf 13893197963)) (node (lf 1958123) (lf 828753594659684364) (lf 1958123) (lf 1958123)) (lf 3293511))) (node (node (node (lf 1335443) (lf 837759150552727568) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 6715371533333206204444) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076821) (lf 1004413777510744084) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 14093533220) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 11544059948) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 1008898681950863400) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366271999406669852) (lf 15571083368) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007679) (lf 120958627840056) (lf 1007679) (lf 1007679))) (node (node (lf 14564139159) (lf 927848738507571264) (lf 14564139159) (lf 14564139159)) (node (lf 1564855) (lf 138550948364346) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 9002947964452679057476) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 1080983768276009050) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 123153356161108) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072817) (lf 1044936275599491084) (lf 2072817) (lf 2072817)) (lf 3227987))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 138548935098396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215052822) (lf 107764957872164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 1098987168514752548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512728584) (lf 11678277678) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524816023607) (lf 864785694508711980) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1098983324787834936) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 134153707094086) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972878685320413320) (lf 1597524) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1663171) (lf 1135012667536113728) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 882780298319003656) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9003002010946742485066) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 8191291231262545068174) (lf 1004384089891045384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 1044916484390027284) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 94569274638376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12691900407449987498068) (lf 1004418176765280294) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 963870386754863158) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 9298140892434703007788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474209) (lf 936857586962661446) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248952513) (lf 127557845188696) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 131955757547606) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 127552476479496) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 16175079633) (lf 1099000913752653832) (lf 16175079633) (lf 16175079633)) (node (lf 17248952529) (lf 7969795161945964691476) (lf 17248952529) (lf 17248952529)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1080943082922999824) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076883) (lf 118753631862796) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389599349) (lf 11140382756) (lf 8389599349) (lf 8389599349))) (node (node (lf 909820593553129611) (lf 963877533915988008) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825508373) (lf 864783495485456424) (lf 3825508373) (lf 3825508373)) (node (lf 1810525) (lf 13556768842) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 101167015591986) (lf 2105597) (lf 2105597))) (node (node (lf 1499287) (lf 981886984287633466) (lf 1499287) (lf 1499287)) (node (lf 105565599924380) (lf 131953610063926) (lf 105565599924380) (lf 105565599924380)) (node (lf 1925351) (lf 972892974609006674) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 7748569360841078079544) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 138549404860500) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 12348489740) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 756690507358601244) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 1004418175557320724) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 16375513124) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 107213927120940) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 1008898683561574440) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 882810542271004722) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 111063828348996) (lf 2105583) (lf 2105583))) (node (node (lf 12416360585) (lf 981890282822516800) (lf 12416360585) (lf 12416360585)) (node (lf 1441222253865320504) (lf 117660629778496) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564517) (lf 9126903816) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8117540277710028996676) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 1080987066810892384) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1876141) (lf 972892974139195404) (lf 1876141) (lf 1876141)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 878301993364799516) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 8855364982673246896156) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164807) (lf 115455096930340) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 972892974139195428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 936836693155233928) (lf 963877534318641198) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639529) (lf 123156845821996) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 936856481008582724) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 127556905664586) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 14631329882) (lf 6107144219) (lf 6107144219)) (node (lf 1459212463387459588) (lf 123159127523406) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577798375) (lf 91268592222216) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 9003002015344788996178) (lf 3522863) (lf 3522863))) (node (node (lf 1581217) (lf 8264843985735028801552) (lf 1581217) (lf 1581217)) (node (lf 1712209) (lf 12818907144) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 97866467393556) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 1188972292932182020) (lf 1008913529384468508) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3959873587) (lf 8043555127638289121320) (lf 3959873587) (lf 3959873587)) (node (lf 15034163414) (lf 14966669354) (lf 15034163414) (lf 15034163414)) (node (lf 9298289549712696230074) (lf 127554489745446) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 1008913531129298998) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 1135001672419835948) (lf 12550758555) (lf 12550758555)) (node (lf 9445746397716005191888) (lf 936859785985917002) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 134155988795496) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1008919579315667022) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 131956025983066) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044840) (lf 8560117987306438590472) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506497)) (node (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1080987069898670224) (lf 122606686879756) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679251) (lf 8117396136133673811988) (lf 7852679251) (lf 7852679251)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 963849493148254224) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 122605478903828) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 1098969576328445988) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887580933094851559428) (lf 1080971124227833896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1387172460663029780) (lf 117659019165736) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725718605909) (lf 14093639762) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072797) (lf 120958225186866) (lf 2072797) (lf 2072797))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 12282159239) (lf 12282159239)) (node (lf 138550948757660) (lf 1135007169977974838) (lf 138550948757660) (lf 138550948757660)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8560280143281303289912) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 1008923977362178134) (lf 778267) (lf 778267)) (node (lf 14832722117) (lf 9298167932724164952142) (lf 14832722117) (lf 14832722117)) (node (lf 16980517099) (lf 14496235532) (lf 16980517099) (lf 16980517099)) (lf 3457359))) (node (node (node (lf 1409392645) (lf 107212048072720) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 1099000914557960212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393833) (lf 990889780730806308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 1008900885470511148) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 95669054717996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1004421476105519154) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 120959433146436) (lf 2056431) (lf 2056431))) (node (node (lf 14563942537) (lf 1080969474624847936) (lf 14563942537) (lf 14563942537)) (node (lf 17248559289) (lf 12885884992) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 6567707497755597504520) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 7969939304621831503942) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 1135030262339436640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967751) (lf 1008926171352268890) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 1098999263142838284) (lf 7584211023) (lf 7584211023)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 878307490923020316) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 85769960718364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 120952655151140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332443) (lf 1044956066809085988) (lf 8255332443) (lf 8255332443))) (node (node (lf 114359947894920) (lf 837769597188259894) (lf 114359947894920) (lf 114359947894920)) (node (lf 12416639145) (lf 8265069181109560524844) (lf 12416639145) (lf 12416639145)) (node (lf 53332555800657) (lf 1004421477313478724) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 120960238452816) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 14362001492) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 97865662087176) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 15101075617) (lf 6346436645261274316816) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192721) (lf 1004403881100640264) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657395039200723024) (lf 114359142055956) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3342691))) (node (node (node (lf 11342520453) (lf 1134996726765027356) (lf 11342520453) (lf 11342520453)) (node (lf 133603213598867) (lf 9297933724652820332584) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 936853737262678058) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 9002839861568947552294) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1220629) (lf 107214598504502) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 117659421818926) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397715736690848) (lf 972888576562495562) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875818004) (lf 1135020366734786638) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829174300683) (lf 15033368672) (lf 58829174300683) (lf 58829174300683)) (node (lf 1080992019110461608) (lf 8560280116893024223240) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195205)) (node (node (lf 96218610196615) (lf 9664364560) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 778252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 8117450179329202356244) (lf 16577896691) (lf 16577896691)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 756694357259911184) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 9298167898639304491024) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 882786897200971796) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 13153894436) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154255887) (lf 1135014319756378152) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 11275272232) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 14967046232) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 108863999754296) (lf 1056863) (lf 1056863))) (node (node (lf 12416376981) (lf 1135014320964337722) (lf 12416376981) (lf 12416376981)) (node (lf 516151) (lf 117660227125306) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1098997064119550015) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8117459212916736180292) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 1135024764781297750) (lf 1319055) (lf 1319055)) (node (lf 1810641) (lf 1008923970718318676) (lf 1810641) (lf 1810641)) (node (lf 1925293) (lf 882806686598234124) (lf 1925293) (lf 1925293)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 981891930814890000) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 119857237147676) (lf 96218878664843) (lf 96218878664843)) (node (lf 48934106488855) (lf 778276) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 990893079265738788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 107213927415852) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 102266124582956) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 909828286174543928) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 114362497499206) (lf 2023615) (lf 2023615))) (node (node (lf 972865490509791368) (lf 1135014321366990912) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 747672307484622856) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 9003002008747719229510) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 1135039058432458864) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 122606687084582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 936830091722522644) (lf 16175194347) (lf 16175194347)) (lf 3178845))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 1080949680529866780) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348821) (lf 14966636582) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570256915) (lf 13087719478) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 94566053740588) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 1098986074036666436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 120960372670546) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 983124) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473723)) (node (node (lf 352291) (lf 756683907872915472) (lf 352291) (lf 352291)) (node (lf 16174948559) (lf 972852292678778888) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 127553281785876) (lf 16175194321) (lf 16175194321)) (lf 3506539))) (node (node (node (lf 2885787659) (lf 878304193193394216) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 819747496795750440) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 12348809272) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756252) (lf 108863060230186) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10182981046450943836164) (lf 12483584058) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123835) (lf 95665565368366) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 1099000918181838922) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 7969939293626715226162) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 119857706909780) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 16912449656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033566376) (lf 294924) (lf 131957033566376) (lf 131957033566376)) (lf 3342661)) (node (node (lf 127005875364007) (lf 131951059927056) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 107758515421196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 9002947938064399990804) (lf 16577880275) (lf 16577880275)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 963849490866536464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 122609505796108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 9002983966861419020308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 92369916166184) (lf 11476885643) (lf 11476885643)) (node (lf 3422855189) (lf 8264979106917989695528) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 13288333382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050869) (lf 134151828045866) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838921751) (lf 107214866645050) (lf 5838921751) (lf 5838921751)) (node (lf 16980123821) (lf 113261912113206) (lf 16980123821) (lf 16980123821)) (node (lf 1990885) (lf 990906280049344592) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 7969876246530466807864) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 131954482479188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15772377291) (lf 113257751412814) (lf 15772377291) (lf 15772377291)) (node (lf 2056427) (lf 11408850956) (lf 2056427) (lf 2056427)) (lf 3342663))) (node (node (node (lf 1597587) (lf 878304191582781456) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 7084306414808068325404) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327403610181) (lf 936853735786283028) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 14496235556) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 13087637548) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 1080956277062533160) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861148) (lf 16376127604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 127555697705016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805747849) (lf 105564055699520) (lf 10805747849) (lf 10805747849)) (node (lf 1564847) (lf 102262635135034) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 1099005865245966440) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7969939303522319876164) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 61028331806795) (lf 131949449314388) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980517037) (lf 945863679390810124) (lf 16980517037) (lf 16980517037)) (lf 3277139))) (node (node (node (lf 107762072748165) (lf 878294296783290396) (lf 107762072748165) (lf 107762072748165)) (node (lf 8633913990596238000266) (lf 7896134290838605381660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748167) (lf 108858027065380) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 1098989367538040868) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114908697059465) (lf 13087653934) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 113261241024556) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1099000916973879352) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 114362765934666) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 14362001443) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 13825114190) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 990866690986508296) (lf 7986798663) (lf 7986798663)) (node (lf 3408175) (lf 9002956978249003581520) (lf 3408175) (lf 3408175))) (node (node (lf 12953329821) (lf 7600761199080276983824) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125297806) (lf 105012487553032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 1098959680723779604) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 1188959098322862084) (lf 981874339434151964) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071961176664227982) (lf 7600833269868454576168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248486510676) (lf 1004421475300212774) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846250203) (lf 114360350015526) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 8855446056262632734764) (lf 12550824107) (lf 12550824107)) (node (lf 141302345441489) (lf 1004421477447696454) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248821441) (lf 134154915053656) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 981897979403911246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 14362280022) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 134149546344456) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 3020234789) (lf 8855211853688846254096) (lf 3020234789) (lf 3020234789)) (node (lf 15101206673) (lf 81370235961356) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314385) (lf 8560090972305744085012) (lf 141303419314385) (lf 141303419314385)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 79172890951696) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369477) (lf 122610042732556) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 801731996492808228) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944059559947) (lf 981891932425502760) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204069) (lf 9298023796645367906344) (lf 7852204069) (lf 7852204069)) (node (lf 53332555817045) (lf 13959299135) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549853) (lf 107764085456946) (lf 16980549853) (lf 16980549853))) (node (node (lf 1761431) (lf 981891933633462330) (lf 1761431) (lf 1761431)) (node (lf 138551351525548) (lf 12214796342) (lf 138551351525548) (lf 138551351525548)) (node (lf 1990887) (lf 1004421478253002834) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 9002947957855609290808) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 138551552344148) (lf 778273) (lf 778273)) (node (lf 14027415749) (lf 963883578008715342) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 13153894412) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 927831143100301328) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 94568469331996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 990873288258060308) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 891810587452260388) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 963864889196724268) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 9298167911833444024360) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1004413779524010034) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 114362363281476) (lf 2105567) (lf 2105567))) (node (node (lf 14563844233) (lf 981891934036115520) (lf 14563844233) (lf 14563844233)) (node (lf 11806492703664705568800) (lf 119859653066816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 828737101985054728) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 9002983993249698086980) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 1080987068958376032) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 981902374564741206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072749) (lf 990907372917112844) (lf 2072749) (lf 2072749)) (lf 3178841))) (node (node (node (lf 4764917767) (lf 837759151358033948) (lf 4764917767) (lf 4764917767)) (node (lf 164929764409380) (lf 963856087936303132) (lf 164929764409380) (lf 164929764409380)) (node (lf 118211661586583) (lf 122609640030244) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 990907372917112868) (lf 2056315) (lf 2056315))) (node (node (lf 114358941237384) (lf 981891932828155950) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023593) (lf 131952938975276) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 945863680263340100) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 134153975529546) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 15033720928) (lf 3959644179) (lf 3959644179)) (node (lf 1459221259480481796) (lf 131955220676686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 9003002018643323879512) (lf 3424565) (lf 3424565))) (node (node (lf 1843361) (lf 8855139796094808195088) (lf 1843361) (lf 1843361)) (node (lf 62128917192783) (lf 9127583752) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 101165002326036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))) (node (node (node (lf 9731907719) (lf 1080953531236483100) (lf 9731907719) (lf 9731907719)) (node (lf 102816619585683) (lf 8264916056523206393896) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004400584847409194) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 134151559610406) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 105564793733166) (lf 16845856939) (lf 16845856939)) (node (lf 8302034753247350751392) (lf 936859779543466058) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195139) (lf 7969822200036403380274) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521677) (lf 1080977171206242382) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575395639430) (lf 14630715482) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860028456) (lf 8117513223126915891208) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522881)) (node (node (lf 88859811120682653817520134) (lf 864770298930003984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618231379) (lf 105014769303564) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 8560117993903508357140) (lf 7852679219) (lf 7852679219)) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 981863891657768976) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 12819005460) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754148) (lf 11408850980) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887652990688889487364) (lf 92369916461096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 119858042454056) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 14966997074) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 127555295051826) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 138551351410844) (lf 105565599039546) (lf 138551351410844) (lf 138551351410844)) (node (lf 1925315) (lf 990910671653404760) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 9003002001051137835064) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 1080981569252753494) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663173) (lf 9298239990318203011150) (lf 1663173) (lf 1663173)) (node (lf 1974507) (lf 14764703756) (lf 1974507) (lf 1974507)) (lf 3490127))) (node (node (node (lf 2483134469) (lf 963859940119330832) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 113260167282716) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 122606686879780) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 1044932977064558628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892968591) (lf 1008913530458210348) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 990896933328093234) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 127556503011396) (lf 2056383) (lf 2056383))) (node (node (lf 14564139169) (lf 1080971125838446656) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231119008) (lf 138551351017536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 7748299118475156291592) (lf 2007269) (lf 2007269)) (node (lf 3309863) (lf 8117513257211776352326) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 2214830097) (lf 2214830097)) (node (lf 114912858267791) (lf 1135026961187274842) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 9932406804) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 981870488727535644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 127556167467044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266907) (lf 1098999263142838308) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 8855364991469339918380) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 990899676537126980) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657969249) (lf 127557308317776) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 1335416) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 14630469716) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 1335331) (lf 6715371526736136437776) (lf 1335331) (lf 1335331)) (node (lf 1513262256791076880) (lf 909801897895477256) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323209296) (lf 115458653700116) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3211625))) (node (node (node (lf 11342585993) (lf 1135014318951071772) (lf 11342585993) (lf 11342585993)) (node (lf 837769598262853778) (lf 95668786282536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 12819251250) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711438235534573684) (lf 9002983976757023670310) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 1946329107) (lf 1135014320695902262) (lf 1946329107) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004421477716131914) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 7969903264829696196658) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 1135020368882270286) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12175328519692063694914) (lf 138553498501216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 9003001974662858768392) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227973)) (node (node (lf 100616656707719) (lf 117657408552976) (lf 100616656707719) (lf 100616656707719)) (node (lf 102157552558725185994768402) (lf 97862910623756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440712) (lf 9298239956233342550032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16913440996) (lf 13288128548) (lf 16913440996) (lf 16913440996))) (node (node (lf 5301739535) (lf 819749701120606252) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 138549740404776) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 14967079004) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 114361557975096) (lf 1007735) (lf 1007735))) (node (node (lf 14563860629) (lf 12886237248) (lf 14563860629) (lf 14563860629)) (node (lf 516143) (lf 123157785346106) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1099000919121363032) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 9002902928456405270596) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 1810629) (lf 1008926169741606996) (lf 1810629) (lf 1810629)) (node (lf 16980517093) (lf 891813885987192844) (lf 16980517093) (lf 16980517093)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 1008895936393117712) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 123155772080156) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834326425623) (lf 1826852) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1044936275599491108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143082815497) (lf 1135001675037114412) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825655849) (lf 837764094328520748) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 1004413779926663224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 118760544075846) (lf 1958111) (lf 1958111))) (node (node (lf 972878685320429716) (lf 13825761358) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 680003) (lf 8265123235300205346880) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9127100424) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 9002947967751213940810) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 1135039060579942512) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717199) (lf 122609103093823) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 945837291111481364) (lf 16175194343) (lf 16175194343)) (lf 3244381))) (node (node (node (lf 11208417415) (lf 89620667334684) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1134992876326813724) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882133) (lf 1004400584578973734) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 927841589735833654) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 1135001672419541036) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 1099000917779185732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 127557442535506) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 113260637093966) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 16912449620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 115457848393736) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 417827) (lf 756683910288834576) (lf 417827) (lf 417827)) (node (lf 14027448465) (lf 1004421473286946824) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 134150351650836) (lf 132507192074449) (lf 132507192074449)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 864783498371137576) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 8264961092519480180776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 13154902084) (lf 138003542139091) (lf 138003542139091)) (node (lf 1711438235534524508) (lf 114360618450986) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 10537312403) (lf 13087752250) (lf 10537312403) (lf 10537312403)) (node (lf 12550774941) (lf 105565330604086) (lf 12550774941) (lf 12550774941)) (node (lf 876579) (lf 945870283775557712) (lf 876579) (lf 876579)) (node (lf 3227913) (lf 8117540267814424346674) (lf 3227913) (lf 3227913))) (node (node (lf 14832345243) (lf 119859854393428) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385788735498) (lf 963883575726997582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 107756703219724) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 6715398561535624495238) (lf 9664659472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 108858027065356) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 7969939277134040809492) (lf 16577880243) (lf 16577880243)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 981863889644453904) (lf 1384489) (lf 1384489)) (node (lf 1089990970752647314) (lf 115455096930316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 107213658685480) (lf 13624369291) (lf 13624369291)) (node (lf 7852154917) (lf 105564391079976) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029609626) (lf 14966898758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 7969822195638356869162) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237139) (lf 963872585778118714) (lf 1237139) (lf 1237139)) (node (lf 16980123805) (lf 12214501430) (lf 16980123805) (lf 16980123805)) (node (lf 1876163) (lf 990906273606893648) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 9002893914660080746552) (lf 3293453) (lf 3293453))) (node (node (lf 270363) (lf 10939727956) (lf 270363) (lf 270363)) (node (lf 14698504331) (lf 1135020364117213262) (lf 14698504331) (lf 14698504331)) (node (lf 1925323) (lf 828755793682972684) (lf 1925323) (lf 1925323)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 92369446043676) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972254741) (lf 936830092729516052) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 14764703780) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 927836092177694764) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 92367030485032) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492372788973043740) (lf 16375513183) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 134152767569976) (lf 2105595) (lf 2105595))) (node (node (lf 12416458901) (lf 107215269298240) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 113262583201856) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 666607512983797768) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 8117513256112264724548) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 1135026963804553306) (lf 1826971) (lf 1826971)) (node (lf 61028331806791) (lf 1135039055815114836) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974445) (lf 972885277557686284) (lf 1974445) (lf 1974445)) (lf 3490133))) (node (node (node (lf 1105927) (lf 878296495806578716) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 8043708243428550230044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415303) (lf 111057050353700) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 1044949469739221028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 114909770817673) (lf 927848737299611694) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362543145) (lf 11543412780) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 909834883244310596) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 118760812511306) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 14362894422) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1044909887320260616) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 8117540285406610391122) (lf 3457327) (lf 3457327))) (node (node (lf 15100813469) (lf 702640712344371216) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 981891931620196380) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 774711500521963560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297300) (lf 1099000915765919782) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16846250171) (lf 118758396592166) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 981891933365026870) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 1008900882584829996) (lf 12550824091) (lf 12550824091)) (node (lf 123709622460577) (lf 1098987173548294214) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157563658807279808) (lf 127558113624156) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 138552827412566) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 9002812823478508863496) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 100065222246416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174948497) (lf 6375637004) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 7674674278363839266836) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1134986279256752144) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327403610195) (lf 120952655151116) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389566549) (lf 828753594659684388) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944059559941) (lf 1008898686447255592) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852204053) (lf 113260972589096) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 13960208464) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072821) (lf 114361155321906) (lf 2072821) (lf 2072821))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525532) (lf 138550679928886) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8117513249515194957880) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 981902377450422358) (lf 221207) (lf 221207)) (node (lf 14832771275) (lf 9298122896727891165262) (lf 14832771275) (lf 14832771275)) (node (lf 16846250155) (lf 13288128524) (lf 16846250155) (lf 16846250155)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 783712102706954268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045589) (lf 1004423673115541524) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 936846584397053988) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 981879287706239020) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1080956277599633448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 945860937054306354) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 115461874925636) (lf 2105535) (lf 2105535))) (node (node (lf 14564139157) (lf 1008911880586788928) (lf 14564139157) (lf 14564139157)) (node (lf 1441222253865320480) (lf 123158187999296) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1908965) (lf 882780298318807048) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 9003002007648207601732) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 123156242038880) (lf 1564815) (lf 1564815)) (node (lf 100949364644899552838074382) (lf 9298140915524447191126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063198040236) (lf 1098993765584617484) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 878304192388087836) (lf 4765048839) (lf 4765048839)) (node (lf 1417387) (lf 1008892084881096732) (lf 1417387) (lf 1417387)) (node (lf 9076798002144061571270) (lf 118753631862820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 1098993765584617508) (lf 8389615707) (lf 8389615707))) (node (node (lf 114359947894926) (lf 1008913530592428078) (lf 114359947894926) (lf 114359947894926)) (node (lf 106115288719529) (lf 11543707692) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827023) (lf 1004418178778546244) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 115462680232016) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107127827) (lf 15033983072) (lf 6107127827) (lf 6107127827)) (node (lf 11953940565910645915652) (lf 13825409102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 9003056061838852423768) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 702640714760290320) (lf 12953329809) (lf 12953329809)) (node (lf 53331750412305) (lf 14966390792) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385)) (lf 3539297))) (node (node (node (lf 11342520455) (lf 1080971123422527516) (lf 11342520455) (lf 11342520455)) (node (lf 133603213631667) (lf 8855211866882985787432) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 891817740988891178) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 9002812839971183280166) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 14161436819) (lf 14161436819)) (node (lf 16845856923) (lf 113261375242286) (lf 16845856923) (lf 16845856923)) (node (lf 9445746397716005191840) (lf 945866978798223434) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 8117396152626348228658) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 138553095848026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 9002956938666584981512) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 8265006115321614434320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 63227757764691) (lf 93464864047116) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896979) (lf 7748515297854340235284) (lf 7986896979) (lf 7986896979)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 102265520676922) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 9298140877041540218896) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 14966489108) (lf 51132995624981) (lf 51132995624981)) (node (lf 16913441010) (lf 11945787428) (lf 16913441010) (lf 16913441010))) (node (node (lf 9887652997285959254020) (lf 107213658980392) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796967) (lf 123156577386536) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 14497079384) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 134152364916786) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 107214866939962) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 113262180548666) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1004423677678944344) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 9003056044246666379320) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 1080981571400237142) (lf 1319067) (lf 1319067)) (node (lf 1810635) (lf 1135020364117508174) (lf 1810635) (lf 1810635)) (node (lf 16175161517) (lf 15570108428) (lf 16175161517) (lf 16175161517)) (lf 3539279))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 10469670940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106587207) (lf 122606955348004) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122665) (lf 936849882931986468) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7600842263877932630150) (lf 1080958479508570156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1044940128856637490) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 134153572876356) (lf 2023663) (lf 2023663))) (node (node (lf 14564139145) (lf 105564055994432) (lf 14564139145) (lf 14564139145)) (node (lf 565315) (lf 1080969471202066496) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 8117233999950018412552) (lf 1876165) (lf 1876165)) (node (lf 3326247) (lf 9002956972751445442630) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 131952335061104) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967695) (lf 9298240000213807661152) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960527) (lf 801722100888141844) (lf 7449960527) (lf 7449960527)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 8855446047466539712540) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 134155384815652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1099005860212703268) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 864791194952532022) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897448) (lf 981879282807242796) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471084095537232) (lf 1004423676336767044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 134154378182736) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 1597560) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 15033172052) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 1513271053890756624) (lf 1004413776705437704) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1657395039200673872) (lf 118757188632596) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3309929))) (node (node (node (lf 756683911430455428) (lf 819747502097350696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 14966734898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 101166478721066) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5704425491) (lf 864793393975787578) (lf 5704425491) (lf 5704425491)) (node (lf 12953542829) (lf 11677925422) (lf 12953542829) (lf 12953542829)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9002920932959310135346) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 117658683621460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12175256455500754599946) (lf 16107110512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108541542568) (lf 81366276538380) (lf 128108541542568) (lf 128108541542568)) (lf 3260741)) (node (node (lf 127005875314855) (lf 119856431841296) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438002440724053245970) (lf 122607492284428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 1134986279257047056) (lf 101716168335497) (lf 101716168335497)) (node (lf 51133264076869) (lf 1004411578487455764) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 13556596772) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 837764099630121004) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 927833887852838952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 15570821224) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 115461069619256) (lf 1007727) (lf 1007727))) (node (node (lf 12416376969) (lf 13087801408) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 131953878499386) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1044956066809110620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 9002920942854914785348) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 1008926174237950042) (lf 1826977) (lf 1826977)) (node (lf 120960239354052) (lf 119854821228628) (lf 120960239354052) (lf 120960239354052)) (node (lf 1974501) (lf 909828284765110284) (lf 1974501) (lf 1974501)) (lf 3162451))) (node (node (node (lf 10000343173) (lf 1080953530431176720) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 131951865233436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426780905495) (lf 122607492284452) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926621024345) (lf 1098979471933243428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 44531361882121) (lf 878301994572759086) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 105564659515436) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 1004421476508172344) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 120959567364166) (lf 1958079) (lf 1958079))) (node (node (lf 972878684649324680) (lf 13826023502) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1614019) (lf 9298140903429819285568) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 801715503818375176) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 9002956974950468698186) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 138549404860536) (lf 6510092321) (lf 6510092321)) (node (lf 131405532684431) (lf 105012487356424) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 972858889278357524) (lf 16175194319) (lf 16175194319)) (lf 3277149))) (node (node (node (lf 13355901063) (lf 107212853379100) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 1004410480183771174) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 107763280150566) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 8265123224305089069100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106390194929471083827036192) (lf 909835982755938374) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050817) (lf 134154512400466) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 113262784577614) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 119861129461846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 118756383326216) (lf 66528037642343) (lf 66528037642343)) (lf 3522875)) (node (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 132506252353743) (lf 990866691188293640) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952553) (lf 7305712375291212873748) (lf 17248952553) (lf 17248952553)) (lf 3375473))) (node (node (node (lf 5033517067) (lf 878307491728326696) (lf 5033517067) (lf 5033517067)) (node (lf 3825623077) (lf 819747499211669544) (lf 3825623077) (lf 3825623077)) (node (lf 138003407855819) (lf 13154115652) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 118758665027626) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 16980074669) (lf 864791189650931766) (lf 16980074669) (lf 16980074669)) (node (lf 106994141370981130044981282) (lf 945870277333106768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 9002983983354093436978) (lf 3293449) (lf 3293449))) (node (node (lf 10805813397) (lf 123156241842260) (lf 10805813397) (lf 10805813397)) (node (lf 14698537163) (lf 981897974504915022) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 120952453365772) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361344659) (lf 111057050353676) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 8117513229723985657876) (lf 16846315731) (lf 16846315731)) (lf 3375485))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1008885487811330064) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 122609640030220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 9003056024455457079316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 963862690173468712) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 864783493069537320) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 13557555274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 9002983978956046925866) (lf 17249050869) (lf 17249050869))) (node (node (lf 1237127) (lf 963877535123947578) (lf 1237127) (lf 1237127)) (node (lf 16979959965) (lf 123157516910646) (lf 16979959965) (lf 16979959965)) (node (lf 1876131) (lf 1098992666072973375) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 7969903268128231079992) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 13087211604) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 8043744299713359953998) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925291) (lf 11945787404) (lf 1925291) (lf 1925291)) (lf 3195211))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (node (lf 127555698237606) (lf 756690504942682140) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327403610133) (lf 1004417076045676564) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 15570108452) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 94568939421740) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1134999473396285480) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441811996) (lf 860288695843356722) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105591) (lf 108864805060676) (lf 2105591) (lf 2105591))) (node (node (lf 14563942549) (lf 963875884313002048) (lf 14563942549) (lf 14563942549)) (node (lf 1441187619047669792) (lf 12885590080) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 74769206706184) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 9002956971651933814852) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 138546787582036) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072805) (lf 1098986069003108364) (lf 2072805) (lf 2072805)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 8265069172313467502620) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 122609103093796) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 1098992666072973348) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87970662170760) (lf 107214061338670) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120705081) (lf 117659287601196) (lf 8120705081) (lf 8120705081)) (node (lf 1843423) (lf 1004413780731969604) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 120959835799626) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 14631067738) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487139394) (lf 119860592590926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040927463) (lf 1098953083654012936) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 9002984000946279481426) (lf 3506479) (lf 3506479))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 1319057) (lf 1319057)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 93468420816916) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 1188972292462395396) (lf 1008895937198424092) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466419) (lf 7895981175048344272936) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 12819185706) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 120957419880486) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 9298167914032467279916) (lf 16845856947) (lf 16845856947)) (node (lf 141302345375905) (lf 1099000917913403462) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162371) (lf 134155183489116) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 1008919577168183374) (lf 51129237069837) (lf 51129237069837)) (node (lf 963883583311200390) (lf 123159932829786) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196222757368004648) (lf 8117396129536604045320) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729)) (node (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (node (lf 132506252353681) (lf 14965571596) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 7969822183543728963604) (lf 1990771) (lf 1990771)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 8265105194513416765456) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369429) (lf 127550328922124) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389332) (lf 1044926379994693668) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 24740957921293) (lf 1008913530189774888) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852040213) (lf 11274977320) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 13959422032) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549853) (lf 118759201898546) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671697289372) (lf 100063611879478) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1892515) (lf 1098993765584617535) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 9002983986652628320312) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 1712331) (lf 1008919574282502222) (lf 1712331) (lf 1712331)) (node (lf 15772246187) (lf 13959299084) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 89619862028304) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237576) (lf 819740899725983772) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135043605) (lf 1044916484390510612) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 972875381952888868) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 981891932693938220) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1134999473396580392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1004418177570586674) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 118760409858116) (lf 2056439) (lf 2056439))) (node (node (lf 12416458889) (lf 1008913531800387648) (lf 12416458889) (lf 12416458889)) (node (lf 12953526433) (lf 131954281152576) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 666607514057605128) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 9002947965552190685254) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 123158389522528) (lf 1826959) (lf 1826959)) (node (lf 131405666967755) (lf 9298167937122211463254) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1098997064119549964) (lf 1957999) (lf 1957999)) (lf 3227993))) (node (node (node (lf 9597689991) (lf 864780749122306076) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1080949679992766492) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 122610042732580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 1098997064119549988) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233928) (lf 1080971124630487086) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526455) (lf 138550008840236) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 972885278027612228) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 118761215164496) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 16107462768) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 138552290541646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 15100813457) (lf 9297861653864642740240) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434513) (lf 860285394489851912) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662138960) (lf 111060607123476) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3162467))) (node (node (node (lf 9731907717) (lf 107212853674012) (lf 9731907717) (lf 9731907717)) (node (lf 133602945163411) (lf 774711502937882664) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 909820589593149482) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558109) (lf 8560118003799113007142) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 7748434236364146507923) (lf 100066497855542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 11677630510) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 1004418179181199434) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 8560118010396182773810) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 113262784872526) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 9002983960264349253640) (lf 131957033582820) (lf 131957033582820)) (lf 3178821)) (node (node (lf 100617059377319) (lf 113259361976336) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 1564684) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 7969876226739257507860) (lf 7718199347) (lf 7718199347)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 734172510832263184) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1008885489422041104) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 1004400583371014164) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443654372) (lf 12348489764) (lf 16443654372) (lf 16443654372))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 131952670539816) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 14496292952) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 107764488110136) (lf 1056879) (lf 1056879))) (node (node (lf 10134659209) (lf 1135009371618508858) (lf 10134659209) (lf 10134659209)) (node (lf 516155) (lf 12482936890) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1044953867785855064) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 117660831383638) (lf 1319063) (lf 1319063)) (node (lf 1712325) (lf 981902372551442516) (lf 1712325) (lf 1712325)) (node (lf 2072811) (lf 16375513100) (lf 2072811) (lf 2072811)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 981874338628845584) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 117658213859356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 65426915254343) (lf 1564708) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 972878680487821348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 94568939716652) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 819749698234925100) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1098983324385181746) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 111063962566726) (lf 2023647) (lf 2023647))) (node (node (lf 828750302433935496) (lf 1135012670153392192) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 581699) (lf 105561170018368) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 9002983994349209714758) (lf 3424553) (lf 3424553))) (node (node (lf 6509830173) (lf 131954482544752) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 1135030259722158176) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 891794094777729044) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 927831143905607708) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 1008892086491807772) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 12819152934) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 93469628776486) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 12215148598) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 1008900880974118956) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 1044942872669577284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657838145) (lf 118761349382226) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 16912769148) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 16107044948) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 111059801817096) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 15101206735) (lf 1004418174752014344) (lf 15101206735) (lf 15101206735)) (node (lf 16175194345) (lf 120956211920916) (lf 16175194345) (lf 16175194345)) (lf 3342697))) (node (node (node (lf 1138699) (lf 837761900606865448) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 100066832859176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 12819300408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1711438235534573660) (lf 107763548586026) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 5704491029) (lf 878307492936286266) (lf 5704491029) (lf 5704491029)) (node (lf 12953542813) (lf 138550143057966) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 1044946171204460618) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 9002947954557074407474) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875768844) (lf 117660831105108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175328513094792527882) (lf 138554572243056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582760) (lf 9932275724) (lf 131957033582760) (lf 131957033582760)) (lf 3293509)) (node (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 122607894986764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 9002920916466635718676) (lf 16443662515) (lf 16443662515)) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 819744752043212816) (lf 1597579) (lf 1597579)) (node (lf 128105521160359) (lf 6346436651858344083484) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672078421) (lf 909808494965243924) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147479) (lf 13959299108) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 864785697394393132) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 981877083783987240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861204) (lf 15570108511) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007711) (lf 118759604551736) (lf 1007711) (lf 1007711))) (node (node (lf 14563860617) (lf 927847087293972544) (lf 14563860617) (lf 14563860617)) (node (lf 1564859) (lf 12483231802) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1098999263142838335) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560226106682844512324) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1080987063388209236) (lf 1695823) (lf 1695823)) (node (lf 16175112365) (lf 990893079265738764) (lf 16175112365) (lf 16175112365)) (lf 3195219))) (node (node (node (lf 13221568645) (lf 89619862323216) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 10469965852) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038939215151126) (lf 105015708942372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 972885277557686308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 878304193596047406) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 864785692092792876) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1044940129259290680) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 127556637229126) (lf 1827007) (lf 1827007))) (node (node (lf 972878685320429704) (lf 1335380) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 828737101985251336) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 9002983996548232970314) (lf 3391789) (lf 3391789))) (node (node (lf 1319069) (lf 138551552344184) (lf 1319069) (lf 1319069)) (node (lf 8781650092566125297862) (lf 666607518017028104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 990873288056274964) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 963859940924637212) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 7084324435803647606824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769429) (lf 1004413778718703654) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 107214598209590) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 981879284820557868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890961617) (lf 1004413780866187334) (lf 123709890961617) (lf 123709890961617)) (node (lf 17248952545) (lf 120960775323736) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 963883580894396494) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 120955406614536) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 1400995) (lf 7600833256674315042832) (lf 1400995) (lf 1400995)) (node (lf 132505178595473) (lf 1098983321566609416) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175145169) (lf 7674647256766074994708) (lf 16175145169) (lf 16175145169)) (lf 3408241))) (node (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 3825623061) (lf 7084387486198430908456) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675210) (lf 14966882372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 120957688315946) (lf 16980599029) (lf 16980599029))) (node (node (lf 85771907383428) (lf 927848738104918074) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980074653) (lf 864791192066850870) (lf 16980074653) (lf 16980074653)) (node (lf 1892581) (lf 1004418179583852624) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217))) (node (node (lf 14832378013) (lf 123158389325908) (lf 14832378013) (lf 14832378013)) (node (lf 15772278987) (lf 1008919572671791182) (lf 15772278987) (lf 15772278987)) (node (lf 13355992209000575352874) (lf 11140382732) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 927820693713305616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1089990970954113218) (lf 122609103093772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb626283ac875713141d5437586720dd21bcc33906f10dce19c837287ef0cec1fb44d9897e136226ac4bf09a9135e25f84d69a4b10946925023837a408a1a8c33d06a10cce0e883329fef07747fb4fd189963f427fdc3431ff513c60dd84f09e9f1b5c7a74fcd8afa3f3281ac1cd1f793ede3008fb6869f0cd41a74f7f83c23dfa7cac3171f293e2e19b8f8a9ef30c8c7bc50278a623da27b0c4b11ec1097e191825e84cb0c8c13243c7899a0f1a11ec1df047909060ef8240847f077c11f447f899211fa1c4c3410711186e0f0861a878313341e043bf899a0efa1e2c4cd07890abe19082ae85670c8415942b586420ad21ffc34307fd0bce18f82f28403077410041fd83ba07f2101c1dd0405090e0ef824284e70784139427783c209da203c343080d10061a1840083f707740fd436b867e0daa22ac4cb08a9114e265845288a3132c22842ad86420ab2158c321056109ee0f0827a84eb078413a427983c209e2122c1df04890db619f836c86d30cfc1b44365867e0d921b3c33f06cd10161a18404889b132c226444f8996113a276c4c709d9121e264848689071324241448189921202242c4c9090913ae26384ea89d3131c27444ef898e13ba7ffc33f204d3fd61a18ff49fc7077c7f1451b8a363ffa7bec4cb1ef93e3e0f08f8e9f070c847c150338b7e1792067c0cf00ae07fa130c1fb04021544130503182f206c2817c039069940b628586128e6f1fcc39b47a98f961ea23f5c7770fd540ae2c8859b0a3940a6360825b0361409e02f855706d9409605780ab00490d3619a834ca04712fc36b84d8a04340842068427084637b2810d0210836105c6f750219bf610bc79144038686100a80fc323014e3de280ec41b1e49406e0af80a30361406636784c320260fac3d987b5101620043e087a71f82061c21f50178a5a15d280ac6cf08be126480481b70f9a05c438fc76d0e3d40060de9000a027053c32a83eb08e9137625f84dc86a300fc1a850118996131c234500f8a9a15d22dcc5bb0b721472806c32102120ab2805c7c50fe31fcc3f85009897e06dc24c84d8a00f15342b850059c0a3cb420c8f488807180420150039d6a376c20c8edc880703b42015001897e1b5c26c8f9906593ffe286801904013ff60ca819f026d1cf63af873c9ff7038c2024ff99fe63fde02982009feb132426583fe9fe715542a886c09fe306fc09b4fef8686038c2014fed8686100a37ec53f0092159c03387d50f7e1bf27f5c1c7027d3fa608482b29fcf0cfc2a583689e3b3b0476583a11da93c6e78d8f1d07423c827b7c1dd0a9a07f23a0cf6f0e813f9604c82529fc7163c04382429fc31b14304867484c70c8c1314fdf8a46159a7eec25f1fb7171c2e1851c9fb310d42314349866a0d227ebc1d900f208da199c6e306653f566a980bd1b113f4e36386749fa3042c2284fcf832a067c09c4fcd83b201f411b47778f7e1dda7e5c195033e04fa7e4c5331f8f1a343094d738d1e185238ac75f0e2935ae6b5842d082a35b26b5cd6b083635ca7e2c5090a1619a257fc55715fd3f0e07b81709f83117c26c4fbf8b660c6c04c82508fbf1ffc40087de9f7b029c0664fbb8b6617427dcc6cb065513c625f86d307a2136a11ac6e309e1034603e8234819703440cc80ca89e3131c0e884f08283071c05480c8827b04f40cb81409f6f03b4203429d86320a7237cc6f90ee13d3e18a8f4e9f6b00bc1a54fb3867e0164059836c9f630094086826f05613ebe2658f65004a05440d84fad90161d027d5c7c31f53200438c4fa783921966085813e8caf196432b851c9f4b387c73182091ab107fe0ee81fe95ff077457f4fa3863a0cca7d0c52f0ae13e7e2d985d29f3b16cc0f482528787133405983c29f3712fc0de8f4f09b63e663b487c98f961f227cbc10903920b3c09f4f958caa053c16f4f93863e19942dc86c09f23132418f86670d813e3e30080ed04ed3e3605381cd018d3e2e2a2804d06b93e267aa80650e521be63fd86f89f0f01240334f85842e3d52389c1c902751bbe3ba86ef0e2603e27c1c62d022a0ac23c2c7850ff21dba0f2c03503b2092429581e48247048c08b81b0869f149c01c842f069d3e062ee85d70d813dfe2ff866704f13df6316811508a13dee0cc819704c61ad41594f798b7e098a7bbc4c709e13dd609280df823206c206ec0df01ba06c21e1c5c907853dce19182609ee313342e483c69eb707847ad4735899a0f0a37ac6f50e691e063df87809edf202c3ee477b8ff21e12374c6e90ef51ce63fc87388efb1df43c347d3821606c23d1c6ef0f451bb637687d29edb159c27b860e8efb1bb43be4f6b8f121fb43d047318ff61cc212ec32304b91cbe3fc872e9ed30cf41a84f678f8e1c363f1870c9ecb043c0898024821b044408680249ec7041c08280249ec3196c0ab84829ebf02640604f5d8a5a179257fc05f04010cb618a832c8c37038413b46158c36140c30a4a7d95fe0b1c15c82c514f92bfe7ae8aff05762a227aec2bd059229d2501ca0b140e11745014f5b81c217dc13b4f59837e042409f46ab8d561aa419f8341078d3d5e0ee80190a1a080a7aac1d503c93d4e0ee850b04da080a7a8c05700b606c26bac2d1021204f2692c40b083a37f2015c02b1a4a00a40168d749a4b00ac69780331a4900ae0158031006e349a7a7c1bd0655) (q (ReplayFast.packedGroup 6 0x6f482f513f8bf609e289ecb7113f60f345a6513b8bee185a86ac14909263f0a2bcc72521a915de2bb84ff0af144e604d81b3079a3d9e8608f67017d44de2998612a26b011c0f551158b924452899c25d034e0ad2898c58d048544be3268676a25b0a146b1512b8d5e3dfc15847918f221f1a894c2691f29449e0708272a24b045422951238216114a890c4d9223f406c33a511d8ea21f6283ec6c920f9446e8128262a2330d0c1a08480a22f069c7b951158166098a889c5f71f9144461e18fe320810e161c2815f0909441e1be9106a21f183407b8e04a21b1b1c0d9808f1f811e563908794a217056c0d851098dc613ba883c6a50d52441624290ff83421cd2814c2cd1f461a9c35490fe9f37201c0b944f187a21b2427890290f8e1a747cd471989361c62881c2391ee544060d08484a1fb07bc12f825d0d6a43f287fc1ef04c643f60d382b2a1f7155c02f836aa08302cc82041458e0e1de2079c0f3028943e62b390f78dda1dc287ac1c5217d43ce01e8051004943c680d84d8a1df154c1b550ed8a5e185a836c65b20d943ae7d48172a0b306f482c50e981460332873c5010a22185a844c241047a163c84450e58f6a1f0a871c32d02e6438638e8768a1bf026c05f50758db641d286ec5bd216d436e0a88153004943660358024a1af16cc3c790d58fba1742869c5b31f361f1a868c6250d81433e2db83a8a19b17ec36050cb8b6e0942864c7690f921372863c0990b663f02862c6cb0659430e04c80bea183126c36484daa17f1b7c27750bd8b0e08fa85dc5371ed11f4e26587d2a1731b7c39e50b78dc2179285ac32d0cee1fa43b150b381fa03ec01250b184660b82857c4670cb1413e82785d0a15b40947b950298da640a427850a9811e42a2828c6db096641422e1c25d04c6170c12150ab8e5a1de2854c099046602fc7df8fad0e11429e0d38136a14b072c27650798db241e2851c0a107553eae24d8faaa1431b84843509f8cce121a843c1c9210d05160a281709f5706dc1e8808f09e23eac3e3818f0e1a02fa84ec0730195426e0399099838e031a84bc3d120b1425608482b0a0af16c482b50938dc6074484350918132423e1969063017d419e2d99066a11b3e3c1795067a0ce422e82985d08f671ecc38b508982c21212843c2d31f45201e38f8806a10b053c32a82e0a10706640d38138a103071c066507f80a607fa83ed02909b541e61f09078a0f715340ff5079896641de0e584eea0eb071425b84eea0e712cc277473d838a1cf2838c54b077d41be0ab848488ef193423b506d86fa12127d5c1b71f5541ae1c08088a09b193c3fd85b304661f747d68753209a0942834c0a901991a5e09a8fa28bab058433384848b9f175434b85cea0cf06d4832c6d50659418e3878768a0c3029c7b9505f8dae0cb282ec16d1bb13eae2788fab02e5416e0539042a0b31b5c1968f9909b5415e04d83a8a0ab1f842e950538ed61f9a828c1cf07c613ba827d04509b941360c782e0a097014403a5049826a3dda23ac1490c9a0fac23a504789b641163e487e4a08716fc7b950418b923dca81fc5b704a540f681090028e23030438885d28e371c3438d503b8f461dd23efc7df0ced40e60d3813ea06f1364814c67720371fa43e150198422389a199c31d06651cf625a84ee8e471cf439150138e4a1f027fcc1c31f450146027805103613fa629685709fcb07247d14fdd83261f3a7e0c0bf0ba21c4638887e69f73026c0604fb59c32149c7144fb1882e37327cdc7e10ba13dee2df825e9edb03b430082789ebf002400a80fe90270c8c814481186423ec2407c5211ed909860ee8260901b187c80c480b86423fa2404c3231fb920060ee8ff88fff1b3c7e047fb8d8e3eea3fcc3151f351fce264901a8fdb130480947e386363f923e5c3151f711efe19a8fb481a315f406847b783363dea128c31b04a108de0ec823686f70ce41bd476d83723d7a26dc4bf09b50d5e19b835686bb0cdc1ae429f86320a7a0f5c1d703d507b60eb81ec84a70c6c129437786720dda16ec31705b90cae18a832a86530c541944327862a0c9a1a5c33506950d1e19a834687eb0cec1fa4359866e0d621adc33706b50fc619d83f087e70cec1f94477898211da1d4c4c507511c863b687208ed71db43b5475d8eda1d723a8c76d0ea11d263b687488e231db438841938f96064a3d2c7cb0f491c763e5871c8f271f2c3c9475f8f961eda387c7cb0e1d001e3af80068e5b1d7c39647078ebe1c1a37fc75f0dfd1bc63df86f08e0b1efc38247e18fc61f823c8c7e30f211d163f187448e971fcc3a547e990021ffa3dac8010f691d5640087548e7f200439f472590161c92379c80b0de51ece40587b28f1f202c3c7475390161d4a3a6c80b0e991f6e3ed87e88f7b1f6c3de47b18fb61ec23ddc7ed0f751e6e3f6879a8f131fb43c447038fda1c0a3d6c7fb0f591e663fd879889fb1fe427e46e78ff21b9a3cec7f90f391a8e40786a28fb3204c35147d1901a1a8a3e7c8110d451c9640486a28aff1f642bf44fd8f9e13f2391c7d109f9064e39181928e431c940c946f38e42064a003c6f3000d1bc637880068dd71bac00346e78dce001a38cc1b7097e136c3e188010e32051c0b887ff0c9e19d43e0880b0ea60a1c16fc31705bd0b8618b82e088eb130423a443f898610fa220c4c30881) (ReplayFast.packedGroup 6 0x123c3078ba714a2179c2f585e905fe474465741db8852148c19a84cb09920d0c7db80e3080e179c28885030c1e19ac0ed81d5050a13f4655857d18d6158c12691a483b7148c19a8c47187a076c2b184fd0b9a15f42d6824d1869475e02091d58a6a3da28e4d1671925338e2c385ac8aff0ea43c9857e96fb11b40d784c7033a13242668b7d1736475426883a1079a338c8e48a04a3ab131c2648b9b09962e5c680845d1739474e3768562a3a3038413c435b809a15141ad51cf8bde0fd28e5c46d1471291626484cd074211b452251c9a38603227fac4011fea00342818f68a387132c26690b8a383142c13b516589921334043858f0711027e04e809f0dcd432e3ed860e8f5b028486547038b420fa22e9c1b70ba6136a37dc7ad0ee1018e03180910e061bea82ac6d50b6206e41e79045a0aa0caa2e9d0450ba544a632a91652251415682a8766a37f102c8b08c06a377038c20351a58b9a16b28b0c4cb099245828b3c5f51fe945860718400a2b70d0c7db50e38d22060425d50b980aa0d9a85ac6c90cf5402e36d84b722cd3e26365864d21693d5e1f090b89a7b077411347ff897e125c30387ff1a63402c3214d2f85a20aca696d0f70ac9159e31f820f0acd348e6918285050e34ba691cd31051e34f2380c0d502da11b48d183f70f3a1c0267dc3f500060d72674c63708c1338632d847e996704cc09081b0993b14fc024835a808b14fc022473185420802375c7310dd5321e1508276990318b48ad4c71806600b46964c6d8076458262bc1b521c5308e347830c97d746f43e747d58ed61fda3bbc7d50eee0d1a5e7c46d07ed2f1e1a6903b07e92ef62968d228e570c7c19091a48e0b0c7c190912686f301ec2368378808b01248e0402797de06b4022839707260e6c5de8027186e32742928c5723760c841918f5703ba068c5e3918700a600fc1028f550e4e1cac3bd8705179e02240128c6700f2468c5f58ce119d2308c2be80e306f233ec1bb4beb80f2315c8dd8c811966321a5e7cc57049a32da5e3c045072e2ef40138c37193a149418f83231792085c8df8f550e561c148e18093178e01dc8c64bc7977a009c61b8c9d0a4a315c8dd8beb18da2f1c6388049042e02f47c44045986e32742928045179e315a659c57d07420dda5deccb3186d009e62b8c370076009c1908323177a014c10184ff1ed231ea5decc37005a00cc5de51c187420d6a64ec045193946de29f8564a04f0e842be87010ef60dda7b7c77d06ed32ce62b8247196e319c1248bee978717d47f646f98352066c09f40458642315c191854d040600248138c7b18ae0c841918f6f04422f2461b852b0642315c1918f6f04421be42a68203008a081465946f9807600bc5e14065805e0d3437c8064a31b161c1224fc79eaa1cac3bb834a9a47177c2b74ce5843200bc8e04cd98dfe3e1a11bc739046d32de18f8321064608fc8db823c996b3eec3a087e2995b0afc5874c418a66466a5efc5110c252f3e8e48bcf1882467c66c4bcf986e472c5e7827d233e32b401d91bb19ca33048e6821d17be0124659d1c1069532b61908323040a07f48c384ff0a163f1c691821717bd2f3e8e48cb7196a32b41028217230e2f3a656ccb3007632b47aa4cb3863e0c74123918c995b14cc3958777069a185c30a85f50d1632b42088cb2a39b0c8418e82d4a3974724654c28518e5310662082851951472618f83210646471e13a82730a16471600a8202a38701e404951c18ef2019e37f80669a0715f41bb4cfb8742340c2368cfa9847340c0b68c22a37f02f464651bd898a02840c951bb86420c8c8dcc55700be080a8dbc5090026080a8d8c07b23610d5e29f8356a36b01541b551b380fa15f41bc51b18e561c1404a51af8bea18428d6c041204d46ae3a487d8a3530c7c19190bca34f0f9406651a58bee09d28d1c0790129468602090baa33f1a3430a519d8352066c09c519b8d1618628ccc53f00920d728cbc4431fdd46562f780db07e9464e0b2830ca32301047b4518f8a6e0d428c6c68d0615462e2988350a31317d47fd518786420c8c8bec05303f50f761ee917ca30b0c5c3278724a11f06e48474b4b969646145a483cf13ed46161e883cb13dd2d2e4fc8b4b079a2dba855c03b068e42ac7aa518383be077412f50cd8bfe4332785c64f0ced38d66f28f0b051e38d2881c025204a440a8c0c1cb021613b43538452a2ff073c1f3917d8dbe3dda8bdc19f090d433e05090cea2f3123432686c9036e447c8605177808e00bc03386f9069145d60b08667090544863649120a2e7028c0528024a2e3054c0a890d980de43628b7c1cb20e71b6c8395063a0c60caa8b6c1470c9e0b7a884c1d1221145ae31582b4a2d31b2424684daa2cf071427650df83760f3486f429f8c46040c14f51658eaa1f428b1c2131c4d4586295834ca2bf406c33d515d9aa63a8c10b8e16a2b7045422a51598c9a41f28abc61f0c85455607580e703613f4e32684911fa5454e18f815503612d364fd8b75079e2d321c1c157070612128a8c6a50cc219947ae851ca29f2e0c1e68a0aa29b172405983c4a29327ec8a48b748fd7149c1a587eb0c1d452e1248c36a0d7054c056906aa10b08cc842514987a22dc28a3c56f0455451617091450659417e1198655029e417c17091458eaa1d8a87cd0f90695450e2c38240a283))) (q (q (ReplayFast.packedGroup 6 0x6941a28a37030603c403280db173211b42688bff0716300a1a2c435098e132c2648b5d091e2d7a0d5c68d0625036e26584c9086a10245cb409f81aa2f3a001d0110ab6027c0328c0b0006156c04f8c1522c2019463f852309a62fd46038be7237e17bc06d843500762f1a07ac4352329000e2ad809f182a404403280031eb60a8460580f50c7e2fda07ac4c709962d8c5b8845916b1027e8088345013e03c400181ab033a0de204fc09f09a603d463f809d0a4600e41a6876f0f3a0dc461e40f5a02203d46588283189d03d600183452022313c14480f519790de607a813a86e3034c8b38283189610d48e7434581e2404423743378bee184a0eaca9d15420f2c551409f850631d2025cb81173e0f345044003800640446314003835606742ad84570006317402580f1068a04e2025c06517d1000e26983ef0a460fb40018c1518660754025916118c1012e19b843508160d343b786e90f3a2f841ae84fd009217a42f78bc518ca0de462d400387da148c2698bb9066e0fbc26384cb097a133404e834d0ede1de43ba86e90f3a1c543d8800306e20e44630843507ea0fcc4a18b4516be0d742f68651013e012c07c8fd90c7a05240db81930de61f3c3e083a509b50e4626584c906863edc8b3839086e3132c26480d501a631848ad8c5a80070fb42698523013a0d343bc87150ede1ba41f784c7099613241b88b5d16be0d74247800301f10dc6269843506e231821f6c03b18650dc626584c906863edc8b0916718b60dc460a439198b60dc61438c64868b00fc04e845721762d64632863718c503d6029821d05421cc4285827505421afc0d783f6813b027407a834522ce10ac20c8d731a190d168b38ccd082a35cc66a40f5813a31fc26384cb085e10942348d1a813b14d41a884d30996132427c809d01ea2f5c207901117b503d6078802b07220d1407a8c4b081e404462740f58092122419b83ef03aa149410b8f870dfa1bdc37f86e90fae32741ae856508b6187c366828f051203d432186e70fea1e9421883ed09fa0dc46b98cf889f3404427c409d813a100227cc4f922ce13ec69084271a2913ee21684211a3513e627c8421082a342a27ccd0d081e345227bc0bd0121134e26584cd190a3ffc62c446f8356067409c443b81c203fa1fbc2e304c10fbe29f8539190a132c2668364875b08747fb437983561adc7ad812905650d6e01d834a80cb019461d4093a1ee3f7a032c06522ca024c1248c68812700cc650852501261de41a5835a8127132403284cd0b0a0e240098077001600cc65085250e0e1cb40498f5501b202dc102821506f230540948bcc86f301d45e8435b80ca0e4c63f406580ca305426384c921c50d561d0835a866b0e642f24145828a02520edd1d30ee105ae21a8b6281b314947c240d78b0e090a064c5f7188102e60de86d706563e648114065a33e01946168c21017230c461680c9186230b460d842909ed032626584c908da30a41a18fb7182e0a1460840bb947e123c5b840b9817230a42368397035e06742648c2701ae30748e18bc1019202ea06bc4c9099a0e845a340b9899613247fa409d801a3da2032d19f1936019404e80b92022458426480d701b211b42048b9c81b3131c688841f174213441cb8cfe81af1324685846d16d502e664d919f00ca02748b09011017102ee05e89f48173131c26584c90172346c6888409173502e665086371a16104c1cb8b7c813b328467c809d0c7218dc65d812d19e5027667c916119de104c5ac40659936467c650916118fe0cd4291803500ca02746778cf9082217a41a6876f017213f40ea8c468173132c26685410a7e317c7ff8cde813b32842919161192600d420883790f0a0d32032c06522c2324a032c4f91936467c0ed8c7f006a328429184bd08220d343b787790f3a1c1c2b18bbb19f230d45ea809d07ee001400180d701b20d542da83ad017605ac05c8065042e311a0b5c795075102ee01a816b017602421d6c3c907390d5626484cd168d027601a852308220d343b786e90996133404e8c9d19be3ffc62f821122ed02763298bbb006a148c208834d0ede1de427d833508ae12f404e83ad07de0d5404f80790afd0eb626384cb16bd0d5626584cd07de0d540038cdf008e3ffc62f409d8b6a11bc32980350a4610441a687750fb61de4383876f0f3a1ba427c848d0c1e18c431a87250f9e1f043c9809d075a134c21d8be0813b062404e85eb09b9134e3c9819309a60ea261ac12b03b515fe2da839d079215fa5f0c4f909ea33ea1aac3ef06aa1b9a2f5c035091e0f340484563993631fc208846d09ef13245a941db9936467c65081db198e336c668841f0c6e13dc2648b9c89ef11b48b08ccc880f11cc2388fdc83b7467c64d8ca1080e076c31b8c9883b700d429185eb069a1dc437684f703b5101e65084070a8214fc2b144079942346c01a85230bd60d3467c87710dda1de437f81db0c7e330c61a84070a1631ac62a812917c2085c7c34c6b899613341b28ce6986b346c26384cb099234445cdc46d173611745cb45eb8852107468d44f7806a148c26384c909ee150429f856308520d345ce8ba10eea12348654563899613346328fff19cd076e0ed8cf91a3610748b084c91a2211b45ce4407899613248dd41db806a148c26384c908520d343b787750fb6076c5ce8ba1091a) (ReplayFast.packedGroup 6 0x80a855c0ed0809425e8b78614995714ac65546bf8d921afa848c6cd166942360e58f769ec3175c7b0508984d60c32836c0ed190132c635e86bb01ca32c2833c6d50655412628785150b950db62a7836ca05f17dc13b502981520f0280ac48f09322d4a7fac1cf1eed3f662988d109f8f153c1b24fb7839e13b260ec19718393e7608888109f0b0b1c5854b2996522cc422d8b269ec314b46884ef18d7a1ac435d86a91de132d635e86bb04ae096465a4f5b8012002c05a4eff81d20b941394c3180b20da2603cc0718613bde04181b09de33fcc1014e5596ea11745b04e41879245ba719c519080938be0d082f29c5b077c0f0892918be23d2696c1971a59305608082b487eb12fc60a83f49c570d0c8ba89a69c1745d4844908c9c0f162411f4de383be07740f091329bbf228c450851c8763153c1d84ddd802e0da26e0c07302120b447f54db787c23dda301c3f90c0535960dd83cd09b9351e16380b89a6f06d43e587d51a1934c628585110b9534be2f684549a5b069c0664d218d621ad41368d21056905c624e817099df1b140db8cee9a47051c7e14d21833e0bca68dc5810b590abe0ee81e1055d33be24d860919de136268ac7fd0ce911d626184750c9a1f463da87d08a8f151c2b84d118a8e15ba1f9c5c507e5343636286070c85044e228844d02260da23dbc343067e1132166c1e10686180428e41ef859a40a40f787b69a17182c69848b9916e22e428e48b3916222cc28e4695850e38ba324c1df03ba302a322c6490d2a1912680c157030533e630486cf19f133fe8c287fc99f7182c3048aa699f333bc26a4cf387921352677c7c50f861fc43f486430d363f82087c453021e1132403c07f048105c633a880702e10b7632782dc819f41fc06744b1896241ba673c2e3047d337e08a82b499b70f840e89072999b43c485a4c7f8d9e182463f443f820610fa63fc49b22be2df2632c3192251277e1e883cb13bd13e627c8c65199a395227ec4fd1c8e36e41438e2c98b331fc62c4cd58fd242d2668c05507813336143828f1c650a7e18c8623223a0a7a663c4a909d1330e0e58cbf9eee0e64276410f821e101265ec48508fe056c7f64c6589f2370227dc4fb18c932ee2558484996b30a40d84cb181d206c2657c115056532ae01d8fc69937072c8244c4b81d2312a649c1cf07c60332642c1491f3644ba63fcd231a6e0a0c6b24177989e12120bac175030a05da63ac0f720291c66364871898e30da4057825c8eef1ddc7ef4c6b80b60802634c23b061531967208db7050e38aa631cf6d056931860a9815d0621317e0b082f298bb017c0ff4c3380b630ca62dc6a9210d31666918d468c8f0cac3ea864698ab2cd460d8b9e98530684614825c989f05840ab831098970b9413c4c478c1a4012620c269053930f636286090c8530ee1438e0a986b088c2bb478185a615da399c7330f023e2a619c2a7040130c609a811d08a5306e0de8c1a87630ec402f8368985b119c8914c2985d2020c2e14c2785d2090a610c2f904f130760d380c698371b5c8648f4e982f07347d14c158caa404a5dcc1ef1771304602a8fe695a70f345694c0b814e097237fc1950342031a034c02f0ef21bfc0344c0780aa0da2601cd2d06952ffe0e080c697ef06dc5f04bf5a306440a5f4c6b122a1204628b8810833b122c0ce4be7806a0d2a373c6c50dcd2f86246915897b714ac8554bd78b6632d25eac6d520cd2f460dc9090979f1274887480d88ba2032400d18710012f3621187d68bdf151c2f7446f81d211ba1fac1b707e90276247809c813f105404f4bc98a4640ba5e3c03506992f1618d91bc978306ec84b4475892611d25ddc31b1f390d6e295835a83e71b847d14111822207ca06cc02d01b12ee60848d2e973b00ec6384b9b88ce46021c1c4af07052e060da90c496fb06dc8604a9d895a41b2522c1cb215d03460ec80d087df0f5c1f744c989923d8251bc19503420332504c1e103be250e18587ff86261fe60aa82f28feb148c3df47d78a4e0d323d2c0dd01fd1e561c080ad07811e4631691248dfb151c2a486c08dcf117c3ff429d8c420a7235fc4db0f220eaa35bcb6713ea0f345a3465382ae120a328c1c509d518f628685050add183e32f860e8c6b01741b34631833e065c0c1460f82ae0fe425784828bdf1604296851c8bdb153c1b445eb80b206c20f9c1f3056516d610c91628aff3b3c6ae80bd1b21158e0e080a5036113f627e8283051e3bda27ecdf9050a377a27dc4fb050a0a0c6fa44fb9bba0a3c77844f989f23bfc1478de289f30a141418e0689af009c1058207197d134e0138209179113367f98f51040111be0d281a30863433413c43f7899a02a40d843f5891e1362032c45d00c90a46134829087e7170428e43ef89520df41f6d10709de06540cc8485074b1ac439a43918dae1fe21c5c09b079e16c41d5437983a21b8c2764371838e1fcc86c84c922150d161ed80a9039a033204ec1490139067622c87ed21ca135a06dc1bb079a45a204ec1b702e5019636791568007134c0ce81a50ab640440019167013a302c685806501e20e6c0c1855b00ca34540b684c901b60e2c8e58cf281b73404522839319e50276001916701b602741cd8d0c813b000c29b919109a610d42658c15013a2d4206dc4d30006156c8e48409086a122426384cb033a)) (q (ReplayFast.packedGroup 6 0x224e30a91e713ea224c5bc8b6b0c1a124477348938c2a224c27c47e78646071426387e7022e2a8c0a980ab03612a8e0e284b50fce04ac27583e307ae13b435486a70d86402c1bc80fd01f63d5c443801923f601d417d8bb90f6e2a8c0f39055849a097a551c955128227cc4ac891d128a47b414f4887a3060094812805304c51f9e25a8f57038a060c0d0815702a6054464990550e7a13b41eb845708ce04d47d187e7060e221c1268f72910f18547d18401079206842d78397049a3d8412e81dd00a6476c7d88aa3110e477e6ec8ee9051e389a8edc615080201c4614c025128225544ac91db12912cd6552860d155d1f9e0ab81510802054c0aa81a11852035c7b985af00a607741e483970fce00948fd868d1f6225023f3c07106161a347d88aa323ce1f9c59a82cb17451f9e84885d10fce1dac59382cb1626282a551ca8713b22c645515055838a12d40c181a102a605543548f73049a035a7e9c1dd04c9311e007801700e92c660dc8d6895e318542bb84f9110e27d68ef8a9a910f221c449861513e62d6436389f5188d224e2b089f2910f2de42b08b7690f7225c40c889310f6430444349f396ea2d5c5b0845b23ed18ce59482c706521d847e98b4513e62c6457884c50b6e4614319905516c13f4e261861f08b62d0c58b8aef0b6e4612616c1c5096a13ac1f183d709da1ab435286a70fa630b47e88c3100b2142c05a83851ff533fe1688f58962706e41964aeb8c12130c30f90c115d62c9c5928b131fa616cc67f51ff8b6617443a0825295e72bd4577860915e22bcc8fec49107d63d228d5c4c5063616dc8d58252a3f7144c28285aca3f3042409b51f7965e2d844fc90c116ed451e0ee850f0a0e451a8facb57165e2dd4163860b1d493c767688dd1082a3b324f7c9f113de27ec4fe86071e3947ce5668ac50c0e2b3a8f8c50b0c2d43b6297856f0a1643b214fc9ef13ce27944fd89f313fa13142d8864f05820a7a8f7c53317be16b27e9c3ef07ae2cac83a8fd316654696112854d0add4596285856ea123424436a86d1174542468489169166d458e8d2916522c537762878ddc91432284451802495232a4454c89d7150a2a6c8f6c45b218147ae2858c30a2d345a47588ee7085e375a8f4c42b1d59479e5a18b5913e22d5c5938a8f0ac241528f2c4ff0a1216b28dfcea3237e385a8f1d15d23c30b141648b30a3bf2a4454c89d721822a128eec1e31c4a389c6d98e190ac210ac5ac51db8922181c80251d986d6016439a4b6580aa01d24fac647092227d45b58a9316562da40dc86070c8b0b2c322464796662ddc4fe8a9b16f22d940dc82cb0ac2187c32351459d623b6420c8dd6990b06cc0478c84a0cb160c2d64c63822a1e447be8c5d18c5094608482b4831308cc36a85b320ca09440c4818f228941963a18fad0eaa1d84170818520c932863d690cf0f261d1a001c0031941422e36a908b0651474e2a58572a39f087c2bb45d38da6174a82ed05d1b291c0676a8d8f1ba23b447668ec31cf600c42f48700a37708548a8cd9504923a0282fc1bd20bd2036245880c9977196c65d50a38b6e428a5e6c02f179912c632d84b0995f18b46574c5d8aae31721c1c6630705101e260840696c746ec8a88b7108b22d8a8e5ce69040e389a8e4d1c905860b2c57d51c996160afc59851c396de2da42478a3ca37f082c72d51bda1ca18ec31f8ee8a2a346ec22f9150a3772d545ac845d16a146968b18423084a376a39bc7370ec926564ca89a307d6260a8c0c11d0361457e7118ee104163992801c0531f691eee24f87bb0ee53ec68af8fb1200545de6ca820b1afd45a68b48ddb085237328b4c42d08563ad28b3ce1f1da6082c7314a79858229e2391c0a7018d15462a881fc81a315f439180d0a08f1b4c82385d0842308446a950f1957a0e44564505394be29bc1608a5c9c1f30747f54e0d951a2a541e58a969ad335a48324dbf88520d326b4d05321e1340e03e8d029a9b35e46d9816d1c49352e70a8db31a930a1c7144d459c9636fc20d8e5295670b2c1618ab29a7f084c6a44d399c1a352c6a28d39041e34fa6a5cd4b042a081c6a64d4b9a9635a2706c211043208341098e0e8423459c70682111c75459e10b82091cdd3ed62a881fe9a97082c6a545299f6a14a42958eb4a2cb3b8c2178dd4a2c73ad475784271b99456e80c8d6122b634ea80cd163203238228b1c217041239a28b0cd61042a34ea8afd003083610bc756515b842e082c6a451599aba39948abc2091c4519162b08644a2a3116c5af51339aba388c10b8ee0a25311a4892c10b08a9448654c8a9508ba2a4288eca99151e117c54a510f9ec604fa034c0690f7d1bae06a86eaa1571804855414187b605023acc7590e8a1eb2322c6d10c8a0caa6fecdfd082e37c2885ceaf1956388a881cd950c72365a878c6d50ba13ec67d88dd2a1cb3a7c77086391dc5413e369904ea1c706f436b84dd1f3245023f7c37d07811d76038822e8ea314cc19b474b8c3e131436291570fde461458942918e960a4214ec64f05390b7e0cf81a701123d8a14ec3170c420af413487d90ea21d740c6c29d031a0b7a865c60708be125c89047d5879a2c92322c7d50c8943263ea8c3ca18b3db464041eb809a07aa860c6090d8a06e416387cb21771f548ab4b01857a2c0285ac1bd09b942be117822700da) (ReplayFast.packedGroup 6 0x3f47ac813f020e191c7b484ff0a6242bc101873da2b6185453e8ea50e0333ec59a429f8bf612d40e282fb00b2131c30a829f030603ec096811b03620c84013827303ce0894319ca7d187e33041428ca6853f115c2fd81c505f601646498f57033e05440bc8137053e09cc16882a116190a7e2fd84b502a605e40a8815708021854123836300b2324c7ab829f09c609342cc8389031200241b386331e3a1c02319c615169a31644f78f87017a365a14fc73d02ae068c0cf84570bf612d40e282fb06c601646498f57098e05e409b82b7072e18cc168829f177a3f1437e429f840a00ac30a822903ce43ec4f9829f22d22d62319c577112517ee25a81c505f60d8c02c8c930aba3d5c355815702a6054420087e70b320e240bc85fb073a01c4319845709c62bc4237c46f1a62312a2fdc4b500b21aac0a981c505f615743f3859902f20d8c0ab838902a2100430a8c931eae06243198457026a27d403a805315e209cc62585fb101527d603689f50c7a2ef428790da93eb34f486d916912811f9e01f91d48d5707142638183024604ac35684ec8c8f0714319c4ed0d8618ca277cfcf03050d8e02c8c93038a12d47ab84c707ae4424277907509d61aa422b83c521f6191c083805506c6454c18585a90ade2a8a323c3d700b212d40e284ef0d521cd41c086ab078a0dac28790b303060544012855d02aa13ac83a84ff0a16184422b86c322120e7c6498f570726010c038916913e6191c5ac89f115d62d4202cc1c5096a3d5c0d0818301fa21f43f38aed00b20f5c05680b120ea13ac0c48457025604b41a090b303ba2fd202cc1a115da01644fa801306cd2bb625a81c5030615742338c2c93eb12d40d081c5030603f402c8081031201fc3f3887d035a069c04b855d1eae131c5cd89f509da402c36186a5070a0e5c0c180fb080203f40c483c915da412c0948af3177a43048f24af3844e079c30a89f323fe2bcc57b4aed8c2a0f2409f82b72182445c59489f3211616c42d98aeca22f3b8c73e8d911c4609248f950c185f618ca4fac4b5173606840e2818301fa016404081890792004c3f3887d01f606b40d3855d1eae131c22b812b025a138c4fa8c69845e08942a68bbc93eb27d40fd81ff1fe618ac340912b212a0b9c7e249f58aee456c4fa868d23ea275c5468a8514e606e42db8d68831347541ce4059838a12d40d081830fce157405a805903111f9e25a81c507c613ac09580ca831312d45cd8189060e1f9c0e281a1030621f40d681a70aba3d5c263856318d213b427586c3072e18ce3198fc79f0e2de43068b589f0f182c3048b5a8c6718547718ee71d6a10745ad863316b131a602b81a70342131c0d68563009e12d45cd81c503060624183887d1eae115c0968bf5844a2c362bb8895a2b627d20c4c7e7096a07140d0818310fa15741859051031202d243ec379025a0cca0c4c0570342013c25a87e7038a060c2ae8f570616402c096887d09621a34112857722b629cc8fa8a8114c22a4c5428655031121f60e2838f20e51f9e3f381c5096a06840c18f5705f60bdc17f91fb112a21f41c491750cce282417990b3080601645cd487d896a07140d0818301fa475443e4a91a2b608a4530487d9eae12d40e281a103060bec17b82ff23f6225407d81ad0aba131c1ce91e50b5a0f8c5de8c310a0e02d45cd90f300ae21f244ac0fd01f606b40d081c5098e1424280851521e642cc8b9805900ae2e6c2b7887da2b608a440dca91151d1f9e2ae918d05f6450a2aecf570aba03ec07e881b0fce02ac43e82ff0ded1f9e2ae87e70236071419184c7206121ee87d82630b923f1a3f3c1c5096a206c2ae80fd01f61f9c7ab84c706f213b480586a910fa225443d813f020e077c8878bf518d122561918889823240c243ec1df204a21ee12691fa903707143f387230aba03f407d84b5103604b41bc84ed20161a9c35491831ee640943db895512b224744a2882923da250240dc7e7096a071440d84ed027e1aa488b481b86661f9c52281c5161a1c8c2ae80fd01f60c8c7ab84c708ae046c0bc83070b5206c443d863d045e478c43e881b11322254860888890f702bc8128bf503ba451c2a3915b10f52c8607e80fb064640940d8815321652c362ae8b0d025a0ccc07e80fb0fce3d5c0e284c71642171c7c381dd0a0e451c2b990ada2b621fa7c3c0fb01fa04b4590811b064640c4812825b0c7a08b48ad88809643460c7b990250c7a08bc8f18880961b157407e80fb096a3d5c0e284ed20161aa48fd9183215915762ae86a90e7a17240e284b50306054c0ab87e71f9e119c0a884010c6204dc15b86ff03423d5c586825d03ba473c5908c65060a3e1c0f883970d1a010c8b4894100493e1e8f383970d1a3ec2632c18302ae054420081550c2a0c2c8438397177130a65668acb14c2158427c4bb99f622d5c54791dd15892c860a8815302ae0c0418386151f9e068412e91cf03ba100422b86ff072e010c59081f118512c8615b82d50542224a586c55d038a12d4318824d19692a8e8ad822913e915760e284b50306054c0aa81a11ee6035c18083070ab91d2e1eb914c8def0c1c2cb82428abb071425a818303423dcc0aa824d06150a7e30a86cd18b213e427d855d00923e1c37b86e9193a0d7426285b10c3e0a7c5868b2118ca2db214fc5b10d9a18243a590c1053d)))) (q (q (q (ReplayFast.packedGroup 6 0xfb62338ca507da12a426084c3175612cc5cb860717590fb623387990bd20f241f683c908ce0d1c0008ca5098a130c5bd84c509862e2c25e879b0c0e2efc5c64b898cbe198c28e4b5d8b7a1cd22f4c5e9068e000465284c509862d741be8b9517121e6c5bd4b89898a130c5ca8b5d06fa2e2c1e484bf1712000465284bd177e2e343038b7a972b2d741be8001194a131425e83c917962f645ee8bbf170618345ca4bdd97962d741be84c5097e2e3a5eccbcb16ba0df42f4834700023294262879b17052f2e5ae84bf098a0df42338ca50c162dfa5dfd0730db6196c0cd85a110352d763c387988f43182c5d8479f81520f123cdcd1d085210b466b9191185d1e6626184c1079232945d58b97098212fc2618ba90c0e45bc5d645e98982130c2f48b5d098a130c25f84a906fa2e223cbc4c1097e2d9a2f4c5e90f0f130425f846716cd1bee5a98b6d0c0e2daa2f4cca5098a12fc25484ad06fa2dfc3068b9086af1524312851c868f17a41a38c7d194a301464443478df617a465285210f0e1e641a3876f0dd20d5c6418ca517e2148461480bd179614841a3876f0f3a0fc43cb8c908f3317a463e47978982130c22190b906fa2e5a3c3c39518fa1484214842f181a30ac01a834b0ee21e64095879e8df7325c2f48ca50a421bec63e45e9800217a41cd83930f2e30246788bf50f0e1e64616835117b11e5e0008ca50f362efc3cb877b17ba2fd4606842d0f412f7667a842d2322307a5dfc0010f360d44652879f085a1e846168bbe8f4346445f1479f981a30b45ee479b800232941a8879b07e21e7c3d087990f122fc46168bf517a51e6e5f88351098631245fa8ced17a630b43cb86e923321e6c66e4c4986a21e2c3c387bd0f3230b45ee8351098212fc250816d177f46445df4c2d898a12fc61647af82da1e2c3d5c7bd09411e6e2218b508bd30e6c1c98001194a131425f85e9083e303467a8bf50f0e1e641e980bd06a22f722f4c001194a131425f85e90f561ebc3bd879b07a62fc45fa80bd06a22f4a621c5850a3930b605e83d2980b14845fdcbf117cb00d45fa8aeb8f0a0d2a1bdc4c5098201f42be837a8f471b6c7fa45e9898612fc67440018a6a000228fc4c1097e12bc25a8b66800331f46528c0517ca140c28f84c509821bec575876f0dd21dec1ab87a317ea0dd400085e918720a3c5fd4aeb86b60d1c2148c508f47320c28f86fb1912325c6168c4315d61e8c6244c43807617a46484c2d8982130c2218c2d06fa2d72616c4c509862d125f2cc05194a140c28f8c2d17ca00d437d85e906961dbc374877b06ae2fd46248c43188a313423c844307fd1e8e1f887a30eea0d1a5f2cc2d17c91bee26184bf084618dc1a386fb08c130b65f8851f00760d2c3b7877b17ea0e546444bf5898a13045fa4c058a5a327a5fdcc0517c62fec8cb8c088bd3105c1a6903b07e3130426185e907e130a626284bf07a61dcc1a34357898a130c1ab4bf580f60dd25ddc16d09412ee60718024966b1b7c274435980920d622e9c04719c907662d884990796174a068c1d901a12c3602f8b0c9653072c27549f39ea2080a2fec6e10b7e17f44f94b0d8aae0da257bc62908a52bce1759130954716fc7bc8aa304bd2bc628485010ae917f62fe83e10469262e86682748bfb1b8484385fc9127224c4c5860b137d224e3068609130d17f62fe85bf0dc2137c3488f5d0666131c18e88930aea3d5c2d286fd05d60c422fec3e1221117e62fe85f90d812bb631286c10bfa1152575c429082e392a551c0ab048527d62a682009127224c12f43d587aa1dce3cd877293e70f842f249ef8be617c43604893843e403a43ec1b90da242ec19546f78366023c0b946c38cba0bca338c64d092219c2355c0a1207d17ee2db81e90fc51576296856e88df16c41e785d087fb06e41fe41cf839e1b8c7d143fda0c603021efc6df0bc90a76369829c86c7158436680991f3e1d045dd429d83760f4426e415387be41a20a8c3fd090d016625a8f57038a131c2ae805902a2042c2338b9b15da454c27684eb20160cfc0d1815702a61b0c35383d708a237741b1846f05a217ec27780fd23123fec2818f69053a191c305860d16f1191e7718ee7083a3ad214ecb5b16862bbc5ac8b17160a13142db829c8bf70cfc02a80711f5d11be52280710c8d0d8e0e284b502a2119c27686a706f2131c02c810b22a62e6c649855d18c60b54522813b01fa2d9217dd1bf239608541078e08853f16141c4415186c60164649855d038a12d47ab84c7053e41cc80586db05fe0c1417d8183060e068c0a986f7072e1a042d3868d103605440ab840108de0f2443e86ab0bf645a46a591e723762a3a43ec13510f922262a986c090fb2ee4114916903ce42445a18aef16ae02848ff481b8dfa15ba2fdc46f0bf61aae7fe807113e917ee2bb8c2885f7046c096817903620c848938c3718e609f463b429f85f612d414f80590bf61aac356c1550615191e03690db0a1e141c2b78d3c8bf70bec02c8c930aba071425a8f57098e17ec0aa91530306042408381190c8e1ab43f3d1a50aed1cf62a682248d5b08bc0fd915b1035191e27f8203044a15dc39e45fb85f60a7c18542fb853e071425a8f570dc64424843887d0aee319214fc301096a071417d836300b2324c2ae8f57098e17ec14f84ed09de1ab444481c509de) (ReplayFast.packedGroup 6 0x211647685ab20ce145c011868d1842211483e88af21223a4477382851c49424624988a8a0fb023c83acd971b0e0a146bc484586820d0c422884310ca078c7128e1d08da3882834c2a91025419e1a0834319c1418e2d8904ea07f023c0f18d7891db23b485085050a2640fa476d06303de0bd42d585a511da244c4dd818d136d418e7a585cd067a0d041ce909307d140fe2d686dd210d40ee81d84950936267a81dc869091a2192818d031093a126c4bf503190ba125c434502d8216113a7fac0f70c1a05c25cac3410686196c5ca4f4b8b920cfc1a080b3078d3d1619e83431e533d1479484171e953f4e22a89909f8b16f41df4faf8d5e44a27cfc15722313dc60598f709f37237c64089769f332bfc88a4f87837e454a7aec1c90dc23d461678fa29a0306fc6804f3787b22c322f6d1150bda098a798c24d06253c762998ad285db313c1768fc49e2f179477bc54b202d39be2a9862d2369392e0f48e6e9c9304d48af4e3f859e4032719c12303053786540818d153537761e58a8c87cf119c11a43df87ce0f7a6dec49b036e41f26d7c0850711335624d87cb19aa1d8a6d4c5810b061b024eac5bf13a934fe7018dbd050a378269bc5a90b32147268bc4bb053d2b8e3538fa295a73f6c28e85871ee51e6e303879a93c7278c5698ae29a272bcc19886c09a13325c0768f7c99f738fc72484191b7933a60df8b21027533965c58da9082e36ba663c587198d337e126914299af00e41a54ccf806a333629185411805275636c85e493a7275416089d299971a9c35a85e4998f035c11f807f04c50db62de836c99833b5476784231d55329e0538262993f04246354c978c5a337a648ce950506376a2b3c5410acd322628585030add0d862de83610789320e8628f8297bf14045ef4c6588522f1a34bc1c90d2d31463b387e108dd000e00189ee989b132c8684c498a16140c2ba4c43814e07048d34c2d87f61152615c3cf1ad130a60538c929813037407f811b206109ee172827a977300f45dc4c0587b217925f1c3cd16f92f76586879097b347947f44bcb8dc2305a5dfc4ff205908f611e807f1ded082610382091aa52ebe69f8e5a97571b4c14e83d121a52ea60d990a8973342ac640429f853e0e725c7c50f0a0e15ba075c0eb1c66436a5c5c40b084636b23abc7571e2d15c628685050ae12d7e28785070ae12a7628485010add1fbe0ef8fd28ca312d432847b58f22317465745658a8215923d9c24d23511e9e15f81e91cb51e867d186e10aed1e6e3648ccc8eaf3cdc20b8f30831b0af4134864f0d8a18240c687fd0ce51c4e16987128e9b072c09d418d8e9a1d4c0c6429184d245b407b82910ead1e1e62e80b316191bee14e8f9920cd1a1624887ec8bd3124c86a87b30fd9171e3da87a6832f0c8c2e386c080030f240cb9097000117062a5836488f3057c23c44bd9f3619d20cbc197070f131425f8b48832f0e1c0cb80010792441c3428614870f065c3cb86db070d0ee61f78b52832f0f240cb9077070e12cc0cb43b7858234da0cbc0010c2a130425f84c3032e2ea400083c9095a130425f84c31752196c1be8cbd0bea2eaa0cbc3b7098212fc5b3819703320f242338f76876f065c0d08a9d070f18540004197870e0f243cd8197070e0ee4221800107920edc5d583ed895a18521dcc3c90fdd0e9628385190c210e1e3c38197832e130425f83c9211a2d9a1a3c3410a66310a0cbc3c90f360e1c00083c9068e17d435a87b70b8217140cb851c870f14cc00043478d6a1bec22883b70749065e25f83ef129500061e483ed0bd20e1c66385e9070e12a400083c907da17a41c38b8f0d4a329426284eb032a12141dc8b4280030f241f685e9070e12f43538b8f068e000465284c51ed212a4004804109d6065c2298fe70f422d0a25ec3870bd2131426184bd07de2e2a25ec3870bd20fb465284c509860f245af8b990c0e12f42748f77095606643cd8b8c897b32945cc8607070e17a426284c30db612f25ccc4c509862dec5c7c38707de17a25afc3870bd20fb41e486a9198d1e8668b8427185d11e60ad802487730ee4211841f081a334c23c8cca8773333c20b84291a1211e46894387898a12fc5a485e907da000465284bf07920ee41a187a107f2252c5aa83f316be0d7c28e83870e6a068454e8b730c0e2dc25afc3f3077e0f141c381a715ee14723d0c4c3097e2d7a1dcc5e906fa130c25f83b90bd232945e5860d17310e960cf81a7074a121a1dcc5e907da0f2437d83b90d6a1ac41db917b08a10ee61e485e90772069c3cd43b987920fb437d85e908a21abc1dc879b86fa1cd21dcc1a10772121a37dc44f089a069c35a83c48bd31e5c1f68ca509820f2437d85e909d11bee3cb84b3194a130437d45e98db61bea1f6c4c1097e0fb42f4879b0f4232923ccc3bf07821ad40d384548bd32e3c1f685e90002130c25f8bbf17b20d0c5ee8be3175e26c43cc4be3971e17a41e48be3095a2eb25f1c3ed17b2130c25f844316bd2f7626184bf07921cd41df81a108862a745d74bd9971e17a41f68bbf07922eac25f84ad16e52f2e1e48bab098612fc2568bae977f32943cd860707da12fc5b84bad877e0f043589100975711fc24086b121fd2e5e0b0909e971f0fb43cd8ca5097e13143058b8e972b12b423f479b87da12fc5aa479987f20fca25ec3ef1719)) (q (ReplayFast.packedGroup 6 0xc1c18284b1097209e445988af123a213413e80b9091622a21adc5170a0a1864398835b0252210a422c011004603fc42185170a0a185a1adc51700460cf41a08851051609f477e8f3f1e5609e41ad82d705c61dbc4228e8690a3145c011833d06822184781827906b60b5c171876f0e722142430ceeb050a3c3a428cf071f9a3a12426c34106863bec77c846d1de5211639c8fcc90871c5c4a047319c46357419f87310686210c74f8225108a32044a283431dae145c011827d1d1e09e416b906907d62502422c0190a1a236410182b9035d210e6ae873106823b141a18ed70a2e141442288431d1e0b4446c826920d211b48cd8ede9087145c0118842908b145c0118ee3050a3a3c421c2d104ed1cc628288811c46455c10b8e65201e3b822a2c52b1ea907ae2a281ea8e2f0cf41a190211e56380c20c8f468d7723cc640899a8c7b2e5400f833d09720a7a2e1c3d90a370cfc1a08fc4866b042c476429187b640a20d7c1af066a146c148885106860d042e18b971256052449c864d0c7a24bc36481b71fea24922e1c5c30c7b30a40d745c3835e0cd428d829111ee24e44288f4b1242007c289892f0e320f2c499905b0b4a090a2b8c84d10e6063442442918a2e008c31e82f504f2029c00c85050a1a1c7c30986bb0402407c13186a9182e0adc7c68129112615c427c85c311f6236442a829112b11aee053909a8c7b1aec85082d300e618f411746bb8d764184053826306220064286820105c61c7a379d03b136621ca35dc1cd0d52305c35d8cb5023a3e3235dc6a9182e029c19180190a1a097462d82610e621c7a2e1c885130615844c3451b866a06bc48e8b9505f2007c28983030486418435d80a70b861b7460b81cd0646008c28681630362421c6194335835e24741808305003e144c17b824320b6394a0d7c91d108a1bcc0d783350a360c0425c91fa8a3720a419a886d1e9621641e785170526008c13b80190a1a146c100884305761c5c19983e91d351c5e436884310de15c438b856122b61a3c09484f88e2f21cc421886d0a2e141443785710c2615843048ee88a370b4c414833510da3d2c42c83cf091221e41998869068607247d186a710de0af467c845708ba3f44430433585261c5c19a90a110850cd637085bf0a26070c18082f703e62a8c28d821f06691c5e00c85130a1a08141008dbd0032143410282011ef217f44148f4b10b221a41e685fd10d206640f982b7034e1224437871719f221e634888728e2f0cfc1a1845708ba113c43047118d9a1c420d7c6f3123a06bc422471181360f3c2d885610e2106be19185170032141400f85130a1a1c5c43c888f05ee0c0412185ad073216fc5519043095e42dc0d78669043e3e0444cc2a90401223e0e185050a2607cc71848798a2e008c42481c9059e07cc8fd82f50fef09e438f47178dba0c1442481c91ea11bce48e884520ce223c17a88291e961bcc04d897311fe1c5c0c6896e8de7223c17a882909121bcc38b474f992238a238bc1b30a2e008c13c87170e3e23c447988d30d8a193c7fa88de8e3f0724167810915c60ac238bc02306820d0c0a18149028e242c4698487059e042489546f39e961c5c17a80190a1a0d041a182930de6050c0a481471216121c35286b1210e080482a4717867e0d0c25f84c3098a25a44b0846720591bce14982f503663d2c00c850d0e3e1f343fb86f30202040c38b874f1376080444c474f932e06344d78be312dd1c5e19f83431232245448382bd0c4230f422b844e8de70c6437981930e2e1d3c3ad88791f86240a43cc879137e0af4620487984d245b238fc31905ea06cc7a5871f0e42040408188a310f140fe35a825e90f30064149850d0402141400880190a1a01d42ba915b110a348c43c4899803214142868011113201d42ba915a932f040c08088ed120e06344cb48ed867e0d0c233844e914726ec476833f0686424c84388a3132126ee19f83431336228c84348ed867e0d0c850908711da1a9c22a8719120d228e3538454911f228c4148f4b23f617f44dd907d207e223a83ec08f127a44e44ac506986820d0c47d8b971291419e3488844813b1c6c04e4fd38dba3f92748c8e9190226426dec30105ee2a8a422c829123a36f442249b79d2226bc36989b69d231b3436789aa9ca714142898e31860216b26decdbd06023e7c0e185170032007c289850d060a38c42df86e105ee3e8c1218669154630cc7b98201034206bc8344e318602141428983050b5936f618083051377141428990a10b592116422891c936738c44d948ed879a0f444b6489190923204430484590aa21141a0833d073a0f2447681b3137622646de85a511221b1c17a88790c9e051c7fa88849b7b2264282851306820d0c2d685fd111e2f846de888b0c9611fa4ddc341067a0e7447680190a1a00444dd85df00ea456c7ae8200937706cc4228341067a0e741e488ed1e96145c0118505003e144c2d682f5049a3f4c334816320ce26ec7298e90a0cf0064282850d0022131c19981d10dc601d42b9915b040230cc8344fd386820d0c88c847f03421ac47b94e9183660cfc1a189691366243c262809b0b621b1c18b81470ba21f943ee8793032646141c581010c3a10f47e94e539ca625cc5f08964937726ec48987191355394e2d89047093638c624789a69843394c71882811c71) (ReplayFast.packedGroup 6 0x6046fa446d88da135425788930a2e1414308833d06863c9c23684d506820f2419f8f1b0c860fac25a82918522170c49e4291927a0f2419f834106860a443cc88350c7a2642321c3c9067e0d041a18965096a0a442e18799133e20e431ec3d1132913561e4833d06820e72236c43f0792145c282861112aa0cf419f83410686135431e864308da181c4398e2b09263c9478c83eb0742266c3cc897288db0cf41a18f2d1e4e11b4432849d1c55190e28b85050c22053c4aa833d1232242c30384911e5918f628b85050c22053c4aa833d067e0d041a18b97175a246447f86071e35135628b85050c22255419e834309aa3c9c2b8c60712b113561e485170a0a18440a7833d067e0d041a184d51e360e8c25d8b9711fe243c14885c309b3208c1e889128747053c1d144d5829e25541a083430c0e24645cb89a709760fac321443f8a2e1414308834111263b2a1d1c33506b725141f5906884631b3c26a419d908a0d0479d8f4109be3cfa0c3cc7512a9053e0c38059029d061e4aa843f0a2e067416b802304f215c438f830c829f1bec21f819d05ae255428b8023029e21a442e84d9123a09e438f8570829f1bec0a78f9f030e25fc4cf849106b5061e0a78f9f0df625540c3897b091a08c40c688de830f255437d86c50c9e211419e83410c0e125c33a8805073a1f24679414f92821224257818712aa1bec19f834306b6053c30e9124829f13640d784af09120e8c0a788cb0b6e16cc4b285c313450e8e25f86070d8a193c18b87251a29053e26c81af0c0e1224362864f108a0cfc1a08343029e0e8c3cc83c9223e13521d1c8cf10da23120a7c14f09b22474244864f0b861b8430386c5108a432c33a81bb100620143f887c90ebe343426a8477056e0e8c60b882c89b3193c0de90ca86b71bec4aa8231031a23a20c3c2310df62554422818706b62644478899f11d211061fa85c70d090d6e37d89550462061c390818d11c5061e47689550df61b143278317108a18f44bf897b12ee237c3db814f12ba061c3b487cf0b6e231c49581ae8463255437d86c50c9e0c5c422833f06863204476835b0c7a25fc4bd8977029e1edc4ae81870eb61da43e785b7118e06bc7a782cb05c20adc442823121f9061e3e487a90ebe136426a8477030e0e8422047b7908a3d2c14885c3118e20c44c1829d0b66404a1adc33f0686320447689550df61b1432785170a0a067430883170682181c1ad899111e2267c34283eb0ebe3cf479a87cf074e21e44b485c313550d6e37d89550c0e0cfc1a18c8105261b143278721131e053c1ad90cb0cea06f43fe81af0ea642c445e435b908a11a41ad472191da1bec4aa880d0c3e181c362864f219619d40dd81bd0ffa20e40d791850522232c2db89648df706744ac4643866a266a21fc19d12b210fc24e8940887f2554362864f033a0b5c4228517004610fc31e889304f219d40c6880311be1fc432182c70e3e247232ac4c511b110fe28b8505033a184419e83431f620594490419d972a25040ce843f12921bec4aa872107c2124c19a865509820c5c4a889450d9a16c430f87d10fd91c860ce805910a91bee49e843f07ae067221fc43f033918f64aa833f06861c8221fc33d068212cc1ce419d8b4225444db8845033a25ec4cf843f12ca3d2c14888cb175620e221fc845087e21940db849920121f0c7d48d22887f0f2c4598845216a1f343b581bd065906760ce894c87eb0fac21f419d936e2554422819d10520a441fa85b10b662574462880d091606bc46e82c101710fd64db819d1052255419f83430c7a0f2c37d83f50e43187c3108f9a87eb19542608317108a1c941fa87c110ba42d445946fb936e0674414863d07961954260831712aa2114406848b09aa1f04392861d067e0d0c89487b7128918f6148865509820c5c4aa884512ba203424588dd0c421c941fa87c110b213541e4863c833b053c32a84c1062e255442281bb07a20a743e086fb0c3e067439046fb8df62552390c7250b6216cc437895c8df7211414e87c109821bec39086210e4a16c42d989611e962322390c845053a1f1c3f083d1125e174237dc845053a1f343e081bb067e0d0c37d892f0e4a187422a81010e42026404d88c2925f16c42d988c391ba3d2c45e46fb908a0a743e081bb0c421c942d988c3035e0b0437d48cf8b6216dc467492b85823d3a492c3d10ba12486011801101fd24563649023203644ba483c6dd182d240e1638f4e91030d041a18725230a193444048f79cea385c1248d88917f0d041a18725230a193445f8b97119523c619f83430c3e188474848ed898613044c74291867e0d0414848dd867e0d0c46e8c8112c11aee5cb891880cb1b3c422833f0686190c03286210d7522f619f8343117a32044644891867e0d0c30f8621112123662db8bea91670c1448e440f881e3c92457c5b1185522a62048dec9147385c6558e96833f067c09d488f862a0c6c0d788cc9103267c5cb890e90f316c42d989691e962332422c8451282116c4aa4845908a2512437cf4b118d211622b884490db16cc4b648519f521d8c193484d8d960ca211bc07b006614ac124857d069a08dc3b74845867e0d0c8164843811e315a398ce231cfa09246c841a5834a1b02289cce51b49143671182071cc90d6e711851700461414289850d068221141ad900b05fe))) (q (q (ReplayFast.packedGroup 6 0xb6c31e809b037607740ef918304ba1ad42d786b10342069c6f188eb02060b044da41038dae0c547a7839118361da424484570f260eac1d4835306de114c24289931342188c081840685b3230414c82d903c207740ef91831ef609743588e2f12210b6e1fa81dd03be3dec4b542d98dae0fd482c914118a223f41188963091e123442b82ff12e10a6618b88c107ea259c2e3888d0c7a26a42d884c503c207740ef86492306097441d85710d6a1aa435880970342378c17988e7121a0a5c843892c852f0c640f081dd03be1b540dc8e8d1cf6398c16c82db052e0a647ee463d83ba077c7bd45c7918207740ef8f7b0b8d181e36183088bd31b2c58945c791820fd432485c70bd215c441e83cd12d517a6283850f040a07742b991668b8f23043248205062e07744d4857116be459a2b8c31711820fd42e385711075171e18b88c107ea0f441e789668b872f0482c8571879620aa23ac1e103be1fe2220c441133a219c249897c88831104431848b10b51106247849912f110f60dc88ae87eb02cc2e487ee862f0164460918303be077412e819903421ac435491150a32008400e8515062e0e24254848309da119c7f643179182192441388c123061aa40ef81dd04ba066421e86b1034213b422b84850d6a378c0f082f3062e214c46b8623128e24fc47c83f50926171c3f643179182460c0ee911503be3dec12e809703321ad46f186a9087a1ac40d08017034e13b428c8021090a10142e1845703c20bcc2d7895f12ea217c4c68493062e16ac455808f1b2510f646086492306077488a81df1ef6097404b81990d6a378c0f081a10d620bcc0d386a90b5e14640108017091215c422b84df20e612a420285c3087a0c5c420881f104220dc4178441106510f64b888db12b6257c47e844112c50c5e3038317108e212c431885b088221c218bc317121223444808911122e0c6431186c708e90c5e18b88eb134226e42208980862f06cc18b89890bd2269218bc147062e06cc262864f0d8e3c2c40287fd0f26064c392843d0715110631184408c0f25d44cc890510be264c4c6864d0d8e051c0d98ff48b871ad4697457187323dda28dcd8f0492387a28bc3e5213905be141816e8a0b146428386168463058411844d98da20ff226ac011038e032c87490d8833b15840ce44b58cf61a4c33c446d84d60bca235c54d04423fda21fc44321f506760de83cb0b6206721f5c5d90bc227ba1d3cb73147612545b343a39cde202a1a0c52b0a46389a01cc03906810d6e76a83439ba20a3c70f40d5807203541a0c6ef06990cfe01f8074867b108c2068f24866b107c20e84091e4d0a460db81b5036627b2118c1e103be199c1794209836a06cc41241af8022069c05680b1027e2ee409d419d8daa41120c3c1bb029f0f448634065825608ba031c3c707d1008e24c8d22803f08245d740198c160b1c43e40118022018c0a782ff11f5004642a80651282052400881871299004619a8011029e0d6c4a0401180c6053c0118019003e00441a1905109662504834882911f6016417e88551142124c0478daa80c72564031894109220192031c0650c9a018a032c14f20d1018e03288450a2e1414308806312822554303833d033a0a440d783a70d8a131433a87fd04621c9219ecd191a3e137c68342319282018c28b85050c2225544228023067a00441a1805901fe224438b900501ee137c6fc41af908a0cf419f83430eae3ce426f8f2e80cb25044aa86070d8a019414884c5029e21141a08343121e223c4788b97133e193433a88030ffa1fc44408d0d0b6e233416381ae80cb21144aa80631282019424b82310f9a1dac3e287f11126053c1a08343120624741d183eb11a62e5c472917905ee21221f5c621057a34321d1c84512aa018c4a08065092e08c43e6876b1206247428b802306820d0c1d18b970fed0e8e422895500c62504032849704621f343b58903123a06bc3e387e10f861fa43e287f10f82224c3678291098a19d434d869d0d42193445f83a31a1a0b2444543a3a1421fec4d140659126133c4a080630a2e1414308814f12aa211419f8341068624645cb89a7091608c43e287f100ca0af416388f3123a32044cd82f707d612ec7a44291928225542b88291129a25640a79069108a25540318941092e08c43e187e90d9e193433a429185220f5c49e4291866a250403185170a0a18440a78955068625641ad86071e85018e4a0843f07460a44031814f097611ac834443f89aa0a44031843f0792145c2828611029e0cfc1a083431e6a0e8423684bb172e243c47f851b20521362236c95512b21b1419f84d50a2e141430883431e6a10fc1d08d0f00c60f240a78341066a41a449e8855128a0efc30f85af08e90a4644980630a2e141430885c308da0d0c1488f4888db053c1a083430de640c435d4291879211b421f85170a0a184425a83a10b8621142088f45067e0d041a1829108d1170e28b85050c22053c1a1833509aa256483491fd128913562b88954896b0cfc1a184b50852105c79944b5867e0d0c79a84111e710a463cc893c80c7135444985170a0a184403180f106860cf47d8406388da0cfc28b85050c220d0c1488f35108a3d1c0b2843f1bfe36b403d8035025635b405e804900c50a4625784b508da10fc28b85050c2210642e1864307d60a422e1c33f0742) (ReplayFast.packedGroup 6 0x2092024c0490b4a253a024c007129e0b5c2d08310800f05341828957029a0bdc180894f09fa025c0c2800712ce22c448682330f5a1d0c3aa82dd04d20b6c473400785ee0c040b2830511f224ec32786c9097e025c18d81e103ba16dc00387470f9e1eb411980491156325c18c40498a32141c28a850f080d001e04b85b70c9e1b240dd84bf01320c6c3e4870f0f26036c6b290df1f72433c85180290092001c04a84370fb21d240f540959f160d742a191aa800f0ce403d809703a61e0c3bf8707000e1e2404a814b23661d648584185812e0c6c0f081dd105620ec40e8821098a16dc364864f04661eb43a387430e8a1f243c987550d46428c16e90b104d2061440f84dd192e0a620a6c94f09fa025c0a6882b107620948a090590ed21e4c867836f0756040c42043ab812e0bfc18384b11042207482f8836829b025c23a8571029a26c44b382ff060e2434458823319421eb41b7874309621d54842899c829b05342d08970829b025c36b8bd122821da4387876d00521d847d6879320b2438c2db90cf21461eb4355807b029a11c40f5c5fb03d50536024833922821dac36b81bb097e025c04c831b03a61f6421b8f8b0f061dfc0038789236605341d585c711ad15c604b891f126e0bfc18388f5113e08cc65087ad06de1d0c2588755210a24a223ac475129615c448d465583ba078464b892708ba24d22b8c097228241643b48761092e123438787931f5a1db44ad81eb80c2025c0ee90cf21461eb435591b30f1a1bd40f590190bbe3e9223ac097063615c449689670d9613142db8b130ed21d843b187930fd2433c32a890d08ea08c4325899d0e4a44bc23985c68cab461431089ac8ae3025c3648571228241645e887690ec2125c246870f0f263eb43b6802912b617ee86790a30f5a17ec8d98cd90f1915c60dd857111ea08c45f089288ae30b5c33585a506150c6645d8319113513f600e8097049e005c05a805909fa41244b58679137220f443581b3012e131c18d85190042007428a8571063a074437186771222193c0a3871b02c619a40d886c10202187432a86c513691c6e0e8831d1372131c28c8507001e12a41bc8619130230245e746778366025c11882f5134222d40a48495011e1bdc38d90c28ae326e4435830d126208c4365857113421d8c32684950fd219da33cc4fd107a016443581b312d6025c43c88b5011e430c384870d1f5a1d9c3d6823312220be44988679064e35e41448d7690f31b6c27e883d060624c44c084b3039613b44da845708ce182c163887d132513f683c84fc82df35e40b78d8689fb016428385190c26078433c83e109f921d602c883a90e74134410486fa09a24322f5c52d0b59017602e85ea90db12546424869811e423a432c7f70305217e416818290bb021c2c7824090b707040c148598162009242ac1bb21950c5632783148e6731741e18b0c8ad7143c28385748ad31ccc0f5406780ce1e0a279c56b09e615a22a7c54f11111f2e16390c90f9500460088ce890930044569484780223c72422c0111a6d20e6008911a81d70044075483580222ee2419c01117110d5e008835688f3004423c48318022221a416c01121b520a60088b209047004488742df80220b7a1f9c01107e50dc600883708bdf00442f7481980224362408c01122e12036008917290130044859480380223f6a3fcc01117d11fde00890f28fdf004481545b9802216e23f6c0111011195e0088656821b004408647e380223d8a3e2c0111ec9009600880248a3b004428e47a98f5207748ad82fb0fc604a43e247e383ba456c17d81291b891ea6078850503c21ea427c820b0fa3352470a47c59b66082c6ec47b785fa0c1c42547a983c207743d48e11050639b23d4c1e103ba0a3c61d47998d4e3dda107c02718a6083c61f475b8d621792342c685120106960d181a4865706e41954023836e008a0cec2cb03390cf620f833c8007009c00146a18a321a8234ec5190d3911b60ac846c8a8b00ec2a244d389a630da1b0c0b106c109ee074827a82b7149c632415182b605423abc00118491d060008c8e8e43000466447178002341237dc00118011bce0008cea8ddf000467e46d58022093c04b90248d770adc8de46a18c4e3e7234ec627102108360da90d4803f007c7048e17041a34ea28dc51b1cf51a1604b8979124625f482f88a68cf702a439a41878da6061a33cc021001e03fa1d5c4bf012e0c6c0f081dd0dae45043b4876103260eac39246758b661b4c7df87411249190e11988f88c7b190c24d863c8c87218c24688668c7b12544ce46238c9619343278e2c8b8f1d847d68769063602640dc87e30536064a2b8c6cb16262e0440b44078c3e22e21fac7891a050eae30e8c14875300d48d14319916e063444e431783ba2d7c8ad4315828e3fd216dc1e103ba38fa16cc5190a0e14542878dde812f23040ee81df1816025a14cc4371065025e46083f5062e025c31e83e8812f230414c80970c9215c416d83cd0c7a20f204bc2990b8e230404b81dd03be19248c18f7b103216bc354883d210e209414bc1bd1ad1040e24b882e812f171c46081e103ba077c8c1825d0d6a1ac40d08de305e6025c43b887504d23a3204bc8c1012e246c62d9182812f0a6425f88c107ea07740ef86d705b2040c8a08c512306097435a85af012e378c14b88da8207)) (q (ReplayFast.packedGroup 6 0x77435386e104a20302024c505012a01244a988270142235c00790a1012a001c2de850503c203cc080808d03960f74096813518b1023604b8099125a023404e84d882031b3c04b809912360ff4046809d8792088c2f285a5013903ce31090a103ba0184114855b12361b4419587650fe2190430485a112ad02860f081dd05a2403204ac00f03c2077415b90a1201a028404a82c711a9028614982bd0129027635286d91411025647782b91269003e41381e103ba003c80682d116be1ea443f400f812a141400780c0812b025416d88d6812b0284282809d00920b4c04b809503d221fa04ec09503c2027206dce8d1daa0a1470f40a18a0a0a4c04b809503d20282060c2d514fa0122050c87f001f143c283856f012e0264282824f03c2077411490af00c20adc09a8129025e246c0dc83270ed21c3c06083c9001e3ddc36d80a10e9d027614a8e950516385204ac1e103ba0272046c1e1017d01260f0801d9d4a385c1428e88802f38046928df0801f253c41383d11295001e04b824f002e007405a80070092209c046894f001e025205fcd3b225a354204ece591c120a14735400f802e143c1b484c7079214640f08507003a1454007891b12760c74884823503a2336c2548c09127e18644ab838909f618341d0809c814302844c4860913090286306860b137902760f08df71dea0a0c721408d8092253c0468007104e3d5c04ac93b079a252a046c5a5064a022e2d083128093001c41383cf1275001e04b80070b66022c04680951632012204ac6d321ad01260038049011a027404581bb012e1b4c25f85b320ae0e2c04a9047209e11c4239845706a6025c2d9831b03c207745eb85d10af21f9430e8437178a040414d82b508a6238204ac08d000e01240458095012e1b4c3f28fba813b025c4b8891f06060c1417c88a510ae2ea447e40958376025c04c870f017e02544b8891f06060c14452808f10ad02560dd80990e1e02fc36987c909b60a7425f831b20ae0e2c04a843908b2064c0b384a50f721dec8d98674812b02642d98fbb0fba3eb47df825323661df47c5408d8092022c04b882b10820234412830506060be440b881d104208cc3d687470e3a008c417408d8116025c00385b3052d0126003808b0092023408185c2811b025c412808d102e2df43e387e10ff50126003808b0da6025c2d985cd013206ec02485d1209e053c5f087e50fba1c3c3c98fad018200a404e8095040a03ca04ec097123e19542fd88d4812b022c00380490cd6173428385150b5a06ec3698097029e02642d985d10fca1c3c06080290fba3eb43c9904709362f848278bd7099e12fc123830101b602548c2838b0bf610dc2b4409590ae247c18088a48093025c02480068117025c00385b3012a022c0508b191259022e04e808b000e028404b89b110ce0c0417b886f11610286045805910a50276045809d060a214a04ec0950116214c3358097000e16cc58c8570812b022c43a8816811b025c18082f710e62072045c097000e16cc046808b1056208404e809510821b1c05082db103e063441f40a1828e025c05084c503c207741048825065a1da43b08bc51f5a461408082530c3a0a6c15a881e812b207404b8303012902760a380970b6608cc3d687431f5a1d543ee82e10d261742045c007011a022c0d980970132027405f87091f5a3efc04b864305b102760108017003a003c04788a08117027418180070116246a04ec1b3000e023404e814312e223f4363831512b5050e0d981431362424c44b85cd03ba2d7c4de90190e21050e26281b3012e16cc18d81e103ba1b1c0a1814b028e193c8498bd708de15e43f2861d178a040414d82b511cd05be6ed8dc9050a36ca0a5d0931219050e2e6814310ee311c18b41438d8e06cc2e680f3062a220a079cb5f0f5102768c9808d811a027417e8956813b008400b801d001e2284003808d013a06cc04b8231011e430c3858fa901e6269486a898881e707840ef86c3028605ba04ec09710820be404acbd51049023600386c704620b5c04b85b3011a025404c81b3221a052c0a4864d1fea229a04ac6c7012e20dc32684950fbe1fea046c00704620bd4104808d106e209424a8f88811b1b1c118808b1252188c0a48ff51245022e04b80498b662c62003c4fd000e012404a809d1296091c04b80990376036c0b9818506060bd447e89170b6e126c5be86bf0f821f0c7d6878f1f52433c07991390d56022c0468815012e074c02686f10e763f343d64185837623d411882fd12522f8449b4173a0b2126c2478499120208c417e89a481b7212c3db823105ea21c4427863d20b1027604a8049000e13f406d817310a606ec04b809d0296023c861870d0f8e1d9c5be9141126e23d432e8e2c813b123c04e9059113d05ce04b88b1121a219c04782310366430c4ce870b02923ea4220817281b70254024800709fa025c06d88b1121a219c047823105f206cc861899d13621c2c0a4863d029b3ea437b40db800e025402481bb01b6212c11882f910c62f8443840db8376025c06d814b011e430c385870d1f521f1c5be814d030a1264480418582ea03dc480414d84620be44d2414b913a08c445640db8376027444e82f917c222ea04ec1bb012e023c04e90c2812b012400384fd102e20ec41081b7046220dc247809505f22f844204095a0b2) (ReplayFast.packedGroup 6 0x1afc2eb8247061e101c80f886490cf28a451082c114450f561ea8be68ccb00ec2a0820b0e210d56332917480fb15f403e83a11ede0d5206ec7e3004a037409d486595e2201c8404863950a438c54a485794fa3a7a429cbdd192d20c60418243048205642df88308d47091c8d486a288db11b4185485195ee080a351cc6722962fba2f6c5ed0d460a2c6fc484f8b0a1cd2089c113034e1cd2425c77d056107ce0e481f290831df484a483f85ba405a41ec5a1061d20b6095882c81df0b6c077483b8106309a41bc059062520ce0e181f2905f1b7c0e58db6905b04b4112482b8106090a332cf8f103d198683d80250fee11b2179c2f30cc21992414c52f104f0c9c30948258a5a15748f286890d020d4a3cfc54b15ed094e18f822104a61e7a3acc66105e508f63ac823c9043450c17491a9014606c240bc58d102d207e3338c5e8c3310d433443eb8a660fac30c481d8b4e165c3be481b864e44da40bc2eb047d20561c087349027066c0d680c68eb71a943ad480189fe0c6202ec05d06d51ffe02d81fa8ff747041b447f78d5e0b9c15a47f185320c623f2d1c504ed0ede31083b68fbf32dc0cc87de87ff32f41ff47df900e142418c47dd8efa08823ecc6af05ce0ac23eac30b04da1ffa3e8c32304be3dcc02b87c48f9f015c100473b80261cea153c32f054d1f2e5428c1b15291f2612383128f8f08d41cc83788f8b0a6410047b7885612c23d6c4b1085e40123d2c39b03051e7e330851c8e77002439d4793989a18a428e478f891a245234ac6c510d916d669f85b50d2a393a373c51104851a6e0dd88550d361b9a3c6c4911675122e245849716791996332851c8f1327fc1e58a068c0720cc30140ef865603ba3c1cde91e26106c786477d8c56189c28e467f8cfe0882242c47909091dce36686cf16dd10de0df84368edb1a441894765872e032a001c0031f9118be11082f305b618ba174c2e90106035a3acc2e903611d56340868904411d3e57d82bd16611d265aa901514691d1e0478a30824f046c09381b08e8b155444c474383ce009c16d82ab086a147239dc015106117b63518db887a7015458685ec8693134420e83d30ee60d2239bc1bf0fa51bde2cd86d907d619f437b47298a7e1c422a1cbcd0c6e150c3b8471b8d060c9a388c52318051c3e8a1809980fe0262386c12f023a06c2385c3d906c91c2615091b88bdf34c42f746fd8532080a37bc2990a3904c6098811f03611bd641681b08de3038401244bd8292193425e46938d261f42369c04f19a114de29b91ae8d870a241468e288b1720cc2c546798cf22772360d1230ad11afe0cd81ad01991aae2b6809c8d470a241468e468cf319e45614693851e324233cc3cd159119de3e2844e88e3161c23846758f62118232ac0850102048a321cb25079e2cba320c6e10d2d14362868e9e8c7b0b6c13b4623901615242ba458b8b160e2230ec9e7162a0f3458d45fb93ae0f3454645f993ca0f34581421b857e07a410d45f18faa27a22f1c9fd169e0f345b945db8cb6058a2e8c3e10aed171e7118dd505063a3a2e1c31d0dc20b722dbd12103c615a22dacd3f051e0a0c77e4147959a2b3c5638abd028e2b222b8c28305123baa2b4cacd158e117456445638936123451c454f82ba056401245478b7a151a2a1c6ed09e503ae0ab80ea8a2b06fc03588110362028c40481828a0b066485344fd864204240d844fb815a028c1f442d983820b6209bc323021606fc19687d3026e01c441644dd838e029c0d8421b84361cdc7a744db952e275c54a879f1bb9136629691d289af0b8c7b644ab8db612ac27644cd8db612cc276405b80b6015c0d844cb81da180464344c783c6389a258c4b1098e37fc2148dec898f10442098df2896337f4702446b8b7a0f6439a83c3100d101e2a6846b0bba1fe428e862704410a9e18e82a9054e101c252c083036111d671484739dd2085c6b14471849a339a08ac62d022a318c6848025101a05740d8414b8c22052c2f885f30bb6178c110414ba2ca184202ec14b00b911be0a5854e8133052c04c4441829621921f5c14b07d510e60a5898a886f052c7194435829636a2218c14b1f0d101e0a58d128023052c00843fd829630221d5c14b196508f60a5823c832f052c0cb438b82962bb21aec14b08610d4e0a5881a865b052c414432b829617e2193c14b13dd0c660a589f2862f052c825431582961e92091c14b02450bf60a584cc85c3052c2b142dd82961bf216dc14b21990b660a591528597052c8aa429d82961fda028c14b00a10a6e0a588128533052c7f942978296200214ac14b1f01094e0a58f928463052c7ba40df8296037a06ec14b01b908860a586c08363052c0d8420f8b6a4582106c1b510a20832104c1bf0c6204ea0f5c14b00ba0da20e9c053044241ea0dec7290dda46da0b9c53302e5064e01e80fe817702ec5b54185886a3e2a0b9c5870d1a09342d6414ba022052c64c4167859632b204bc09716fd053e5268a4b08ba294204dc09b0b623f020a5c4c709962d8a0a3c1bd08ba187c3e5414395b6123456a4103892e122c5704101802601d2079c45f2011030626b820e813b164c2ce851c8133020c0979180812f0f341e78b9e812b31743c8408d8a5e0cda024cf8f172d003e0478f66800f001c00785bd009202342b58c04811b0124007850503c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a456ca61159a158456548ab9bd638ec1418eee914f37342088dd2914b098460547a7a05e17dc0e6c0e901ca073413a46c38d861e9a447d05d1dc907b66e58ea5050e3a22026c88f1c12386c026854103d92286212840b1ba5227e698832690d7293c4e283d1149916d643585b4856b0fcc3ee426f84de0ad244ecf211956391a361c6c31b66226e1458dda91330a0c74648979c3a0a3c6e74893841639aa448cdd1051e3b52447c20b1b8a0a0c72c426b8d1647ba0b7c26b02dd1f7619087dc911b3e648a6488ba0823f8c7b8447d807611f2315c62b20fd222624c84971481136e1e484da848b0554122464788223d1a211c64708463abc2148ede8847108c20f8eb0910f399c772820b1c49221628185ac908f211c75946bb8d76439475186371d4921d652489cb079a2952425c3f3078911f601a8d7888f711f423d839c9093158475140d18a7e0342423ce5d04163862130d18700a645f4053826090730f6c33d48319bb2389c1418e9283b7148c0ed834c8033116c00c40d5883203520d7c199035d1fbe32488488fbf1924423432d837e0cb23dbc2550fbd1aae3db86aa8bdf175c2f747eda30620e232fc6490fd9081e1038c768bff17fc44544dd86461372079c6cf01e502763db809c85d3093417441518cbe05423dbc115000d192632480068b37166c2c88115000e147214cc1e705310ce60db8cd481a30ce406847ad8c5a318a277c1bf09dd1e9e6e58e17051e3a923c9cdb31b8e09246bb41f99f0607e41664011993e0044189474f9c3638747048e1f00fa384a161cdcd1c320a0c745416782ce2bf41618b368e8b3ad470c828f1b9917b62f68e34855f1b7c846410180160402086c2b1055e0432360c84b03ba0ab2349c4150f6e3c9a32bc74f05723e12317c32b08a1188e5528a79150d16e607481b0840f009c1038c368ad729f42b58c1b151229d453f818d15150e2e08591230d720e2a2b5ca7b15562aa40c68a828ad343840ba415382a63f421f2cb79147e1c6458f41e995ea07a45854245810609121efd0050f5a407425841158b4a0f9484e811484f7166c36c87ef0cae3132062c0c5018606c20a3c793044104560a3811514c109ae078869283a732c4139414787ca051c06541c18b7e15420a3c5a1028d054e3578792828f01bc03581c7040a09ec0a381d315e227d482d80a7106213f20a3c20504f6461c0ee806f00d615a408485b9028e416c05384dd010621bc06b414787ca15a413d81dd0ad6081483f850909fe21040e083df038e01ac037815317960454840820503ba028c1358c83028d16e62b481090ad6081413d918703ba01bc03581c70b72416c05384dd010603722dcc20504f6071c0378569021215ac09d81dd20fe13fc284884101c2203427e83e5146d15a6102827b03820f7c0e3806b02a615ac5e5811504020afc2b48555023e1b0474f456b822a09ec08e8569026a45fc7ae806b040a1d140e381532246051a0a9c153161915a6102918700de01ac10081fb0a12416c41884dc84f7081408a901f110a31242b5827b0d6a16ec2de85b90a5e15a45e5880b0f4d15a608a81350252301c8bf85690b87388c6ea828f1dc509ee13d917f026a170a13dc27b0b872f2c80f81150f4e0814442852d0c4509ee102888515e2312480f806b038e045409a812902a63f9c43a88870dc20b3c41488890b6a3e3c13a827b19ce222c81685c30c5d222e17382749113045443c4887822a22140a38135040a04743cf9016910b045444286b50b7616f417d8135180e39248bf8568910b0bec09a83df022a21e48af47a7956a2ac43d38abc9107016c0ff48819b66082c6e2487d85ce0d7230cc1570c310b6618982d9061521e65628ac908be2b3230cc1a3034a055430c43298da20ca2202c2cb080905660ac88188d83115c36046078c0e0c4a042c4fd010a206215fcab315820afc55b486f863e21ba40fd1750806207a43bc1e703fa0a66013829890eb1ae48ce8c9518221b02439cabd18362b2204ac095192d158e2488adc84d707ec1358024874f0e9c2b18a41091e2db2438ca9b152a126c512486f8a9e04c2435c403207921963d488829043126c51a46c99ace3c4410b8e388ab31b2481b411587ca0454065420f841e457228bc4570cb244821c5c38b15ee1472236c6290ab107062df9002822b091c1f28d2d038e28dc35184dd104201bc84081c10eb6168428b8865022a07743ff846d101921960e38153199642dc3708c170c8216ec8bf8731061f301c5b14115848e0f9469681c7146e1a8c26e882100de01ac0e08ccb0a2e219440582b5026a07848bf8115061d219612383e51a5a071c51b86a309ba208428b886a8f93365c330ce2904923a0a2c1d1771af10b8670c8eb5050a3a2a0e6c31f036107062eb85dd0bbe145c12380cb1a5a3c5c0e09035039a208417088650d5e3d5c3209123061f2d8c39842e1848e177c69681c1206a073441085dd182e145c2eb80cb1e2e168435f88650d5e1904094917f22461cc441483112242078c1738d4a838316842ef86bf1a5a28dc0658517061e416c3e481c105c2033405188650b0601bc624856b0a2a12bc334866110d70b5453e88f690cb177c28b85dd0d7e20fa3e4c5a10f91101e6c58e19049239da187c5df1a5a0c3c12381c118862082187c52d0b0e077c28b85df0196) (q (ReplayFast.packedGroup 6 0x2c3427f8c7088e716ac23982470a5a15bc28591370aee081447848fb86ae448a12dcd031a9d0126024827483a7471c21c825b03a5097636a825c8c5f18bc5db48f995362a6454a8c7f144923d632f8c5c88e716ac30a85ab048e3f1c75a8e2908e632aa034c0bd00d1098e7d9826291e73ec47c7816e91e33f1c47248ef9d5a3ad42098eb091db451420a91e8802f005c8a28ed708223aba468c8d116b5227e70c8eb3042e3552341c683113e185a475c22905a246e237ec22905a21bf2474c77d04a1239e1e083bf01623ed2472ce2919563ad232fd041161a197c8f5825c846f387c7558d8f1cf608dc76148df91ba237a137d03f04dd22ee0f381fb004e22ea471ce1f1da6085c6ac48bb91763d7a470c6d51ee5237e7128cab1d6123767128ee5042e357a35ccfd10d72232a46dc80d213109be32f825d034e09bc36a48d998ba07ec2a88057078d235e4eb8a9707a22a522e5c5cb04412166056885888db0fcc23648d585be04e21e5c3cb1385094612882d488db0d7c23648d38b66422a0a8c15104e5172e14c85ca8ca7194c3048b371746282c21e8b828ca72ce45d28b85087a2832323c273087209d42dc83b51a610cf65ad8a35092a2d4a19ac3350679176e7bf8652866b0cd432384290bb5191e19a86471e5523462468b529197042c22888c78d4e21aa19ecf29067a3cb42058f488f1b1e3459f4063871e018a441caa118362a1a435c6af0d6a051a433c61b04ee041409c436390d60d8a430c5ab0c29215e43a89c9079e291a311c6af0d6a1ae40a341cd839a09da132c26515fe3dc2307cb5713e20f445aa45db88263c8a1b1ca51149e28bc51689c506c6289a0fbc1f702120cb47f8421983fa0a6432e81e7004e07f40fd87ff0532004c00a85da8427084c10c8e508a9307cc18542118b420842116c623058e0ae458742118c1e15242e6821101f6185469c822b1f8e08b4467845d201a202c17b913e845b3c1478a8e710cca38f2108c1f30c1e06fc2a491f9045a084240bcb01168108462a482108c472bf415e8b3682cf059c311422d845a29f2307c5a5022a001c2ce85930c4e15241088549045a07cc08a85cd1a72183c6bf8d8b1b2a19946bc460f8356232c0478866801f06ec007455f8abe416446345698ad229821c1c3830c1e14723dfc4691d3d1e7e22b83b68a93177c2a4474794fa007238dc1cb23f1189e3be880a8a9308940f9854914fa007c70b8e9b1d2e354c7ea852b00d1152640586270a9202721dbca85153229dc54d8a25076e2a3a252c07f094908f6403823c85770b2415d8b0e8e2303841ae459b938a281424a8a0c8abf1d1c4f442f185e2157a108c2110b9a166c74b8e5b199e3a8a2cdc59b1b4117c62f88b2c8b3734ac6cc802f1b0215046d087111b3111be38d867d08de166a3cdca5f21c629aa317c4951761116e3cf851d06ae18ba15fca03057e283c22d8a168b8316fc3f6445da3c22a141638a98879b27c45aa83cd168511668ec85c0857f117c22c8a1083570afc8294107820e0ccc22e813d119a072c84c820f03562ca427686df0e030f5c31a41ab841e041c199818103561be635d8a988c6b275c5428a8d087a2a5a22ec10708ba15da2e9c651062513a636d869109d116361cd8b348ad3275c0478a248abf163433445178532220a22ec5df055d04fe5868634820f041c3df813f14d6297c53785171fd60424085845c8a2f1efc09f8a6f020e297c53589d10abe145c50f455f8f7e04fc537810714be1be44668fcb0e6e299c00c8a648a2f29940a9c45f0932351a09fce0f020e1be446687bf1f96205c09f868d020e054c3df85170d762aa45148a89154a276c4688aac8a2f168409fc1070f7e04fc7f581090216215a09fc1070df223343df8fcb102e041c0a987bf027a03c409f81ab0d7504fe5548a2913b62a24557808f093615a48a0410783e604f428b83050c2a1efc7d3912101fa072409f81071f2e054c8f2820123aa1c047a68d6f1e563c3c7398a99152e157c2e945178f361a340e48f970f7e145c54c8a77057a21823cdc1c90f7e145c54c8a9510e2289454d8a8f036e1e6a468c499178117ee2fd8a94902f3d6439b88568f43152c1e341538aee205c46687bf022a410c2ef81530f6a2344890873082a71e843df815310af448442b41538bae1774296810b0cb21e7c0cd8115000e02742c9815288bb297453382c108ba3a7a40bc577119a14b480b91a90bba403c16e8f79102d23465358a6f14ce274422e857e82a70cac0a947a183921e82467ca99057a29da466c1992071232e4e989da9193152c02e47bf841e007c2a6901683b329ac5368a63143e07645324635995e0d9431a85530565174e2e987be84cb17240598264918f27dc462c08f1475230e298900682c70bbc0b148c187422d2233ac7750c6e19d245fc28b1c45218671b8f0f10c20a3c17c91271bcd22f602d907a917705e402d48a98502385213cc5b904f1103e1f983be802f349400b84211151005e692840f002d22e66f78dfb08223802442c511110922de5988561165d22d65998b2d091a2caa349c693116a28641e78b90916b0f2c1e88a0091670f2c83148b1881a368a243c6830cfa1f720bfc17f02f606c223cc479090d22be13c8d3106b91a4e50d8bb5079a2e4a2dcc0e50b7112c653b8de115310f7e1ef84b1085a) (ReplayFast.packedGroup 6 0x1dcc0798621119e342a0b3c57711e2059c751429782ba047c08a8577041d029e08581c706461c8c053864906e20f4c45988a50472206416584550d4e1abc35a8297194d10161818614823f04d408f41d5944a28fc2b08a3c8357248c3e5415d80e604540ae822f044a15342ae415d80e6047e0658115123602a605481d502ba04ac09a916f0c2a1b0a054c1d502ba047c09a846901520216039806f038e077404280a7101a1e1c8be906d12590216039918703ba01ac1b8808504022bfc285855503561152042c073230e07740e38f83116616e404287328153075408a80730aee04d422b82fb080a02a40db440583aa04d42028907025601bc0358612880b04540ea80730aee04d417d8457080a02a437e440582ba42020eccde51e02106478441ab838e0dc4202415d83aa01cc08a857703aa030c64981d5026a01cc0ae81d9063a461c0d541d987b607620d5c115115a1b9c0d58ea283b3075408a807302ba22b4234811f026a076406280c311b1076608a82fb03b105760ea84690256047c09a8765182e1a9c48386a3018a0e5c0618073022a0f6c49981dd161a05641b8845502ba42ac38f493385f62a3c1cc91ef22d11d961ed81d5023e1a8c0628469018604d403981150eca23660ee8b0d02b20dc40ae88b397323e0a3b2c13508ae0bec37ece0d10c51b4e5ac8b570c53158426341d581960f8c0e381d5022a18a42bb80c70152083c22b81b683ab04543148577025a0adc31481c7018e02a405380cb0792204c22b81150eca0e640a0916923be0754167892522b62a3a0eac8b303a918a60e380c7014e045431488070a1214042b7822f038e031c31480a7100e142408a85010ade0b4436982288c53032c1f1862918d2032a314c1c7018e029405380a911b20b4c16884690dfe204c06583130612181c32e8f8f22521a9c3148bbd0df923667f388ea91072a145128a8f041a2a4a33fc6870cfd07560ea8882833b2c9c5aa8b5916ae06745a148b398aa158446c41b7944a2a5c5468a95036e22ca364cb2f21c62dba109c2130d911b9e65784688d0713fc8f841418c2a045429981410d050bbe04182ef0dce09e2498c4eb08a9184e188886f0a0e146430986c2925f0bec43f492d855a0ac42aa80ce83c30784844880c924f448449344a7894e2a52494c22903ba236a0b1c32109fa16e40b1492794fa1f2a0b1c08302c5198e8ba8fe30486198c23f4925863a1bfc7c687fe9247129c60d88b6894f2dc42b08b6e84c305b4253415d80e645f47fb826109ba1424415415982ba05622e3d083213512365348a6b091a29c2161c533227635cc30b85c7058617d46924921868238642928eb2923f454471345d39b1a36543948d8a89d313a411a85d291fb165c0a3463d91fa18f23e7cee31d1e0a1471144118852104476e425fa0861f3c12f436d86da179234ac9d9144e2a945538695153d24767698e1f042a3a6a48dc39708e524661cb890d8b4a11ca43ec2990405124624889c690eb243476844179db2105c77347b78b4a03420a2c14517cd12061cc838f0901084e1098d71042a350a1e5c3cb00951bde5c18a0b079e2e8a2c8c5910ded026e363809a8f131a943c446d383421eda2c4c5890da51bc60f086f090af001c08a894e810b071c042470fa3521c3a37bc1dd0ded12f624a84bc8e8707843a1414b8a5e052a04dc3cf013507e60fc8cae8f131ac443e40978d4207d4422404b8096025c3c4465b8baa196c1c280d6891f123c52b8a5b091a294a349c9e313be27841e78ad087970f2c24e8692879721d442b83d110ea0f2c42b409787a2025a3f7caf916462e9c8268ba28c5f479444287ee891f18bc24d848f1765236659b8c1b1741200e4888e6a8da7096440346bd8daa188e4018f7289d71a9c3114145806a05121b5c77b06e90d6e0d686bd0e690cfe39a83c10b8a0daa15ac39b08e50346472847301a20e4c1cb839b056a04bc09a84eb06b62d2c369833e912b014c19f42b588e60e5c1c980d111ca15dc1ad82b500b21fde5a588e722b6235a15ac8e501a216ac46c857705aa115c15a846702de0a8444a42b588e60e4c2d5830d11ca0e5c29a80d111b20b541ad81210b32001c3728b4b11ce23a43fb826d0569236612685ab08e60e6c1cb839301a22394003853521062ca427782d5061a23645a5835a91b3239c39a8d2107e5194e57f8f7111b1034647284730a6a03441c9839707360d4416882290aba142c0c4800d04ee05ba068c2d111ca11cc10f8393072e0e6c2d58913049a2c3412381890012003448c8b4d169601640b7830d04ee179c7a9824f01a2182c32949199ba23b54768842d0ca5244e10f821d05a20f0c475891291cf0f0c62e88e6922f21641f98734922b312c0c14913877e0f0402b8ef081a33ba47418e291d823b2c29280d0922337141478e08921f353c6c180bd1cf524366af80bd1b25106e76c8dd708363b9a472d1d708e519de071867688e711cc61a88e491d323a416a490b82fa24260bc8050920b138c37247778a82148c3bb490390b20f12472c473026a2392480c4191d5523fe7558bdb1c3d23f618f827289f3458c27c88f196ae23c45474815804a216440a486b8d4e21ac87748e588e616ac12381290c2a3f1c8b188e51dd22d5c478c56116b121ee8dc865fa082197a057c87b015e02cc1b3465f8cbe))) (q (q (ReplayFast.packedGroup 6 0xf245058ba7166e2e8c2f481b91ad21d9c21e85af0b661f845c18af90b9e3dc4059873b11e204dc8da41c7822e0cb20dbc22f020d06b6345881a8353190c4f4419d8026002c03ac01700e905fe11082a50871039e7f68fef01ce04ea0b4c06d1f95059e5b18457105d05860198f5482bb077c3f1824304821b54218415993f6023c51f40a78b9209340ac8e0722860bfc005801b01fe09340ac868d014e1724238816e814f09343d9815903be029c3aa815d0b0e077c8a18807002621ac1e3415d815e3dc20acc58708d6338a0a0cacb13ba0f44564413996860f3c4f840ed801a005403a40eb8b4611ca06fce931aa2085c70a40cd96ae2c9c5a1843d13e1031e6bc8d29042e3652062cb8b0282369a061c33b0dd5030627f85030fc902de29a8472814f1a2434088fc814b0a8c17781b08147458c26f9168810b0f7c26f903c80e72b3c55a818d157101be2ea83a680c30b6c1788220802f04540308017010a01cc051806f025204ac0ac8c9501821854805911c814701cc00b831f06420214893831d00de04a4319407380e601ba042c0170352071c042813900e6473409d408580c2005c0d1885b00de04d40398457035206b418e808505b21afc10386a3096e0f243cd408580c20c1c037813500e6018402c801708ae0c7c190831d0d7e081c1e4856a80df204c00b406b82f2037a00bc115002e15dc039801700c204545ff80a3014a01ac5c7880880d7018403986ff010a032a00bc017014e01cc030806b022e0604063851480d7029c03581c700c201bc00b80b710be35cc36140b78a323f24361401780c2029c00b8129146e216c1cd8061014e04a400b8a3710b601bc09a8073022a02dc6b9819c802f029c08e8129026a01cc037806b00c2030c062843102fe055c40880eb0a0e0d4400b83a507be219200bc061060e0c1480580170d09029e06580cd00c2029c07d80fd11b6077485640cd80c2029c07d80fd1251031e0ee892e814f018437f80858732216a030c061022a05740634061838e029c7de80c701da0214030918f0d8502160638073022a03b40378085022e10ec07f80cd01c645f417d8167119e0ccc88e8e9e80c3031c0768073010a071c09d810922fa042c08281a7022a029c030823516c605842da861517861e9c3478cfb0ae222e20b0ca8f05762a3c57788f11c962c12066c2ad0c564252030c6c3010a071c09d81090cae042c0398061014e045430a87a70f4605845b188ab019a379a0b3c65702ce3a7c74e8409081a3a846b98ea481db031c039811502d204a4037808501da06748c782c2833b03b48ea916282d3031c0ec80b682c32a3c5938aef11e22d5410d8b04818f032c053c115014e031c0aec0730aed05663418fa0814f02140538c95018e01cc0ac80c107c644720acc0c700e6473405340c79026029e08a80c700e615dc06380c300de029c04281c702b2042c0ae4159818e030c03780a7010a071c0ac810902bb0c5409d4159818e030c03781c7062a029c06383c9010a071c09d80730d86185448386830c2a35cc63586871f6e0bec493414199ca22c2063c0a7010a383a053c397014e04542bb80c7023a031405b80a70282021408a82cf1dfe04a48cf84f882830adc184815902c21ea444140c7822a029c2bb80c6823f2c9c1c88b5481db2b143698a8e819b03dc0ea40c7814e071c60e86ff07ee031c1f181c7059e24948ad8115223a06da063c3e3183a071c37f83f7022a021405b80a7018e028c26e82b7079203348a1814107321cc4211819d223902a65aa87490151033e0d58ee081530e4459340a78152071c0398723010a370437f85c7235a029c8c840cd90f221ca054c0b705a60c4c34480a8816f045423940a985a60c4c184865d010a370403981c7022a1bfc60e84dd0fe208a46448a9d10ce08f430340a7900208a2042c0a7038e3ef435f80a9014e071c0668d2d019604ac037811f02ba115c08a857701da021426781cf20a2033c0f081150aee032c05b917d02ce472474b8ea31b96362472d852307aa075445b842f02d219140f440cf838e0d4417d84ff019d021608a815d0aee029c0658d2d023e11a404282fa81db04540ae8577014e047c48e40a9814e071c6968a3707ee057443f829701da02a405381c7019a028c065806f1a5a047c0ae845709aa0b2c1b881cf20a20edc0f0c1e112590dc66968115016e11a426d83710d6a30b2165c297014e071c06680cb0256057485c8c3108862a3c3418fb0852f029c06581d980de4752076c15d10fe02a40ae80a7019604ac08f8297059634b407681cf08ce0f4c0e3892d080611740ec43d38152057408f80a7019604ac14b82cb01da41440e7879e81db029c05484d5022a057406581c7019a04ac07680a31a5a047c23480850dce0dc41fd912903b21a9c34b8a7c86e316ac68b42cb822a15dc12388f11e3e2f6c7224297a31e17b2076c577217230c42218dd11da613fc76688f106a22402053c11502ba15dc1e4811f0152071c1ed83e308d2042c05383210dce04fc7c18c8103ba22cc07687f31032083c2d588f8814f02a40ae811f07b60f8c23480a7022a15dc14b806b00de030c8be82fb152a2a645468a25152e2a3c43f8a77097e1dcc07985b110de18843e087cd15021dac8c2892b15360c0c542429782ba115c08a8297152a2a645128a8f14ee) (ReplayFast.packedGroup 6 0x1b840e085a503e6079c001847503920c740e980df04be0a1c090812d00e6044c3c9425f822a1b847ae90a122b6070412f85fd15fe001c899859d07170e2c5b1409b8366026c3638a61151a3eac4368a9507de2a4a1eac6cd0d8e2de21e9c4131a650f3e6a283cf1b86105472643cf882610b46dd43c1a35242f432e82dd0ab906ae0d58ea2876f111405743a59daa387c1c1c28b1d350dc68d2822e86d33d4c28e81f504ed08f62c3824d0f6608f21adc54b004e405a1abc451089e154c1b4431f837e217a129ce1f113237420d6c0f90b8a420c39a41a5834a1b3c3688b2c834b2dc436b8b3083472cb41e88b2e81f3068c2e28735034e06640d083bf06be19ec1ad81a501f20c5c01e84690275069634185c5077e0d7c0d1813502522d8c2e141a389fe17141df85570e6a19ec1a881a3121a066483980ad0342152c1ad850b09fe184428786c3053a089c07641a38b8a1cd40cc850909fe068c1ee8f770db616b20d1c50b09fe04d409586170d8503e62ab854b044d0016018834b0ef21c540a2800501f1054613e8e9480933e3c0248b9702a1051e1138299215d03667748d971d8238a46b1866101b103be398891f0c6e1f22013c08701de051c01381e71059051e2eb85dd06e21aac08a8007010e17742eb856d028e03bc0d6852d03021a440d284690976189430140ef828e0e6c1e086ab028e0e542eb85df0bba045400381a30e6a0d6c0d081a701de21620d1c1a3034b3d5c0a385a521261db20d1c5a50bbe04540d186a30cf232320d1c5dd0bae1aac1938382828f021c0d18013022a001c2ef801b0016175c40a8fe70d560e942ee81a506563ebc1d281a50b2614b42eb85dd010e0454003814708d106962d085a5063e0c7418541a383460e942b6852d0bae177c2ee8087022a001c2c985a10d5611a41ab825300120d847b4839d1a2e162c0d2438385b605ba0d1c5930b4a0e942b6852d0bbe021c08a800708d20e0c0d1800906c23da414f427b834206640c142538b4a068e1db8115000e15b429683a50bae17740438469210e06fc40483570306094c0d1827b06150f060388042876f0454003856d0a5a0e942eb85dd010e11a4843835704a620f20d2c3f9034a120a1d2c5df0bba41da1c4cf830e8632ba1b8c2db0d550d8e68887a10add0cee8dc885080e701cc566420789a604a4103432392060a7a081c1030ac62b9a190c51d05b307d431342cb8a5a47942b74233802e001c14e8822833702bc8a64167877e16241e041138b0e129412140c58d4e0a9431e40878b4a021c062819b0bbe17742eb852d022a001c35585930656059c46381130899059e2eb85dd03360314355832705b6059c3e74087818a15b40cd85df0bba175c2968115000e161428e832b04663f8c42e80870ff2051c057914d072a198c1c442338a5a03140cd85d70bba0454003856d0b0a147419583270726177c1ca83350466232c17842338e622b12062c5a50189043e0cc81a7027503162ef8115021e0abc076819b0b260bbc2d082cb0bba175c2968007201e312478b882707163fb4178810101da192c003823305b240f406281290a1a15a216cc9f116b62d5451a81bb09361562119c6af0c3206fc14e903d158a2bcc398410f989202742a681150596177c77b819b05de1abc2ee85d704663e4416c810f05e10b662bf82d885e30abc5b14233813a153408a85930bbe16840cd85dd0bae19a46638aa308f620a418884af066a2c5c56289f115de08cc48742cb8bbe163416542ef8bba20fa165c1152316177c165857f0a5a403c16cd15913ad0b2e08a852d000e164c77b88fb16c5066e2ef85dd03363ddc64a85a50d4621e2089c54b08b2044c22d42c38d060da210fc21f11850aee2bb900f04210a5e34691ee84cb005c5b241bd802e27ea06cc525042e06f406c425f8a12161c12f41d985d21f420b0c8ef0822105a019c0332362058209bc137071e005c2ce81d9052e1f1c1f485330a0614040598265059e07240e6426582de07240598323059e0b4c08c8265107606c20f4c69514c903160628512826f14d400b81d9026e1674299852d03d20a5c16782d322c60e643e3836311e2223a0f4c01703b204dc299852d0a0613fc0f48129059e0b4c0fe861b22b60ab62b4907483d3169c18941d9826e005c2ce85330a5a0f242d38399071e07a40ec42a3807a04ea0ecc6bb03b10a5e2d38137062507a62d3813706660c4a0ecc3110baa123c0ec81e9139a296452d84f114ad07a60f48a17143a2fdc50941e98366023c56f8ae517c22ba20eccd9f1b620a2c6be41c79fda0cd209bc0170a66140c09b8399038e07a40ec831d03860bdc13c821b825205ba0f4c1a1033204a40c141c7838e07662ce8535026e0e3c2d383990a6607640f0c05907d107661eb830b0baa0adc1e48423023f047c4688b54839f079c0138cff0631071e2ce8399038e0de41f4838f1ee202cc0e790fb063a197c1748736839f0de488a83e8838f071c2ce852d079208a4182915b152e29cc5308a9b05ee413454041c78b3a04dc1c787c707d20b4c7cb8652826f14cc2968399026e14d435d842315b104de299852d0b3a14d41e48137060a0e6417b81c70d76108c3f741c7826e0e640e785070412070c18e8909038d073e29681b6826f169c2ce85350a6614b428384ff07320e3c0db86bb0846)) (q (ReplayFast.packedGroup 6 0x22ba17dc2070ea90b7610383ea81bb081c06e405d840e017216dc2071035049e10381268263081c09842d7840e2092152c2070fe10a7610387c4852b081c3ff4279840e1642137c2070e6d016e103805a8297081c0a541eb840e07aa131c20708810966103843684a7081c21a4251840e0ff2127c20707550926103835c846f081c1a94231840e0caa110c207064d086e10383188417081c18b41db840e0c520e8c2070fa5048e1038122836b081c16e41b1840e0b6a0bfc20705390146103805082d7081c14a414f840e08c2089c207044103a610381b081ab0f4487140d38dbe0f84254907681571a7428e40a58666336c3c081d120e60f5c26684b319b64144371868d01a6044c35a86b10b4e029406a408f811e2b2a052c20706060be4074800b003622bc13980ab0542029413740e985f203a4167827281d3081c7b68161002a16e407480e5016a0a6c0029087151d044e10382f90dc6044c340817e82271a340e884cd01ab04b40b740d383a20e5c839408f811e28f204cc03d087501f63708112809b081c0df86f48073197c3c8403789fa094a002c04d000a3a04734820522b600dc759803f04ca0e5c75f916700fa0e4c76440378072221c1a0915b05f604d48af831b084a00147138037069a1de4383804d1d0204a42c1891f20ba0ea201cd15b05f60c6c0028e2702521a441478ee900631d444184005800a456c10582fb063601342c1816b108e24840a7812f0252221c0b681b501aa00e41248e2101a63854300891514690016105915b05f604d48af831b009a160c0b58847124200c41a687750f62053c002824704923824348821b0a82118c0ed84330b9a0e648f28395236a1d3a002c20b040a456c00b82fb026a457c18d804d0b0605ac423892100620d343ba87b10ede1ce40a7800502ca1a4410d8465099e093c04c828f1c1215040ed85cd08e60e6411b8312849f1a441fd85cd0006076c61184f505ae3f5a10dd15b040a0bec09a915f04161a4400b80070c6e0264299833717be23a400183fa8417160c18d839b110e05b48ad803f040a0994026814f00f200c41cb916707261d3c124820b2346397c8138e6082d70c6c8ad82fb026a457c21384250132463c423414f9cae082c70940999c52224c774404d840e01348ad82fb013205ac66f404d849a081c17d915b013201348738240809b05ac026800302e501360b5821b0b060c6c018824f040a456c17d813522be047409482d504a20a4c64b916b0d6a098c0a787ed007e211c4908425069a1dbc397804d1061053e8ad820502d6086c17d82510d6a1cec16a8c970d4e00342c1831b22b60bec09a915f025e04a400b80070c2a1a3c443831f09da05b4210814e8437081c8ad82fb025e17dc171827504f20a9412c867f0c2905ae102915b05f604d48af811d0252005c076821b018a135c22880af23be200c1058e291c36388431b816a8437456c10d82fa8637456c17d8129110237620dac16d0009059e8dc8f7d1ffd05268a6885d02cd04e6019854517b61c9c249836a80030f248b78b5b03960f2400090bf09522d4c18d813903960f2400090bf0912005c19e81b506ca1b2c0a4436582722c9a0a4c14910862b1219ec5a5000106d64f581b51f110c6e02c8a348273000c000c01707920c6c1f3800116ae0d9409c431b80b228d41e4916f16b60c6c5c08b268637000419e8b5707720c6a19ec7630fd21da43af83c9002e052424a847706de0f0c37b86c5225d0c6e00b813880030eb41e4916f00b2005c5ad8aef146a2d5c18d85b3036604e41f7833d16a619340008f89164d00061e48b590d8a00041f38b510c3e1c943fe8fe0875b005c4f84365815e1d2a12ac8ad03aa023c2b4836502b108de1cd839523ca156c2048d8f1c3e08dc2b4821722ce356483f8257075a09541534409872a0fe40a088d711ce05642c142378a3608dc5158acf0e322b221fdc47323dd0fe600b8b4a87ef01b4038854e87bb3b4c29f8eb8840f0f7410383f71945081e8d0820687ef30dc3828ca887c7005c1f443df80da01c40124207840e0f7660983dd0e56328c1478c3687bb31cc1418c36840f081c3518c37195631ea1edc52321f10d962b089f8863b166c4e7849314290c3e4738b4a85fb1a9423c41f38b5607ca062c6b50189097e3598788816f167c05b42538402142c0ee84ff0c4607ea0f9c4ad0cb5076632486bc83a7122c3c641778db211ba090c533090d044e01385e480e73bfc0b7406f96c61f3a001d0a11eba07cc18e80031892021c1778fc9025a17fc0b7400380e601bc0f990a10dc23d7418e81150b42000c40d812901da18f40b7407380de42843708f5d063a04542d0881b15322a6c258860905ee0bd42b48d9680df175c03785bd0bb216ec0f990a1022a17342d280731eae1f1c88484670c8204b41cd8365005615a42e940738b4a01bc7ae90a1038216f42ec85bf0d6216840f981c90b9a01cc7318ed31c3e044c3328eaa82270e4c1cd81771da2123428d823d08e204641294073822a17ea037cf5d214207042de85d90b761ad40f980030c82457c157830e800742843708f5d03920c748ad81c100061a04182821903b20bf2001c6e11eba42848ad81c9063a000c0fe87ff10ee169417640038dc23d74850915b038217942fe800305ee0e641c7806f11b9000e7ae90a122b6) (ReplayFast.packedGroup 6 0x7820dac5970d1205e40be8681064e207415240eb807200ac25c830701d601cc07d80fd0b821b540f883ab034f009c11740eb807200ac075817901f603f436a812305ae08ba075c4b900ff00e40158073837e060c31881a107523ff201cc03900560b4403940398072075a026c0fd009900e68eb80390b4212e400b80eb000e016417f807f036a0e7428d8081034e2d2a0dac5a1002e001c02c81b48073168425c801701d600ac102800700b200e40dac70309f6069a01cc1410071069e058880880733aac76a8ed1085223fa015c3070056069c01c8017000e01642d082ff0d1203ec07e88590e06001c36a885906061a4c06d41a78056075c183802b037e03f41288107067a0eaa01cc307005606d40bc803905fe00ac0da830700fe23dc07d81a680ff01fc06b41a785fe069c015868906361a040bc817d036a0c1407e86d50632403453e4039824600e20d3c1b500560c1417f817d02f2069c0748109224e1d1a0d3c02b02f205f435886a90d6a06d41838305034e162414988f7056629f20dac3070056005c003830500b206d435a86a90d620bfc0be817904ce069c2c4829301f603f4096885904ba1cc42f7800505aa1eb4890429385360c62133c02b03af05f403541b5860a0b5417d80c3802e001c40e4039824e041a015c02b0d121a040da8fe900561a04177402b805601cc17f8307037e042419580d680570d5c039826705fe01643e4891f0f2600ac14688f7026a1cc489080390f5900ae13387930f920a4c17f802b02de0d3c14789111eda35e47098d3b03ae15047108079008e030c89a435780e600141a7c16f05421b0a039c691037e01cc0c1420180b60802133c34f060e01641338ad6869f0bfc1a78f6d02dd0d3e25c835284cf0c141838abf060e45043b0875302de0bfc55d82671eda3e542648ad4869b16845a542c382120132148c8ed114e4512142cf131c720a14776424391ee247c31c866122050716148855f20b22ccc4f48b7d001e1f0c0c790ea83232dcc4fb8a3b165a2b243658869031e210a0c5c18b16e628ec24e8b54831722244108b5a82e30d5c1b3416d879a047a0a5c63f042a3f7a03bc3fd032205c43a08bf1038a01dc26084bf031633d460f816d085612843de87751792052c67b418b83221d045f8807717ea1e2c3de818b029607145f883eb0a4605c468e8243185d062e5f88bf50ef61dbc0b881c503160b0c617852317c90b0e3a0814b00ed062e0c88741038a01dc215818b1a3a052e346814a831707142918cd682e301dc0f2818b02e201dc0c88ce108fe17cc89b419187321d020b8c79700ee131426084c3039606440b88b8708ce133430a417180ee072c0b885f51fde119c255861482e3062c0c880f109520164670847f02e21abc2338fd083230f5c3a0418b8e820d3c1eb82c282e301dc302869f098a06440c5869909862dec521817117190b0e1a7834d00ee1314261835905862e6c5a2435980b23d7a1a7c38706fa1e5a1a6c38d0e8107962fa8fc8838b0d341ac8c1917e207140f2834f19a507960f284c509820dcc1eb84a9168d0dce0e284bf06b20d3460c8a3b01ee2d520e2c51f03ca0d3426284c106ea07140c1815706e50dd61a684c1097e34045b3437387ae2d1a1acc39703cb0d345f887210eae07941cd8717069f05b426284c1097e28cc51d83ef147107960b28bf10eae147c38b834f0f721dec0f2434f80ee130425f84a3094219ac20a85370ddd0d3663e91a100ed0a1e291834c83cb0e4c5fa86f280ef102463e8077194a149c5fd407780ee10241fe83b9194a2ff43798cc5183e07941cc8cf483cb056c214876f0dd2079466e835917a604a409583e683cb0fec622842902b61dbc3ce83f119da1de4396866b006a1bcc143813719e20d3c67b85df0a9615cc671820503ca31ba143d1970886142c385888480ef10241fe83b9194a130425f841100ee0a1c662842f08250d3e26184bf07a50a1e65283b907fa102403b83ad0a421044206841b075a148403b840d082e1042121c4c1097e2eea03bc4c509822fe45fe834f0ede1dec1bd837506e62fb403b857b04860b8c1438bf2875b1044210841917f22ff4607852d0bbe0e641a78c0d0ede1dd43bd87bd06f60eb45f6866b19c5106621084c1097e1064662841387320d3c67a84130ee91086217841b885a0e646694419882e149c1f54417898212fc1cc8bf50f5e334a209c16d0f55104637d86f30e42149c206c42f07d510261fe8ca5072e14d437d86f308120e6c38b4409898212fc5fa878b0f7a46443ab842d17750ff61c7874087f7130425f815b08521eea1f5cbf50f0a2f1a1f3c4c3097e149c01a834d0ede1dd43bd87b117ea32e4678863b08c10f4e33a87d6877332943a08c3912320a2c63c43ad898212fc24f4359898a130c1ac436386c61c0a1b7c017000e1b5411c836e8757005c00380fd022e01321d4c017000e01c4036804c86df1f8c07442a3821606fc02682a30cb10a7602d829c86d7453c5d0435388360d4c6e984131bb50d961cb916e86bb35ac6ed83d31a690d4e20d8415085a3b72103c2070e1908ce10382328683081c32a433d840e242a195c20709490bbe10382ee80d7081c0354061840e0182193c2070b950c7e10386468637081c3884177840e05da18cc2070a2d0c5e10388bc862b081c4644303840e)))) (q (q (q (ReplayFast.packedGroup 6 0x2164065425f84be05e407e802701f601640df8017000e0fa442c80e90fc60934835425f804e0b5a0f8c00700c60c8a012c02503e21fb20f2c5df05ad05fe281817e814302840f241b78a1e06da10fc91311cd0856168826883ef23ac11741e585a20c820eec45705e1029e1d780a6839f39545b741b789fe11b20dac1dd03ed044e31e82ab0225069e140828d1b69063e6ed8e9504fe07b20c2c12b026a467c361417f8a2217dc420414da2063622007c00f16fa063c0a687c282e706fc0e7416791ce00120a8c30b00560c220a5c6150295032e1f48b4b007501060b9802d807a01040168167005a14b401e81a70fcd00b6020803d048e0544107822f0b4a16ac016839911be005c01e822f041e032c07e887081970ccc380402d807a00b406588d7066611720a8c20f1145007600e8151115238a20b9c041121905ae46b90dd0bf5059e29682ba82973f1c44e4125834205fc087402f805e2e746a080291af503d61bf83c681b717d41ff40c996e602e459940c585fe0a12019c02b02ca43d43ad839320de040c7728d931c4a3a8476382150a4a00ca049cc5d0aa20f12046c017028101de1cb803a809f01540274067821606d4229403b805a374470f8899050e0d0c016d1d7018a3b4475580671c3e00b40788c6d0ee21bb43ba87db007602347698ecf1916032476a80930c6e14ec29e880f09e619bc336807681930314064868d00d5032629980671c3e3aac01680f1011a2f6c1238c6d0ee21bb401d8ed30a4a3b3c74d81b7024a18fc0a5827d03ca00f473184f30a720f7474681dd0b9a03842fb8173068e059a062ce1f018a3a6c145827d1daa032474640c59c3e00b4769808d01e23aac0338c6d0ee21bb45ed8247018a398c76781291ab235cc76a80db0a86038464386910b9a2212062ceab0076149407885410aca024c2e6826b1da9023647181291239019e0788ecf00ce3aac660841d08163b4418d8ecc80cf03c476791a11daa107c1cd8ed0805b03c476782831d9a00b4205831c808f14bc34182d8805b011c70f802d1d560a0c7668c6d0ede1e7429780f11d9e023474680f50619011e70f8ed50706036c01680e104be03140b5402d85063b3470f80f11d9e021c8d08ed523163564016828b1d36087c7318fa5008e0c3c75c806703090c3e2a58302861b0c3475c428381e214b4043830f23220a0a187ce9b1c3e07960f2830e863b46b4755431b87da4622187c28b1da905ae0b5828388e60b5a078c0f11c3e0a0c44840f181e23744141c12d061d03c60788e1f1ba20a0c8898e8c861f3a6c70f827d05163a34143d1131da9024e3028eab1d9e3304143863701250236346808c861b152c16c423da2d23fec0b041d980c60f12092c56721ee0a1a06cc18b13e22d545938bc116ad01ae09681d9010e17345948129002e0adc001830f05a20c347e3861501f603f41688017000e04b40928119025205e4035822900b61b5442c833b06ce08f406c430d863621d41d3830d1e620d5218dc9fd138227dc4f489fb0c120ce2187c1d9000604b416a808716520c3c00282a1025244cc00b800702322d8c4298361012a41041968f30861f2a6c54a801713ae0adc54c869b151d076647281d8860f001418788e283b3005c8f78885025a2ca48eb839d0b0a17ac0ec842316ae2d544f883d101b5076609491d101c20b8c6438fc70f922a420b3c91703b2059a181c52d05b10bfe15b815118410926124855c85df142428082d885db18c47f842498e7a15da0b8c3b302e1044e08982e704910546145815085d714b411741438b360c7424e84908207040c0a18ad685b315d4013856e856b14c47ec90710add0ace2a383be853b153c415429b8622313c33383851c150a567b78c9c8527005c0034289802e2772134c017000e13fc28482d884cf0b34360425d85c607b2022c04507420fd43bf423f82aa09ba10cc1810ed907f60fe8aff047e222a0fec1fd00560862129c5ff1dfe0a7211fc65305f208fc82081fd83fa0a541768876847f163c41d82eb053908de0fe8004805f00d4017803b1a4d089615a910883eb32bc0fa838883bf10bc759419f832a067a055c403195e3e3a04dca971536275c5128569013501d636d90a4801701d42c391430106201c09381df0156161c11f865d0015077e2ef822480eb02ac11b400ba286002c00d80130b0e08fc0ef8137036e01d4113814706d2210211bc68d0d8508962968587100e217400b83c10db60d8a055c6890b0e201c8a18083049e04dc0558207029e35d411f865d002621f41288225046d02ae2c3823f0cba450c0418013100e077c127813705f211c434480ab11d109468a180830b0e201c1138207045104e6295807b02710896013822883ff22340fd41e1802e235a0dac017000e042c32c8fd1027601540808834809f013c1e3417d9f8e2c1458b82691d29057609586c282370a2444d4117839613f2086c5271b7d03ae890886281570a640ff407f8232045c08d810680571a34015407780ee15e2032c12d00c9012e0df832b02b900ae18384b9005601fa01cc6f1021900ae00b80eb007200ac003804b05fe42f4344817902fa1a040da8227045e0a9402d8299007a030c12985a720d602aa0dac5a105ad012e07580170b4200e4015800700b207840da8225044e04ac8c5842300960e920f0c0170b42) (ReplayFast.packedGroup 6 0x17406e908308ae005c00181bf0b4a168404d803b01fe016415b80e709120e5425780c91f8a1adc026c5f11f121e3c02640e780ba06fc0c140dd802e000c02e81bf0b4a168404d803b01ba016415b81d101d2093c07381050c62021c2fd839b095e05b444f91330802228207fc5a5037e017400185a10136000c02e80dd0b4a0d6c081875b0b2616840df80ff013a07ac07380b3100e1f5416a41038b3a164c2d080591f9e05540ab882b08ae23d40028a8515362a543c78a9281ff00ec1ad80dd00b2017400b850b0aae00142fd81b701fe11a47e740ff8a16155c1ad80dd00b2005c01d80050bf606dc0df805d01ce11a484140e796ba03a41ca863081370e6404d40dd80060174049810305a205bc7c781bf0b42169406e804306163bfc171859d0b2601640df8027002e001c0c1839505be235423489310cbe07da06ec39b01371ab40c140938b42018e001806280db000c04540679ebe076c07f80e302e101762d0805c80c71694189405d8b4a000c00f831280af07ec02b809280a31364159402180060082027cc8900730c3c20740218042005c01c86dd0b561f1c16982cf03921e0414b80cb03fa001488a8a990242002c0778a60807300e4180888523ca00848f782d30aee007c16781c30f8e032c0168399009724540b74039804200e4486839b0726246400b87c701960ad400b82d3059e01ac0d6802c8073008400b87c723ca051416982cf019600b41c78653000a026a016c121111a08da010cfd3009600b401083d90b7a01f2010c1c91f461a9c016805101ce012c010806d1a3616b42c2804f1072338c8208885060634f43e380710072018c06e91b518c2074201cc10f015a00e4857402d81ce012c3e3802d020e005c00181c9000e03b40808fa30d4e1aa4033805d024a0762016c0e700961f1c2d2834503923e8c35386a900ce01740ec81a1119a043c016820a80bb46d47e5805c8297317457f90fb03f23df2031c3f300c6212a073c0e70a160bd45df86c323a20072073c00323c9031600b80ca8097005c3e3804a80db008429981370a5a167400b87c702d50086126814b071e0144073802100da089c0298d3d060216ac3e38fe50eba0b7c3528713090a18541d380990189052e02880e7004201b411380531a7a0bd418085ab0b4a091c3e3839d02960e047f281c90eba1f8c35380dd0c2a1c4c0d7809900720cd40be414b840a0fe40a540e780a216a41a8406d80a2462c2d485a5191201441878b8f024e0bd418085990b561f1c0108fe50392028447d86a504ea01b403881730036037407381a109060e9c0624173832602aa028c2eb210e1b841b8402180a20084001826b0d8501462d28021073208d41ca8017033e043c0e481d100a20cfc065416b80761aec8a44145810e0b2a010c399046a0e540108145046a005c09482d3000615dc1838120828b1a440c084bb000607241888885172e038c07381931f4d00861ca85ab121a00b418084bb1ebe03fc7f2802101c60bf2093c02721d9048e00f8192824305ac01d4119803e0822007c49b001d045e28085110b0a103a081c5a10c2903f60bb82da806300c4023c473052d00c6023868d234200c207dc0e1003e03fa075c533024216b2055c1ed031e0a2c0d3407f9f96233408b406fa2d23ec42bb807f00de376c07b81d502de12bc855406f8c1618345bc816f22d201bc7d8407f9dd2077c6ec406f895a42aa032c0591659016e00d8676809b06e44fb40379b2e3a0c03c87c9028900ce00286f8803f00cc18080330b4a03ec07e8059002e09a407e91d5003e0134019818101f601640df801700de00dc1b7823904ae055c0f84037803e01940df817900b600da037c01f00ca06fc0bc84fd1175007e01985a5002e06fc03280fd02f2082c01980fb00b247542398269003e09bc46b80ea8097000c065403380ca01fc07d80fd00b206fc00b8007030205e40748859005601bc01982b7025a01ac09b83970b5a0e3c00182dd0616108c2ea816c8067019407d80fd00fe06fc0bc80e9002e001c42c80590196012c03280fb01fa01fc0df817901d21b540158017000e21640c080591066152430a80ab1176016c18b87d910120c6404083850bc20e74081803b00661f2448f863915320dac0f182c503a63892055c04b00ca03ec015883300de060402c8017000e046405585db020629f42ce862682073a8447b81028233185400e406f80b2019407d80fd00fe06fc0bc80e9002e001c42c85930195012e032807f01f603f42c3804a80cb03ec07e806503ae1b540bc811902520b44096812700b206fc015822903ee18540b9850b15ee219c0374065824e03ec07e80650daa06040bc8259045d01968eb80fb01fa06fc03281790466060412f90a100b2071c091834109f606220e3c25f05ee060403283050c2a049c07d81bf19fe1964115912702d2142c0e3817c81ab2ccc4fe8b7301aa2dda032c12700c905a610d8169040509f640b82b9058e2c42026d0fb0216013212fc25f024e08ba026c0fb01fa005c003805f161a2164026425f8256016400b802b00da001c1d580fb01fa216412f813f0f222d8c74f8615117e3b8a12fc6151f8e195c7524127824e005c00380fb01fa216402c80271696097c01d412784be05e401380fb01fa053c0df81270466074418a8059002e1e540654269800e)) (q (ReplayFast.packedGroup 6 0x21744038b5c802700bc005802d00260454003801507bd00c6049800a805f03a4005c031072600bc023802d024e002c11440478062463c0174031808e00ba005c00b0062005c10f80ca805f002c01d8051002e00c401780d102822d2c016820500d60e54025911510ba101c3e4847d00d2088c094891f10061e4c8b48bc9199a150414787790eea0f6c6bc8e131a9a389438387bd0c12098403c83d1012101a60168017005e034402582d70451012e03580510a5200b4102821d00960b8405f806920e9012e0188017005e03442c2815116960b8c17282e709960a84820804b018216b43448133054901ae00b803100a22d2c01780d100160f0c037821f00d501be2c38ce7073a08640b7406b80de13fc035406f8062005c5a5800b000e00b4035804f01f208a2035c051002e00c401780d1028200b410282d1060608a409481350e8a200c47991df01de1dda028c031002e2d2c01780d10016001c01685350726014403581a101620544037804f06a208a2037c3c300de103c2ab870905e501be7a9875880d700c400b8b4b000e14d4005802f01a20e4c39a83f30bce17142c0805107360e7c0a091910f9205bc3c98897059a0a3c7098e211c4a340c7b5809e80a3005c01780d1001600c45a583930786161c174880719ce053c0b7404b872a0cd4307400b805a0b4c0058135005a002c018801707d2087488a822312320a5c1cf838f072e0e641e482510446081415b804b10f203bc5988b7511a62bd2025ceaf1b223b1476f8e230e6204e2005c91903ca00bc00540298cc6057c240400b80620e5c48c82970732002c442838f07920adc0a885d5047a047a005c031002e24641f48297073e0e3c1cb839900963dc4344800b005236546c58d2900a21dbc3fa402980d63a047748ec91ac23acc68180290a4e2baa035c0510ede01ac3fa8ea91cee3a9c03d857d052901ae6b18d5f02b63552028c6e90ef6014464e825b1aad014675b8d031cf1012e01682290062005c1f483b30b2e246414b802f071e0e5c1cc83c9000e0adc02f802b009641040f98051025a093c021829c80a3108c054404b83ee00b2018c01700622184025868d0061012e8f7803180620d941cd839722121edc02c9109062500c601682d3006245bc01884b3009645a41eb80cc809704b403a403188e620da017c2d3005b012c01681cb005e12cc8398365099a17441c78467025a01bc33e80db00620a44478404b80a21854025405180a200b40178bd900b201ac1cb83130f8e04b4037c0a311e2477a035c051005e2214016806f007601ac000406f80a200b4017805907360c4c3e3812d01e201bc000406ba0ee2ca403586a508ce45a41a9839307fd014601791ee809700bc016801701a211cc1cb8224805f00b41f085a50dbe326c073402d805a00bc48c803a805f012c045802d002e00ec065838f0ca60aa404a80b30b9200bc09b82fb0c5d00be025802d0076005c045838f019602547b890fb0866194c8208587000e172407582a1072e0e640288185087e00bc0b080c7113e237406f8475021a1dbc3ce91951c42356c10b8eda818f115c04580170196012c016803b071e194c04a90410b9202cc15b82a70f95025604580170196012c016803b071e194c028809508ae031c54b8a9513ae2eac53940c788ae0adc16788731246131a04ac02d0076005c04580510096032c1c786530542079c15b8021012a069406380cf0b6e073c15f8e2717ae158457a40c7a2421f2a025c08b00a2005c063839907d2246488a8005152e012c54c80d50e1e298414b80ee81ab03fc54a89d714e615a40c3404b80a2001401682b708ae1f2c1988051002e022c0638919000a0fa488a839707320cbc14b812d059e0354442804b22d20a6c0f440d580560be418f82ac818f00b401d408b80061694016801701ce04a4097803b0b420adc04d80dc80a300b42bb85df007500b6016805101160e542d0801701ce000c003812f01da040418986ad04c502e60d6809c816f17e4583408b805a02dc02883c9002e0adc66580c70bf60014399808b20661b842f880e7026a225408e8453073a12240ee8ebb1d8a02e4460408b805a000c06a8051011600b206ac0c7002e02dc2fd8051005a035400283c9002e0e7444a80e681ab05ec016805101aa03262d082070191035600b81991eb6082c07340c7879202dc01685a1002e0adc473800515322a3c54d8a950d36275a016c0b70792005c5a588d702ce005c46b805102822d2c05b8393020604d408284ff018e2d2c1e482cf0059031e02880b7002e235c1c98103026a227c063839511ba2d2c0a081050a6611d40ad87790e0e0df42d383a702ca22d40178457056e035442687630e7e048469d824b00f213da090c01700a205040f188d6820b0e4c017839506fa161400b80070b5a19ac3468005005611d444f88dd238610a43448681053214742f386290fd502de0288577010e04d40734051816e0f2400b890d0b4a0e4c5a588d711ce01440024103921a0f240818105002e235c5a58141000a0e7c4738395024a03fc090412596960f24094805303fe0a5c1a74121805e031c44f913311ba0d2426888c4820b0f2448684e8820715dc043818501d103fe00f84ee81d31694073c5a1019103760c5819121e207141c88a3081930174001831280bb169400185a10d5a) (ReplayFast.packedGroup 6 0x2a62018c00b0b5216640a580450006400c029819d011200c408740958016089c0fa90fa8127000c18182150aed024600180c4808b172405980448073008c01c80f4802f005c0d44045802e0112021c2930085002600b8008811f0a4c1c5408b802e4522044c01703b1021e149811681030a4c1ef407d852605fa03cc01701b101ce14982c280df005c12a406d85260fda035c017019901a600b815880cb0a4c47d406385261ae202ec29309d5016e00b856880af0a4c3134055802e18d2028c2930fb9013e1498840809b0a4c3be403d8526211201cc29307e5009600b8b4c80470a4c28e4019802e27a200ac01702d5004e00b8038801f005c4eb8a25152a003c530401183760194008400d96ae2dd40278a3d001a2cbc009815316dd004e0278a3d001a2cbc00b89f903962dd40058b5710ae03dc16380191b9608345b08b69148a12a401e801304ca2e6a006c023014a2dd402682bd16120b2454b81ef16ae182c0278a3d0046009400b89f9011e06cc005832516ee0c4400684bd16d212a400a402396de005c4fc8b5716ea013c51e80f30f863ea424c80f700462c740ba82f5011d01360278a3d16ea2d5c0288b77009a2dbc07987c31f520be40118b1c809b0134028c00b06662dd45ab804f147a2dbc22f8cee809f2dd40288b5700b22dbc00b89f90d36013a028cb5716ea01645b7845f00a22ddc1828b2f000e1b22028cb5716ea01645b7845f002e27e424b88552002193c59782f71639013e0158b76809b02945bb40478ca60e3c02b404580061d2c0ec4039800600e2013ca95150a21c482c4025814a2ddc19982f500a22c72006c00d0d8a0ccc598400d86662cca004d1150195001e00b800700060b1c8a440079c82005c02c82c713f62de451f81b917021da438e8059147e000400390d516d5001e00b80d307de2d32001c0090792000c0038fc5072a002c013800c800f009c00483c9055e009c0058087001204540038593227a167435d913b1082011410281150012009c043800b227a1aec302834d004217c42f186c50006173405b82c106521d8c3f48673096a193432784890d6e18742ea839300490116004859d022a16940138087001644f435d834d2276164c00381070bf621040028bbf1fed009e2d2806d0016115c0228833004d01160058185007f007c17640279eae168400483c9000604542448395095e3f1435b804d0bc500966c48e97006a00fa008c1b3037228c2004c03b07320024005800d8b4204640314009830a01dc01d800b0bc217641088009001600ec2f085d90422088413c913680131b0c00e80e10225000e00181850022002c586813f04224754004800d0ff60172008c011030a000a008c011004e0092008c00b00223174108853523220e4c1ec850516b90046001800b076e02bc88a844706be2bfc15883d90b4a4444136809c80071694022800b020e011c0278087022a001c665803b055e000c0088005101601540808a6114fa337c47b4055822a44542fd4011820e01542ab801118b9011e022804f010e002c36c85a30d1a041c02a836d0bca275401987b5038101160278087008e43ec0228ccb1fa1013e0278f37008d013e027800b0b4a041a027c5e10bb2099401e80fd0093002c36140478016021c11340458892112c0438115000e002c2ab805f161a16f417d83d900fa01140d782a306250116005859f008a165413340458016089c126887a807f3a6475187291d2d00ce113803280730f2401c8365069a0e4c01f80070a6a013a01fc03906ca0e4c29a800b06a20f2411787f6807301141c985350736475c1a8805d007e2d2c01c859900921ac42e282cd08fe002c023837100b5012600583c91696141439a4039807e00e40a0403f8a6a3da4006800923ae01741a8839b008a0e4c1e4800b066e000409e81cb08ce1c6c2828403067e0d9c02481cd04e60f3c644811b04ba00fa022c53500160e6c8eb835105d900fe1ae8783008a050a01cc3930a6a091c1cd80391a360f245a5873523ae09ea01cc247000e0f2401f8b4b110a14d41c98038807f091c1cd853520ca346c1c983c9007e0e9c88283ca807f47541cd800b007e084c11788d6808b02f46d08d9b1b3a01146c2405d80ba4684033c00b00390176005919f0155016e46b83a711b901465ba818d059e2c22025cb630f7d011e00582488087002c04b403789f60222018c0410de100be1f28b70805b007c0394025801608ba00dc60d1dc500561bc85d508ce217440f401388ce042c038812300b6038c03387991fa1002e023800b004a0e746b98043006200ac0b28fc71d6a14a401b400b804a00bc1c9801500160e542c98013053e36bc04080c88027002c0188025005e005408a802d00260e54013875b0036055c1c280b50191010e005802f0b26006c0188245100e032200dc01b004b00bc018802b005a0b4c00f81bf0135006e0058031005a006c7bd821d00b9006e005802d004e16fc85b802f02a2002c018801b008e00b42df8115000e08ec012801f07be010a00dc02f006200ac00d80d7003e1854171816e808f00b4018801f005e06fc169815102aa1e92017c5a50015005601880152222066c059823e802b002c009802f02520054018906b005a002c01385bd216e1d6c0158115000e06fc038813507be217c4a18151072a09c405c40158b0e))) (q (q (ReplayFast.packedGroup 5 0x7e00191ee803b002c11780098026006c0158003110a479400580c5000a002482080af0b9218bc3ef801d0c5a3e0c0078185087e083c0f0803b073200a40308905036a07240b1400f8036000c00581370029001600d80130056002c62e8005020e0e8c0134005803600ac001801318ba00140f0803b0732002c0c2803f001e2a6a009c01b0056000c44291e50016004c01883c907c60e64016801f011200e435481371ff2115c0c2820f10c5007e00f827a805b00c40058013073200b2018c01b0056000c00580c50076052404380370119004e00980030062031400d802b001600d401d8149010e00de2d68533008d00d600180c5008a0e7c00d802b07320e3c01b8ee51b263b1c75e8eb100f6148c01a834b0ede1ba43bd8c9d1a060ddc6af8e7f0af6338c1208807026e020c09840378056062a018c01b1456006c001808d159600ac5678289159203140dd849b008a411c2d98ab08057006c00182d7001600f411380430006031401580450d22165c2d3801b0d021a240a3829900a2008c0098031009a0e3c053804f032a00dc03886a0809f3e8c0a8806d09f901360158003018a002c346801b0076052404680478486022a018c3b507760e72009c01300ed00ae2cb85a7001600f411390fb00ba006c0158003018a00c417d4043801608bc01e40318016089c2ab802300be43ec35480311f0609b47f28308807b000c2bb803d00160034021803b011615841648ea2808700f40018577003600ac00580431d46365416480691599010e001801b071e003401e8691018a00ac253856100de06f46c9818701762bd40f99040807b000c2bb801b0056002c54c805b0d1a053200ecaff0079006e00e84050035007600d800b00861b0c00e82f5224d010e2d485990016013c00580428037006c02385a90b561854001800b02ba0dc2025c00b044e02548dc4047808e0f2422e80030aee006c22b800b0355011e0018577001600ec0f091e1001a212404540438d8600be02080fa803700bc001801b0aee16ac013c003008600140f08021001600ec1cc8119004d010e0018aff018a00f60228046803716a4005803d044e0c3c1778065024e00847b0802f0b56000c372800b0096023c116801b04f900f6102802f0006002c2d580210dca00f4048804500861ac468881468087166400185ab00421b94017803d048e002c04488cd06a2023c885403d8b322c3487d805f0aae018c0188231007900c62e48ef0805f000c0058093018a16642d485ab009e013402b80310eba0284088804300fa09b405686bb00e6022c0174031800616a4005859900ae013c2d580c5012600c419b86bb041e) (ReplayFast.packedGroup 4 0x3c0018009004a0fe4000860b00261854001800b002e001e0038ea4801f000c004800f07f1005602c80048027001472080098076006c88980050006002416b800b003e1b0a004c01b0012012402080590875002600780030012138c272801b0016008c30081b100b234c40098021002a094a011c38f0012138c00d8c4b106e1a042d385971976008c85582990043000c1cb8009004204ac042806a8043000c005822b1a72015200fc02f0035007619980048037467c033400980360024033401b8c2a1a2c03a80048013002400d82770a1640bc005830300660014004801b04ee142c005830304e6072c00e822f02d20204038823b11c21aa465f401d9fee3f2c100401b81c20394005874d0009004e184831304da19742d3859701861a240cb8022801f002c1994009800a003c3288cc30016004c270800900fd004e594800f9986002c273807f00b2002608480990275001600d80030056479418180130012006c001802b23ca30c4059800f0016001400f8015845e002c0ae400f8012006c001802b23ca004c61880b3000a0ecc1de800b00421b94025853300290026009801b0056000c0058009044e2c3400e80210dca00a40138533001d00a6005822700060ec409b862f0095009e00185ad1a36213a00ec01b0056002c00e812b0d86)) (q (ReplayFast.packedGroup 1 0x601d800b003a185400380150002000c03c400780163f1c0038fc7000600341ea8009166600640d1801107de2cac33888050e3a016486a8a308013) (ReplayFast.packedGroup 0 0x2800107ae0022000c00522de002400083d70009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26462 : (runProg 6 (evenMask 217) (s26462,get4 s26462 0) p26462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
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
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h94 h100 h102 h106 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z4882,Z967,Z967⟩,⟨(R Z2131 u106 106),(R Z6075 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z7163,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4216 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1292 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2343,(R (R Z6366 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u118 (R u94 Z3212 94) 118),(R (R Z7408 u24 24) u88 88),(R u118 (R u94 Z3212 94) 118),(R u118 (R u94 Z3212 94) 118)⟩⟩,⟨⟨Z512,(R Z4486 u106 106),Z512,Z512⟩,⟨(R u94 Z1540 94),Z5607,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2526 113),Z6636,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7645,Z3372,Z3372⟩⟩,⟨⟨(R u94 Z716 94),(R Z4662 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1901 102),(R Z5820 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6920 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,Z5060,Z1006,Z1006⟩,⟨Z2149,Z6140,Z2149,Z2149⟩,⟨(R u63 Z3025 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4274 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R Z5294 u106 106),Z1369,Z1369⟩,⟨(R Z2370 u38 38),(R (R Z6392 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3240 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4524,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5671 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z7753,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z4698,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,(R (R Z5848 u106 106) u124 124),Z1978,Z1978⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6979 u70 70),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z5156 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2214,(R Z6194 u82 82),Z2214,Z2214⟩,⟨Z3093,(R Z7264 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4330 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1401,(R Z5371 u124 124),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6490,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6754 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7814,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4758 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2025,Z5960,Z2025,Z2025⟩,⟨(R u127 Z2846 127),(R Z7050 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R Z1179 u88 88),(R (R Z5198 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2263 u36 36),Z6272,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3163 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),Z5411,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2496,Z6574,Z2496,Z2496⟩,⟨(R u127 Z3299 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R (R Z5776 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2665,(R (R Z6803 u24 24) u88 88),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4795,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z2070 102),Z6028,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u118 Z2899 118),Z7102,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z4886 u106 106),Z973,Z973⟩,⟨Z2137,(R Z6083 u70 70),Z2137,Z2137⟩,⟨(R u26 Z2978 26),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z244 u70 70),Z4232,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1302 26),(R Z5266 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2348,(R (R Z6371 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u118 (R u94 Z3218 94) 118),(R (R Z7489 u24 24) u88 88),(R u118 (R u94 Z3218 94) 118),(R u118 (R u94 Z3218 94) 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4494,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z5614 u36 36) u100 100),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2530 113),Z6655,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7667,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),(R Z4670 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5071 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4288 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z5308 u124 124),Z1376,Z1376⟩,⟨(R u102 Z2376 102),Z6410,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3250 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4534,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5711 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),Z4710,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z7022 u70 70),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1082,Z5169,Z1082,Z1082⟩,⟨Z2229,(R Z6211 u82 82),Z2229,Z2229⟩,⟨Z3097,(R Z7278 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z401 u70 70),Z4348,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1409 26),(R (R Z5378 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6543,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4572 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5764 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,Z7839,Z3543,Z3543⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4764,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2030,(R (R Z5974 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u127 Z2852 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4176,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u26 Z1236 26),Z5203,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6296 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3175,(R (R Z7317 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),Z4456,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),(R Z5417 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2501,Z6602,Z2501,Z2501⟩,⟨Z3318,(R (R Z7565 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z682,Z4636,Z682,Z682⟩,⟨(R Z1814 u100 100),(R (R Z5780 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2672 u36 36),Z6826,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3618⟩,⟨⟨Z922,(R (R Z4849 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2081 u100 100),(R Z6040 u70 70),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2920 49),Z7114,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z4892 u124 124),Z980,Z980⟩,⟨Z2141,(R Z6104 u82 82),Z2141,Z2141⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7187 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),Z4244,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5271 u36 36) u100 100),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2354,(R (R Z6379 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u118 (R u94 Z3223 94) 118),(R (R Z7497 u24 24) u88 88),(R u118 (R u94 Z3223 94) 118),(R u118 (R u94 Z3223 94) 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5652 u124 124),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z7682,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),Z4680,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1955 102),Z5834,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u118 Z2781 118),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4024 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5138 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2157,Z6168,Z2157,Z2157⟩,⟨Z3073,(R Z7223 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),Z4298,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R (R Z5317 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2384,Z6432,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4542,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u94 Z1645 94),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2570 113),Z6735,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),Z4718,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2009,(R Z5864 u124 124),Z2009,Z2009⟩,⟨(R u63 Z2814 63),(R Z7033 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R Z5176 u106 106) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R Z6219 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3136 63),(R Z7287 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4422,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u76 Z1428 76),Z5393,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2465,Z6552,Z2465,Z2465⟩,⟨(R u63 Z3271 63),(R (R Z7548 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4580 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R u79 Z794 79),Z4768,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2050,Z5984,Z2050,Z2050⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7088 u24 24) u88 88),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4186,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1280,Z5207,Z1280,Z1280⟩,⟨Z2303,Z6322,Z2303,Z2303⟩,⟨(R Z3198 u54 54),Z7342,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z459,(R Z4464 u124 124),Z459,Z459⟩,⟨Z1491,(R (R Z5467 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2505,Z6611,Z2505,Z2505⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R Z694 u30 30),Z4646,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1887,(R (R (R Z5784 u36 36) u100 100) u124 124),Z1887,Z1887⟩,⟨(R Z2695 u124 124),Z6878,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3633⟩,⟨⟨Z949,(R (R (R Z4861 u36 36) u100 100) u106 106),Z949,Z949⟩,⟨Z2104,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z7133,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z4900,Z990,Z990⟩,⟨Z2145,Z6131,Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4252,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2361,(R (R Z6384 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4512,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5666 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6685,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7737,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),Z4690,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5839 u106 106),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6972 u70 70),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,(R (R Z5152 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2198,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2198,Z2198⟩,⟨Z3086,(R Z7234 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z354,(R Z4308 u124 124),Z354,Z354⟩,⟨(R u26 Z1395 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2394 102),Z6463,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4552,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6748 u82 82),Z2594,Z2594⟩,⟨Z3517,Z7793,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),Z4726,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,Z5890,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z7046 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z5190 u124 124),Z1171,Z1171⟩,⟨Z2243,(R (R Z6240 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u127 Z3152 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4432 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1464,(R (R Z5401 u106 106) u124 124),Z1464,Z1464⟩,⟨Z2477,Z6566,Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4588 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R (R Z6799 u24 24) u88 88),Z2645,Z2645⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4777 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z2059 102),Z6011,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 Z2888 118),(R (R Z7092 u24 24) u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4208,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),(R Z5240 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R (R Z6355 u24 24) u88 88),Z2326,Z2326⟩,⟨(R (R Z3202 u30 30) u54 54),(R (R Z7402 u24 24) u88 88),(R (R Z3202 u30 30) u54 54),(R (R Z3202 u30 30) u54 54)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4474 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u94 Z1530 94),(R (R Z5492 u106 106) u124 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),Z6628,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z703 94),(R Z4654 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1896 u38 38),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3641⟩,⟨⟨Z961,(R (R Z4865 u36 36) u100 100),Z961,Z961⟩,⟨Z2121,(R Z6063 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z7157,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z4883 u106 106),Z969,Z969⟩,⟨(R Z2133 u106 106),(R Z6076 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,Z7166,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4226 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1296 26),Z5254,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,(R (R Z6367 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u118 Z3214 118),(R (R Z7410 u24 24) u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4488 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1541 94),(R (R Z5609 u36 36) u100 100),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2527 113),Z6638,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩,⟨⟨(R Z719 u70 70),(R Z4664 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 Z1905 102),(R (R Z5821 u106 106) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z5062,Z1016,Z1016⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨(R u63 Z3037 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4276 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z5295 u106 106),Z1370,Z1370⟩,⟨(R Z2372 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4526 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5691 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6706,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7754,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1980,(R (R Z5850 u106 106) u124 124),Z1980,Z1980⟩,⟨(R u118 Z2794 118),(R Z6995 u70 70),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4124,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1074,Z5166,Z1074,Z1074⟩,⟨Z2217,(R Z6199 u82 82),Z2217,Z2217⟩,⟨Z3094,(R Z7271 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z386,(R (R Z4332 u36 36) u100 100),Z386,Z386⟩,⟨Z1403,(R (R Z5374 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6492,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R (R Z7539 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R Z4565 u36 36) u100 100),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6760 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3538,Z7822,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z787 79),Z4760,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2027,(R Z5962 u82 82),Z2027,Z2027⟩,⟨(R u127 Z2847 127),(R Z7052 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4170,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1180 u88 88),Z5200,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6276,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3164 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),Z5412,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2497,Z6584,Z2497,Z2497⟩,⟨(R u127 Z3300 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z669,Z4630,Z669,Z669⟩,⟨Z1810,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1810,Z1810⟩,⟨(R Z2668 u36 36),(R (R Z6805 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩,⟨⟨(R u26 Z875 26),Z4796,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z2071 102),(R Z6031 u70 70),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2902,Z7104,Z2902,Z2902⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R (R Z4887 u106 106) u124 124),Z974,Z974⟩,⟨Z2138,(R Z6084 u70 70),Z2138,Z2138⟩,⟨(R u26 Z2981 26),(R Z7175 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z249,Z4236,Z249,Z249⟩,⟨(R u26 Z1303 26),Z5267,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2349,(R (R Z6373 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u118 Z3220 118),(R (R Z7491 u24 24) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4496,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2531 113),Z6656,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7672,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),(R Z4672 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1951 102),(R Z5826 u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1020 u82 82),(R (R Z5078 u36 36) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2154,Z6155,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z7218 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4290,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨Z2377,Z6420,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4536,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1629 u30 30),(R (R Z5712 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2551 49),(R Z6719 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7762,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),Z4712,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,(R Z5855 u124 124),Z2002,Z2002⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z7023 u70 70),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5172 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2230,(R Z6212 u82 82),Z2230,Z2230⟩,⟨Z3124,(R Z7279 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4352,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1412,(R (R Z5379 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6547,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4574 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5765 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6767,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,Z7845,Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4765,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2038,(R (R Z5975 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2855,(R (R Z7083 u24 24) u88 88),Z2855,Z2855⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4178,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1273,Z5204,Z1273,Z1273⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3177,(R (R Z7319 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R (R Z5454 u36 36) u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2502,Z6603,Z2502,Z2502⟩,⟨Z3319,Z7573,Z3319,Z3319⟩⟩,⟨⟨Z686,Z4638,Z686,Z686⟩,⟨(R Z1815 u100 100),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2673 u36 36),Z6870,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3619⟩,⟨⟨Z941,(R Z4852 u106 106),Z941,Z941⟩,⟨Z2084,(R Z6042 u70 70),Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z7115,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R Z4896 u124 124),Z984,Z984⟩,⟨Z2142,(R (R Z6114 u24 24) u88 88),Z2142,Z2142⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4246 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1341,(R (R Z5272 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2355,(R (R Z6380 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z5653 u36 36) u100 100),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2535 113),Z6675,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7684,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),Z4682,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5836,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z5149 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2189,(R Z6172 u82 82),Z2189,Z2189⟩,⟨Z3079,(R Z7224 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z346 79),Z4300,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5341,Z1392,Z1392⟩,⟨(R u102 Z2388 102),Z6434,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3256 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4544,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1657 u88 88),(R (R Z5716 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6742,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3505,Z7783,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),Z4720,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2010,(R Z5868 u124 124),Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4150 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R Z5185 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R Z6222 u82 82),Z2240,Z2240⟩,⟨(R u63 Z3138 63),(R Z7289 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4424,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1437 76),Z5394,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2469,Z6555,Z2469,Z2469⟩,⟨(R u63 Z3272 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨Z811,Z4771,Z811,Z811⟩,⟨(R (R Z2052 u36 36) u38 38),Z5999,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z7089 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3794⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4188,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1282 u90 90),(R (R Z5212 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,(R (R Z6350 u24 24) u88 88),Z2304,Z2304⟩,⟨(R (R Z3199 u30 30) u54 54),Z7391,(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩⟩,⟨⟨(R u26 Z465 26),Z4468,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1499,(R (R Z5468 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6612,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7607,Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),Z4648,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1892 u38 38),(R (R Z5785 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),Z6880,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3635⟩,⟨⟨Z951,(R (R Z4862 u36 36) u100 100),Z951,Z951⟩,⟨Z2105,(R Z6051 u70 70),Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z7136,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z995 u24 24),Z4902,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4262,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,(R (R Z5276 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2364,(R (R Z6388 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4514 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5668 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6688,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3455,Z7740,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5843 u106 106),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 Z2790 118),(R Z6973 u70 70),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R (R Z5153 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2204,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2204,Z2204⟩,⟨Z3087,(R Z7235 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z364,Z4310,Z364,Z364⟩,⟨(R u26 Z1396 26),(R Z5356 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2397 u106 106),Z6464,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4558 u36 36) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5743,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,Z7802,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),Z4728,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2019,Z5922,Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z7047 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4162 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z5192 u124 124),Z1174,Z1174⟩,⟨Z2245,Z6244,Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4438,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R Z5402 u106 106),Z1465,Z1465⟩,⟨Z2478,Z6568,Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4622 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R (R Z6800 u24 24) u88 88),Z2647,Z2647⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4782 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2060 102),Z6012,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2891,(R (R Z7094 u24 24) u88 88),Z2891,Z2891⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4210,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5243,Z1287,Z1287⟩,⟨Z2327,(R (R Z6362 u24 24) u88 88),Z2327,Z2327⟩,⟨(R (R Z3203 u30 30) u54 54),(R (R Z7404 u24 24) u88 88),(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4476 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1534 94),(R (R Z5598 u36 36) u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2520 49),Z6630,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩,⟨⟨(R u94 Z707 94),(R Z4656 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1897,(R Z5817 u106 106),Z1897,Z1897⟩,⟨Z2700,(R (R Z6907 u70 70) u82 82),Z2700,Z2700⟩,Z3642⟩,⟨⟨Z964,(R (R (R Z4866 u36 36) u100 100) u124 124),Z964,Z964⟩,⟨Z2122,(R Z6067 u70 70),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z7158,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4884 u106 106),Z970,Z970⟩,⟨(R Z2134 u106 106),(R Z6079 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z7169,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R Z4228 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1297 26),(R (R Z5258 u36 36) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2345,(R (R Z6368 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3215,Z7429,Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4490,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1542 94),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2528 113),Z6639,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7651,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4666 u106 106) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1906 102),(R Z5822 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6934 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5063 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2151,Z6143,Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4282,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R (R Z5296 u106 106) u124 124),Z1371,Z1371⟩,⟨(R Z2373 u38 38),(R (R Z6399 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4528 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1606,(R (R Z5709 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R Z6713 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7755,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),Z4706,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1983,(R Z5851 u106 106),Z1983,Z1983⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6996 u70 70),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3713⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨Z2223,(R Z6203 u82 82),Z2223,Z2223⟩,⟨Z3095,(R Z7275 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z397,Z4340,Z397,Z397⟩,⟨(R u26 Z1405 26),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6539,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4568 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,(R (R Z5762 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6761 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,Z7833,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z788 79),(R Z4761 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2028,Z5968,Z2028,Z2028⟩,⟨(R u127 Z2849 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4172,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R Z5201 u106 106),Z1181,Z1181⟩,⟨(R (R Z2268 u12 12) u36 36),Z6292,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3165 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),(R Z5413 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2498,Z6598,Z2498,Z2498⟩,⟨(R Z3316 u124 124),(R (R Z7561 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨(R Z1812 u100 100),(R (R Z5778 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2670 u36 36),Z6817,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩,⟨⟨Z887,(R (R Z4828 u36 36) u100 100),Z887,Z887⟩,⟨(R u102 Z2072 102),(R (R Z6035 u70 70) u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2910 u88 88),Z7111,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z4888 u106 106),Z978,Z978⟩,⟨Z2139,(R Z6087 u70 70),Z2139,Z2139⟩,⟨(R u26 Z2984 26),(R Z7176 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z258,Z4238,Z258,Z258⟩,⟨(R u26 Z1304 26),(R (R Z5269 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,(R (R Z6374 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u118 (R u94 Z3221 94) 118),(R (R Z7494 u24 24) u88 88),(R u118 (R u94 Z3221 94) 118),(R u118 (R u94 Z3221 94) 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5616 u36 36) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7674,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z4674,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1952 102),Z5827,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1021 u88 88),(R Z5095 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z7220 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4294,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5310 u124 124),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6426,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4538,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5713 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6721 u70 70),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3496,Z7765,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R Z4714 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2003,Z5856,Z2003,Z2003⟩,⟨(R u118 Z2801 118),(R Z7026 u70 70),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u118 (R u94 Z1111 94) 118),(R Z5174 u106 106),(R u118 (R u94 Z1111 94) 118),(R u118 (R u94 Z1111 94) 118)⟩,⟨Z2236,(R Z6215 u82 82),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z7282 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4356,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1425,(R (R (R Z5380 u36 36) u100 100) u124 124),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6548,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4576 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1736 u36 36),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),Z6776,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7847,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R Z4766 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2039,(R (R Z5976 u24 24) u88 88),Z2039,Z2039⟩,⟨Z2859,(R (R Z7085 u24 24) u88 88),Z2859,Z2859⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4180,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1274,Z5205,Z1274,Z1274⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨Z3183,Z7331,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),(R (R Z5465 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2503,Z6607,Z2503,Z2503⟩,⟨Z3320,Z7574,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨Z1817,(R (R Z5782 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2680,Z6873,Z2680,Z2680⟩,Z3620⟩,⟨⟨Z943,Z4855,Z943,Z943⟩,⟨Z2086,(R Z6043 u70 70),Z2086,Z2086⟩,⟨(R u49 Z2926 49),Z7131,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4897,Z985,Z985⟩,⟨Z2143,(R (R Z6116 u24 24) u88 88),Z2143,Z2143⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4248 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1343,(R (R Z5273 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2358,(R (R Z6382 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4508 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5664 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6676,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7686,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),Z4684,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5837 u124 124),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 Z2783 118),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1046,Z1046⟩,⟨Z2191,(R Z6176 u82 82),Z2191,Z2191⟩,⟨Z3082,(R Z7231 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z349,Z4302,Z349,Z349⟩,⟨Z1393,(R (R Z5342 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u102 Z2389 102),Z6438,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4546 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6744,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3506,Z7786,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),(R Z4722 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2013,Z5870,Z2013,Z2013⟩,⟨(R u63 Z2820 63),(R Z7040 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4152 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5187,Z1167,Z1167⟩,⟨Z2241,(R Z6232 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7291 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5398 u106 106),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2475,Z6556,Z2475,Z2475⟩,⟨(R u63 Z3273 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4773,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6000,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z7090 u24 24) u88 88),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4202,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1283 u90 90),Z5236,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,(R (R Z6352 u24 24) u88 88),Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R (R Z7399 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u26 Z469 26),Z4470,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u94 Z1528 94),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7611,Z3328,Z3328⟩⟩,⟨⟨(R Z696 u30 30),(R Z4650 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1893 u38 38),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6884 u70 70) u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3637⟩,⟨⟨Z952,(R (R Z4863 u36 36) u100 100),Z952,Z952⟩,⟨Z2107,(R Z6052 u70 70),Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R Z4903 u124 124),Z1004,Z1004⟩,⟨Z2147,Z6136,Z2147,Z2147⟩,⟨Z3018,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4266,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R Z5285 u106 106),Z1364,Z1364⟩,⟨Z2367,(R (R Z6390 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4516 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6691,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7747,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),Z4694,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5845 u106 106) u124 124),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6974 u70 70),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R (R Z5154 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2209,(R Z6184 u82 82),Z2209,Z2209⟩,⟨Z3088,(R Z7237 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z366,Z4320,Z366,Z366⟩,⟨(R u26 Z1398 26),(R (R Z5363 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2401,Z6476,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4560 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6751 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,Z7807,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R Z4730 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2022,(R Z5954 u70 70),Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z7048 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),Z5195,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,Z6256,Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4440,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),Z5408,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2479,Z6571,Z2479,Z2479⟩,⟨(R u127 Z3294 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R (R Z5774 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,(R (R Z6801 u24 24) u88 88),Z2652,Z2652⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4789 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2064,Z6015,Z2064,Z2064⟩,⟨(R u118 Z2896 118),Z7098,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4212,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1290 26),(R Z5245 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2338,(R (R Z6363 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u118 Z3208 118),(R (R Z7406 u24 24) u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4482,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1535 94),(R Z5601 u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2524 49),Z6631,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7626,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z709 94),(R Z4658 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u102 Z1899 102),(R Z5818 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),(R (R Z6913 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨Z965,(R (R Z4867 u36 36) u100 100),Z965,Z965⟩,⟨Z2128,(R Z6071 u70 70),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z7159,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z4885 u106 106),Z972,Z972⟩,⟨Z2135,(R Z6080 u70 70),Z2135,Z2135⟩,⟨Z2977,Z7171,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),Z4230,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R Z5261 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,(R (R Z6370 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u94 Z3216 94),Z7482,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4492,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1546 94),(R (R Z5613 u36 36) u100 100),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2529 113),Z6649,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7662,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4668 u106 106) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z4010 u36 36) u100 100),Z35,Z35⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5066 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2152,Z6144,Z2152,Z2152⟩,⟨(R u127 Z3057 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4286 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z5297 u106 106),Z1375,Z1375⟩,⟨(R Z2374 u38 38),Z6402,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3249 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4530,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7758,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,(R (R Z5852 u106 106) u124 124),Z1989,Z1989⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7000 u70 70),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,Z5168,Z1076,Z1076⟩,⟨Z2224,(R Z6204 u82 82),Z2224,Z2224⟩,⟨Z3096,(R Z7277 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4344 u106 106),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1407 26),(R (R Z5376 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6540,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4570 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5763 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),(R Z6763 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7836,Z3542,Z3542⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4763,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4174,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R u76 Z2275 76),(R (R Z6294 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3166 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4454,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),Z5414,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2500,Z6600,Z2500,Z2500⟩,⟨Z3317,(R (R Z7563 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z680,Z4634,Z680,Z680⟩,⟨(R Z1813 u100 100),(R (R Z5779 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2671 u36 36),Z6825,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩,⟨⟨Z917,(R (R Z4839 u36 36) u100 100),Z917,Z917⟩,⟨Z2076,(R (R Z6036 u70 70) u82 82),Z2076,Z2076⟩,⟨Z2912,Z7113,Z2912,Z2912⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4890,Z979,Z979⟩,⟨Z2140,(R Z6091 u70 70),Z2140,Z2140⟩,⟨Z2986,(R Z7185 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z261,Z4240,Z261,Z261⟩,⟨(R u26 Z1308 26),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,(R (R Z6375 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u94 Z3222 94),(R (R Z7496 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1550 94),(R (R Z5636 u106 106) u124 124),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2533 113),Z6669,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7681,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5833 u124 124),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2745 113),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5120 u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2156,Z6159,Z2156,Z2156⟩,⟨(R Z3068 u124 124),(R Z7222 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4296,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5312 u124 124),Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z6428,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4540,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 Z1644 94),(R (R Z5714 u36 36) u100 100),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2569 113),(R Z6731 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7781,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R Z4716 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2006,Z5859,Z2006,Z2006⟩,⟨Z2806,(R Z7030 u70 70),Z2806,Z2806⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R Z5175 u106 106),Z1129,Z1129⟩,⟨Z2237,(R Z6216 u82 82),Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R Z7286 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4360,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u76 Z1426 76),(R (R Z5381 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z6551,Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R (R Z7547 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4578 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R (R Z5767 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩,⟨⟨(R u79 Z793 79),Z4767,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2040,Z5978,Z2040,Z2040⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7087 u24 24) u88 88),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3765⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4184 u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1277,(R Z5206 u124 124),Z1277,Z1277⟩,⟨Z2302,Z6319,Z2302,Z2302⟩,⟨Z3189,Z7340,Z3189,Z3189⟩⟩,⟨⟨Z455,(R Z4462 u124 124),Z455,Z455⟩,⟨Z1490,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1490,Z1490⟩,⟨Z2504,Z6608,Z2504,Z2504⟩,⟨Z3324,Z7575,Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),(R Z4644 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,(R (R Z5783 u36 36) u100 100),Z1871,Z1871⟩,⟨(R (R Z2694 u100 100) u124 124),Z6877,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3632⟩,⟨⟨Z948,(R (R Z4860 u36 36) u100 100),Z948,Z948⟩,⟨Z2096,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z7132,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z4899 u124 124),Z986,Z986⟩,⟨Z2144,Z6120,Z2144,Z2144⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨Z1355,(R (R Z5274 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2360,(R (R Z6383 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4510,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6679,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7736,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4688 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z5838 u106 106),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R (R Z5151 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2197,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2197,Z2197⟩,⟨Z3085,(R Z7233 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z353,(R Z4306 u124 124),Z353,Z353⟩,⟨Z1394,(R Z5350 u124 124),Z1394,Z1394⟩,⟨Z2390,Z6446,Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4550,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5736 u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,Z7790,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z762 15),(R Z4724 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z5871 u124 124),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z7044 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R Z5188 u124 124),Z1168,Z1168⟩,⟨Z2242,(R (R Z6238 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4430 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1447,(R Z5399 u106 106),Z1447,Z1447⟩,⟨Z2476,Z6559,Z2476,Z2476⟩,⟨(R u63 Z3274 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4586 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4774 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z2058 102),Z6008,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u118 Z2886 118),(R (R Z7091 u24 24) u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3800⟩⟩,⟨⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R Z1285 u90 90),(R (R Z5237 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R (R Z6354 u24 24) u88 88),Z2319,Z2319⟩,⟨(R (R Z3201 u30 30) u54 54),(R (R Z7401 u24 24) u88 88),(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R u26 Z478 26),Z4472,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u94 Z1529 94),(R (R Z5472 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),Z6619,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7617,Z3351,Z3351⟩⟩,⟨⟨(R Z697 u30 30),(R Z4652 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1894 u38 38),(R (R Z5787 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z6887 u24 24) u70 70) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3639⟩,⟨⟨Z960,(R (R Z4864 u36 36) u100 100),Z960,Z960⟩,⟨Z2108,(R Z6056 u70 70),Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z7151,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,Z5057,Z1005,Z1005⟩,⟨Z2148,Z6139,Z2148,Z2148⟩,⟨(R u63 Z3024 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4270,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,(R Z5293 u106 106),Z1366,Z1366⟩,⟨(R Z2369 u38 38),(R (R Z6391 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3239 63),(R (R Z7507 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4522,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6697,Z2541,Z2541⟩,⟨Z3458,Z7751,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z5847 u106 106),Z1977,Z1977⟩,⟨(R u118 Z2792 118),(R Z6978 u70 70),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4042 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1071,Z1071⟩,⟨Z2212,(R Z6186 u82 82),Z2212,Z2212⟩,⟨Z3091,(R Z7252 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),Z4324,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,(R Z5366 u106 106),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6482,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5749,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6752 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,Z7811,Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4732 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2024,Z5959,Z2024,Z2024⟩,⟨(R u127 Z2841 127),(R Z7049 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z5197,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2254,Z6264,Z2254,Z2254⟩,⟨(R u127 Z3162 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4444 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),(R Z5410 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2491,Z6572,Z2491,Z2491⟩,⟨(R u127 Z3298 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4626,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z5775 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2658,(R (R Z6802 u24 24) u88 88),Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4791,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2066,Z6026,Z2066,Z2066⟩,⟨(R u118 Z2897 118),Z7100,(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4214 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1291 26),Z5247,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2342,(R (R Z6364 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u94 Z3210 94),(R (R Z7407 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4484,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1536 94),(R Z5606 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2525 113),Z6632,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z713 94),(R Z4660 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u102 Z1900 102),(R Z5819 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2724 u54 54),(R (R (R Z6918 u24 24) u70 70) u88 88),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3645⟩,⟨⟨Z966,(R Z4876 u106 106),Z966,Z966⟩,⟨(R Z2130 u106 106),(R Z6072 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26462 ok26462)
