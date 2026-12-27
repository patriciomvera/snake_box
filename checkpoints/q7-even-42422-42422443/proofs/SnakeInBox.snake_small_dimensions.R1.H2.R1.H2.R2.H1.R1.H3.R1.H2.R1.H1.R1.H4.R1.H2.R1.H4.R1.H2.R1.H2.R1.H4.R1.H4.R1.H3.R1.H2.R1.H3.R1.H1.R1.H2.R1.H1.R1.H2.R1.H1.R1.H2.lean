import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s18653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839882200645676) (lf 57349) (lf 57349)) (node (lf 64325255864371) (lf 846777889042399244) (lf 64325255864371) (lf 64325255864371)) (lf 136904298930391) (lf 3342661)) (node (node (lf 81000834017453136196747268) (lf 113262180548666) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738222026805) (lf 11140956198) (lf 35738222026805) (lf 35738222026805)) (lf 843811) (lf 3416479)) (node (node (lf 828750302433935496) (lf 8265069198701746569292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125357547602052) (lf 16375513196) (lf 125357547602052) (lf 125357547602052)) (lf 1974385) (lf 138548129792016)) (node (node (lf 417827) (lf 12617244732) (lf 417827) (lf 417827)) (lf 5302231057) (lf 1007711) (lf 102258474057768))) (node (node (node (lf 1089541) (lf 1135019264605519916) (lf 1089541) (lf 1089541)) (node (lf 134702859460757) (lf 134148204101644) (lf 134702859460757) (lf 134702859460757)) (lf 1810525) (lf 3162451)) (node (node (lf 87970662170760) (lf 7896125303430559924288) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661785629) (lf 107764085456946) (lf 33538661785629) (lf 33538661785629)) (lf 7852597349) (lf 1597484)) (node (node (lf 12550627467) (lf 1008919572671791182) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 8560172056890246201400) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 112434676543674628493180980) (lf 783712100156768284)) (node (node (lf 57728185999399) (lf 972888576562495562) (lf 57728185999399) (lf 57728185999399)) (lf 102158438020455122562727954) (lf 3219847) (lf 12214255656))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 7969822183543728963604) (lf 1515577) (lf 1515577)) (lf 68725987057693) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 123158993305676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135012671898730652) (lf 111063291478076) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1908841) (lf 16107462768)) (node (node (lf 846764701413228692) (lf 1135026961187029076) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5167996997) (lf 9002893916859104002108) (lf 5167996997) (lf 5167996997)) (lf 66528305946681) (lf 102265050841116)) (node (node (lf 59926403964941) (lf 93467615510536) (lf 59926403964941) (lf 59926403964941)) (lf 64327135158293) (lf 3391773) (lf 16107044904))) (node (node (node (lf 2885787659) (lf 9150449851752004452406) (lf 2885787659) (lf 2885787659)) (node (lf 16711622837) (lf 945837292856688660) (lf 16711622837) (lf 16711622837)) (lf 1135030266232520860) (lf 3244397)) (node (node (lf 10134659209) (lf 16912449620) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 13288439878) (lf 581699) (lf 581699)) (lf 7181262891) (lf 1008885487810969616)) (node (node (lf 2214830097) (lf 107758515421196) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849541) (lf 9002983993249698086980) (lf 121509793849541) (lf 121509793849541)) (lf 1121530463204868280) (lf 8043699236229295472668)) (node (node (lf 131954281660560) (lf 11140382732) (lf 131954281660560) (lf 131954281660560)) (lf 119311441748167) (lf 3424565) (lf 864790088797028396)))) (node (node (node (node (lf 155659) (lf 1135012667535654956) (lf 155659) (lf 155659)) (node (lf 33538930286613) (lf 1044936275599491084) (lf 33538930286613) (lf 33538930286613)) (lf 136354476007638) (lf 3260743)) (node (node (lf 9731956871) (lf 136351925076026) (lf 9731956871) (lf 9731956871)) (node (lf 33539064504365) (lf 103365502009386) (lf 33539064504365) (lf 33539064504365)) (lf 1990885) (lf 3539327)) (node (node (lf 972878685320429704) (lf 981896874993287244) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12027736546106338197510) (lf 828753598149492774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7852679251) (lf 9298077826646756917264)) (node (node (lf 1368103) (lf 14093639762) (lf 1368103) (lf 1368103)) (lf 7584096333) (lf 2072825) (lf 5637505064))) (node (node (node (lf 1409392645) (lf 123151745450028) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675520925844) (lf 101165002326036) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 53332555816989) (lf 3408215)) (node (node (lf 10134659219) (lf 9150512907644345892928) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187765) (lf 134152364916786) (lf 106115557187765) (lf 106115557187765)) (lf 7852564549) (lf 837769597188259894)) (node (node (lf 1286173) (lf 8043744299713359953998) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 7969939296925250109496) (lf 120410416455883) (lf 120410416455883)) (lf 1135043461982863588) (lf 1116978477548240924)) (node (node (lf 1400875) (lf 1044950569250971730) (lf 1400875) (lf 1400875)) (lf 1089990970954113218) (lf 3318163) (lf 12482723880))) (node (node (node (lf 13355901063) (lf 12080283700) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558569) (lf 7231970434992514236436) (lf 35737953558569) (lf 35737953558569)) (lf 68725718491165) (lf 3514795)) (node (node (lf 10537312389) (lf 13825114190) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 127555966140476) (lf 516151) (lf 516151)) (lf 108807751488355205487820840) (lf 1008919577168183374)) (node (node (lf 990895282853224596) (lf 9298140915524447191126) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 59928551710789) (lf 8560262131081817030716) (lf 59928551710789) (lf 59928551710789)) (lf 13872496543862660726840) (lf 8265006121918684200988)) (node (node (lf 11142328850567594819598) (lf 111059801817096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 64327403610181) (lf 3211559) (lf 1008918473160097832))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 9002983966861419020308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 794719) (lf 3539313)) (node (node (lf 14563860617) (lf 138552827412566) (lf 14563860617) (lf 14563860617)) (node (lf 1630403) (lf 118761349382226) (lf 1630403) (lf 1630403)) (lf 62129722712109) (lf 98965710602256)) (node (node (lf 6509830161) (lf 120952655151116) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 9003056050843736145988) (lf 120960038027460) (lf 120960038027460)) (lf 2072701) (lf 7896134290838605381660)) (node (node (lf 92487031301390908245950482) (lf 12616957964) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 118761685926086) (lf 3350935) (lf 1135006070465789996)))) (node (node (node (node (lf 1204357) (lf 14362001452) (lf 1204357) (lf 1204357)) (node (lf 11363716799950966136882) (lf 1044942872669356044) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 121510733439179) (lf 3244363)) (node (node (lf 13892706443) (lf 112163071557696) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860077) (lf 115460130095146) (lf 68723570860077) (lf 68723570860077)) (lf 1990887) (lf 1080953530431176720)) (node (node (lf 6107144219) (lf 9150548943038434689100) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 8117414170323392626744) (lf 118211393151111) (lf 118211393151111)) (lf 16309182643) (lf 1116971880478834704)) (node (node (lf 100617059360903) (lf 884831) (lf 100617059360903) (lf 100617059360903)) (lf 1513271053890732108) (lf 2040049) (lf 138546786959400))) (node (node (node (lf 13221568645) (lf 1135026961187029036) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 111060607123476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68725718605901) (lf 3277145)) (node (node (lf 12013723795) (lf 8855401031261475225664) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 111063023042616) (lf 139100906021045) (lf 139100906021045)) (lf 1892455) (lf 102265520816186)) (node (node (lf 85837127663781805736280084) (lf 9150593980134220103758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 972878681830260792) (lf 129207314800843) (lf 129207314800843)) (lf 1135041812513980596) (lf 10469343260)) (node (node (lf 102816082649227) (lf 118754504335448) (lf 102816082649227) (lf 102816082649227)) (lf 48933972369477) (lf 3326217) (lf 1116998268757737512))) (node (node (node (lf 1188959098322862084) (lf 131953475846196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524816023605) (lf 7969876226739257507860) (lf 66524816023605) (lf 66524816023605)) (lf 139103322218715) (lf 3309923)) (node (node (lf 5838921751) (lf 131955220676686) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702584) (lf 111063828348996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117024664621465828) (lf 1080987066810892384)) (node (node (lf 778267) (lf 9298239994716249522262) (lf 778267) (lf 778267)) (node (lf 6241755205) (lf 8117477227315245695044) (lf 6241755205) (lf 6241755205)) (lf 16712114361) (lf 10469670940)) (node (node (lf 96218677297294) (lf 127552476479496) (lf 96218677297294) (lf 96218677297294)) (lf 51132995510293) (lf 3424553) (lf 981902372551442472))) (node (node (node (lf 909820593553129611) (lf 7896134305132256542774) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399583387) (lf 101166210285606) (lf 103916399583387) (lf 103916399583387)) (lf 1843297) (lf 3252619)) (node (node (lf 14563942549) (lf 138553095848026) (lf 14563942549) (lf 14563942549)) (node (lf 11953940565911115702338) (lf 127557845188696) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 68726792233005) (lf 8265006115321614434320)) (node (node (lf 12953329821) (lf 882786897200971796) (lf 12953329821) (lf 12953329821)) (node (lf 7449731143) (lf 9002984000946279481426) (lf 7449731143) (lf 7449731143)) (lf 68726792364093) (lf 8043744272225569259548)) (node (node (lf 133602945179827) (lf 14093533196) (lf 133602945179827) (lf 133602945179827)) (lf 118211594469526) (lf 3506497) (lf 1008906378532012076)))) (node (node (node (node (lf 1335431) (lf 16643981356) (lf 1335431) (lf 1335431)) (node (lf 134702859460787) (lf 111057922768908) (lf 134702859460787) (lf 134702859460787)) (lf 120960977617098) (lf 3211601)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (node (lf 68723839311925) (lf 11409391658) (lf 68723839311925) (lf 68723839311925)) (lf 1990819) (lf 112161125400616)) (node (node (lf 12550643867) (lf 9150593979034708475980) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 7453367412465659838520) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727597867061) (lf 9298122862643030704144)) (node (node (lf 1035923583015338118) (lf 972885278027612228) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 50033618231379) (lf 1974465) (lf 864790088797028392))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 101167352135846) (lf 9932996628) (lf 101167352135846) (lf 101167352135846)) (lf 68725987057749) (lf 3539291)) (node (node (lf 14161436819) (lf 113263388508236) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472861) (lf 127555697705016) (lf 139101174472861) (lf 139101174472861)) (lf 15638257863) (lf 13691805772)) (node (node (lf 121508719730843) (lf 9298276019115222040654) (lf 121508719730843) (lf 121508719730843)) (node (lf 8634004080183119200394) (lf 9003056044246666379320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986667575) (lf 1134992876326191132)) (node (node (lf 1053937981793255562) (lf 9126903816) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 64327672045651) (lf 3178773) (lf 688168))) (node (node (node (lf 1188972292932182020) (lf 7084387493895012302902) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 12416639157) (lf 9002893894868871446548) (lf 12416639157) (lf 12416639157)) (lf 139103322218701) (lf 3228009)) (node (node (lf 1761431) (lf 14630469716) (lf 1761431) (lf 1761431)) (node (lf 12953559225) (lf 134153572876356) (lf 12953559225) (lf 12953559225)) (lf 136355549880550) (lf 9297861653864642740240)) (node (node (lf 1269911) (lf 9127583752) (lf 1269911) (lf 1269911)) (node (lf 6241755149) (lf 8560235113882099269700) (lf 6241755149) (lf 6241755149)) (lf 16712016089) (lf 136349911810076)) (node (node (lf 16174817425) (lf 6936804508817045258248) (lf 16174817425) (lf 16174817425)) (lf 48934106587207) (lf 3277107) (lf 11677319212))) (node (node (node (lf 42334217707533) (lf 105565599039546) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366643826842) (lf 111061815083046) (lf 103366643826842) (lf 103366643826842)) (lf 15101304993) (lf 3539321)) (node (node (lf 12416458889) (lf 136355548954736) (lf 12416458889) (lf 12416458889)) (node (lf 125907840311429) (lf 14764834908) (lf 125907840311429) (lf 125907840311429)) (lf 110016824881924623227781164) (lf 119856431841296)) (node (node (lf 1843361) (lf 1044916484390510612) (lf 1843361) (lf 1843361)) (node (lf 13893189774) (lf 9003002018643323879512) (lf 13893189774) (lf 13893189774)) (lf 16980353213) (lf 9298140883638609985564)) (node (node (lf 8929061901273685835922) (lf 884748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 66526963769431) (lf 3195205) (lf 102260219002924))))) (node (node (node (node (node (lf 90117) (lf 105558753935404) (lf 90117) (lf 90117)) (node (lf 33538661834773) (lf 882806686598234124) (lf 33538661834773) (lf 33538661834773)) (lf 15101272279) (lf 3162439)) (node (node (lf 3154255887) (lf 12482936890) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026797) (lf 134151559610406) (lf 35738222026797) (lf 35738222026797)) (lf 106994141370981130044981282) (lf 3539325)) (node (node (lf 972865490509791368) (lf 9150512914241415659596) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1026932878448541828) (lf 6789167522324991524902) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584194665) (lf 918813494458548240)) (node (node (lf 1368227) (lf 13154115652) (lf 1368227) (lf 1368227)) (lf 7584096335) (lf 974943) (lf 105557411594280))) (node (node (node (lf 872488965) (lf 1135020364117164076) (lf 872488965) (lf 872488965)) (node (lf 846777897163571348) (lf 91269397528596) (lf 846777897163571348) (lf 846777897163571348)) (lf 53332555817045) (lf 3227987)) (node (node (lf 3422724115) (lf 9150503900445091135552) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 118759201898546) (lf 68723570810925) (lf 68723570810925)) (lf 7047258181) (lf 10939433004)) (node (node (lf 14698111115) (lf 1080977167783460942) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 882806689282687032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905641320629) (lf 810733698323644444)) (node (node (lf 57727112241161) (lf 111057922941002) (lf 57727112241161) (lf 57727112241161)) (lf 102158438020456222074355730) (lf 3227907) (lf 918834384642424872))) (node (node (node (lf 11208351879) (lf 102266661453876) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558581) (lf 8117396136133673811988) (lf 35737953558581) (lf 35737953558581)) (lf 68725718556749) (lf 3408225)) (node (node (lf 83418980840616371454885892) (lf 131955086458956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1135012671898681500) (lf 115461338054716) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 66527500754985) (lf 16644333688)) (node (node (lf 990879889489084564) (lf 1135030259721961556) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7315497035) (lf 7969939299124273365052) (lf 7315497035) (lf 7315497035)) (lf 66527500640313) (lf 8264979100320919928860)) (node (node (lf 59927477723149) (lf 101164197019656) (lf 59927477723149) (lf 59927477723149)) (lf 51133264076869) (lf 3490077) (lf 16643981352))) (node (node (node (lf 5033271307) (lf 113261912113206) (lf 5033271307) (lf 5033271307)) (node (lf 16711688377) (lf 9002956945263654748180) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811278492) (lf 3309933)) (node (node (lf 12416376981) (lf 119861129461846) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 127556905664586) (lf 614467) (lf 614467)) (lf 15772246187) (lf 1116971880478474256)) (node (node (lf 4362346525) (lf 108858027065356) (lf 4362346525) (lf 4362346525)) (node (lf 120960038027460) (lf 990899677409542212) (lf 120960038027460) (lf 120960038027460)) (lf 8389615707) (lf 8265060165114212745244)) (node (node (lf 16107700368) (lf 11408850956) (lf 16107700368) (lf 16107700368)) (lf 119311441748119) (lf 3359031) (lf 12080021548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524332597) (lf 101162317971468) (lf 64325524332597) (lf 64325524332597)) (lf 1794139) (lf 3342663)) (node (node (lf 11745239183) (lf 138550948364346) (lf 11745239183) (lf 11745239183)) (node (lf 33539064504349) (lf 107763548586026) (lf 33539064504349) (lf 33539064504349)) (lf 1876163) (lf 10939924496)) (node (node (lf 972878685320413320) (lf 1008918473160163404) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12027736550504384708614) (lf 9002983976757023670310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7852679219) (lf 9150512881256066826256)) (node (node (lf 30239724216359) (lf 14496292952) (lf 30239724216359) (lf 30239724216359)) (lf 6510190609) (lf 2072817) (lf 123151745122344))) (node (node (node (lf 4630618117) (lf 136347495596076) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 103364025614356) (lf 1499191) (lf 1499191)) (lf 51133398294605) (lf 3424599)) (node (node (lf 10403094675) (lf 9298086860234290741312) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187741) (lf 103366441533496) (lf 106115557187741) (lf 106115557187741)) (lf 16443580645) (lf 12215148598)) (node (node (lf 18143888187405) (lf 8265105228598277226574) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 8117513249515194957880) (lf 129206509478091) (lf 129206509478091)) (lf 9298276040563618513076) (lf 810733698323677212)) (node (node (lf 32438747504683) (lf 115455969452114) (lf 32438747504683) (lf 32438747504683)) (lf 981902380672499858) (lf 3350935) (lf 12885426216))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023607) (lf 7969840197942238478356) (lf 66524816023607) (lf 66524816023607)) (lf 105181121531399715726983244) (lf 3539297)) (node (node (lf 12147990677) (lf 117661569302606) (lf 12147990677) (lf 12147990677)) (node (lf 516143) (lf 12617351228) (lf 516143) (lf 516143)) (lf 13282160193960349040680) (lf 1080977171206242382)) (node (node (lf 270359) (lf 8855446079352376918102) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 9002983988851651575868) (lf 42336231399437) (lf 42336231399437)) (lf 13872496542763149099064) (lf 9298023790048298139676)) (node (node (lf 11745452199) (lf 115457848393736) (lf 11745452199) (lf 11745452199)) (lf 48933972254741) (lf 3260711) (lf 1117004865827602472))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 9003001981259928535060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 778331) (lf 3178869)) (node (node (lf 14564139159) (lf 123159932829786) (lf 14564139159) (lf 14564139159)) (node (lf 1663171) (lf 127557442535506) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 100065222246416)) (node (node (lf 6510092321) (lf 127550328922124) (lf 6510092321) (lf 6510092321)) (node (lf 14765629636) (lf 1098986069003436100) (lf 14765629636) (lf 14765629636)) (lf 68727329366109) (lf 9150512887853136592924)) (node (node (lf 92487031319405306755432466) (lf 13153894412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 972895731106496662) (lf 3375425) (lf 864791188308672556)))) (node (node (node (node (lf 1335429) (lf 14630469676) (lf 1335429) (lf 1335429)) (node (lf 103916265447603) (lf 107759387836428) (lf 103916265447603) (lf 103916265447603)) (lf 121510733439131) (lf 3293515)) (node (node (lf 11745222791) (lf 113262583201856) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860061) (lf 118758665027626) (lf 68723570860061) (lf 68723570860061)) (lf 1892515) (lf 100066497314856)) (node (node (lf 6107389979) (lf 9298122895628379537484) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 8560136028093227171896) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2007157) (lf 8265105194513416765456)) (node (node (lf 127005875298439) (lf 16375513183) (lf 127005875298439) (lf 127005875298439)) (lf 1513262256589733904) (lf 2040033) (lf 11677319208))) (node (node (node (lf 13221666949) (lf 1117015860944044076) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 118757188632596) (lf 101717107957927) (lf 101717107957927)) (lf 51133398229021) (lf 3359067)) (node (node (lf 14161207443) (lf 8265123235300205346880) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021021) (lf 115461069619256) (lf 139100906021021) (lf 139100906021021)) (lf 7047274567) (lf 105564055699520)) (node (node (lf 85837127663781805736280076) (lf 9298167932724164952142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416439435) (lf 9002983986652628320312) (lf 120410416439435) (lf 120410416439435)) (lf 1135043461982748852) (lf 85767544471580)) (node (node (lf 129204361715851) (lf 1044956066809110620) (lf 129204361715851) (lf 129204361715851)) (lf 64327403610195) (lf 3178765) (lf 1135012667535654952))) (node (node (node (lf 9740061023700435124228) (lf 136351522422836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279119913) (lf 8117450179329202356244) (lf 66524279119913) (lf 66524279119913)) (lf 123709890977949) (lf 3342691)) (node (node (lf 1237139) (lf 136353267253326) (lf 1237139) (lf 1237139)) (node (lf 11806208975238779568160) (lf 118760409858116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1117024664621465828) (lf 7084252365015470014480)) (node (node (lf 1319067) (lf 9150593986731289870426) (lf 1319067) (lf 1319067)) (node (lf 7315497029) (lf 909834884116725828) (lf 7315497029) (lf 7315497029)) (lf 136905641238745) (lf 119857237147676)) (node (node (lf 12953444497) (lf 9127690248) (lf 12953444497) (lf 12953444497)) (lf 64327672045589) (lf 3326251) (lf 1008923970718318632))) (node (node (node (lf 24740152582155) (lf 1116992771199762486) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816351084699) (lf 103365233573926) (lf 102816351084699) (lf 102816351084699)) (lf 6510321753) (lf 3375481)) (node (node (lf 12416360585) (lf 131956428636256) (lf 12416360585) (lf 12416360585)) (node (lf 11953940561512599404548) (lf 14496399448) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 110016824881924623630630988) (lf 112159850332176)) (node (node (lf 15100813469) (lf 945837291984273428) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 9003002015344788996178) (lf 113813078204559) (lf 113813078204559)) (lf 14020088513050675216444) (lf 8265105201110486532124)) (node (node (lf 6863008549520194945170) (lf 14496235532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777753) (lf 3522881) (lf 1116992771199516716)))) (node (node (node (node (lf 1204363) (lf 16912449580) (lf 1204363) (lf 1204363)) (node (lf 134702322573461) (lf 990910671452045324) (lf 134702322573461) (lf 134702322573461)) (lf 120960977617050) (lf 3244369)) (node (node (lf 1140957193) (lf 131954281152576) (lf 1140957193) (lf 1140957193)) (node (lf 35738221912093) (lf 134151828045866) (lf 35738221912093) (lf 35738221912093)) (lf 8929278100447367282850) (lf 10939433000)) (node (node (lf 14698127515) (lf 9298167931624653324364) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 7748515317645549535288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528305913909) (lf 9150593946049359642640)) (node (node (lf 1035927981061849222) (lf 990899676537126980) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 50033483997203) (lf 1843393) (lf 12080021544))) (node (node (node (lf 9597689991) (lf 11677630510) (lf 9597689991) (lf 9597689991)) (node (lf 101167352135830) (lf 134150351650836) (lf 101167352135830) (lf 101167352135830)) (lf 53332555767837) (lf 3244381)) (node (node (lf 7748434236364146507923) (lf 13690896460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100905971869) (lf 12348915768) (lf 139100905971869) (lf 139100905971869)) (lf 15638257831) (lf 13825761358)) (node (node (lf 121506840682645) (lf 1008923970718318676) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058123378647646346) (lf 1098979471933669432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2039929) (lf 6862999529118679597084)) (node (node (lf 1053944578863022218) (lf 828737101985054728) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 51132995624981) (lf 3195157) (lf 14362001448))) (node (node (node (lf 9731907719) (lf 105565330604086) (lf 9731907719) (lf 9731907719)) (node (lf 12953526455) (lf 7969939277134040809492) (lf 12953526455) (lf 12953526455)) (lf 123709890863261) (lf 3309929)) (node (node (lf 12282159251) (lf 15033172052) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 111063962566726) (lf 1581245) (lf 1581245)) (lf 136355549880548) (lf 9664004112)) (node (node (lf 1269903) (lf 990866691188293640) (lf 1269903) (lf 1269903)) (node (lf 7315496973) (lf 945863681135755332) (lf 7315496973) (lf 7315496973)) (lf 16712016057) (lf 138548935098396)) (node (node (lf 12886327440) (lf 7231952413996934955016) (lf 12886327440) (lf 12886327440)) (lf 103367511432038939215151174) (lf 3309875) (lf 918829986595848236))) (node (node (node (lf 42334217805837) (lf 8265006138411358617658) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366643761306) (lf 118758396592166) (lf 103366643761306) (lf 103366643761306)) (lf 123709823844512) (lf 3187075)) (node (node (lf 14563942537) (lf 138554572243056) (lf 14563942537) (lf 14563942537)) (node (lf 125358017388738) (lf 134155183489116) (lf 125358017388738) (lf 125358017388738)) (lf 7584211023) (lf 123154966773776)) (node (node (lf 15100813457) (lf 81371108990996) (lf 15100813457) (lf 15100813457)) (node (lf 13893157006) (lf 9003056061838852423768) (lf 13893157006) (lf 13893157006)) (lf 139104664395965) (lf 9298167905236374257692)) (node (node (lf 1482805) (lf 16375513100) (lf 1482805) (lf 1482805)) (lf 66526963769429) (lf 3227973) (lf 1008908577555300396))))) (node (node (node (node (node (lf 548869) (lf 1008911876090232876) (lf 548869) (lf 548869)) (node (lf 64325524299827) (lf 909828284765110284) (lf 64325524299827) (lf 64325524299827)) (lf 16711885015) (lf 3211591)) (node (node (lf 5301985295) (lf 123157785346106) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 97867943788586) (lf 35738222026781) (lf 35738222026781)) (lf 1892581) (lf 3359103)) (node (node (lf 972878685320429716) (lf 9298086866831360507980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630279) (lf 6936804525309719674918) (lf 1630279) (lf 1630279)) (lf 1657386792662171752) (lf 8265060158517142978576)) (node (node (lf 1400995) (lf 13288333382) (lf 1400995) (lf 1400995)) (lf 6510206993) (lf 909407) (lf 360488))) (node (node (node (lf 1409359877) (lf 117653516222508) (lf 1409359877) (lf 1409359877)) (node (lf 1098979476296319124) (lf 93468420816916) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 53332555817037) (lf 3277139)) (node (node (lf 5570207763) (lf 927847081992372288) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810909) (lf 127555295051826) (lf 68723570810909) (lf 68723570810909)) (lf 7852630117) (lf 11678277678)) (node (node (lf 14698373275) (lf 1117005965339295822) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 9002893914660080746552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104933028021) (lf 837755296490520604)) (node (node (lf 57728185999369) (lf 972892974609006674) (lf 57728185999369) (lf 57728185999369)) (lf 133605361377491) (lf 3285391) (lf 1008906378532012072))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 31339772813353) (lf 8560117993903508357140) (lf 31339772813353) (lf 31339772813353)) (lf 51132995575837) (lf 3440993)) (node (node (lf 10537312403) (lf 136353133035596) (lf 10537312403) (lf 10537312403)) (node (lf 532543) (lf 118759872987196) (lf 532543) (lf 532543)) (lf 66528037642281) (lf 112155823800355)) (node (node (lf 990895282853224602) (lf 8855419057754612645974) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5167996941) (lf 9002956967253887303740) (lf 5167996941) (lf 5167996941)) (lf 13872496543863466164280) (lf 9297996768450533867548)) (node (node (lf 1433647) (lf 103363220307976) (lf 1433647) (lf 1433647)) (lf 64327672078421) (lf 3522845) (lf 16912449576))) (node (node (node (lf 5033517067) (lf 12214501430) (lf 5033517067) (lf 5033517067)) (node (lf 1116998273120780468) (lf 8117540251321749930004) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1135028616763637916) (lf 3342701)) (node (node (lf 14563860629) (lf 123159664394326) (lf 14563860629) (lf 14563860629)) (node (lf 680003) (lf 13556875338) (lf 680003) (lf 680003)) (lf 15772237994) (lf 9664036880)) (node (node (lf 6509830173) (lf 115455096930316) (lf 6509830173) (lf 6509830173)) (node (lf 13758972100) (lf 9003002007648207601732) (lf 13758972100) (lf 13758972100)) (lf 8389615675) (lf 9298077833243826683932)) (node (node (lf 1466419) (lf 11945787404) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3359035) (lf 98961684070444)))) (node (node (node (node (lf 1106053) (lf 13825065004) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 909834881834975244) (lf 64325255864341) (lf 64325255864341)) (lf 104576584825608357357961242) (lf 3162443)) (node (node (lf 13892722831) (lf 8043744288718243676218) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860085) (lf 108863060230186) (lf 68723570860085) (lf 68723570860085)) (lf 1876131) (lf 927831143100301328)) (node (node (lf 1269787) (lf 1135019264605585484) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 8560118010396182773810) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16443662547) (lf 963849490866536464)) (node (node (lf 88859811084653856798556166) (lf 14764728412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7583932433) (lf 2072801) (lf 131948911886376))) (node (node (node (lf 4630683653) (lf 138546787287084) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 107762072190996) (lf 31339772796967) (lf 31339772796967)) (lf 68725718605909) (lf 3178841)) (node (node (lf 12013707411) (lf 8043744292016778559552) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 107764488110136) (lf 139101174472891) (lf 139101174472891)) (lf 15638241477) (lf 864793393975787578)) (node (node (lf 33537050976269) (lf 9150548944137946316878) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 8560235107285029503032) (lf 113813212455051) (lf 113813212455051)) (lf 1135043461982863540) (lf 837755296490553372)) (node (node (lf 90068884478223274941366282) (lf 990910671653404760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1089988771729391762) (lf 3211529) (lf 918839882200645672))) (node (node (node (lf 1122313) (lf 119858847760436) (lf 1122313) (lf 1122313)) (node (lf 66524279136297) (lf 9002857866071852417044) (lf 66524279136297) (lf 66524279136297)) (lf 105181121531399715726917660) (lf 3162467)) (node (node (lf 12147925125) (lf 119860592590926) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 134153036005436) (lf 1581121) (lf 1581121)) (lf 13282196222757368004648) (lf 119857706909780)) (node (node (lf 778273) (lf 9150593984532266614870) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 9003002003250161090620) (lf 59929625469003) (lf 59929625469003)) (lf 16712114409) (lf 112160655638556)) (node (node (lf 11745452175) (lf 118756383326216) (lf 11745452175) (lf 11745452175)) (lf 64327403610133) (lf 3309863) (lf 1008919572671741992))) (node (node (node (lf 13624369291) (lf 7896125297933001785398) (lf 13624369291) (lf 13624369291)) (node (lf 103916399648939) (lf 9003056024455457079316) (lf 103916399648939) (lf 103916399648939)) (lf 778327) (lf 3309941)) (node (node (lf 10805747849) (lf 131956025983066) (lf 10805747849) (lf 10805747849)) (node (lf 1728707) (lf 14093746258) (lf 1728707) (lf 1728707)) (lf 68727060930605) (lf 102264245534736)) (node (node (lf 1319069) (lf 7248535564) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 8117540285406610391122) (lf 1695823) (lf 1695823)) (lf 68727329366077) (lf 981870486714220572)) (node (node (lf 102816619602099) (lf 13288128524) (lf 102816619602099) (lf 102816619602099)) (lf 118761685926038) (lf 3408193) (lf 12214255660)))) (node (node (node (node (lf 1138823) (lf 15033172012) (lf 1138823) (lf 1138823)) (node (lf 101716973740181) (lf 1098986069003108364) (lf 101716973740181) (lf 101716973740181)) (lf 121510733373595) (lf 3342667)) (node (node (lf 13892706439) (lf 12885590080) (lf 13892706439) (lf 13892706439)) (node (lf 35738221977645) (lf 120957688315946) (lf 35738221977645) (lf 35738221977645)) (lf 1990891) (lf 105564055535656)) (node (node (lf 10537361555) (lf 8265123241897275113548) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 846777892263657528) (lf 963883583311200390) (lf 963883583311200390)) (lf 68727329415253) (lf 8855401004873196158992)) (node (node (lf 819750800901554310) (lf 909834883244310596) (lf 819750800901554310) (lf 819750800901554310)) (lf 1513271052682756112) (lf 2040001) (lf 819754091852234792))) (node (node (node (lf 2617319431) (lf 1135030259721961516) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 120956211920916) (lf 101717107859607) (lf 101717107859607)) (lf 68725718605853) (lf 3391835)) (node (node (lf 12013756563) (lf 9150593972437638709312) (lf 12013756563) (lf 12013756563)) (node (lf 106115557138589) (lf 118759604551736) (lf 106115557138589) (lf 106115557138589)) (lf 7047274535) (lf 13690830883)) (node (node (lf 103914386186389) (lf 9150666037728258162766) (lf 103914386186389) (lf 103914386186389)) (node (lf 8634058124478226456770) (lf 990893080339775544) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8121147479) (lf 981870486713892892)) (node (node (lf 837765199679471754) (lf 120953527591004) (lf 837765199679471754) (lf 837765199679471754)) (lf 48933972369429) (lf 3293453) (lf 13690830888))) (node (node (node (lf 1188972292462395396) (lf 138550545711156) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 66524816023593) (lf 8560172037099036901396) (lf 66524816023593) (lf 66524816023593)) (lf 139103053766861) (lf 3178857)) (node (node (lf 1237127) (lf 138552290541646) (lf 1237127) (lf 1237127)) (node (lf 1441187619047702560) (lf 127556503011396) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 131957033582820) (lf 85771570872336)) (node (node (lf 1319063) (lf 9298167939321234718810) (lf 1319063) (lf 1319063)) (node (lf 5167947789) (lf 7969939303522319876164) (lf 5167947789) (lf 5167947789)) (lf 136905641238713) (lf 123155772080156)) (node (node (lf 16174817455) (lf 134149546344456) (lf 16174817455) (lf 16174817455)) (lf 64327135043605) (lf 3359023) (lf 1008926169741606952))) (node (node (node (lf 24740957921293) (lf 8043744286519220420662) (lf 24740957921293) (lf 24740957921293)) (node (lf 846779546229620890) (lf 107763280150566) (lf 846779546229620890) (lf 846779546229620890)) (lf 12986944728738600517664) (lf 3424633)) (node (node (lf 14563844233) (lf 136354475212896) (lf 14563844233) (lf 14563844233)) (node (lf 11953940565910645915652) (lf 134154915053656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110016382146554406048989228) (lf 113259361976336)) (node (node (lf 1319057) (lf 972858889748545556) (lf 1319057) (lf 1319057)) (node (lf 13893189830) (lf 9003056058540317540434) (lf 13893189830) (lf 13893189830)) (lf 14020088513050138345532) (lf 8855401011470265925660)) (node (node (lf 8929043885775664726162) (lf 14764703756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287348821) (lf 3547567) (lf 864793387331960876)))) (node (node (node (node (lf 1335443) (lf 1080976068271767596) (lf 1335443) (lf 1335443)) (node (lf 103916265447573) (lf 120953527566348) (lf 103916265447573) (lf 103916265447573)) (lf 120960977551514) (lf 3260753)) (node (node (lf 9731956873) (lf 136352327729216) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311917) (lf 101167015591986) (lf 68723839311917) (lf 68723839311917)) (lf 1876069) (lf 136350381572136)) (node (node (lf 12550627475) (lf 9150666036628746534988) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 7969876246530466807864) (lf 1663051) (lf 1663051)) (lf 68727329169461) (lf 9150666003643397701648)) (node (node (lf 8486322024707295297670) (lf 1044942872669577284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 102158438020456222141603906) (lf 3187075) (lf 1135006070465789992))) (node (node (node (lf 10134560903) (lf 123156980039726) (lf 10134560903) (lf 10134560903)) (node (lf 101167352037526) (lf 7231952420594004721684) (lf 101167352037526) (lf 101167352037526)) (lf 68725987057741) (lf 3277149)) (node (node (lf 1220629) (lf 117661435084876) (lf 1220629) (lf 1220629)) (node (lf 864795044787683484) (lf 134152767569976) (lf 864795044787683484) (lf 864795044787683484)) (lf 15503777959) (lf 688163)) (node (node (lf 121508719763613) (lf 1135024762163740756) (lf 121508719763613) (lf 121508719763613)) (node (lf 8634058124478159274122) (lf 7748515319844572790844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528306077785) (lf 98966515908636)) (node (node (lf 33538124898317) (lf 81372987424776) (lf 33538124898317) (lf 33538124898317)) (lf 64327135158341) (lf 3293461) (lf 14630469672))) (node (node (node (lf 9731907717) (lf 7527136373262611120182) (lf 9731907717) (lf 9731907717)) (node (lf 16711622839) (lf 8117513229723985657876) (lf 16711622839) (lf 16711622839)) (lf 139103053652125) (lf 3342697)) (node (node (lf 12282159239) (lf 16107044948) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 120959567364166) (lf 1581241) (lf 1581241)) (lf 7315742795) (lf 918813493921382416)) (node (node (lf 1237135) (lf 81370235961356) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 9002956971651933814852) (lf 59929625468997) (lf 59929625468997)) (lf 16711884985) (lf 918820091528314908)) (node (node (lf 16107700398) (lf 8560117987306438590472) (lf 16107700398) (lf 16107700398)) (lf 103366625961301253300994070) (lf 3326259) (lf 819754091852234796))) (node (node (node (lf 81000833945388945089052676) (lf 9298023806540972556346) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816283967642) (lf 120957419880486) (lf 102816283967642) (lf 102816283967642)) (lf 876645) (lf 3219847)) (node (node (lf 14564139169) (lf 138555109113976) (lf 14564139169) (lf 14564139169)) (node (lf 112163408068740) (lf 15570141288) (lf 112163408068740) (lf 112163408068740)) (lf 7584210991) (lf 131951059927056)) (node (node (lf 319523) (lf 11409285162) (lf 319523) (lf 319523)) (node (lf 6510207053) (lf 1044956067077619804) (lf 6510207053) (lf 6510207053)) (lf 139104597278908) (lf 98959536521256)) (node (node (lf 33538930286643) (lf 828753594659684364) (lf 33538930286643) (lf 33538930286643)) (lf 12691900407449987498068) (lf 3260741) (lf 1135009369000722476))))) (node (node (node (node (node (lf 90119) (lf 1116998268757737516) (lf 90119) (lf 90119)) (node (lf 64324987412501) (lf 972878680487821324) (lf 64324987412501) (lf 64324987412501)) (lf 16711950553) (lf 3227975)) (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311931) (lf 101166478721066) (lf 68723839311931) (lf 68723839311931)) (lf 1925349) (lf 3383707)) (node (node (lf 972878684649324680) (lf 963882476215369804) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12027736550504854511682) (lf 8560118003799113007142) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1974505) (lf 9150503874056812068880)) (node (node (lf 1466531) (lf 13556768842) (lf 1466531) (lf 1466531)) (lf 7583948817) (lf 14093861976347205419070) (lf 113254932512808))) (node (node (node (lf 4630585349) (lf 119852807913516) (lf 4630585349) (lf 4630585349)) (node (lf 1098981675319574676) (lf 97866467393556) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 68725987057755) (lf 3342675)) (node (node (lf 5570453523) (lf 7896134310629814681664) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 11946262578) (lf 68723570745373) (lf 68723570745373)) (lf 7315693637) (lf 819754099167117364)) (node (node (lf 8043618171440365453450) (lf 1135020364117213262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 909828287046959160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136905641205941) (lf 10469310492)) (node (node (lf 10920940896786378440712) (lf 990907373118521426) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 120410953375891) (lf 3293443) (lf 1116992771199516712))) (node (node (node (lf 11208417415) (lf 113261777895476) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136309) (lf 9002839851673342902292) (lf 66524279136309) (lf 66524279136309)) (lf 68725718556701) (lf 3490145)) (node (node (lf 12147925139) (lf 138552156323916) (lf 12147925139) (lf 12147925139)) (node (lf 516155) (lf 120958896275516) (lf 516155) (lf 516155)) (lf 13282196226605860044900) (lf 1008918477656555596)) (node (node (lf 990895282651873428) (lf 9150566962934502342742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 51132458688581) (lf 8117540273311982485564) (lf 51132458688581) (lf 51132458688581)) (lf 13872496543863466033208) (lf 105563585773596)) (node (node (lf 11142328850567594852366) (lf 108860778528776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 51133264076821) (lf 3162407) (lf 927853678659469352))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 972858890620960788) (lf 1531963) (lf 1531963)) (lf 1135030266232406172) (lf 3285391)) (node (node (lf 12416376969) (lf 136353804124246) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 134153975529546) (lf 1614019) (lf 1614019)) (lf 62129722712141) (lf 918813493921415184)) (node (node (lf 4362346513) (lf 118753631862796) (lf 4362346513) (lf 4362346513)) (node (lf 14765629642) (lf 1044942872938086468) (lf 14765629642) (lf 14765629642)) (lf 8255135803) (lf 927827290783072284)) (node (node (lf 32439284441139) (lf 12348489740) (lf 32439284441139) (lf 32439284441139)) (lf 118211661586583) (lf 3391803) (lf 1008905279020367916)))) (node (node (node (node (lf 1138821) (lf 688172) (lf 1138821) (lf 1138821)) (node (lf 64325524299797) (lf 990899676335603724) (lf 64325524299797) (lf 64325524299797)) (lf 104576584825608357357895706) (lf 3195211)) (node (node (lf 11745222795) (lf 9298167921729048674362) (lf 11745222795) (lf 11745222795)) (node (lf 33539064438813) (lf 111062083518506) (lf 33539064438813) (lf 33539064438813)) (lf 1925351) (lf 1008895936393117712)) (node (node (lf 3959660571) (lf 8855401037858544992332) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 7969840217733447778360) (lf 127008023109831) (lf 127008023109831)) (lf 16443662515) (lf 1008885487811330064)) (node (node (lf 88859811120682653817520134) (lf 15570108511) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7584096273) (lf 2072769) (lf 136347495268392))) (node (node (node (lf 10000343173) (lf 1008926169741606956) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 108861583835156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 51133398294557) (lf 3211609)) (node (node (lf 14161191059) (lf 8265105220901695832128) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665309) (lf 108863999754296) (lf 103916399665309) (lf 103916399665309)) (lf 16443547845) (lf 12483584058)) (node (node (lf 51129237020685) (lf 9298122896727891165262) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410282221707) (lf 9002956965054864048184) (lf 120410282221707) (lf 120410282221707)) (lf 1117027414004498612) (lf 864776894657429532)) (node (node (lf 90068884532266470469812234) (lf 1044953867785855064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1089990970752647314) (lf 3293449) (lf 1008911876090232872))) (node (node (node (lf 9740061023700435124228) (lf 123157382692916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 7748515297854340235284) (lf 35737953542185) (lf 35737953542185)) (lf 123709890977997) (lf 3195235)) (node (node (lf 810733704834072708) (lf 123159127523406) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806208975238779568160) (lf 108864805060676) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13282196226605860028456) (lf 123156241842260)) (node (node (lf 221207) (lf 9298167937122211463254) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 9003056046445689634876) (lf 59928551710733) (lf 59928551710733)) (lf 16712114393) (lf 113260167282716)) (node (node (lf 11745419407) (lf 120955406614536) (lf 11745419407) (lf 11745419407)) (lf 64327672045637) (lf 3326247) (lf 1135020364117164072))) (node (node (node (lf 13624500363) (lf 9150503894947532996662) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648923) (lf 93469628776486) (lf 103916399648923) (lf 103916399648923)) (lf 778319) (lf 3342709)) (node (node (lf 12416458901) (lf 136354072559706) (lf 12416458901) (lf 12416458901)) (node (lf 1613893) (lf 120960775323736) (lf 1613893) (lf 1613893)) (lf 62129722466349) (lf 105562780467216)) (node (node (lf 10805813393) (lf 9932890132) (lf 10805813393) (lf 10805813393)) (node (lf 5302214727) (lf 972892975481421906) (lf 5302214727) (lf 5302214727)) (lf 68727329235005) (lf 1008892084881096732)) (node (node (lf 100617462112403) (lf 13556596748) (lf 100617462112403) (lf 100617462112403)) (lf 118761685827734) (lf 3440961) (lf 918834384642424876)))) (node (node (node (node (lf 1204359) (lf 16107044908) (lf 1204359) (lf 1204359)) (node (lf 103915996995733) (lf 990902974870536204) (lf 103915996995733) (lf 103915996995733)) (lf 120410684874907) (lf 3178833)) (node (node (lf 13892968591) (lf 119859653066816) (lf 13892968591) (lf 13892968591)) (node (lf 35738221977629) (lf 127554758180906) (lf 35738221977629) (lf 35738221977629)) (lf 1925283) (lf 1335336)) (node (node (lf 10537361547) (lf 9298140910026889052236) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 9002857885863061717048) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727597867093) (lf 9150548910053085855760)) (node (node (lf 1035927981531652258) (lf 945863680263340100) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1513271053890715664) (lf 1974497) (lf 837768490630152232))) (node (node (node (lf 4764803079) (lf 98967723868206) (lf 4764803079) (lf 4764803079)) (node (lf 828762948696850582) (lf 127553281785876) (lf 828762948696850582) (lf 828762948696850582)) (lf 53332555767885) (lf 3490139)) (node (node (lf 14161240211) (lf 9298167925027583557696) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472885) (lf 120958627840056) (lf 139101174472885) (lf 139101174472885)) (lf 6912794663) (lf 13691543628)) (node (node (lf 121506572230805) (lf 9298239990318203011150) (lf 121506572230805) (lf 121506572230805)) (node (lf 8043708269824413548682) (lf 9003002001051137835064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 1008892084880769052)) (node (node (lf 1053944579064422562) (lf 127550597431391) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 51132995625029) (lf 3326221) (lf 13825065000))) (node (node (node (lf 1188972292932182022) (lf 1135006070466052148) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 106115288719541) (lf 882786898073387028) (lf 106115288719541) (lf 106115288719541)) (lf 121510733389981) (lf 3211625)) (node (node (lf 1499287) (lf 14362001492) (lf 1499287) (lf 1499287)) (node (lf 1441187619047669792) (lf 13154222148) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 136355080093924) (lf 8264843985735028801552)) (node (node (lf 1319055) (lf 74773166129160) (lf 1319055) (lf 1319055)) (node (lf 7315628109) (lf 8117513256112264724548) (lf 7315628109) (lf 7315628109)) (lf 136905641107641) (lf 131951865233436)) (node (node (lf 16174669969) (lf 6789149491433807593480) (lf 16174669969) (lf 16174669969)) (lf 1761367) (lf 3162419) (lf 1117015860944044072))) (node (node (node (lf 42333143965709) (lf 9150593966940080570422) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366643826858) (lf 108862791794726) (lf 103366643826858) (lf 103366643826858)) (lf 15101305049) (lf 3449251)) (node (node (lf 14564139157) (lf 138553498501216) (lf 14564139157) (lf 14564139157)) (node (lf 97926681115943859833552900) (lf 127558113624156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110016824881924623630434348) (lf 9664364560)) (node (node (lf 1581217) (lf 990873288258060308) (lf 1581217) (lf 1581217)) (node (lf 113813011087502) (lf 8560280160873489334360) (lf 113813011087502) (lf 113813011087502)) (lf 16980549853) (lf 8265123215508996046876)) (node (node (lf 8929061900174174208146) (lf 15570108428) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 66526426882133) (lf 3178821) (lf 12482723884)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117004865827602476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859493557) (lf 127550597431308) (lf 134702859493557) (lf 134702859493557)) (lf 120410617757850) (lf 3342673)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (node (lf 68723839311901) (lf 103366038880306) (lf 68723839311901) (lf 68723839311901)) (lf 7315726437) (lf 1335340)) (node (node (lf 14698111123) (lf 963883575726997582) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 8117450199120411656248) (lf 50033081294923) (lf 50033081294923)) (lf 112434528969722038816768052) (lf 85764860084252)) (node (node (lf 31338833174537) (lf 107759388057668) (lf 31338833174537) (lf 31338833174537)) (lf 102158438002440724053245970) (lf 3195139) (lf 864791188308672552))) (node (node (node (lf 11208302727) (lf 7084369478396991160372) (lf 11208302727) (lf 11208302727)) (node (lf 100617260679318) (lf 7748461254658811691028) (lf 100617260679318) (lf 100617260679318)) (lf 53332555702301) (lf 3318163)) (node (node (lf 46732801187861) (lf 119860458373196) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135012671898730676) (lf 108864268189756) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 127558852591782) (lf 15033720928)) (node (node (lf 121508719730837) (lf 1008926169741606996) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679437) (lf 7969876248729490063420) (lf 1679437) (lf 1679437)) (lf 66528306077753) (lf 7084387479601361141788)) (node (node (lf 59927477723179) (lf 91268592222216) (lf 59927477723179) (lf 59927477723179)) (lf 46734814781461) (lf 3326229) (lf 15033172008))) (node (node (node (lf 79174032212100) (lf 8265006136212335362102) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953526453) (lf 8560235087493820203028) (lf 12953526453) (lf 12953526453)) (lf 1135030266232520908) (lf 3178861)) (node (node (lf 14429905047) (lf 16643981396) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 127556637229126) (lf 565315) (lf 565315)) (lf 7315742763) (lf 927820693310341136)) (node (node (lf 87971266216078) (lf 778252) (lf 87971266216078) (lf 87971266216078)) (node (lf 59928551661581) (lf 972885278900027460) (lf 59928551661581) (lf 59928551661581)) (lf 136904835801273) (lf 7896125283639350624284)) (node (node (lf 16107552912) (lf 9932275724) (lf 16107552912) (lf 16107552912)) (lf 103367511432038939215151126) (lf 3375413) (lf 837768490630152236))) (node (node (node (lf 81000834017446539126980612) (lf 112162668904506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 127554489745446) (lf 1548349) (lf 1548349)) (lf 942183) (lf 3391869)) (node (node (lf 14564139145) (lf 927853679062138956) (lf 14564139145) (lf 14564139145)) (node (lf 1026932878448541828) (lf 134155988795496) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449731119) (lf 136349106503696)) (node (node (lf 352291) (lf 11946156082) (lf 352291) (lf 352291)) (lf 7583948877) (lf 1007735) (lf 100059182366760)) (node (node (lf 31339638579221) (lf 1098976173398310924) (lf 31339638579221) (lf 31339638579221)) (lf 1549291054346977364) (lf 3293509) (lf 12885426220))))))
set_option maxRecDepth 524288 in
private def p18653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2c0e4432585c60c920f5c18103d50b4e16282d285a30b1416842cf858a0b3a179c2df05e50bc616f82f0873f0b941cf430985c20c22186c2e106190e76172839c87470b941d1440f88d6103a2f9c5f50be5170e32485c28bd3192431b45b78bd216da2d8c5e90b6117762f485dc801718fc00545b58c7e16d22f0c6770bc118ae33b862a8ca71a0433f46358d0218d22f3c6810bcd193e343864e8c671a1c31945e58d0e17922f1c6870bc518f6333863c8c63199c318463b8ce218ea30dc6710c35184633886108c5f19f431746198cfa1862326c67b0c99188633d86208b0f1a242c3464f8d0a161a241c64f0905193632684828ca3194c24145a78ca2120a005c5a70015168e2d1800a8b3f167c0054269858e09a2135c2c704d51036235840c87b711b41ed43df88da0f7a1eec46d07b90c8e1718322864f0b8c193432185c60c821d0c2e507412f4e0c28bd2983305ac23a430185ce0c025f7c18317dd2fde0c28bf697e70bb45f94bbf897a2efa5ebc4e117ad2ef61758bbc85ef0b7c17b4bab85c22eaa17fc2e705fd305e2568b92836b06140da41b9830a06e20dbc185036d0bee17382fa867b0bac19e433785d60cda19ac2eb066908560c3821487530bb41d4419b8306066a0cbc183032d06760c1819c837706140dd41f3830e07ca0fac18703e90eae17683aa832b060c0ca431985d20c620fcc18703f107de0c381f6862f0ba418b431385d20c4a18ac2e906290ce6175833886770bac19d43af85da0eba18dc2e90635305612e8b54941b06145064149830e05225c8c03317212c0e4fe8b0903822c0a17ac02d05e916f631f85bd0181174633b85d0982704640a04bcf81462f3a5e9c1cd00ce06e2336cbd30cd90c6e02584bd06353046049808f003d0bd616f82f496ab035c11d447588d211d2528ca5107660f341e48a4e94a32d541e083bd14a12d5652d83d516a90eb617683ac981f0a6c606c43b17f1302e0b18285021e04c25abc3c116ad2d661ea83c116b13026091808702bd2ff62368c07073218cc31a86870d0219043148bcd02960f7a325c3fb08762ff40b2864b026217162fa85c497f305ac5fc4c078226159c1cc840c980b05d408047d387f60fdc3e9430180620c02601c4bb09ad300606b823697ff191433ac6770ce92ff62348165087611d2269c4bb09a52d8652c8b61076a2d725b2ca6b16ca0efc5b94bcf85be00b40608bcf05e90eb628883ac97f729345a283bf16810eb605c83ac97f311a423a8bb30a652fde17584e309352fd60a981590201174e2f485d297e702bc1d74bf183f2007c0d8812104f52fbe01f819a83d306040f44bed82da04025f5c2ed015e0eb25f4c2ed07592f9e02a8be58cb616be31f85ae97c705d40844be181ae08f25efc1830976065a5eec483031e16ac3294a1782320512506c4e300de06ea1aec5190ae506be0bf8061035d0d36379874d00ea202a1a3c35d068e283c1a48a1c868f0d741a6834714250d361a6835d9432285c1ae8a0c96a30d641aa834516a12f6e06c83ec97b3054c0ac810297af05fc03281ae8bff18fc2ff4bd582a605640844bd38c7e16f25e8c57b0a592f3e30085bf8bd216fa3d8c4bd0f612f361fd847489fb02341bc408389fa0b2c04181c685ab0b140b5829d05a92f2e16f8353094e0bca382c35501361c122dcc5d70b712f261e680c08baf19ec2eb4bc782ea2f1604680a082172ab40cf8a74820f041c0aa810a845f0b241174bc3804e0bcc02885ad0bf12ec61628bb09783009c1794bbf84661ec25dec11b022e0cda5ddc5eb0bab1a1c2ea45c18d0217025dcc177176f03640844199830606623d8c1830f612ed604b8378976717c4323c6490c8d2ec60b582d6975f035c0bb825b02110bfe01982fe8293144405c81f4828f051c0a98148975b081c1ea80a301852eae25b803906152ea60ba80a08b5b19f42d64ba7806e01525d2c02306b6026c03f4ba389be070427a46618ce219825d0c50103bd14862b68520973f12cc28184ca973b037c11d460d8c1a19ec2fb4b9b802a003c02f4b9581da03840af42f7895200b41ea82f68b67037c1f644f98c1a19ec2d944f78a92178c343867280070d0c00140ab85d602aa23ec4f908fa13da5c4c0ef01c6057a055c4e300de0ce2054c0ab0152057a17ec2e705f900160c3821b1711000e00280031729173e06b8259020116ae2d585ce8c0719ec306430385ce0c0a2cec59d0c052e461738b9097331814307462581b2057a2d2c5a50c492e5e00280010caf12cc18445a18b42195a2ecc5a50bb118162d08604972b13741924b9385ce0c022e4c67d0b912e4625783028c2702b406745a98b52184a5c7c9eb095a27da2e3c67b0b8d133625a84cc81bb037406d801e97170354069801e90c3046c20d47b18096066a3d3c32906f114ce16282d4842b085405681f48a5b14cc244852c8f3f1e7c1288243049e1e9a3cfc79f10c209143d8479f848e094c3cf470f8e221c3c1fc870c971302b428781f4963305b406b810886970d2c593835f16310d2e1a7834b16452e1e5c38b8917162b325c3cb87041607f45544b8d823209e25c5c201153d2e265558b87957a081454e4b8591820e3c3794b8391e60e2c37e4b8187120dfc4674b7f8086011c0af402980522dfc01189de96ff26f4014c025005226e2169c16b05a5) (ReplayFast.packedGroup 6 0x2b9c19d8339082a0e6c0d281a3157a2a0c0cd8199046a025c2cf439b86b61ed2185cc9b0b6e1994261407f80c60d3c03f40a7946e029c4de40eb81fa03ac0af40a7890e127424289df061628e451d8487093a1214172850907660ee45188a33146a0cec19c84150816169c1d181c103860e6c5128a2b144606ec0dc817d096a00d4133826d038a289c0c680a70b96171c2e485d90caa120c0f584e90a3613221d1c36d0a12121429084cf0cbe0e8c33145a7834a068c5148a23033606640e782350b3f03f40af452186da195432d83a38b3a18842da83a1145e0c641eb8cb90745133e24e835b0a0611f428b84ce8a3f117c08d846689cf001c5d2430b861628e2270c34506490c2e51d85090616180c2d4865f069e137417286b50b4e12d451184c30737070451281cb03710c2e1a784dd00c60b9418f832706da0e641cd8317145e12cc01b830b0d6a167a261c4dd0a0619b20d7cb8f035e277c65d8a38863f018c26e8cc0835f0084008800f001a330c0d789b91976274a0d7c489093a121426181af090a32ec18f43a1896600dc184431f8a12029455382070a3e068c540819b045616f20d7c485035e06940d18cbb1576148454041af890a127428480a50912121c17285ad03f6083c10681f503ee06bc30586270cba0e7c1d083d708160c6419d84e1096600dc18484cb0d7a22ec18f865109ce2b92270c267155e2afc5708adb046609b41a78a77151a1b1425a81c109c106be133822b0ba616ac2ee85bb04662aec55581af04da2a1a2ddc267150206bc539826d14dd06be26f81c1035d16b624280a50a3f32f428480a5073e0f5c18c80c10b7616b465d8ba715c1130e26182e50a12175c4fc866b0a3d1486119819a8a3f1424337851f0a4214fc4f489e704262122335c2e50a12175c0528ca88bbb12d462d45d783f6083c10681f503ee27e44f489e7045608cc13689e113c605f425a81a3006a137c5ee44c38986081c4f244c38a12029417287b9034627844f289f9033606640c0822b039607a44f185d70bba137c33586510986147a661c9fb19762c02660c34f064932fe27588dc971f2bf465d8b8e997b32a43134cbb86b622ea65cc009174932de06c83ea996b10445f94cb3859e32c42a34bd1843e14b22abc21f0aae2f422e1c1630b8532c62f98678995f17743284cad8a8e19e42f982ca99571804654c5bf018113d626f84f4994f124424484d68a430f0428485209733014c5cbcbe50995000e1b7800317322e5a64cc4b309952f5e0cb8485032a00345c946818a1a2fa2270c4e10d022f5a5e7c3d5179d19b61a184f48c9b137c326464989c20c92304c0a3040e182433686488c1312841038c9888ff0c2c23f839e8b4b0e7c2d286088b3f18142cf4c998a163262621cc43119e0e0437d4ca5897a012c0ce4ca380660bf217fc4ad05fd32862598306993f0f8464ec0410631326e0318ba4993314f41e6851e992f14342944c95895a0bea649c03106053246060866d0a3d323e0308080991b12cc645c03706152fae1f08bea8bb712e418c45bd83d216f42ed4c89895e0c02643c4ad190b00cc5c94c83895a0c02640c03f032931fe63f8845050e210a63fc28d053221e22c3c5f30b0d1bd663f86f5119e0e1c37d46f5871e0e0c37a4c7f8dfa23441c288f298fb056420f4c7b82de051263cc125083531de0438089003d31d608b811518e7017402d801e98e314e4068823081bb037400f81ef047531be47c838311a531b61c187568e6b1cd441884290e711cd621384410e6931ae06f83f098d304540a040b3816e02cc0af4779887a10fc212877898cf097c0804c6582320abc0a04c6398c61c6c1be870a98c70e2c1c08930924b04640af4711924a0e143884c61812e0dea2f3c283035630c2135c38f11e9044e0b581ab0506159c089853304d6179c2f64c5f82d614ca207c567081d317622a8c3298a723d437f838511a5310e1be838b0de9136e6298125188609ea26cc4d9090a136a62dc035031d15d62b1857498b302b40f94c5781be0fba62ac0d907dd1a1e23a86870ae5314e1978123083931461948c4c989f047c0af4c4d883a056c1bc41338b8a04ca625c5a10bf13126017803d003d2cfe5a58a4b07aa2cfa623c03105f9311606b8104988706e40da84e317f914be255852e8b8714cc09985c30be1310606c83f0987f045408b801e987b046413d4c3b8b6e19920e3c4ff038d020e0d48082987312bc5c94c378ca617b2617c0c9185d30d62018bb69867046c60d468382ba04022e2c5c50d0530c6089856704d5103e089840e985f031400f4c2d82ae05740814c2b897630a601f8198984f05740824c2589760662611c11b0839308625e8318983f056c0504c1d8ac6103a60dc3290839301e1948bb497fb049420e4bf182c614ca334c5f30cd12f2601e805e978713fc0e44bc189762fba5d6c4ad0972135a5b0c56308191a260ae81088d0f194c32146858bfe169a340c5d30ca119fe1b583650652118201ec03b007a057a33ec00b0b4d19ee4de83c113a919de05c851103ed19c60c38bf08ccf14d45fe42df85be2f0a32bca5116c119260128bc88c7f11ac603463785be2f022fac2e10cad0b5e0168bac85970b1416b41c78596071a0d6c17f03590c1e170830686170b841854231859208c20c7c17d031d06360be818c8393)) (q (ReplayFast.packedGroup 6 0x2d4a50cca13068228620dfc1c3037e278a675ccdf13d133a63e087bf07121ed2673c65714a20f2c1d88a628f1b10cc21f893e8c97192c3c64ce396ea0efc53649c193822bca3e5c7cb157521de3d68cbc8faf1f5c124825510ed333667189ce8a0b14141654a938f561f0c12587a08f972a1c0e089e68b93205c2e488148f5b1e1c5498ccc8f471f2c3d6824b0f45067e55d89d3033e2a0266fc1c103862a22549c1c119c91e1e3c389b893832a4c0e089f28f0f07044e0464b8c961e1a65eccdf13a522d60aa8be28cd31edc3df83830f811416334850490bf1eac3c2829b0e4d1f5e45a824d10bd1ebe3d787a504961f5a324ccbd11850196032864896e70ed41e38b7294bb0f341e283b314b91fe64018733050a1fe2672c9f703462782671caf7034629f2670cae3034629e266fca8103462bf266ec035006e29da53fca3d148e0ef451f49d184aa09343f549bf94fe27444df81a1138529fe66e81a5033e29fa66eca7103462ae266dc4a709462bf266cccd907aa0efc5974cd9964a0f0458d42df806e0b7a66bc9c51592068c539453582c614d42a4c2550a91335646e88c90706236a669c4c511e933461fb88e49883310420447d38f861f4c3dc4b81970223ca1bec37d11a1333e3e187b907f61efa666ca97034629ba665cb8b021102e628880b8998f331c3a387ff051e21e2664c4291211331e663829b050a1fda663c73105061d02662c101020e03642044cc394160d14593418f831e0b2a660c0b30755294e52e83bd14a5224e44c8893113532f61c188b89977219c434838310c52e065c088c091270e0c449488f8a0a19a4299415582aa057405045e7910a23ac2f3883c8e87223c143829f0e85223e44782850ef509a60ac815d00e22e2a117c22f029e09a265cc225091207e25a8c51707f610e4343434796a20d1a2a5c3851125063e658854a807300e40c740b981720eba654cc6d07e1326e62186f29933032c5f64c4b83da312c13c4c718a6e092c2a448b7851621e243dc74910f60a4c45b4c6f850e1d02426c50f03e91b7e42a884f084e213236ec42908762362224c449086a24521efc3df0dbe0df436e4c6d808a0c5a118c0c30461319e035815e8fbf2e2c3ef801e98b705945d34c4f89320eba625c15904751a86350869f0935298600c83168fbf031c08041f184b207c2396c163053e0b3c65885468e571cb439582850fbd1cb614b82810e5904c6223813086bb05941ae44758306061c11c435d854a110428c835d08e9151e28b854694af29841d88a56986b0a9439742e985da0ba41f447fd84961ff2619c0d704ba2f8a0f8c1f116a930861078af49547081c5514c1f8236050a410c5170ae51b4e0b286d28c8710dc21c882086bb191432186750ca6151c2bf835c8b8b019c0dc451b91fa238428d8854826315cc2e281308a3b14744294b9f80ee1cc235ac1ed1739037e06f823e87bf11c41c586b481a303441ef45cd946e2bfc1038aa485a7110414f82d28ae32fcc5ed434b806e2e7c64c43498696282c5018349140915b62b8856d166d122e246848b0b99306e092811d075d1e2e06f823c89ef13dc6384679816a19e2325c3830f1504ce08881330ae902fe05f864a981309b41604047808e066a5ffc26309b128961038a2497e313b427788c697bb049413e4bcd80960662339c0470ce515261678cb10a912e9e29b839a8cf309bc0fb4243974e1fcc12188068ce708d40cd423181fe039c1f7414b8ce619e42f185f30462052c1674bb384e206ea5d3c24704a21faa5d2c0ad03e90b4e60c8bb305a52e7e5f280528ffb14dc2a447f58fea0a6414087fc8feb1fd41468808869f2e7c568834f13d52e7e1af834913dd0c2e1a9835b13d5030e020831681030c2c17940098186002404041e9814607a208ac015037102ee08a80ba8ccf0fe433342f589460bd25c7c49f173d2b9e0bb8c66946b11a45e641ad838206b2518c29b17e128be22a8c1a944705e461a49bd88ae30ca3e3c08d06f51be60c381850d8b0afc16186bd823209f235ac7c7070a1f220d6c06109be06b233ec411067519ee05480ce8cdf0cb4048837680e712ec039439b87f60e6a117c537045d19b647586f9070a2332335c17308f5199602483148ca305640aa81428c9b115c1d7463b808a057a317c16f0112057a311c63b0c4517762278c508bb3143c29445d782ea30246278c728b9b2e2c08041e98a1607a22e5c5430a4117261c1880c8b7b143c29545bb839609b4614848f036d16e60bf849f0c9916ae1b785aa8b6b0b6410e82c28b5f05ac1658bb3183116b605681f68b5700e425b83088b53184418f45a7895e32122cfc06f09c60cf2290cc6f11e913a613682bc838f02140e344cf8c5e17e2264c0a50a1219f2261cc370ae5120e02083148747012c610439b88d210e428b8bcd17fe151a0f5cc6d0e9d0306051850b040e03042dc81ea8617312c26542e582a6307a0d7c495037506361368a0c8017002c17d40a78372123c0cc404f89c60cea005c03100660bbc25782f9095a06bc33d800d001e0084053800b009d01ce0e58198809f0f044fd400b801a003c01080a707760ed41e08aff014a121c1728b0115f62bd418581c103862a6c56681bb037209b40e281cb15522a0c0c084b5034600d40c685cd0b5e002c039804e8617121c24e84850616) (q (ReplayFast.packedGroup 6 0x238c1998c4d0806264c237846d123e11bc236892d0a2e1634497440186ea0de41f0815b083d0cce2a48403080216fc190899308d20ccc4d98417133a0d441e7890a882f0ccc190896b0b7e0c8419989b3080200244c9846906b2242c18183d3006625e2199c40100120bec20084690faa16fc4c984cf11a611bc2348401120211ac48a83330d8e15242df82eb13260f841d38417121624cc1e7837b12ee25a40ab808d0e0a31244ad48d392160ef41e789a6899f264c2df84010faa11a44cd899f0ad6246c2c584ce8fab1f541ab844a8fab100400482fb0b7e1f521fec3fd0fab266c1a989b487fb0d441fe4549920a11b446b899308da1524236859311cd152628b858d11d11006237846d0802152419487d5125a11a449589930b1a24bc28b891e8fab11b4234846f0b2624aa200c549065211bc3ea89210802234a490c46f08d2152419488ce8fab152419485bf064200244c987d5080611bc2348931124124ce1ea83d313351f562a4846908de0ca4201853b13261f5449988b38b1613623eac469065211bc28b89208a9318dc201846b08d224fc234846b1326255c4a9851712aa16fc1f983210b1e22cc234846b0b0605342be827f0a921f524abc4050c6d24c64d983cf07a626746428978920b11b431ec46911c916fe2df846d08d211dc472463788d611b4471461d88d611a447545bf8b7e11ac234840311d5185e46c88f10a2e23ba1f2c3e506e6057a2dfc40313260c842df8617082218741de89ab06a6187e23488c08c2f10442378469089e1154194892112660ef428b8617135116fe190899308de11a42df8361089e1154194899d124224cc28b86178ab224c22dfc4030c3e1054208800913260bec4cb83c112e218dc2df86168c6f1014078862506e6310230fc4770c3b11a446d461788de11a44808451080223fc191c9050a2e240a190c32106450e760e5886a86430e744c8800905f60d842818321130d0e764c88393064626344c885031326002423784690722187431e861f07a62e4c019896e8647264c4c8832313050e4e1ab835b12d10c8e250835307260c8c30b86190b3a17e465082f705e22f2c31b83bd00560e72311c977079a26b230dc3c507a625d2226c61b0c0d112e1ac896c873b25941ce896312ae124464f8966864311bc234834306420e4416bc6190c1d0026311899300121224237846b08d226444af850306b60e4430b861d0b3a180c31e8ca105ae26144c3895906c22634225856b089a187c4c4812f078a34244b7495988d233fa409c03110f518c61b98c6c8c470024256898e8bfb11ac234845708b623aa2dfc99f06b62582004c0091305133e1ab846909b2164c46043fd86ae267a1c9c46f08d20d4c2818390864711b423483c90a7a0bc426783fc85af11bc23583228013002416b89590bf21864237846913220d4c1c9809b12bd0e764b2895d12c62fac4b342d7893a256401386371796341a004c99313220d4c24e80090bee0bc417b83c912de03d44c540098c4200241de839c801326441a986030642122424e800901ea0b5c17885bf0bf90b5e1e483cf05ad16fe31e863108da11a41ff861f05af26b44d28cb5134100264c883530c060c8424e8987131225bc1ea82f7005a188c30085fd0b7e16dc31e861f131a10444af82d7130204b40e1820f00110b5e17b86010b7e204c03a81c105ae25f40c6897e902711ac409461f88d611a430f4d0997d6262a683c35512d90e76235846d0a120e72311c46f08d20e4c67d82f0889711ac23685090772112c311839c889711ac234856b0772112a682c01717d1187e2b5844a864311bc23584dd0641014e02985b10c3d3286237846d1941340e018805e8647018c19140af815e007a680c46908de233a67fc8c30b2e230264dc41318aa0eaa621c0ed18910c9e26e83269543326c62188c1070a22e2027c06f009d012e0258aa099fb05e423d4b9f80f22e7a550c4bd062d28b6516820715411476247848709ad146e28d851d1092146446f451d8a2e147267dc61b0bf52f0e0b382830a652cce0428bc28b8317042f682ce950b2ca459983bd1639289613084d889f309745f0407f80fe13e418f4059944a2a1202bc0490631000602c800100ad33b63ff825510310da663f8cec822f03240628c1102be045c617436388b605cc6798cf7011602841b1847b01ea03a40a18925022e31d41b48cf98306074267bc59b19ed0da650681bb090e0c041b44cf78b2e078a67ac485172533ce2cb859b03b933c60b3853299db227c140888a8203035c080436385d60b9c1b14ce3890a0116022837499a312442684b6999c62da2530c49314c12f365e68845053a21525e6c2950546227a549c05f007601041bd4045863201141bc487b8082017a099c161054e01d409947438e8621ea451c8f711320a7c3aa486f82ea032c63a81408ccf108c333486b897a2f32159c2b3171921766768cd111ea0fd447347a38f4621ac42e88a290d7092412a886e90bb093442e485b952621ac126825510b521ae435824911392c8e29082551125286657881a114f528161ad834314090d3e1a78a189417282c1a9835b1405282e5918355141529f60d08a7c99df06fc5654cd199da0fec6684ced91b6237c1fc88d699d727ac0e08a8a8ba317442f741bf837e33aa5a9c1c1152d286650c834506aa) (ReplayFast.packedGroup 6 0x15c1918131092a143419c861682f301dc2c68123001212bc0bc846b08de015c03b846d12520cc418180311722020c232433188b2164c19985288247015c237846b024623320bcccfd00ed048e03b817900ee015c237847b089e048c45c432382f201da190c4530cd50bb6497891f0a26111c14f85930a5a24b40f882cf049621c20a8c179026311ec2c985770a51048e0988416823f048c08f413186b60d4c4b0408381b205b408140779a02015e0048469074e015c25780770012015c0418393083a14042578323065225641fe841117b5020e1c98057001212ac25783a7064611a4479808306522304176832111b5020e02b83a708d20024257807781060d9446040578726107417483a70646015c23483a500ee04c435f849b06620de404684e48263015c1f2800880ef10741d3832300ae00242348c51065226f42bb837506f201dc294853107ce056c0ab85950aa2236c47b8469074e1d5400485130b0205440a6844b017a086c110813104f21d0a225c3930209107623683a70c790f962c8858b0a510e4e1d3832300ae00242c1846d08d20fcc2a7839318a20ca44de85770a5a0dd41bc80770a52055c0ae809107c22fac242893b0ee625344a78be9193e00442458ae704821cb4457439388d20e9c46080090a9e0e9c1918057072615dc28f85290106104420483e508a10e9e02b80090b2616341d38477083a0ff42578528883b0c8c1d384030bba112a1d3c3230bba11b41d388bd074e0c8c2cd858d0b2e164c02b800908da14a425784ab01060ff4229841d127a25441768320883b00241fe84110a2616040a8814d08da107419084eb06a61dd4458899713320a7c1da8130874f0e9c00480570b1a164c19185290bba166c2898581029a33f45ed842108a61044041874d1122231c14f82ce874f00242c685930646133c174824101b205e467e8a2317b604141d384131886024431243238c3a166c191853300ae11ac2368585048215c2191c46b08d223ac299846d0b2e11ac19189450b3622b427780090ae612ac4db84c50fa10c8e2cb846b11da100c2cd853300ae002423588970ae612bc277832311b113be00485130b06053428184ee8ae71634299853b00ae14a40044571880603640bc8571020914ce235861d0b2623ba23cc17b08f5015e00485130a1e015c23c85930b1a166c29983f30806160c235814d08da252445689470ae632cc236846b0b7e22b2299c4790b3616342c980570012143c289858108d605342368533129222b44a38cfd084215cc16785bf8482092c5aa88748ae711ac236827f053e0a1c3b88b8d11190b3e2b98c37059d14ce199800888f311a402b846b11d5015e23c80090a1a01dc194805707860ff223cc4790012143403b83290c3d11e6004850d00ee0ca402b88610836054c2c9858d0b3611ec29683f307860ff4201858308da241c48989110ebe22842a481f110d9015e23684690b7e239423b805680ef0dd420f837880af16fc0048577084214340a8846d0b2e166c2ee845300ae0dd41bd808d08f214cc458890f0eea01dc38a45338012144c2c0814d08da17543af88a1053e130c29945d5801211b41c684eb0baa1c3223cc71912a20e344894057801211e42df850d0922107c1bc841500ae057a2eac321136226ac5c883b512f516fe004850d08a2107c1bc841506522f6c1f2c57708ee0f94233445188a20dea1f2c16d07c9161645682550fa11526125872c889711b445e43938726112c4da4545824a09e2282c4b9193913be1658cb10a89139646086fb071a23ca267c48d093214a220bcd07133d0f0e25782fa868312ac29443338a1a2f6a191c99f13620f2c1d8897b17e626aa190c99f13620ec41e189ab082226d2176c3530a062672041c009095e13944d18341133d0026041833319fa133c04180090b1a165c2cd83210b0a11bc0a6844f08a60c8c452892712461d9c47f84eb05d90c8e2678083089e00242c685970b26264c23783230a92105c27584ef1045105e23789930106164c2c680090b2e15242cd8321082e22ac49c87cf0b0a053412a8504882f11bc4c980830b26163400484cf089e0c8c2cb854908a6166c19084168a9324dc28b893489cb0d0c1a98994882f1614237814d0a2e13ac454876b05db0a7c447400980120ccc2a483a50106165c2c984d105d90e96187863685db00240418597099e17742c6899306420ccc2a4859305da26dc4708cbf11750bb61d28375061e0bec26882ec874b105c1d2441d88da235a20bc329060600cc30d86230822105c1e683c11349105e4ba83b312e5047e08f801e874b0e941e483c50766266c2088996874b26641de83cf134a10444d642ed882e26ba041c46f08d2233c26783330012264c23485bf05da24141d286bf11b618dc187849b06622ed41bc883d02b6023420e86fb0d8e23cc1c688c10bfa28bc47b851711ea165444c88a319e217ac27285d501051b1e234858b0b2223dc28b88f48c6f0dec0ae83ee8b7f11b423485bf11c9185e63e83ec8b7f036419983ec883f056c1b9841e80ef0a7c03b85c2899f11ac4c9861d0b26163430b441787922672199c41708d611a419988ea88a305741f8433388a2105c19984011209114668084178b26100c23684170c6e114446b85bf1326145c26745bf88da239a267c46d11d1105e201846b08da)))) (q (q (ReplayFast.packedGroup 6 0x83422946cf83822c0200cc0190d2d1a6e00c869a8d9b115c08d86c88c77212c42783f510910126024863a826710d409946cb8d66050a364c16f02851b0e0fb8b868d832b341038a9e8d7f025400f46bd84b2311235dc16916a11ade0b6815902811a564358bb5009515ce00c869482971ff4125853702950346062874280ab009402a405780ae0342173c2e70ae50ff617383fc815f0b9c057411f85ce047a176c2e705d91ace1738c3e822f0b9c08b46b185ce332a134c2e704d11abe17387de8baf0b9c2eb46ad85ce31ca355c2e718e91a9e1738c7681bb0b9c06e469f85ce30ba338c2e71891126e173867086a30b9c5c5401f85ce007a0c3c2e70935006634f8013866600640098183030a0d4412c86aa80330ccc0c3818b0031061e0c3818318021aaa00cc183030a044a009c6a7030e060c0098c010032091435546a7830e060c0098c010666061435383518316044e4f0811315010c8e246849309a9004e35082d9066607140ed81dd002608e62c582c2822707045374019830a1f2a009c013092e162c0ec801903b209841914019830e3054199801903161aaa00cc333030606145388a6f03561af411c86ac8027125c0c3818303b2004c6008018803b27dc54b81c115f900661998183030a216c355818b1605004e0ec848d0d5e124c26b84970b161a840c280ff0646087c0098c9313821b0c1a886b680271a842c581d90d5e0c8c157821f01fe165c079816f003a0b9c08d8019091a004c18083fd0225007624c801d091a187c0a1830108ae044e1ac81130d611abe24b85910d5e123424984d68d5f060c0c288768c1b0a7416844a7894e1832191c6f90d410c4604a8310851b02d414640db81b60c8a354c2e7038a0ccc60846a5888a1e32351c3cd16e5044e19986cd0d661b3c08986a28d431a840c3818504ee1aba350c69f066606ac0c281bf0d4108e60c381830482092411c86a88393317c5dd81c88d43061454c44978932123424b84930d411a4606b823e8d1b16640ef468b838a2e8231fca1915690cce352833303ae1a2c35286c10c7e1a3435f468f84fa0af2346c3850d750cce19986910d821a9431f86c90d1a1a3a364c6c10d4a18fc1c783870d911a4635283330d8218fc34886cb070a1b42346c3830d190cce19986a48d7b061c0c286bc8d831a94360833381160cca360c6a50c7e165c35d868b070e1b023afcce5137118fe04b833280af015c31f474385ce05d40648c7701411cb6173886e8e330f841d147158396077232bc8f70eaa10d447543bf87462f821acca510cae0d641df44c389860b42378c42f088e10ec4aa416182ca058c0b086f0811b025c04681da8a732abc1b78ab081a314e406846b98f0e274a0f0c5950b220782342c4390b5d0bae0f68b5485cf0b9c17586b881a30e6406842f589460bd4259868482230a7c08844ef89de0f241d88b2e8e1b05b40a0870582b20412363c36508c91a1e0eb805e8c1b0dbc179860d063d19ae2cd84608c9b068c53d4039896e00e231ec2cd03c50efe53483bf16e10d661f98ce685d70bac1ac42e785ce0bac1b2463782da285a31ac25d188918a60b689248c4705b460f461f8c9a050a102c61f14760814513461f8406083c554461d99f60e5230dc5270ac1185e0c58b068bfb1ea409887c48bc70e0c3db45df884a10fc21b876c8bab01b419e45c3945a2b622dfc41108c10c6e5da831a86a30c8429e83508b0b2b4c57483bf1465160e2c485308a1b14341d7458199b62b5c24f8ad48aef2bc429f8af48ae705b408b81048ae32cfc2b88a49079229322b8c3cb079a2d02299c08f00da057a277cb1b07662c92179c35500560bca190c321143e0c841a98a1089cb0e043e64339811a021c19c44d18056128c25a8080899f2ae429e8abc8017002c17e448b81b210141f6447b849a20fa198c0d7008d0c6e198831a88ef2e7c372446f80de138c0dc446d89221224268446b88220eba188c31106f511a624384950a61116e0168caa88b32e1c42944538a120294648428d84de07e2057c02f015d044608884350b85065e24284910a6104560cb8195091e0452098c28d026111460da844b80ce319a20eccd914fd0d461a88a2106a6285220bc0b918d50d66173834e86af0d641ab8a1286a30d541ad8b6a86430d541ad8b6683cf0d4c0f342e98386279a0b9c32102e601741a880d905d20fb41f78041074a0ff605b8c4f187d0f9e58e8b29077e29021d2c09d02bd0d46335845b02e6166c2cb832106a2013c1d28337177a0cd4043815f091e077406b83a797de07421d2c59b0b2e02341bd83a303a207721c9c48f090e13421a8c5970cd6116c2c68c4702e60c842c9834f06a20eac04e80b286a322f446288bb1016230c45f83f717e20e645b74333830a33e2198c5b30f610c8e0f7823685db30fc0a0422f99d62b5a0f3c35506a228720bcc17914ce2d7c1df8b6e82f3295c1e583b516b5054661d8c8e829b12ec26a4131848e079c2b285190262177c10841318bc61794117412390d6025c02540778882059434340578c6a18a2004c0770012100c236846f00ae232a004c0770012048c0bc814d089e04c20a6c58d095e11ec0a98593192e106a098c07702f20c842c68009024612bc2cd80570b0211bc0a6846d0262229c3b482ed02a104c60048123095e01dc0bc8303001e) (ReplayFast.packedGroup 6 0x75c0ec858b0b221404016806080fb2c9c2d58b0880c302642c08ad713f22b8401582f306aa18042fc85b70c320e541b78ae508de2a640de8061159601f409482c30582072455d821d043e084c51c8b0109522a9a0e4c24105d6216a042c1a5069500b628381d703b21f1c2c58597005a0214237809906160b7a042c365069e20e444888c1118e1ed445c808509fe0b5414e81a90392062443b402d8a02141c0eb858b0b2e0264016858106161f7c4f68acf08de00ac179836515b617dc30085f90bf6137403186030b6e1864330832700fa0e5c279840b084e04a42318adc805b141c28081d703b21f1c2c5802d094d00e65f0885a805b08d428381d708de02742c581d913ee06fc11789e302fe137c01689e7045a087c01c89fa845b0afc16180e70c5100e6170821d0426277c17a89e4805b08d428381d708de278c26f89f7096608bc0df830b0b0214040ec858b0b220b8416b836b005a27846148485092200e426386550cb619642dc85ff0cc20bc4279851507ca27ea01cc53f0a5227ea016c4df09660b840d08081171e00b432a865b0cb2277c2e385b90bfe198409f803905e213cc161822d0a2a085c11089fe85af090404e809f05ae1e8c5aa80d70eea02d42eb806d04de2ef409342358a02141c0eb858b0b220d6c0e0846f013a027c04c858115162a5c01582f3096602041a985f70bf216742d08619098e0e5c491836b12522a1c4978c29007e065411a848f02be01b420a833c925f29bc5d583f901fe2702494c53f03422a6c5378c29124f121424885289247162c0ec81d705a9129e1b2834f094e026449389eb13de000c49149278132249c4878ad0924f070404c802b06a62f2c2fc8619072e0b5641c8891118e071e0e38bbb05a9129e4fb8ae3094e2b52491c36f06a52486036811f06791a6630e81b9090e0c0230ec06b0819114e012845286a70d4c30e8bca85af004c34c406586de0e5416b80648b5716ac1b7844c92330b0c160821317b921f63c5885a8e8b1d14677469780261a5a3a5c351003e02a4082474590fa1d1439f82910e95245e0aa817517c602840818265010e022406380cd043a1a8400f491383b2216a488c91113f20d14572491186860d6c4f7490f86de243618f82d7072924265028cc2920f069400e490596a627da480c7bb0f720fd43df42df845e160435c82df0fbd23fe57881a5139911ee3b3885304aa11ea474c191003d1d16141829d0e8921f614d82a7051e21f2472c8e5113e0a4443c48e5853a0a0c44548e3852a0a84151874a91af2e5c000409382ae05740498109020a00bc02f48d380d62eca227c36b089e167a17bc3d505ed232e16188cb058123360b782c08d5f0334357488191021142465c21304f903f607e80f702850cb619683789163012418c48af96fe06522a4c5370a91081e55e8a9d040e28a2456c25916a922ae0a483e887a30f441db48a9876e0f545b248a794662a8c57a439b82d21aec2bf839a914b02cc5f445bf88ce16fc1b248a391460f441e98b2491472c7c1ea8b369143290c59b83c11655223e0e28333036209c41a8815e911b06ec24a81f8910309c40af486f86a21b022a0c86f11022d3c2a08b48910314fc2a18b4a90eb05b40a0407b91b61b743a8407980f601e436a487181ca03c40af486f962e2c4c29e8b0e85eb0f5428582f490db16c400044a390da128c3a3486d853a0a6c3ad43a186de0e84226c44d07291386560886100c61382431c16d0c492186560836f157d128e153889e8103128c040483f81f21916073815e8c5700d425a8b98881b03a407d815e87bb083456643db8d66057a0a7c6450c8218ac31983db07ba15fc0a7840c907b27e424f89f68487090c3ee87e10496214a411c8230dc920c61618c090449209e08f841a904720341c288148c0f181c42944f78a6e13da376c6ed11020e144424821870a1eda375c6eb070a218a0d3c2490316069a2a5c54b0ddd0cbe08f832f00e12046090801e8ffb279c55b812f14511f7e4f68ae103822a323eaca9513ea070457c438390a2211c1c1884e8fa3206440883f910291f3e22084270ea51f360908795823a007a1fec11b07f913de0c5824d09ed1e3635380a08ef30554081468382ae1a0a3bac0d702bd1dce06380cd0d511b060ba808b02bd17463608a2a834f069c2e88bb08ee31f1c54945e38f821b6c3df87c70bc51db612c8c9884af0aa412b476b97ee0d92278c447104113360e5846e879f128426643b789e20edc53183cf149d0ede1db83b914b113c65298a6a80ef1594149807682e305c408c82ab028113ae2788817101613ac40d44f197e2230c27888fa8ed3334429447678f3e1e54429824b0f3117060b182850b82302a328c16d0ca20412029c36f006e014c1ca431780920c5a316c7790c591d962378bfc8ec3318c4818707070a24623aec49109121352303c84f07f2212a2d4c5ab06de16a430344a98952081c5e742b98572078a291c3f911d1116e291875a85ef116c17b4743810a13fc0e446f9905a109c41346d18872108c41846218c42245448d842d1215188631084390846245a316c4290eca109c3b04621921a109c48444298852110448b45278a4e10ec66445278ec2108c3ae43ff806e0ffa291cc6f0e8d095e12b8c4a88ff149c291818687ff0f6405283ff0c5a1674310847e88a7)) (q (ReplayFast.packedGroup 6 0x75c0ec84c1034d042e08589da81fb0a6c07e829b0043162c000849703b2027c04e805d004103f62c581d901ae1db407e429b82fe000424b829b02ea071c06680c70f190b864df82e5115d0b7e4038bf910650a6e14d80e900ba027404f8001092e07640af858b05e10b5e35982ea853716440bf88b5013a027c2c585970002125c0ec805d05e218943e8828390b62ad20d3c04d0ffe1e143ec8815034e1fb20c5cc79075a2f720a5c18b029506f605082df06d505fe2c58597037a0fcc0ec817f0586096413082c10482075c000829b0506108439a876512310a6e41a88050fe21cdc4198549105106f60ba817f0b6a076400084970ef205d404e805d05e219120bfc241000207642cb817f07e603fc07b829b03790b5628c8563098505fe000849705aa05fa14dc42105350b560ba809d0d56191214dc7ff0b5e2052141c5af0fd6201c404880318b61cba0bfc15502fd09b6216882e80af1ea43d087bd0f76015c3dc423b8f8a1efc220872682f705ec050422b8f9a10320a2c6a1028a051c01786b284330eb41ac41ed85ca21c20f4c28305361cea0e4c4410ea1071e0aa8c04837b0b94364417f82ea2f8c08180d10b6905be1e988a081fb0b0c160808583da22b2038c065122a242c217876280cb177c293406187e62edc3e9402d917a00b44624053834229d2024c0710d660484160403983161d0a016c3f911810086178877480271e7c23d40038cae1f3c36e875a8003164428381d703b2000c010805310d600e465e8bc702ea028417280490d72026400085b10cba0554043801315fa140463684b10b16165c265802d107a07a40de8cee802705d45f087cb180a004c35787668073014c0eb800310d6076401c805d0392014e0ba800303ae11bc27e805300c1008628381d7000621ac280809900420b9403287ad0f0e241424f8bc702ea235c258831680cb0194010c59103ae000c43581d900a606fc010803101f90086029822f00a606fc2c881d7000621ac0ec850101320214241836d06a6008407ec2f5007102162c881d7000621ac0ec808510fa1f2a042c05d039101960eb800308de13f40ba806185ca028418b848f17a5014e0018041013a027c0eb846f09fa030c18a848f037201ac312403980721f2a009c57300261a7423a824b0d2500b63db87930f561efc0e387c4800716442c587c70a0e07640eb8501013200b40aa82e50006014c0bf8afd0fbe1ae425989f915320184011806515962b94465816f0c5e028404380fd03d20d2c65e8233010a06620f4c49d09422c0410f85bd0d8903f6172858b0a0e07644fc80611596232c57e8591122e086407e855709422c020bfcae108de026457e89f913a62b942598037068a0dbc226830880a7000c01682e502aa141c0eb81d90f8e162c2c885010132014c3ef86b9037e232c170816f0c5e028411d883d13c627dc0bf84df0966086411582d70f5a08cc13e89e5057e07ec10e821f13be27ec0f4850b195d086635c82e50a0e075c2808099043221dc46b423b8132021c0df88cb03820b541ad87ad121e08640cc8a8f04660216247833d04fa0ce415f821d0d99014e172809900a627b456f89c7093e008c11a808514ed08d60d1862a810b021410cc175115d014e23782e502aa0264029821913de26e44fb8343074108662378099046a09b411f808582ea1dd45bf8067014d014e23782e5013209940ba88af00a62444042890f0b562782042cce11391014e04c8053107a27844dc89f7096e235a029c46f013208d410e802906b6243c4e48a7915c6127c3154003805a055428381d70b161644280809900062aec0298afd0fbe1ae44838085047627e4030802315960d2c24e84a1160208642de4065868a019216fc0330d4d014e04c8abb08de2b845728afd13f2274c1a28023034a014a001c02d0a0e075c0ec858b0b22140404c80030fbe1ae43e5890705aa20f44fb82d78966235a16ac1c100462a5c24f834a810b1644489400382aa026423782d5000609b411d885a80070b5c41e89ed13de26e44fb800301090b5e11a834e84db09b4466845085ab28144f382d5155d01f667789f900c306f454c402d80c200b4018809d013e075c03e8061005a00c40e4c58b03b20bd467788e5187a128a03ec18500b6039c0af845100d61e52030c1c9013a027c0eb81d90f8e164416b8ae10392027404f802d03ae07642c585910a02018403e87cb19de216c5e68c4b11c901f6350803101321a6402d874b00d61dd442d807c80c30724016803103b2164403087cb10b6027404f82f30ee901f6457890900f90186030885b1575072604e809f005a16443e381d903ae14040e4830b08de0b7c19389ed069f070c55f432781ce2202185c50103ae07643e38591005a072401881bf05eb027404f82f485bf14040eb81d90f8e162c2c8802d0392027404f809905be0c2c1938259179a27a2193c6a104ca1cb425189e8861714040eb81d90b221f1c016809f013a072401882f581ce057c179c58b03b21a5c178c05b0d560bae3e682c085bf070411a80e7110208b454741c9813a027c16b81c90fbe2abc42d89ed0386018455f42d788de1f2c42d847517c230a406b87750bae123c2ea41c98132072448489e705ab243c558423583862b04116c35b121d072642d803117c233d4614406197c216ec5aa402d8a0e) (q (ReplayFast.packedGroup 6 0x1e62184c3df061106f60de822889972f9c26544e589de2a1225dc70f09761c4c1fb871a84a3003418c41ed83da1eac3cd82510f85136e37b88db070a2322254c38509520fec1fa892c89770fec1fa871689531c441c283f9123d0f7e1ef84e50dc1001600281090b36165c0bd81e285071b6c03a8726842f1f0427687c4808f012c26d400582122ea402381e30b2a001402388b503c5024e44782bc800b0b6c00240618aee2ad2002c0470212024c002817700c206fc3c240939752078a023c5910506164402380050f0a001466789c0808f16442cc81db0396041c02382171802024a023cbe1000a1e1400280468507041c065800502122f5443187d3163216640098ab4848f1e3c3bf82470ef9093e3e187a1048e1e6a084c1570d11024e0028ccf0505011e0df82e9049e1eba002c4a9012615844df8005020e2c640b680cb02120f94023400589fe076c0498107095215844df81cb17aa12ec0f18c33000a09f42c482c1198e052a25dc5910951024e27f84a917aa024c25d81c70851024e27f850b0126000424d409383b6024c0e8450b895213fc0ed81cd175210a227fc595095113a625c88b083db07b444e8253108912a627984a9031213fc0ed84e9039613cc22944ff89e62ee442e84a889d313cc4df4217842e13a2279c50709b10b0e2c482c283832a444f881c115d906ce0d981d089bf094c12287f289b71e2c332823c89ab1f0436d838f0f7d12de3da86db07161efa254c8ff1569129e04b81d089431b6c41087be8333072c08a81db04ae06dc0cc81b488a7114c3e5449d990a0d9208ac1cb0229126e0ed81e3011607421e5c9fb0d9e2a6a1e4c3c90796291a23eca4516422ce42548b0c85d30ba455d447b816207e2093c273024d11d60e587ca85d30ba4555413389da04ca235c1d510d5118e2c781e288a7241c35c43e987d20e8a227c0010dd10fa62d987b107d110a62c881e283ef02c40fb427784ee09e40d8879483bb10a446d41db83ba076a226ca0d176910fe44e84c5113510b644f8899084e225a214c5af11290da663f836910a906fe57981bf13e50d5e227836483cf079c1ab8b6306b6283a20ac41516ea0ed4536441587660f3452f440b8d4a1dba0dfc1c3158901f60df807c874f123c1d341dd800207721dbc0b10935081610285d0809f013c5da413d827a04e40af431b863621aa179c7a10bfa1f0a14dc29b076e0f4c17943e5890a12442c1405980b22a6a1eac7851032131440b43d18cfa125423540b5909a02c605a80b102bd0e86429879b098a21421cbc219114d0e561d58358815702ac237417f82fe1ffa1b7c48f090e12543b543558f8a1ea43df80770e4d0d4e247848709a902ae63080aa869f10ec21c875a868b16fc1b5433b8c9223020f5c1eb0ea90a7e14f887886731ed446284c511850cde5a58a4b07a62d1a198c3c108a50bb635082ec822f05b408b41e983d21caa01cc8e3007107a614a81e8864f10fc214430b88220d84243833b003612241d740b7816e326a06ec47501b90c261ef87c885eb0bd451e83b516350bd61d883cb147d0a36112828d04510bce1dd83d116b90666247801503310b8635086a685bf0a14445429b96ca22a45ab83b6849f1ee41fd87c284971cf4422829f10a9090e3ff881904a21f8a0ecc8190ffe092c3f641d785321e4201cc039186a20220e3c33102ea2dfc3608198837b089415881f8805701b419b402196fe0662000c02b0b2e076400087ff0b1600820c4c80f102a0fec40c4021804200040de817f0b2200840ec81d7000206240e381ed849e095442941898b2205d4010827f0002125c0ec872d0196173c14d8189106a0a1c63287fa831309fc2d78421031106f6010800102fe0fcc010827f0002125c0de81750e5a032c35b8102838f09fc0e38835105a1fa42d786430fea108426d86d0838f0a643f386850fc906f640d82990fc5069e4e6864d15e106261728c7a82ff206c14f873080730a6414b8738804300043c2859100020764676803900422aaa0a5caab159206944e2409f955629cc0d08ac88073141c12081d903ae000404f80390042335a04fc18910d61f1c04f410b87aa0f0459e40fd819a031c00f403981fe00e204fc7ff0fb220345998bbb05a100e604f87c70b22008400081d903ae165c01c8c570fa22b1204fc0ff0b2e027404f85910042000424b8ac50fa2039c31285d701fa030c2488bdb020302cc1d740fd89fa01b435680b717b5034608e86ac80731ffc3ec87ed102a00e4406402b80021e12010c0010f0a03f40bf8001092e07640eb85010b220084068817502020cfc0e381bd058615a42c6815501422f8c04483f3190e30941b5819f084211f416f86630bfe00ac12982550fc100ae0e38c87005504060ba817f004203440eb810b01ae04045f181ed011230945f0410b82fe03f401080d10982164400081d903ae2f7c121819f02aa279c5f1835b07e61f6c400881f02961fba015c9e7033e042c0158bca81a300842c880fd02fe027c04e81d71856329c0d387750cf23002010c0fd02fe00840ba8001092e07640eb82e10202034411c40218b2203f40bf80210b160764000824300ba016c04e8175092e0afc16b822b0c4a165c3e88ab485e3281c1ad8b30837b05d409f80c503790bae3ba806d0d590a6e4e8880704921fca0d3c5970002) (ReplayFast.packedGroup 6 0x2bda095c3d509b2076c0ec843b1412291444981eb0a4204ac097812d18e216f20b1c09d0306016c2eb816303361ec4248810107e1058e0c18175173a105c05882eb0d29016600c802102c6074c04e840d01fe181c00084d901ea03a402e805b07e605d41158451031e01642c781930a260d5202cc17503a6114400084d900b2064e3e5801d0342044a02cc00102ea074c22885d7021a13640f4819300b200720c9c2250b1e02e425140598ae6064c1d0805903561efc05f87c283d301745c987cb09120a34127418f804203a40ba81d300ba016c04e822b08a2000426c87b9072a00720b1c021013a03fc303805d00b60fcc00081db038a0ccc115843b03d2144c66a8521112607ac0b18c0f0b72063c65685d10a6e1e920f4c02103b6017402d809d038a0ccc115843b081a03d407f800104de12440618c410a2208940f4443b889a1512137c00104dd1076010805d00b602740ed81c5066608ac20680f501fe00046448b93091209be14681e984de07a2080c1750bae040220bc41717390a2e145843b08721ce21bfc85b03f608941d6841d0bf223741bf88c88927335c30043178a8a076a147c229044612bc2ec428b906a111c39b4193851e064c145871e85430a841c141218e7a1f8c422884f181e2122010c175004202840458cf2804300842ac860b004314540aa8c0502ea028404580210b8a11bc2438175093a0482010c1750142022c01081318b2a076a010c175024210241eb81750142022c04480870a2a05546028bc505ca076c0108485091e1244249849d0d5e0cf4642836b196a11546208123008e0b6c4df8ba500fa09d4098402182ea000404c8317004217544df864a8c17000426c40a981ca0614054887110221142212c425156d175622985d48c0f1e2c27c84088c031e6c3dc87c30f7e02fc39345ff8002163c24d45d5803a1ae43ef85d5191904760e28333023917f612f85ce80f701ec0ee45fb80d602c4139888c8a2b0b740ba85ce835f01ac13981af03ed13de45b87468523214c1d0884110961e6c41b860709ed04c6098877c842f085c3c2427784ee07a626c801315722aac0f483d48497092c28a875b05221d02125c24b103517e626c83390f460bda2fbc00101321f2c1c185e3048a32ea2e5c01d0f96172c4e045cd813a10322e0c37900de1512090c0010241150e2e087be85ef2c8459c8b2d148a029417b426f857a076c06881c50665047608e826482432f14142411d857a0474090826f11d208fa0f4c1e904290a860f582a10b91133e0f782ea80c3158403086070b9a14842a184ce80c3158403085208127076c049868e8bbf0b640ed45d590da182a093c06b024d173e2e780a08ba3131447945cf8116076a2e3c1c313ed030651b80c1154909de350827703b510d639a843481a3048406845c199a623ca2dec7eb0b5e1fc22ddcc57115510c64a18431127d0a2612f81e282631e043c8877f02621e3a0c9c2a105121c9206ec19301b906ce0d9862d0ec61dec218877688872d2c5a183c1149510ae0ab815d0ee60412212c1a5139d0ffe212843d12810df621b842b08862552193c3b507fd06ce193837c811f023c0d94049802a0122175c17505d516e63eb87ae8b6b019c30e45ad8e6a1bc439b4435906a20bc21a87368883082c5d28b8687bb1104414428b85161e020f4c2a103d20a2439f404f809e129a147c7230efa0a3c3cb40b381720ea41d780df039e02ca107c5ad174a035c314420b841e082c1ee8a2a8417082c1048a3a841f2aac55e820f145116ae0b486d28ae702c40f94449958a3084519437d88920df22b6c3871205116e2b68850888b00fc681438d976a21ac1ba4381888a0e341c08934888b1c741bf870a88670ed41e68b44885f29945bc83c116d90cb6048837a803f007c048832c872b237426288de87130044017839486fb246c219895484f709ec0f9433b8ae62e0c1c683890df50b7e16f874d117610bc45f42df85be2364219875085bf10ac2228752853f0644132428597020cec1c4837c842b210c42282850e7901c61d185b319490196032821500e105060ad815702810a4e22d82df053e099c149845a8b0723f415287588b032b24562853d1599024604886be8aef010c1bd428185021d022b9cb85118515be34882648adb1ba41c7884e827704ec09b815e898708141c14287850e130a205c09b13d10b7e16f889e80e3019420580708ad3122c2d98264842b01c421584450eed040e10a81f501a6040a2abc9d515fe068c541454b816207d22a2cc610f62129a294cac7145604bc4f445278d3e2fb20d2c1a515ed145614782a711150ef65b48b5914be0ef452a40278b22009a285c6a903b513fe2cc81da89bf05b45fa814289971d541c2874e896b00d425a84ca8947118414d402797c2009c2cc885a804f141c013428385061e1223bc74d0b8221fa1a6c43b0b5d091e12384df10a609343ee42a384a60914439407980f20d320bfc4a302fd01e603c8476804f26fc01341d785461df40eb878289df15b459d856f1669134646a8701070a23da1efc54508bd092e39882930fed00e601c824a8103152c44c40278002140450586db07be009c04d89db09a2275a013c9bb1406009c04089fc87bf277404d8a08810312d4504808114050a8e15187b3052a1e720d5c72103561c92151c2a3053a))))) (q (q (q (ReplayFast.packedGroup 6 0x1960108005009200040ba8bff0b9d012601081750206016c02e80bf00ca071404583330e9602cc64481d3009203845ca853301a201ac5da85610002331c05a858d05ae150403e88188093019404581750206016c02e8021017e0714199874b0166311c0e98c890ac20c04244801b0002041406b85c1012608a40de883100920d8423c80b58b961722049c02102ea041406b81590ac21224000854b012609da059c1750206016c032808b00ba008405f81c506661d2c05a81d3020203845ca85d701a201ac66380b30b2615842928221023e000c56340b38042040c08080e100ca022c0ba805b00ba02fc0e283330e9614cc5da8b9501a2175c05e80b503a6037c0f880b3021e086c5aa410f80420004087858d0d8e33f2087ccd50cd22c8c27240df90b60d241b280de8203019405a81d302ea040c02d808b00ba008405f81c506661d2c00d8001020a1af406c85c10906030c2c985610a4a1a040478715074e09a408f882706d60cd2047c1c5066612fc047847e8187216c0618681021e04b455c40c390b607ec112822b06fe0eb4096833f05ed02d60ba810300b60194045805d004202fc0e283330e96000433d810502b2035c2e081d30186164c2b08669016a0b0c0c781c7013d030e0108175020a035c06c801b0002004c036852d0d0216340c9406d820a035c06c801b018607cc10c81b1025a00744074065820601740c1810101c2031c0328c47060212142468c290d4e1ab42eb8b9500da01ac1b381db0bfe19aa032c1db0b2a060c08181db0b1e166c080809d172a031c070800100321ab42eb806d08c20d9c1a380648203060c05f8103004205d408286bd01a604041808c89091208a411281f90552076a080c103030605d401080bf000204c435e8c81020a0364069810104561a0408e810f0b36163c42e8a19042e05e2115c219044904063dc88df10ca09340804183820602fc02e805b004205d4000822b020a060c0ac815d01b2035c623830119121214244848d1162152c3a581db0cde166c030422b820601740ba809d0cf5060e08180bf0262060a0f4c001013228642f14193821e33520c1c02102ea041406b8c8101b2034c00081db02c7166c148885d02c60e5c340858482c71ee41518100823f11841978466823b041435e80d91902216c3408101021f0bd41f341018f7220ec096861710c9037e44882df08ed030e23e83a1025a2ad41e485c2817f000408180bf04c2096412f80e703061b0402e805b038a0ccc08f80d108760474010808b0186037c65b8cc70482040410f810f0b1a33f4493846517de126c6448356821f043c42e816316910476407875111ba237c432889511b2220c4648a3100120b2429b856709f6161a080c0210206016c02e80f3017e039c0c186c1038a0ccc12c80d10876097c04581750186047c06f8cb704c20d646238301090e122449083670202163416083b7044d040600085c910ba07a42bc81be81bf039c0ba81011982124411840bf8206060c05f808b01ce1b040e2833301a2097421d8263057a05d42b9859301e600042a884c2817f040c07381830d82071419980d100ba0434045802102ea00040e9811d04ca331c0c9822b0a5a163405f807d037e06bc38a80df10b902fe39887e3103202fc40a422b81ce03cc0ba80010ae20c04244810103ee110c10283a10829064e0968ac88307060c13181da8307040c073802102ea00040c181db0bbe00642cd80d108a201f40c941e988c2000c2178a5d15f5030e24180c314c212440f44183820605d407383a48207008400281750bfa040a087c7270f721efc667885f0305040e11b802102ea00042e78bc501420554172825b04c6166c0e980890206065411582750542335c2498727021e1ea211bc17505b2173a115c27908a1085606c81e982020fb20e3c3e5038d06ae2a684d8831f09e40c7419387aa0624578418f842a13dc14b8280820730b408180ad092a171413d4183981a1eaa0b1c059087e0d342a1412b90ca092444a40b1890a3212032c06506722bda02cc7270eb213143ab40218042027402c85950042017402d80b1092e08ac02c8407080a03fc00081db025631842e4412b89060efc21d40b1804202740584127924204861b2828481631a5c02c859502ea008402c80e90bae017402d822b081a03d407f812b05ae048411180b1024e1d12090c40701ea03fc1f9812108d21d142da81ba8243082c090412b8b12016602c859b07e6008402c8403025600041ea805d00b6027424b822b02c605d407485d71982103426c80f501fe060c2c682d7031e0ef429689270642088c5f7880b099e0d920c7cc89051e082c10a8ac883070fcc0108059080604ac00083d500ba016c04e84970456058c0ba80e90bae330420684d901ea03fc2c682d703060ef429682230162143c5f081f88307008404e840d00b604ac24b805d00b203a42c682d7045603d407f817517261074147848903ee08da0b1c82b0ff21e2440187330a6a2092095c0590b3604ac01080010e2a017402d809d030610340b182d700f9058e2c68058825701642cd812a825b0e543dc412b804203fc5f0802101fe017402d809d03b607141998059081a163416b885b05d10166000802101fe03a4204816300b20f541f980f50c0e017402d8019013a08ac095880f0bae13642c785ad08c2) (ReplayFast.packedGroup 6 0x68c02a40af8042006406c8bb717b604140208b9b015d09e6644856084ef006400f427586521002137c7a708c1040e08187e884db00e461e8368836b132c36a40e5839a06d2071c58b08c5038607180e101ca001208bc0e3022d0026004864e813b05b4225809c8487028412142698b161b1212fc823000217220e4c1c911ee1d5422388da83930d3c0e488e084a30a74040404988260122127c4ff023d092651584330885071e0e38a2a8463008467b40538462014a068c0d902da086c0688bb6848b28341b3418f848a063c52e8a3a848b063c2178a3b0772296a11ac23513cd014e0298ad4846308c411a835f046f2bf40d08a80846b27dc0d089e084632aec1af89e6845f1bdc40780750ea108ae65383408443008426a415d82ba32a2050c5950141086e0b683da8433035c17342178062048210acc6103b5083e630846f06e908262b5870083fb008403c41f983960b6c0ed41f793f62b340e18b00838b07f41048a268267165c043c1c50b1a0d8c01088e10ea2237404385dd11b204cc40741c580421bda049c205109101661ea805900ea0a0c0e2809283d30f640f441b386c206ca0f4c5a519150786048837680ab00d402a853d17ca068c1e741d38876076a085c10b17f5063e0c786a307a60eec5b840b7804221ec05b8bc8838f0cdc1e683c71699071626286fc80a3026c01185b10b6e139c02841c18062060a0dec301090a327a0d9c30b0606003c00883d0828b056c0a241b18196083a069c43707fd02ee06980ba82d705ac01085aa8133026425441a5834a2ada0d5c04718ad069e427884707060e14227419d85e61e6a0cdc73105160f74416419788420d9c0d9419389fa2ed40ba418f8d4610ba0c5c4ad1805061625986050b42186418384c707f20e420c1c03f00bd05e6018805e82eb1a340ed417386320dea0abc15b02ae050a0b8c1470e6105560e881da820713bc58b8b110ad62c5205fc6d104da20d200ac591002a05c405a4069839a177a032c2630169005606280c9002a098c071850b0c51005608c810302da019406280c900d2008400c8015017e0782081c065000901a600c86710d61019603484070042006403280c5023221c406480911541019603484070042058c0818065055610a2081c02102aa040c63081e08207058c03484070206162422f410382aa101408c816d116212441d184f9080e01a4081841f0a9e15742a582af0451058e0b681190285040e08c83ad0566058c08183ab17d22f746118491116202aa0b1c3ad08be104413e8bb506ea22c424785c506f105560348407029f0084550406980d20aac050c591016901a60b68c130232006406280c910e202440a7845701421014064811910e203143548019012201a461e40a18b3e0284243849c829f1014064811910e203143548019012218dc034c13f06ce01a4237818b067a0dac2438c8480a7014c556414582b2220209dc503157104c61058852825b0fd41cc8423029e3062047c3a318c2023a095c157184d049e2cb885c8243008443d411f8042077a02fc02100bd017604d805c823b16642b740bb818a02ea087cbdb10b9040e00c8011002e1b2a080c2fb05fa121412840498092057a06fc04718d50346017810481872adc53e8af6817f038408b405b924a016a05ac02103c502ce47985af113502a62558768813b06141a8809c8143039406480c502da061404e801500ce045c054409d837606e4354862881271bfc03a8758811f32942bb819c8117205c372838f1029021e46483870ded01be008801700bd01b60cc81a680d715ac47040618afe151a02ec5030469016e0fb823e80930f8c4524021804201bc024800106461aac02d8061011601b45ca81750c4a017426c859300d501b6010817502ba021c34f810480c300840008049064601bc35585cc809301bc02e805b004205d403080e1018a01240a28135013a2e52030c08b00de017402d802102ea0004176806118ca0ad404e81db038a0ccc355886f081a1dd4312801b0b8205cc241806d19121a04061808f0e2a17244e0822f0f96240409583b1038101b62b080c319720c02030c06f00b605d4010805d0116000403683011912311c244848d06c61aac3658361013a10343ba862506f2152c030406d80de016c0ba802100ba0bb40458001013a01b404986ab0d9610343ba815f0c4a15ec0b980d3032e1a040cd8c9d0ee233540c9817903d213ac480863b0d9a0d94122859f0bee1fb2049c48d09320ccc29881c50b1e076a036c06f013a016c0ba802100ba0bb40458001012604142b080d301b2035c03681d31902058a036c10501ae15840ed8013038a0ccc036874a812701bc02e805b004203a4206813d0d560ff414d869a811701bc0ba802101ce02740af80190d55022614f81da80df00840ba80a102aa021c04485150032149a032c2b307bd012609f82e102750086049808b00ca017402d8021038a0ccc0378b950092000426c875d042a141463083530b26320c093406f81260124032802101160714199800109b21d7410a850518c205d42c98c8300ba016c31a8bc101661d2c0e8806f024102ce02480650042000426c81750c6a024c04581c506661d7410a850518c2164c0738bff144a1554360854b01a20af426140938092000409884d880d714143ae88a5190606ac1ac877119a9)) (q (ReplayFast.packedGroup 6 0x64048801f065a1e9c06a8c9d0322000a056c0b10b2600840a48033011202b4067861319463214643815b0912186c2c4827d00061064194810082b7052404480330c26033c058859300423214643861b01ea063a067c149015a02240198261019d05260a4855d02921014010819d00620c042428c9d179200840ad837b020107ce0108bc8833b02c45fa81430162052420283ad17ea106c2c98021033a15640c7419d8b261624001418f884a13520a4c1490aa208ac0a4c1f30c6a02c41308149031e00840ce40b18b2202c2021cc61008502c603280b0845f156c058410982da218c27440b1816204242b085a7045712bc1808106821302c42568c85045502c62028109048e08bc34180b106f60d8404d422f990a08bc65140b186f201140588682848f311c180822f86c2338a115c107190609e2114c85d08122ad2103c3b5076628ea085c10b1455080601c811906d1012602483ae83ff16645ff41e38b2a1c52030c06109e106c6010806e815312ac05484b90a9a135a054c4ab015208a40a640a983620a3c05481ff02560dec0f141ff804201bc00c802f065a078e27981098042164408040a9804206c414781070212169c01380a906f61bd2054c5930b1a02a20d8c5550362008423682890a5d06c62c58555045503f607e8682833b164c46d88dd071e1bda0cac0210c7906460448bec81330fdc04c40cb87c2032a088c17f19ae04443934171845e06c2088c7bd0f561f14141811082bf1bac4334137896e000467441358112051a021c1950086067208bc07d0fc5040e13586fe816f02243284099804212ec04c80b71255038e54984a081c3000c58840cb86260c542488d048193159414340c5840e08040ff40bf8462226204ec9250ae5022606280c901c2022404e8628811303840b680c5019202240af809d8d52093a044c0890192006435980bf02e202740c88be0813b038c0658135017e165429680890b32046c09b80e1018a03241188c59170e214c36f810300fa0ba408b81f7013a14fc1c985c716f9040e1238102817f046c09a813701c60224065823106d2045c12180bf1621045e08d8135026e038c04480e101960314064823100fa027424a8469050a1b7c56340e38042038a044c2dd0196031406480210032076c0f186a9022e2e24050808902aa06bc08e425d91ee23c421188e082a72c1458989d900ba2c52072c297052a1cc2033c06701c905160a98144841b056c10641af82b606ba11bc237157507ee0fd8440849700c41c4420d82a617ea0d7c153035d0806100820d144d0926194838c83ff28ec55481ff040d08a62c88c02827704ec55d4227804211c419d858b044e0e2c46384391175089e113843d0e01089e38484390e05081664e83a3004d07860f08597188e00046518aa10d060dea0f0c00103c107ce0838c830ac1078604d88130009077e16c8918838f0f1403541bf8a120ecc1ec839e837b00640f0419386e6064a0d8c8e1112a1d4408888d88343207400086e6833b21ac1bd417180421a32098c0bd084204bc0b8412780022a4a079c0210de902ae055807c813f08a404f40b7870e252a04fc5410ac204c2043c02101e6027c0188b930912322407c80ff00be2f2401d8087044e096423d82731836092403e880e810f085c07980ff033a027c01882fd191202dc0e38127040a16ec04341278afa215c5668ac70ad62b2a05bc031042e03cc07f80f901ce067404f82fd191202dc1f582491092021e2248127010e21720cec217013e3224079826104ba00c45c9848900de07d410282fd0d4206741b081e10b26069a0cec0f300622e4c12e809f19120984244806f03ea081413080ff038e2122079cacb00622e4c24280f3190632242b081a105fa06741b08c89013e08a4105886106ea211a0d0c1bd091632720cec09f14563224105822901e616245668ac70ad60f4c42b40f39912320c04f82290416214c07981f705d214fc56440f38452082c3f1409f9912320c0ce802101ea03cc2a0856101e6111404f87290dc61e3c03a89e8833b32240188b930912320c02f803b01e603d406581b10a82158422c418394562aac0ff8a9e824b2b242e38afc80b301640c1870c80b3016456281770b3616540ce4059800a16642cd8059011700840454059804216542cc81a102ee166c2c781df049610ac02c862510ba06fa02cc02109b209ec09280cd0006118443d8c5510ba286c02c8b76834316542c781a102ee16642cd858f0522008405781f28523215439e82a70fc507ce0f982a50eaa1b541c7875683e71f1447b82530a462ad20d0c58310a5067642e80af81b202bc1f7418382ee03240c180c5019600840ce81f302322f24002419d8b2a166426c80c90306032c2c7852d0a36166c5c6819d000a0324010805f10f600fc62a885d16162ad40d08b7a851f154c459822a83072ebc0c18be084d709ac47c428d82d605843a4428b83b6013e02781cb0a89047e630811e8203164c37a405d8046127c02e409b8202026c0058aec82030f84080409b85f60bf40058c95188e1214006831907c227c44e58aeb06b6026c28188c300021bca142c1fb0d8502fe05f86f91051065e2cf819685030b2416282c710b109f62028be882a3054427a41ad97461a2c0d641758042072c0ba426f84de119a13dc1530e0907a625981e880ab) (q (ReplayFast.packedGroup 6 0x2b1405e804b878e04bc0a38750806f12b40548c85159a28ac4f4803700322b1a01bc4210ad604bc2be81470eb500d604389c503662b044f4840b0a0608b2011cacd159200345628087138a28ac04f80550c1229cc5df8a9e80332afc256800d158a021c4e289e9081600641b081b301560bfc5618a2b014a02a456680510c4e06fa00cc023157e2b04430822d0b5201fc2808a7319be078c269400d93d22b2c01a800d1592021c4e2805d14e60064515803715820d8456384cd00dd00de0068ac9010e271402e8a730a06102c01a833f045a2afc025836d121900660068ac9010e271402e8a730a06102c01a801906c22b041168695157d0066019800d1592021c4e2805d14e6102c01a8ac706ce018c00c8abf097a30e4318857d006e05ec0e44019801a2b2404389c50a06127c205802300320d2a031c03506ce00345648087138a01745398503093e0cfc0118129099a2a2403e8150806f2b2428186fd0b4e162c1048acc806b026c0068087138a102c5648abf15960d6c281822d158202ac0d0400d992a0cfc1478acd190e021c4e28acb001a0d842058ac7028e14a42be856b00421b62006c28f159a2b2c2528c87145612b404389c500462b0400682e300c61374561803509ae062c5d684b114e633740be84c8806b0a3c566853b0abe0cc4555400d95962b0426e89e9001a0c7c1b680cb09c1003601a89e91582018c56580230c2a183c30186110ba6181432f809d01462a7c1d683d707c22afc6468ac9095a0a3c60b8acd001a129401b8bab14e500de56589e900e605345448001035900d601a803714e61c6455f409d95820b8c2d1817d030212045398a9f0e320eb455f83d710c20c32037c07d0261006607b814a802b005400c833f0b2e00040a78a930062282a00ac4ff03aa005400782428033003c00c80150b32090a00cc0790032029c056845d08ae031c2c880e9000201bc0b68089002a165c2968229018a02e406f81f5013a12440ae40c780021174053801901d2022400a8597152600c41b280cd0416031c09e82ab011903362c8852c818f082c062813d0cee0dcc2c88c40815b01e400080ad152600c41b540ad8002003c2cb8822814f003c00a87e2803302240b68597003209ec0958ab5007a03442c8885c80f3003c405403f8b32085200ac01500f22f8401f40798002003c2cb8823012e13fa01fc5970b22003c0c4802f156a03a400088230b3218a40e940158b22006401f859903b6073c03c80e90436003c01883f30b2e005440a87ff0b5e10841b5822680f316640ed8019007e08642c88079001e076203cc019007e16642c881db0332073c0688ab50b2e1f2c3e84075807e072c5cd80a680a70754048400f801e00be2c880158b320242007c7cb0b22000417481f9005e00540078597041e162c2cc84a10582076c11a8271039a06d42068075156a315425d402f801e00042c8851d17360ba43e588d317a602a40dc858b172a075441840158b221664007859700f22ad42c5802f045203d400a800f0b2e00041f08275039219fc2308171006230e4450402f8b2e00040da804709a2314c040815f05a6152446d40158b22005407d8ab500f202b2016c37b029d00560168a29002a165c0a78591001e00041bd803b012e340c17487cb17a6019c0ed846f090e125415682a90692119c29588a3117500b62c880f5005e2ad200ac597029e003c016803105d21f2c0c9801501b21894440827103aa013e2c582c0802b16442cb8205091e234c5058014805b000443d400f801e311c00780ad0f960ba40fc8be10b2e053c2c8816d032600b400a840d0c4a042402987d305e100b608d804f028900562068625005a2ad2007c7cb05d2003c2438301018d003e0b6859717a6234c2068625007a2ad442e8015036e06ec0078686818f0dbc3e540ad8b2e053c10787ca80f30fcc017812b04f6165c03c886310b901e600080ad00f2279a056c21707e6165c05680bb8b1619fa056c48301b2162c1a283ec805f0004017887b07e6165c62a885c812b025c25381af0ee9024600080170dde227442d81ed010a21e42cb858b01222264472889f0aca1aec44a409199da1e1200dc0190cde0dec04a80fc802f216c1208231004200640f68091015a23d4629838b118a006c00680170622025419688e70f4e0c14477812d11bd006e0108c530176004400d806f018e036c0f780dd0d062e740b940bb8042314c47a8277019a02ec1df837b081204aa05dc085111207c406b878b04920e34477831d11be0ebc21183ed081e0fcc3198641183102b6118802110b607b40f88091048209543df84a1026e02140568b9d0f160c440f7824904ee105c1c6832b063a09243de87a900320c3c0c382f906d6108420786390be62f0c3c240ad8f760efc04287a906ea0ca43de86670f71024636d82550dfd023e04484de80cb0224311404589a20944411401f8306071451482031539001600f80ed01e203bc002401f80ca007c0198031008a041c34184050b260084048837b074626fc26a4045803e00cc0188107015a164c010828f044a031422d401f982e02b460a801f172630e42428561080a02c42c980210202023c06184d4803f02b42c98b9305fa30e424284890b121584202801f0122011419483a90176000a048c0210201007e2028b93090a0bf42c980210202) (ReplayFast.packedGroup 6 0x194002853b000e085c62a85970451001e10b8ab50462315429d806701323352002cabb1386001c5588031000a049c2c8859701350016033800506c202c403f8050800b02dc67e852103d600143fe4067842e047a003cab5190613741a1813b1572127c10b831d0a722abc2598185098e183c32a83250b3a001c2fa405183c224742b6805080cb01946418ab90062320c28181c101ea28a400b8597188e0054093809d06c202b411a812f018501966448abd00ca311c1b38049860212240d8817901f600ec024406581ea28a40188065188e03a40588ab3078204cc114812107e1019664480f500ca00c46238217036204cc0de807680cb05bc5144055901620541c5805480c705b41188cc4806f00dc310401984c6006202dc59904d1015e2c8811c8013008c00482af04b208c401e814f0b32074a004c231007a02840048023027205b401a80650ee900f602b803d01420024011813902da00d402d877480af00f40118259055e10ec2ef403d8a0e1664118802300c60024210825f055e096422b803d014204e402b80eb00ea019c35c801d03b6068c0e7811280af08c4044808310ba015c03689c080c7002422b845d0142008c13f84210b3209041188062807b00240118139107e1664118803d011a053a01ec02300de087c0b68009027200f40bc81f3036203fc05084210b3209041188457010a039c07f83ed18aa00240118139107e05b4044861f092218c41b2406f82da0024011813903e620fc07380ff014210842cc8241046200d4037845d08ae024c1f785b3024602e411f40938a5a021642e824b03b901be011823100cb053c02dc0970bbd008e2c8823100b6053c01182590112166443a811b0515016e0118009011205b41188c1308ba096421085990482076c21d809b0102028c03b80ab0a2e0322011c00901121664118816d0046117422b805b182605041b4842104820dec031c1a70136020403582d50145016e01a80090046117429680890b3205b443a8c6918260504100800b0012117404485990402115c21082410462018c085805b07e6077202dc0d701122f64020805a80c719dc1d583e10ae2024a02dc16d0ad20fa418c849100b5008e0448875046200242c5851e801302240a3823100460aec0044023804616642c582be804702240b1400980de02242cc814702da050c08c82bf04c2096414080650482021400480bf113a018c011889e8013051c10f827f023204340ab824105a200042f885eb0bda191c2f480090ca630645b08c1d0aea081c18e834306ce22ea042c1d300d501be0448599028e05b40a18119057e098412c828104fe01940ab8241085a0b4400085eb0012089c213836700d6283418b40098bca23d440a85e7110a23ac433843b0aca30c429b88cf001206a41b881d10f621f7a025c51901450086037816b00420212021c7b1008500ce12c80328043059c025400180420002056c021036902ae01086ec808b008402240a78042040a052c02102bd028e01084d0813f0084088409d8042038a04dc02118a50216010828c81030084040407f80420e0203dc02108b501de01084da80eb0084250407380421d82038c021061101be010816080d70084336406380421bba02ec0210e01015601086e480a30084383404b80421b5a01bc37d01a610c201ac59904c900ce06b8015032100060008700804b0fcc03d40018b22009401982cd0002165c2688c0703b500ce0b382cd01220b2c2f8864711fa165c47b8033146a2382019c59704b9009600085970e02231c1c588f6804709fc1cd8894802f028400b401982ee10140574017804a166c46e88f9002e1d5c47983fb0032008c428858f11f6145c03b888704ae00da011c8f90032094c3e040198032166c47c88dd0a2e005c3ab88f307f605941ae8077174e2144443808510d1005e47c802311ba0084118808902da1bf44798cc502d20fec1c288d1002e00d4025858f006623ec5d38868809723cc46e80b30872108c11388fb18ba23b201ac8dd046223cc01086fd04fe0e6c15c88fa802f00d447d858f002e226a01ac8dd11f208c447983fb00421bf421c803504fe1aec5fc856511360aac443403591f200d401bc869049a1f0201ac023011205b41188cc5006708c4011816d0112035c08286070042205c03a807c804b065444d40238482237401082310dfa23cc0b480b50b2a096c47c8869174e00662c788fa8023000c2308ccc801b054c500400b95960044561801901522b24006803300150036563801901522b2424f85a714560044561800d158a021c4e2850308e60c9c55f802300e2072c03789e88047021c4e28025159229cc66b84b48033008c5648035006e006201ac00d006a2b12011c011158600345628023006a00cc651402389822b34284800d158a0ecc04389c51456008c05281e9157d00ce2818011001a021c4e2836113d2102c560805d045a29cc18d8abe802300345628087138a004451580330b4e305c2c08035004202c420586fe806b2b3402a8ac6802300345628011159a0f3401a8ac70afa01aa01ac035002202f40118037845e2eb2008c4af078630e4008850d006e2b1c22a80b1192d00de4f480bd001a2b14210804a806b00d40288a2a806b2afc01b8ac9006a2b1c0068ac50b4e2b3402ac57d038d01464f48abf006e2b2401a8ac7001a)))) (q (q (ReplayFast.packedGroup 5 0xd400180a3010201d404d806b032e158c167853d00d9000e00681150b32076c0038591007a00042cb8bb506c2000c0088ccf15dd00d60168599000e1644006803d00160ac4283821d17b2232c08a859715e20044667402d8b32001c01e804e805716640ed80070b22003401e80010b2e097c3c28043176a301c6308361042e2eb42c58435199900062cc858b0b2e001c1b58421005a0fcc12081dd0b22003401e802b00de0002016c00706d61644006803d0b2e162c000867f0b7e020404d80ad014a01dc08785488057001c01e85970cfd008e44782c0801b0964005c007001a00f42cc8239001500362cc800b001a08e42c88015027e018a006c00b00120032002c04d000a0bbc009c36b000d00362cc82388017001c01185070b161664006800b0026035c11f8be103b6025460380f9013d008e2cb85910136069c03a82530b32004c0108081059617bc2f0800d0016035c11f81e501ca08442c5804a8027002404480128017001c2c5802306d6166400581350071008e01b858b0056165c003802306c20e3401640238b16165c01680070b1600342cb8b55004619fa015c591006a00aa01bc591006b162c296402b805600d41ce8116806b00ac2cb803f034d00ae2c580350b1600fc0154035801a08cc1ce846b00fa09b41218aaa805b069c015c5910b2e026c051825f0a3207da009c6b700a1003601680370056164401a8597001a010c03a858b029616640518299010100360158591006a26fc2c585990026075c00640378056164401a8597034e010c01689bf0f3500b62c880350b32004c2c5800900722aaa015c5970b22329c01a80a903f6069c02187e3001e01f40138bad041d00760cc807c802b002403240078b2e16640ed8007176a053a003c0070b2e0152003c0150a0e001c50684cd0b2e04dc4df875f197a070c66b818d00ae0abc0fe40078a0e005403e86b9003a001c2cb81370b32114c0d181db022631842a28bbf04b2016a003c507002a001c229859700e1001e283801d002a1ae403e85df0b2e16442c580710346044c0e7802b03be2ef45e885910b2e01cc00e80eb000d00ae283807d0bbe005435c801d0b2e01c40d18113039e0b642c583350056123c4658673027a00dc3ea4015802a00c4016805f005e282a02fc079005b1644016805f00fe23142cc802d112209042d783fb117501fe2cb802d1181017e2cb802d044e2302016c5970012005401881e70b16119a00ac05f007604842cb802c8013002400a40018002227a022ccd70b320112037c09b010202942a480ac80cf09c407540658012023a028c0090321001e1e5853d1381001655689c31576) (ReplayFast.packedGroup 4 0x140008597002a004400e89c3034a162c0cd4011803a000c0008013002211d44df401d8002165c00a87850016001c3e58ab705d208ec158824480232f5c4df40038042002c2cb80110b22000401782290c0e06640118417000600042cb801c804700840058597002216440198001005e08a435a8607008e11ac001858b05820a4c07040218016165c00880330002181c0178021008e048c2c5826e804300042cb85910c0e002c0cc8229000e105c13a801d8f96097a008c02f000216442cb800704522e743c581ab17b6092405c400d88a6097a001cc51000d00060038599007a00040ed8003038203e40bc803100760554006858b004500362cc8003000e00f4000858b02fe021a001c0030b1600342cc802b00160074003803d0a0e027a006c5990056076c005800300fa073400387a7003a165c2c58507008a01d2001c0070b3200f4001858b0582077c008800d022a000c003800b043a164461687a70052084c10f859704ce0ac405180750136141c03685570a2e14f4060401180d2019a001c00b005a0ac413f85990056076c0038591001a00f41208597000600445da8545012e138c46980ea80230fcc0518081013618342f785ed015a19d432980610049000e283800b005a0ac410e827f0b32165c0038591007a00841208bd91196)) (q (ReplayFast.packedGroup 3 0x1c0018c610032005c65e81ff033d0066002801704c6010400c85db046d005e00282db02ea01f200ac223003e0022009c231000d004616d8004801308c4004400f801e13b4000400f801e08c447b400f80020e3c02e40018002005a006c001014d002e000808a8013000403d4007800203ca002c0010169000e11080018a0e00140008003001e00242cb80070176097a002c5970002000c007859103121e1400281c1042e18fc0248c408007001400180010b2e001c27f800b0f0a003408a802706c22ed403a400d83aa00042c880910f95002e00080030016165c00389bf0f62045400d800c800b13fc2c880530002) (q (ReplayFast.packedGroup 2 0x13cc00084c505b20492004c0170012129c0094009800e14ec00284f30012003402c40098002001c262853b09e6005c11b8ab9001e094c15b8008801b004400a8241002e00142cd800c802b001416e82e88023073407a840d02b2004407f8017002a08f4106400d937e000a003c231001a1624007824f000a) (ReplayFast.packedGroup 0 0x8c4005824f000200142cd80028003001400480070a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18653 : (runProg 6 (evenMask 217) (s18653,get4 s18653 0) p18653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s18653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5364 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1292,(R Z6971 u70 70),Z1292,Z1292⟩,Z2274,Z3641⟩,⟨⟨Z272,(R (R Z5664 u36 36) u100 100),Z272,Z272⟩,⟨Z1501,(R (R (R Z7186 u18 18) u82 82) u118 118),Z1501,Z1501⟩,(R u49 Z2517 49),Z3875⟩,⟨⟨(R u76 Z612 76),Z5792,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z7292 u18 18) u82 82) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2859,(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6191 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u40 Z2034 40),(R u63 Z3239 63),(R (R Z5196 u84 84) u86 86)⟩⟩,⟨⟨⟨Z35,(R Z5389 u86 86),Z35,Z35⟩,⟨Z1333,(R (R Z7036 u70 70) u118 118),Z1333,Z1333⟩,Z2348,Z3697⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5719,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1517,(R (R Z7217 u18 18) u82 82),Z1517,Z1517⟩,(R u49 Z2543 49),(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z658 79),(R Z5819 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,Z7649,Z1892,Z1892⟩,Z2990,(R Z5058 u84 84)⟩,⟨⟨Z979,Z6611,Z979,Z979⟩,Z2108,Z3320,(R (R (R Z5237 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5511 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,Z7113,Z1394,Z1394⟩,Z2364,Z3758⟩,⟨⟨(R Z483 u12 12),(R (R Z5757 u36 36) u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1550 u86 86),(R (R Z7240 u18 18) u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2647,(R (R Z4578 u36 36) u100 100)⟩,⟨⟨(R Z718 u70 70),(R Z5846 u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u40 Z1925 40),Z7696,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3087,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨Z1086,(R (R Z6749 u18 18) u82 82),Z1086,Z1086⟩,Z2146,Z3452,(R (R (R Z5274 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5606,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1436 76),(R Z7161 u118 118),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2397 u106 106),Z3813⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2719 49),(R Z4780 u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z6063 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1955,Z7762,Z1955,Z1955⟩,(R Z3121 u123 123),Z5160⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2217,Z3566,(R Z5329 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5372 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1300,(R Z6979 u70 70),Z1300,Z1300⟩,(R (R Z2289 u100 100) u106 106),Z3647⟩,⟨⟨(R u79 Z331 79),(R (R Z5670 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1505,(R (R Z7191 u18 18) u82 82),Z1505,Z1505⟩,(R u113 Z2527 113),Z3886⟩,⟨⟨(R u76 Z616 76),(R Z5797 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1788 u36 36),(R Z7341 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2920 49),Z4875⟩,⟨⟨Z917,(R (R Z6211 u18 18) u82 82),Z917,Z917⟩,(R u40 Z2044 40),(R u128 (R u127 Z3291 127) 128),(R (R (R Z5201 u84 84) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5399 u86 86) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1340 u82 82),(R (R Z7041 u18 18) u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2352,Z3718⟩,⟨⟨(R u65 Z434 65),Z5730,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1527,(R (R Z7226 u18 18) u82 82),Z1527,Z1527⟩,(R u49 Z2549 49),Z4422⟩,⟨⟨Z671,Z5823,Z671,Z671⟩,⟨Z1899,Z7673,Z1899,Z1899⟩,(R Z3012 u106 106),(R Z5071 u84 84)⟩,⟨⟨Z1023,Z6663,Z1023,Z1023⟩,(R Z2130 u106 106),Z3326,(R (R (R Z5248 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5544 u36 36) u100 100) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1399,Z7118,Z1399,Z1399⟩,Z2368,Z3763⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7245 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2669,Z4634⟩,⟨⟨(R Z723 u70 70),Z5856,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1930,Z7724,Z1930,Z1930⟩,(R Z3096 u64 64),Z5144⟩,⟨⟨(R Z1154 u24 24),(R (R Z6756 u18 18) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2150,Z3500,(R Z5281 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5614 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1470,Z7166,Z1470,Z1470⟩,(R u63 (R u15 Z2411 15) 63),Z3832⟩,⟨⟨(R u76 Z600 76),(R (R Z5778 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7278 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2757,(R (R Z4816 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),(R Z6087 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z7767,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,Z3177,Z5166⟩,⟨⟨Z1259,(R (R (R Z6906 u18 18) u70 70) u82 82),Z1259,Z1259⟩,(R (R Z2236 u111 111) u123 123),Z3613,(R Z5339 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1310 u18 18),(R Z6998 u70 70),(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2326,Z3665⟩,⟨⟨(R u79 Z341 79),(R (R Z5708 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1509,(R (R Z7196 u18 18) u82 82),Z1509,Z1509⟩,(R u113 Z2531 113),Z4038⟩,⟨⟨(R u15 Z622 15),Z5805,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z7639,Z1809,Z1809⟩,(R u113 Z2958 113),(R Z4887 u106 106)⟩,⟨⟨Z960,(R (R (R Z6227 u18 18) u82 82) u118 118),Z960,Z960⟩,(R u40 (R Z2051 u36 36) 40),(R u128 (R u127 Z3295 127) 128),(R (R Z5207 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5411 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,(R (R Z7045 u18 18) u82 82),Z1366,Z1366⟩,Z2356,Z3729⟩,⟨⟨(R u65 Z446 65),Z5740,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1533,(R (R Z7230 u18 18) u82 82),Z1533,Z1533⟩,Z2594,(R Z4486 u106 106)⟩,⟨⟨Z694,Z5833,Z694,Z694⟩,⟨Z1911,(R Z7680 u118 118),Z1911,Z1911⟩,(R Z3016 u106 106),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨Z1063,(R Z6683 u118 118),Z1063,Z1063⟩,Z2138,Z3359,(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5548 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1407,Z7132,Z1407,Z1407⟩,Z2377,Z3773⟩,⟨⟨(R u15 Z531 15),(R (R Z5765 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7249 u18 18) u82 82),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2694 u100 100),Z4710⟩,⟨⟨(R u15 Z734 15),Z5861,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1935 40),Z7744,(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u128 Z3110 128),(R (R (R Z5150 u36 36) u100 100) u106 106)⟩,⟨⟨(R (R Z1181 u95 95) u119 119),(R (R Z6761 u18 18) u82 82),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z2154,Z3510,(R Z5298 u84 84)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5626,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1481,(R (R Z7176 u18 18) u82 82),Z1481,Z1481⟩,Z2454,Z3854⟩,⟨⟨(R u76 Z604 76),(R (R Z5782 u36 36) u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1733 u36 36),(R (R Z7284 u18 18) u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2773,Z4855⟩,⟨⟨(R u79 Z787 79),Z6131,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1983 40),Z7836,(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3197,Z5178⟩,⟨⟨Z1265,(R (R (R Z6911 u18 18) u70 70) u82 82),Z1265,Z1265⟩,(R (R Z2241 u111 111) u123 123),Z3618,(R Z5348 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,(R (R Z7014 u70 70) u118 118),Z1321,Z1321⟩,(R (R Z2342 u111 111) u125 125),Z3690⟩,⟨⟨Z353,(R (R Z5713 u36 36) u100 100),Z353,Z353⟩,⟨Z1513,(R (R (R Z7200 u18 18) u82 82) u118 118),Z1513,Z1513⟩,(R u113 Z2538 113),(R Z4218 u84 84)⟩,⟨⟨(R u79 Z647 79),Z5812,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),Z7644,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2978,Z4893⟩,⟨⟨(R Z966 u84 84),Z6551,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2084,(R u128 (R u127 Z3299 127) 128),(R Z5224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5464 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z7051 u18 18) u82 82) u118 118),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2360,Z3741⟩,⟨⟨(R u65 Z452 65),(R (R Z5753 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1542,(R (R Z7235 u18 18) u82 82),Z1542,Z1542⟩,(R u113 Z2623 113),(R (R Z4556 u36 36) u100 100)⟩,⟨⟨Z707,Z5837,Z707,Z707⟩,⟨Z1920,Z7686,Z1920,Z1920⟩,(R u63 Z3037 63),(R Z5087 u86 86)⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2142,Z3412,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5587,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u76 Z1423 76),Z7136,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2388,Z3795⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1643 88),(R (R Z7256 u18 18) u82 82),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R (R Z2698 u84 84) u100 100),Z4767⟩,⟨⟨(R u79 Z747 79),(R (R Z5963 u18 18) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1939 40),Z7756,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u128 Z3114 128),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R u88 Z1228 88),Z6818,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2191,Z3559,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨Z263,(R (R Z5653 u36 36) u100 100),Z263,Z263⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z7180 u18 18) u82 82),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u128 Z2496 128),Z3864⟩,⟨⟨(R u76 Z608 76),(R (R Z5786 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1757,(R (R (R Z7288 u18 18) u82 82) u118 118),Z1757,Z1757⟩,Z2779,(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6159,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z7845,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,(R u128 Z3219 128),Z5186⟩,⟨⟨Z1287,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z1287,Z1287⟩,Z2248,Z3633,(R (R Z5356 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5366 u86 86) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1294,(R Z6972 u70 70),Z1294,Z1294⟩,(R u76 Z2275 76),Z3642⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1502,(R (R Z7187 u18 18) u82 82),Z1502,Z1502⟩,(R u49 Z2524 49),Z3879⟩,⟨⟨(R u76 Z613 76),Z5794,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1763 u106 106),Z7295,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u40 Z2871 40),(R Z4869 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6195 u18 18) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u40 Z2038 40),(R u63 Z3242 63),(R (R Z5197 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5396 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1335 u82 82),(R (R Z7037 u18 18) u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,Z2349,Z3701⟩,⟨⟨(R u1 Z414 1),Z5723,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R (R Z7222 u18 18) u82 82),Z1518,Z1518⟩,(R u49 Z2544 49),(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z5820 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R Z7650 u118 118),Z1893,Z1893⟩,Z2995,(R Z5059 u84 84)⟩,⟨⟨Z980,(R Z6623 u118 118),Z980,Z980⟩,Z2109,Z3321,(R Z5238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5522 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,Z7114,Z1395,Z1395⟩,Z2365,Z3759⟩,⟨⟨Z484,(R (R Z5758 u36 36) u100 100),Z484,Z484⟩,⟨(R Z1552 u86 86),(R (R Z7242 u18 18) u82 82),(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2656,(R (R Z4582 u36 36) u100 100)⟩,⟨⟨(R Z719 u70 70),(R Z5849 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z1927 40),Z7718,(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z3091,Z5134⟩,⟨⟨Z1096,(R (R Z6752 u18 18) u82 82),Z1096,Z1096⟩,Z2147,Z3456,(R (R (R Z5275 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5609 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u76 Z1439 76),Z7162,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2398,Z3816⟩,⟨⟨(R u76 Z594 76),(R (R Z5774 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7269 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2745 113),(R Z4782 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z6067 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7764 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3127 63),Z5161⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2219,Z3572,(R (R (R Z5330 u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1301,(R (R Z6980 u70 70) u118 118),Z1301,Z1301⟩,Z2295,Z3651⟩,⟨⟨(R u79 Z334 79),(R (R Z5671 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1506,(R (R Z7192 u18 18) u82 82),Z1506,Z1506⟩,(R u113 Z2528 113),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u76 Z617 76),(R Z5798 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1789 u36 36),Z7391,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2921 49),Z4881⟩,⟨⟨Z922,(R (R Z6215 u18 18) u82 82),Z922,Z922⟩,(R u40 Z2045 40),(R u128 (R u127 Z3292 127) 128),(R (R Z5204 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5401 u86 86) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R (R Z7042 u18 18) u82 82),Z1341,Z1341⟩,Z2353,Z3719⟩,⟨⟨(R u65 Z437 65),Z5731,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1529,(R (R Z7227 u18 18) u82 82),Z1529,Z1529⟩,(R u113 Z2569 113),(R (R Z4430 u36 36) u100 100)⟩,⟨⟨Z682,Z5824,Z682,Z682⟩,⟨Z1900,Z7674,Z1900,Z1900⟩,Z3013,(R Z5074 u86 86)⟩,⟨⟨Z1025,(R Z6667 u118 118),Z1025,Z1025⟩,(R Z2131 u106 106),Z3328,(R (R (R Z5258 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5545 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1401,Z7123,Z1401,Z1401⟩,Z2369,Z3764⟩,⟨⟨(R u76 Z497 76),(R (R Z5762 u36 36) u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2670 u36 36),Z4638⟩,⟨⟨(R u15 Z727 15),Z5857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,Z7726,Z1931,Z1931⟩,(R Z3097 u64 64),Z5147⟩,⟨⟨(R u88 Z1156 88),(R (R Z6758 u18 18) u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2151,Z3503,(R Z5283 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5615 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,Z7169,Z1471,Z1471⟩,(R u63 (R u15 Z2417 15) 63),Z3842⟩,⟨⟨(R u76 Z601 76),(R (R Z5779 u36 36) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7280 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2767,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u15 Z768 15),(R Z6091 u70 70),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z7768 u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3194,Z5170⟩,⟨⟨Z1260,(R (R (R Z6907 u18 18) u70 70) u82 82),Z1260,Z1260⟩,(R Z2237 u111 111),Z3614,(R Z5341 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1315,(R (R Z6999 u70 70) u118 118),Z1315,Z1315⟩,Z2328,Z3668⟩,⟨⟨(R u79 Z343 79),(R (R Z5709 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1510,(R (R Z7197 u18 18) u82 82),Z1510,Z1510⟩,(R u113 Z2533 113),(R Z4202 u84 84)⟩,⟨⟨(R u15 Z634 15),Z5806,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z7640,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2965,Z4890⟩,⟨⟨Z963,(R (R Z6231 u18 18) u82 82),Z963,Z963⟩,(R u40 (R Z2052 u36 36) 40),(R u128 (R u127 Z3296 127) 128),(R (R (R Z5212 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5413 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R (R Z7048 u18 18) u82 82),Z1369,Z1369⟩,Z2357,Z3733⟩,⟨⟨(R u65 Z447 65),Z5743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1536,(R (R Z7232 u18 18) u82 82),Z1536,Z1536⟩,(R u49 Z2597 49),(R Z4526 u106 106)⟩,⟨⟨Z695,Z5834,Z695,Z695⟩,⟨Z1912,Z7681,Z1912,Z1912⟩,(R Z3017 u106 106),(R (R Z5081 u86 86) u106 106)⟩,⟨⟨Z1065,Z6691,Z1065,Z1065⟩,Z2139,Z3372,(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5549 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1409,Z7133,Z1409,Z1409⟩,Z2378,Z3774⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5766 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1629 u64 64),(R (R Z7252 u18 18) u82 82),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2695 u84 84),Z4757⟩,⟨⟨(R u79 Z742 79),Z5864,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1936 40),(R Z7746 u118 118),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3111,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u88 Z1216 88),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2155,Z3525,(R Z5299 u84 84)⟩⟩,⟨⟨⟨Z250,(R Z5636 u106 106),Z250,Z250⟩,⟨Z1490,(R (R Z7177 u18 18) u82 82),Z1490,Z1490⟩,(R u40 Z2465 40),Z3858⟩,⟨⟨(R u76 Z605 76),(R (R Z5783 u36 36) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1735 u36 36),(R (R (R Z7285 u18 18) u82 82) u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2774,(R (R Z4859 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),Z6147,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,Z7839,Z2016,Z2016⟩,(R Z3200 u64 64),Z5179⟩,⟨⟨Z1282,(R (R (R Z6912 u18 18) u70 70) u82 82),Z1282,Z1282⟩,Z2242,Z3619,(R Z5350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,(R Z7027 u70 70),Z1324,Z1324⟩,(R (R Z2344 u111 111) u125 125),Z3691⟩,⟨⟨(R u40 Z366 40),(R (R Z5714 u36 36) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1514,(R (R Z7201 u18 18) u82 82),Z1514,Z1514⟩,(R u113 Z2540 113),(R (R Z4226 u84 84) u106 106)⟩,⟨⟨(R u79 Z648 79),Z5813,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z7646,Z1817,Z1817⟩,Z2981,Z4899⟩,⟨⟨(R Z967 u84 84),Z6555,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2090,(R u128 (R u127 Z3300 127) 128),(R (R (R Z5225 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z7052 u18 18) u82 82),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2361,Z3745⟩,⟨⟨Z455,(R (R (R Z5754 u36 36) u100 100) u106 106),Z455,Z455⟩,⟨Z1545,(R (R (R Z7236 u18 18) u82 82) u118 118),Z1545,Z1545⟩,(R u113 Z2624 113),(R (R Z4558 u36 36) u100 100)⟩,⟨⟨Z710,(R Z5839 u106 106),Z710,Z710⟩,⟨Z1922,(R Z7687 u118 118),Z1922,Z1922⟩,Z3071,Z5103⟩,⟨⟨(R Z1074 u86 86),(R Z6719 u70 70),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2143,Z3413,(R (R (R Z5271 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5598 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z1426 76),Z7158,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2389,Z3799⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u128 (R u88 Z1647 88) 128),(R (R Z7257 u18 18) u82 82),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,(R (R Z2699 u84 84) u100 100),(R (R (R Z4774 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z748 79),Z6015,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1940 40),(R Z7757 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u128 Z3115 128),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6819,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,Z2210,Z3560,(R Z5318 u86 86)⟩⟩,⟨⟨⟨Z267,Z5659,Z267,Z267⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z7183 u18 18) u82 82),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2502 u104 104) u111 111),Z3866⟩,⟨⟨(R u76 Z609 76),(R (R Z5787 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z7289 u18 18) u82 82),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u63 Z2814 63),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z793 79),(R Z6163 u118 118),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z7847,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3222,Z5189⟩,⟨⟨Z1288,(R (R (R Z6916 u18 18) u70 70) u82 82),Z1288,Z1288⟩,Z2254,Z3635,(R Z5359 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5369 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1295,(R Z6974 u70 70),Z1295,Z1295⟩,(R u76 Z2278 76),Z3644⟩,⟨⟨(R u15 Z320 15),(R (R Z5668 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R (R Z7189 u18 18) u82 82),Z1503,Z1503⟩,(R u113 Z2525 113),Z3880⟩,⟨⟨(R u76 Z614 76),Z5795,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1765,Z7332,Z1765,Z1765⟩,(R (R Z2881 u24 24) u64 64),Z4872⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6199 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u40 Z2039 40),(R u63 Z3244 63),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5397 u86 86) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1338 u82 82),(R (R Z7038 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,Z2350,Z3703⟩,⟨⟨(R u1 Z415 1),(R Z5725 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1519,(R (R Z7224 u18 18) u82 82),Z1519,Z1519⟩,(R u49 Z2546 49),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z5821 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,Z7651,Z1894,Z1894⟩,Z3004,(R Z5061 u84 84)⟩,⟨⟨Z990,Z6655,Z990,Z990⟩,Z2121,Z3324,(R Z5243 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5532 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1396,Z7115,Z1396,Z1396⟩,Z2366,Z3760⟩,⟨⟨(R u76 Z486 76),(R (R Z5759 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7243 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2665,(R Z4593 u106 106)⟩,⟨⟨(R Z721 u70 70),Z5854,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u40 Z1928 40),Z7722,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z3093 u64 64),Z5137⟩,⟨⟨Z1129,(R (R Z6753 u18 18) u82 82),Z1129,Z1129⟩,Z2148,Z3458,(R (R (R Z5276 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1442 u84 84),Z7163,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R Z2399 u106 106),Z3817⟩,⟨⟨(R u76 Z595 76),(R (R Z5775 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z6079 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7765,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u63 Z3128 63),Z5164⟩,⟨⟨Z1235,(R (R (R Z6904 u18 18) u70 70) u82 82),Z1235,Z1235⟩,Z2224,Z3589,(R (R Z5333 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,(R Z6993 u70 70),Z1304,Z1304⟩,Z2318,Z3661⟩,⟨⟨(R u79 Z335 79),Z5693,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1507,(R (R Z7193 u18 18) u82 82),Z1507,Z1507⟩,(R u113 Z2529 113),Z4018⟩,⟨⟨Z618,(R Z5801 u106 106),Z618,Z618⟩,⟨Z1791,Z7575,Z1791,Z1791⟩,(R u113 Z2946 113),(R Z4883 u106 106)⟩,⟨⟨Z940,(R (R Z6219 u18 18) u82 82),Z940,Z940⟩,(R u40 Z2046 40),(R u128 (R u127 Z3293 127) 128),(R (R Z5205 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5402 u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R (R Z7043 u18 18) u82 82),Z1343,Z1343⟩,Z2354,Z3725⟩,⟨⟨(R u65 Z440 65),Z5738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1530,(R (R Z7228 u18 18) u82 82),Z1530,Z1530⟩,(R u113 Z2570 113),Z4470⟩,⟨⟨Z688,Z5826,Z688,Z688⟩,⟨Z1901,Z7675,Z1901,Z1901⟩,(R Z3014 u106 106),(R Z5076 u86 86)⟩,⟨⟨Z1046,Z6675,Z1046,Z1046⟩,(R Z2133 u106 106),Z3352,(R Z5259 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5546 u36 36) u100 100),Z141,Z141⟩,⟨Z1403,Z7127,Z1403,Z1403⟩,Z2372,Z3765⟩,⟨⟨(R u76 Z499 76),(R (R Z5763 u36 36) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1606,(R (R Z7247 u18 18) u82 82),Z1606,Z1606⟩,(R Z2671 u36 36),(R Z4654 u106 106)⟩,⟨⟨(R u15 Z730 15),Z5858,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,Z7729,Z1932,Z1932⟩,(R u128 Z3108 128),(R (R Z5148 u36 36) u100 100)⟩,⟨⟨(R u88 Z1158 88),(R (R Z6759 u18 18) u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2152,Z3505,(R Z5288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5619,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1478,Z7171,Z1478,Z1478⟩,(R u63 (R u15 Z2420 15) 63),Z3848⟩,⟨⟨(R u76 Z602 76),(R (R Z5780 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2768,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z6095 u70 70) u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1977,Z7833,Z1977,Z1977⟩,Z3195,(R Z5173 u106 106)⟩,⟨⟨Z1262,(R (R (R Z6908 u18 18) u70 70) u82 82),Z1262,Z1262⟩,(R (R Z2238 u111 111) u123 123),Z3615,(R (R (R Z5342 u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1317,(R Z7000 u70 70),Z1317,Z1317⟩,Z2330,Z3670⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1511,(R (R Z7198 u18 18) u82 82),Z1511,Z1511⟩,(R u113 Z2534 113),(R Z4210 u84 84)⟩,⟨⟨(R u79 Z645 79),Z5807,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R Z7641 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2971,Z4891⟩,⟨⟨(R Z964 u84 84),Z6539,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u40 (R Z2053 u36 36) 40),(R u128 (R u127 Z3297 127) 128),(R Z5222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5414 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,(R (R Z7049 u18 18) u82 82),Z1375,Z1375⟩,Z2358,Z3735⟩,⟨⟨(R u65 Z449 65),Z5748,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1538,(R (R Z7233 u18 18) u82 82),Z1538,Z1538⟩,(R u49 Z2598 49),(R (R Z4553 u36 36) u100 100)⟩,⟨⟨Z703,Z5835,Z703,Z703⟩,⟨Z1918,(R Z7683 u118 118),Z1918,Z1918⟩,(R u63 Z3024 63),(R Z5083 u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6695 u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2140,Z3378,(R (R (R Z5268 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5550 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1412,Z7134,Z1412,Z1412⟩,Z2382,Z3793⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5767 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z7254 u18 18) u82 82),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R (R Z2696 u84 84) u100 100),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z743 79),Z5865,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1937 40),Z7754,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3112,(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u88 Z1217 88),(R (R Z6763 u18 18) u82 82),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2156,Z3536,(R Z5303 u84 84)⟩⟩,⟨⟨⟨Z261,Z5638,Z261,Z261⟩,⟨(R Z1494 u95 95),(R (R Z7178 u18 18) u82 82),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R Z2477 u64 64),Z3860⟩,⟨⟨(R u76 Z606 76),(R (R Z5784 u36 36) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1736 u36 36),(R (R Z7286 u18 18) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2776,(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6151,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z7841,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R Z3201 u64 64),Z5180⟩,⟨⟨Z1285,(R (R (R Z6913 u18 18) u70 70) u82 82),Z1285,Z1285⟩,Z2243,Z3620,(R Z5352 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5387 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1326,(R (R Z7032 u70 70) u118 118),Z1326,Z1326⟩,(R (R Z2345 u111 111) u125 125),Z3692⟩,⟨⟨(R u88 Z385 88),(R (R Z5715 u36 36) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1515,(R (R Z7215 u18 18) u82 82),Z1515,Z1515⟩,Z2541,(R Z4246 u84 84)⟩,⟨⟨(R u79 Z656 79),Z5814,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z7647,Z1871,Z1871⟩,Z2984,Z4901⟩,⟨⟨Z969,Z6559,Z969,Z969⟩,Z2104,Z3318,(R Z5234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5469 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7108,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2362,Z3746⟩,⟨⟨Z459,(R (R Z5755 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1547 u86 86),(R (R Z7237 u18 18) u82 82),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u113 Z2636 113),(R (R (R Z4561 u36 36) u100 100) u106 106)⟩,⟨⟨Z713,(R Z5842 u106 106),Z713,Z713⟩,⟨Z1923,Z7691,Z1923,Z1923⟩,Z3085,(R (R Z5105 u36 36) u100 100)⟩,⟨⟨Z1084,(R (R Z6731 u18 18) u82 82),Z1084,Z1084⟩,Z2144,Z3418,(R (R (R Z5272 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5599,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u76 Z1430 76),Z7159,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2394,Z3800⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u128 (R u88 Z1650 88) 128),(R (R Z7261 u18 18) u82 82),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,(R u49 Z2706 49),(R Z4775 u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z6031 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,Z7758,Z1941,Z1941⟩,(R u128 Z3116 128),(R Z5158 u106 106)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6826,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2211,Z3561,(R Z5327 u86 86)⟩⟩,⟨⟨⟨Z269,Z5662,Z269,Z269⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z7184 u18 18) u82 82),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u49 Z2510 49),Z3868⟩,⟨⟨(R u76 Z610 76),(R (R Z5788 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z7290 u18 18) u82 82) u118 118),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u63 Z2815 63),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6175 u18 18) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2032 40),(R Z7849 u118 118),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R (R Z3228 u118 118) u125 125),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z1289,(R Z6920 u70 70),Z1289,Z1289⟩,(R Z2263 u36 36),Z3637,(R Z5362 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5371 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1298,(R Z6977 u70 70),Z1298,Z1298⟩,(R u76 Z2287 76),Z3645⟩,⟨⟨(R u79 Z328 79),(R (R Z5669 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1504,(R (R Z7190 u18 18) u82 82),Z1504,Z1504⟩,(R u113 Z2526 113),Z3881⟩,⟨⟨(R u76 Z615 76),(R Z5796 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1786 u36 36),Z7340,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u128 (R u88 Z2903 88) 128),Z4874⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6203 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 Z2040 40),(R (R u63 Z3247 63) u64 64),(R (R Z5200 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5398 u86 86) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1339 u82 82),(R (R Z7040 u18 18) u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2351,Z3706⟩,⟨⟨(R u1 Z426 1),Z5726,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R (R (R Z7225 u18 18) u82 82) u118 118),Z1520,Z1520⟩,(R u49 Z2547 49),Z4370⟩,⟨⟨Z669,(R Z5822 u106 106),Z669,Z669⟩,⟨Z1896,(R Z7665 u118 118),Z1896,Z1896⟩,Z3006,(R (R (R Z5063 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z995 u24 24),Z6659,(R Z995 u24 24),(R Z995 u24 24)⟩,Z2122,Z3325,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5543 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1398,Z7117,Z1398,Z1398⟩,Z2367,Z3762⟩,⟨⟨(R u76 Z488 76),(R (R Z5760 u36 36) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7244 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2668 u36 36),Z4606⟩,⟨⟨(R Z722 u70 70),Z5855,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1929,Z7723,Z1929,Z1929⟩,(R Z3094 u64 64),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6755 u18 18) u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2149,Z3498,(R Z5277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5613 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z7165 u118 118),Z1447,Z1447⟩,(R Z2400 u106 106),Z3823⟩,⟨⟨(R u76 Z599 76),(R (R Z5777 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7271 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2756,(R Z4790 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6083 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7766 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u63 Z3140 63),(R Z5165 u106 106)⟩,⟨⟨Z1236,(R (R (R Z6905 u18 18) u70 70) u82 82),Z1236,Z1236⟩,Z2230,Z3591,(R Z5336 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z6997 u70 70),Z1307,Z1307⟩,Z2319,Z3663⟩,⟨⟨(R u79 Z340 79),Z5704,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1508,(R (R Z7194 u18 18) u82 82),Z1508,Z1508⟩,(R u113 Z2530 113),Z4034⟩,⟨⟨(R u15 Z621 15),Z5804,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z7638,Z1808,Z1808⟩,(R u113 Z2947 113),(R Z4885 u106 106)⟩,⟨⟨Z941,(R (R Z6223 u18 18) u82 82),Z941,Z941⟩,(R u40 Z2050 40),(R u128 (R u127 Z3294 127) 128),(R (R Z5206 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5408 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1364,(R (R Z7044 u18 18) u82 82),Z1364,Z1364⟩,Z2355,Z3726⟩,⟨⟨(R u65 Z441 65),Z5739,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1532,(R (R Z7229 u18 18) u82 82),Z1532,Z1532⟩,(R u113 Z2575 113),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨Z689,Z5827,Z689,Z689⟩,⟨Z1906,Z7677,Z1906,Z1906⟩,(R Z3015 u106 106),(R Z5077 u86 86)⟩,⟨⟨Z1048,Z6679,Z1048,Z1048⟩,(R Z2134 u106 106),Z3357,(R Z5264 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5547 u36 36) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1405,Z7131,Z1405,Z1405⟩,Z2376,Z3767⟩,⟨⟨(R Z510 u106 106),(R (R Z5764 u36 36) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1627 u24 24),(R (R Z7248 u18 18) u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2673 u36 36),(R Z4658 u106 106)⟩,⟨⟨(R u15 Z731 15),Z5859,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,Z7731,Z1934,Z1934⟩,(R u128 Z3109 128),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R u88 Z1161 88),(R (R Z6760 u18 18) u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2153,Z3506,(R Z5291 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5623,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1479,(R (R Z7173 u18 18) u82 82),Z1479,Z1479⟩,(R u63 (R u15 Z2421 15) 63),Z3849⟩,⟨⟨(R u76 Z603 76),(R (R Z5781 u36 36) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1712,(R (R Z7283 u18 18) u82 82),Z1712,Z1712⟩,Z2769,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),(R (R Z6103 u18 18) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1978 40),(R Z7835 u118 118),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3196,(R Z5174 u106 106)⟩,⟨⟨Z1264,(R (R (R Z6909 u18 18) u70 70) u82 82),Z1264,Z1264⟩,(R (R Z2240 u111 111) u123 123),Z3616,(R Z5343 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1320,(R Z7012 u70 70),Z1320,Z1320⟩,Z2339,Z3689⟩,⟨⟨(R u79 Z346 79),(R (R Z5712 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1512,(R (R Z7199 u18 18) u82 82),Z1512,Z1512⟩,(R u113 Z2536 113),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z646 79),Z5810,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),Z7642,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2977,Z4892⟩,⟨⟨(R Z965 u84 84),Z6547,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u40 (R Z2056 u36 36) 40),(R u128 (R u127 Z3298 127) 128),(R Z5223 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5421 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1388 u95 95),(R (R Z7050 u18 18) u82 82),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2359,Z3739⟩,⟨⟨(R u65 Z450 65),Z5749,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1539,(R (R Z7234 u18 18) u82 82),Z1539,Z1539⟩,(R u49 Z2610 49),(R (R Z4554 u36 36) u100 100)⟩,⟨⟨Z704,Z5836,Z704,Z704⟩,⟨Z1919,Z7684,Z1919,Z1919⟩,(R u63 Z3025 63),(R Z5084 u86 86)⟩,⟨⟨(R Z1071 u86 86),(R Z6703 u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2141,Z3380,(R (R (R Z5269 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5571 u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1421,(R Z7135 u118 118),Z1421,Z1421⟩,Z2383,Z3794⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R (R Z7255 u18 18) u82 82) u118 118),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R (R Z2697 u84 84) u100 100),Z4764⟩,⟨⟨(R u79 Z744 79),(R Z5955 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1938 40),Z7755,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3113,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u88 Z1218 88),Z6767,(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2189,Z3553,(R Z5308 u84 84)⟩⟩,⟨⟨⟨Z262,Z5648,Z262,Z262⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z7179 u18 18) u82 82),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u128 Z2492 128),Z3861⟩,⟨⟨(R u76 Z607 76),(R (R Z5785 u36 36) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1737,(R (R Z7287 u18 18) u82 82),Z1737,Z1737⟩,Z2777,(R (R (R Z4861 u36 36) u100 100) u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6155,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7843,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u128 Z3215 128),Z5183⟩,⟨⟨Z1286,(R (R (R Z6914 u18 18) u70 70) u82 82),Z1286,Z1286⟩,Z2245,Z3632,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5388 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1327,(R (R Z7034 u70 70) u118 118),Z1327,Z1327⟩,(R (R Z2347 u111 111) u125 125),Z3696⟩,⟨⟨(R u88 Z396 88),(R (R Z5716 u36 36) u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1516,(R (R Z7216 u18 18) u82 82),Z1516,Z1516⟩,(R u49 Z2542 49),(R (R (R Z4274 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z657 79),(R Z5817 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z7648,Z1873,Z1873⟩,Z2989,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z978,(R Z6563 u118 118),Z978,Z978⟩,Z2107,Z3319,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5510,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z7112,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2363,Z3756⟩,⟨⟨Z478,(R (R Z5756 u36 36) u100 100),Z478,Z478⟩,⟨(R Z1548 u86 86),(R (R Z7239 u18 18) u82 82),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R (R Z2645 u119 119) u123 123),(R (R Z4574 u36 36) u100 100)⟩,⟨⟨Z716,(R Z5843 u106 106),Z716,Z716⟩,⟨Z1924,Z7692,Z1924,Z1924⟩,Z3086,Z5127⟩,⟨⟨Z1085,(R (R Z6748 u18 18) u82 82),Z1085,Z1085⟩,Z2145,Z3420,(R (R (R Z5273 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5604,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u76 Z1432 76),Z7160,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2395 u106 106),Z3810⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7262 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2707 49),(R Z4776 u84 84)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z6035 u18 18) u70 70) u82 82),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1943,(R Z7761 u118 118),Z1943,Z1943⟩,Z3117,Z5159⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2212,Z3563,(R Z5328 u86 86)⟩⟩,⟨⟨⟨Z270,(R (R Z5663 u36 36) u100 100),Z270,Z270⟩,⟨Z1500,(R (R Z7185 u18 18) u82 82),Z1500,Z1500⟩,(R u49 Z2515 49),Z3874⟩,⟨⟨(R u76 Z611 76),(R Z5789 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1761 u100 100),(R (R Z7291 u18 18) u82 82),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z2826 63),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6183 u18 18) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u40 Z2033 40),(R u63 Z3237 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z1291,(R Z6970 u70 70),Z1291,Z1291⟩,(R (R Z2264 u12 12) u36 36),Z3639,(R (R (R Z5363 u36 36) u86 86) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18653 ok18653)
