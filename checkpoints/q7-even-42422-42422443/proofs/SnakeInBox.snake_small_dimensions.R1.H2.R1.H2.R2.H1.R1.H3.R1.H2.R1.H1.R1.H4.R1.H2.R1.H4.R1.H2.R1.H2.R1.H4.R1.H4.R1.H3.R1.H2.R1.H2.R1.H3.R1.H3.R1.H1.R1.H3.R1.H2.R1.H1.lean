import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008885487810928656) (lf 57349) (lf 57349)) (node (lf 3959808043) (lf 9150404799263056248856) (lf 3959808043) (lf 3959808043)) (node (lf 65426915254355) (lf 8265123247394833252438) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615731) (lf 801722100888141844) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154255887) (lf 138549404860468) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 9150548916650155622428) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827035) (lf 122606955348004) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 115454224236580) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 6862891436130552741904) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949019) (lf 1008901980485484590) (lf 67623924949019) (lf 67623924949019)) (node (lf 7315742795) (lf 120952655151152) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 8707691958588081111082) (lf 3506479) (lf 3506479))) (node (node (lf 516111) (lf 8043708236831480463376) (lf 516111) (lf 516111)) (node (lf 15772377291) (lf 1080983764853276724) (lf 15772377291) (lf 15772377291)) (node (lf 111830139851395719213236274) (lf 129749620686943) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3408225) (lf 101162049798200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 1080953530968047640) (lf 2483134469) (lf 2483134469)) (node (lf 3288637453) (lf 9150548914451132366872) (lf 3288637453) (lf 3288637453)) (node (lf 51133398278219) (lf 14966128703) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44533509398541) (lf 963875884313002048) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 100066832859188) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 129749620613156) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 5369266212) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715631349909) (lf 1008898685172187152) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980074653) (lf 7896071250339426730030) (lf 16980074653) (lf 16980074653)) (node (lf 8389533805) (lf 1004423675128807474) (lf 8389533805) (lf 8389533805)) (node (lf 3473723) (lf 1062947375842476080) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 9150512902146787754038) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 76971182948364) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3375473))) (node (node (node (lf 1384593) (lf 11275624500) (lf 1384593) (lf 1384593)) (node (lf 131403384971407) (lf 1008898685977493532) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 122604942295052) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 828743701202665492) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013723795) (lf 1008923975214694486) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1080966176425508922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089999768121016482) (lf 1062954526560845862) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3178773) (lf 1062970465587003428) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 837748699420852240) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9298140893534214635566) (lf 1581121) (lf 1581121)) (node (lf 16175194319) (lf 115461539381316) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 111056580591664) (lf 3342661) (lf 3342661))) (node (node (lf 10805780625) (lf 927833892416241688) (lf 10805780625) (lf 10805780625)) (node (lf 1513262256791076880) (lf 8855446063959214129210) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 801717702841729036) (lf 8121147447) (lf 8121147447)) (lf 3506553))) (node (node (node (lf 1155085) (lf 963865988708352046) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 1080949679992504348) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843421) (lf 105013292957716) (lf 1843421) (lf 1843421)) (node (lf 115457138689183988937637950) (lf 1062940778772611108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876947) (lf 6420151563962208682000) (lf 10268876947) (lf 10268876947)) (node (lf 101717107875993) (lf 1080981569588297814) (lf 101717107875993) (lf 101717107875993)) (node (lf 7986815079) (lf 1062972119015325738) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 1062940778772955174) (lf 3408159) (lf 3408159))) (node (node (lf 10805813397) (lf 9297978747454954586128) (lf 10805813397) (lf 10805813397)) (node (lf 1459221259480481796) (lf 963875879145439284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225344864161882050265136) (lf 111057654505546) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3424599) (lf 1099008059235991600) (lf 3424599) (lf 3424599))) (node (node (lf 30239724199943) (lf 9150368770466037219352) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309182611) (lf 9150593972437638709312) (lf 16309182611) (lf 16309182611)) (node (lf 66527500640313) (lf 9002839847275296391180) (lf 66527500640313) (lf 66527500640313)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 1116982327450206224) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 8265006119719660945432) (lf 129204361715851) (lf 129204361715851)) (node (lf 16577650899) (lf 8855446079352376918102) (lf 16577650899) (lf 16577650899)) (node (lf 8255332411) (lf 81369766330388) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301985295) (lf 1008906383028650038) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 9150593952646429409308) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555800657) (lf 122607492284452) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 129749620228132) (lf 8658034785) (lf 8658034785))) (node (node (lf 1253401) (lf 8264843985735028801552) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 7084369475098456277038) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846266603) (lf 14966128688) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 93464394596394) (lf 3326259) (lf 3326259))) (node (node (lf 1319063) (lf 8043744265628499492880) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 1117015860944044084) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 666609713080860684) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 5906235460) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 1134990677303123992) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265060618252) (lf 9150566928849641881624) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 104576584825608357357961290) (lf 122604942032908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 909808493555744788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389090458612408334) (lf 1080969474624847936) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 93696104730989123407757334) (lf 123156577386548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942115) (lf 1004396186532397094) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 6979878948) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 783705503489703952) (lf 1269787) (lf 1269787)) (node (lf 138551351525532) (lf 9150449847353957941294) (lf 138551351525532) (lf 138551351525532)) (node (lf 139104396091621) (lf 1062972119552196658) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 101160975794224) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 6420169582758764707864) (lf 4362346525) (lf 4362346525)) (node (lf 12322848423588720623630) (lf 9150566945342316298294) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028083) (lf 1062926485121433612) (lf 139104933028083) (lf 139104933028083)) (lf 3506545))) (node (node (node (lf 5033271307) (lf 113260973285454) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 783712100559470620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846489067610) (lf 76972190007308) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980484317) (lf 1098959680724140052) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161436819) (lf 1080983768276009050) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 981890283158061120) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 105014769352746) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 765703199339659302) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 1008885487811067920) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705503264) (lf 9150666020136072118318) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040911055) (lf 120952655151172) (lf 16040911055) (lf 16040911055)) (node (lf 3408207) (lf 129749620490288) (lf 3408207) (lf 3408207))) (node (node (lf 15100813457) (lf 1080956279747117080) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 8043708263219759530048) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 76971719917580) (lf 16712130775) (lf 16712130775)) (lf 3375485))) (node (node (node (lf 1140957189) (lf 1116988376039227438) (lf 1140957189) (lf 1140957189)) (node (lf 92487031319405306755432466) (lf 9150422815860589019164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101304989) (lf 105013293121556) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 828755793682972708) (lf 2105567) (lf 2105567))) (node (node (lf 10268876933) (lf 7084234350616960499728) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184553) (lf 1117012565630582874) (lf 136902151184553) (lf 136902151184553)) (node (lf 1958119) (lf 105015708942384) (lf 1958119) (lf 1958119)) (node (lf 3522847) (lf 93463857463338) (lf 3522847) (lf 3522847))) (node (node (lf 14832345237) (lf 8264979093723850162192) (lf 14832345237) (lf 14832345237)) (node (lf 1892567) (lf 1116998268757737524) (lf 1892567) (lf 1892567)) (node (lf 140753663541484) (lf 1004423677276291154) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211609) (lf 9002839868166017318962) (lf 3211609) (lf 3211609))) (node (node (lf 10847144912192639614982) (lf 864774695634239512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113170) (lf 8265105228598277226574) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643491687329514818043960) (lf 76971720179724) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 734172510832263184)))) (node (node (node (node (lf 1204357) (lf 89620398637080) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 8043708241229526974488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769431) (lf 9298239994716249522262) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 747678905225494548) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 927843788759089210) (lf 11745222795) (lf 11745222795)) (node (lf 11363446580124630417428) (lf 864786797241565230) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 106390194929471084095537184) (lf 14965932068) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 97863514603556) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054252200188107210772) (lf 783718703803252752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856947) (lf 8855256906177794457646) (lf 16845856947) (lf 16845856947)) (node (lf 16040943787) (lf 134153237332016) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 1062942977796407338) (lf 3359031) (lf 3359031))) (node (node (lf 1269911) (lf 9298122862643030704144) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 1135043453861691444) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 666609716570521612) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 134148204068932) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617368583) (lf 837759151358033948) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 9298167903037351002136) (lf 61026184060971) (lf 61026184060971)) (node (lf 138003542139091) (lf 105012756086796) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824900700) (lf 990873288056373268) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1204243) (lf 981897979403911246) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 864791195288076342) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 860288695038050342) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 120952453726244) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 7600842263873569800208) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 9150512897748741242926) (lf 532543) (lf 532543)) (node (lf 1135039063399416036) (lf 1004413779926663224) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506497) (lf 1098979471933243440) (lf 3506497) (lf 3506497))) (node (node (lf 6509830169) (lf 8264843990133075312664) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 9298239977124063477814) (lf 13893197967) (lf 13893197967)) (node (lf 16980582645) (lf 8707610877302113878028) (lf 16980582645) (lf 16980582645)) (lf 3277173))) (node (node (node (lf 11476770955) (lf 131952670957680) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 8043564128240474112028) (lf 3288719377) (lf 3288719377)) (node (lf 15101305051) (lf 1062972117002059788) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 765703198936973348) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465171) (lf 1117015863829921888) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136281) (lf 1135012670488936512) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 1004403883382341674) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 91264834207782) (lf 3522841) (lf 3522841))) (node (node (lf 10478164982626875818004) (lf 6863008529720864587792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559265) (lf 981884780365135924) (lf 17248559265) (lf 17248559265)) (node (lf 1974385) (lf 14966128708) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 120952453791792) (lf 3539279) (lf 3539279))) (node (node (lf 319523) (lf 6715398552731947221016) (lf 319523) (lf 319523)) (node (lf 12470404365078690807826) (lf 8043744292016778559552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 1098955282677366796) (lf 16577781975) (lf 16577781975)) (lf 3473789))) (node (node (node (lf 9731940491) (lf 105564055535668) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 9150449837458353291292) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 81370840555540) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 990885382684229668) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 8264825971336519286800) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 1135030262674980960) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892519) (lf 14965833776) (lf 1892519) (lf 1892519)) (node (lf 3309861) (lf 1062942977795948586) (lf 3309861) (lf 3309861))) (node (node (lf 270359) (lf 7600923328666862616592) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 1080977167783411764) (lf 50033081278475) (lf 50033081278475)) (node (lf 17181843692) (lf 120952655151192) (lf 17181843692) (lf 17181843692)) (node (lf 3391835) (lf 1062947375842721842) (lf 3391835) (lf 3391835))) (node (node (lf 127005875364007) (lf 1008889885857579032) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443482261) (lf 8265123242996786741326) (lf 16443482261) (lf 16443482261)) (node (lf 141303956283577) (lf 76972793987084) (lf 141303956283577) (lf 141303956283577)) (lf 89619861766160)))) (node (node (node (node (lf 1335443) (lf 927831143637172248) (lf 1335443) (lf 1335443)) (node (lf 7315267627) (lf 9298086838244058185752) (lf 7315267627) (lf 7315267627)) (node (lf 1549304248956297302) (lf 9298239996915272777818) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 6567806583544469602324) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 1080966176089964602) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1008901985317683246) (lf 1499191) (lf 1499191)) (node (lf 123709958095008) (lf 122610311200804) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050817) (lf 101160975794212) (lf 17249050817) (lf 17249050817))) (node (node (lf 10268893333) (lf 864783497096069136) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109995) (lf 8264979110216524578862) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224444023324234301610) (lf 105015306387506) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 945853783786012720) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 9298140877041540218896) (lf 1564823) (lf 1564823)) (node (lf 15839346828) (lf 8265006136212335362102) (lf 15839346828) (lf 15839346828)) (node (lf 66528306159669) (lf 765688905285795852) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309929) (lf 1062970465587003472) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253509) (lf 1008895937198424092) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 783718704608559132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675162) (lf 860288693293219852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 6789203541226405904404) (lf 16980599021) (lf 16980599021))) (node (node (lf 10134659219) (lf 1080977171206242382) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1116992774421282870) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 1004418176765280294) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 115455700910116) (lf 3408145) (lf 3408145))) (node (node (lf 14698127515) (lf 8855220860888101011472) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 9150548926545760272430) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 1099000916973879352) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 120952453627952) (lf 3195205) (lf 3195205))) (node (node (lf 10805813401) (lf 783718704340123672) (lf 10805813401) (lf 10805813401)) (node (lf 53331750412305) (lf 8855364999165921312826) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 765688907835981836) (lf 2023543) (lf 2023543)) (lf 3375481))) (node (node (node (lf 11476885643) (lf 819750800632234030) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 9297942725255005323292) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832853149) (lf 122605478903828) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 91264834125860) (lf 1007711) (lf 1007711))) (node (node (lf 10182836929063844724740) (lf 1117024657037197379) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 1117005968560816206) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 122606955659306) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1098969576328527910) (lf 3473693) (lf 3473693))) (node (node (lf 10537361557) (lf 8043600150440423374864) (lf 10537361557) (lf 10537361557)) (node (lf 680003) (lf 1008908577555300404) (lf 680003) (lf 680003)) (node (lf 62129722499121) (lf 134153237332036) (lf 62129722499121) (lf 62129722499121)) (node (lf 3162451) (lf 1062970465587003440) (lf 3162451) (lf 3162451))) (node (node (lf 1466531) (lf 7895990173451506008088) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 8265123235300205346880) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 8707664920497642422284) (lf 2039929) (lf 2039929)) (lf 3383707))) (node (node (node (lf 10537279629) (lf 131948911951907) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376418857106) (lf 8855364982673246896156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 97859890708516) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 756690508969115664) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120665752) (lf 819750793317351470) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1621361843598311524) (lf 14965932080) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440941) (lf 8707664936990316838954) (lf 3440941) (lf 3440941))) (node (node (lf 221199) (lf 8855301925681393827856) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1008923970718318644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 120953259155548) (lf 7852679219) (lf 7852679219)) (node (lf 3244381) (lf 101160975892536) (lf 3244381) (lf 3244381))) (node (node (lf 1035927981531652258) (lf 7084369463003828371480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16376283284) (lf 8855446074954330406990) (lf 16376283284) (lf 16376283284)) (node (lf 136905708437688) (lf 9003074034455920082956) (lf 136905708437688) (lf 136905708437688)) (lf 864780748316999696))))) (node (node (node (node (node (lf 90117) (lf 1008895936393117712) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 9150422813661565763608) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587159) (lf 8855419057754612645974) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615723) (lf 828743699055018004) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827031) (lf 12818186276) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 5905973284) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 14429642899) (lf 14429642899)) (node (lf 67623924883483) (lf 1080959575597154350) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315742763) (lf 122610311200816) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 9002839863767970807850) (lf 3522863) (lf 3522863))) (node (node (lf 778255) (lf 8265069165716397735952) (lf 778255) (lf 778255)) (node (lf 14698504331) (lf 1117012562409111604) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 129757338239080) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 1062950674377670712) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 1116982327987077144) (lf 4630618117) (lf 4630618117)) (node (lf 7315267621) (lf 9298122867041077215256) (lf 7315267621) (lf 7315267621)) (node (lf 67626206978123) (lf 860268902083624972) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 801722100888240148) (lf 2072701) (lf 2072701))) (node (node (lf 10035244966473436872716) (lf 981890282822516800) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 105564391079988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942181) (lf 134153237332004) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 115454224400420) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393365) (lf 1080956279210246160) (lf 12416393365) (lf 12416393365)) (node (lf 16980123805) (lf 8043645202929371578414) (lf 16980123805) (lf 16980123805)) (node (lf 13429788193594314408036) (lf 97863514972210) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 1098976173398310960) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 61028331806795) (lf 8043744286519220420662) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724918087124272316468) (lf 76971719819276) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3408241))) (node (node (node (lf 1384601) (lf 100066833752118) (lf 1384601) (lf 1384601)) (node (lf 131403384938639) (lf 1080956280015552540) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 945860934504169484) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 8707691946493453205524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161207443) (lf 1080981569252753494) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1116994973444538426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 129749620686884) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 864770297587728400) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238511067168) (lf 8855446057362144362542) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175194287) (lf 122609640030276) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 5906235440) (lf 3162443) (lf 3162443))) (node (node (lf 12953329817) (lf 963862689435271192) (lf 12953329817) (lf 12953329817)) (node (lf 1513271052884099088) (lf 9150593969139103825978) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986667575) (lf 828739301008605196) (lf 7986667575) (lf 7986667575)) (lf 3539321))) (node (node (node (lf 15944059559947) (lf 981880387217866798) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 1116978477548339228) (lf 1466419) (lf 1466419)) (node (lf 16980386013) (lf 122605479002132) (lf 16980386013) (lf 16980386013)) (node (lf 2105595) (lf 1098969576328445988) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 684626311687372816) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297257) (lf 1117010366607327318) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274535) (lf 1098983323848310826) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 801734195516145706) (lf 3440927) (lf 3440927))) (node (node (lf 10805813389) (lf 7084387473004291375120) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259480481796) (lf 981890277923356724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991998988336) (lf 122609103339594) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490135) (lf 828760193877082162) (lf 3490135) (lf 3490135))) (node (node (lf 56628540203047) (lf 9297942723055982067736) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 9150666030031676768320) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 76971720081420) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 1134996725959720976) (lf 286731) (lf 286731)) (node (lf 837765199679471754) (lf 8855301930079440338968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134423) (lf 9150593984532266614870) (lf 14430134423) (lf 14430134423)) (node (lf 8255266875) (lf 81370840072212) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956875) (lf 1080963977066709046) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 9150666010240467468316) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555800609) (lf 122607894986788) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034753) (lf 134148203610148) (lf 8658034753) (lf 8658034753))) (node (node (lf 48929945346069) (lf 8855139796094808195088) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 7600878309163263246382) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906726091) (lf 129755190755376) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 1062942977796210730) (lf 3375413) (lf 3375413))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212746) (lf 1135030259721961524) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577880275) (lf 666609713886167052) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 6979977284) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155205) (lf 92369916755996) (lf 1155205) (lf 1155205)) (node (lf 1351139264657915916) (lf 9298140881439586730008) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 104576584825608357357961242) (lf 860278797688422412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 81369229557780) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956877) (lf 1116998271643877440) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 131952670539828) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 122606686961702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 129749620391972) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 6715398548333900709904) (lf 1946378259) (lf 1946378259)) (node (lf 138551351525532) (lf 9298023799943902789678) (lf 138551351525532) (lf 138551351525532)) (node (lf 16175177957) (lf 1098983324385181746) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 990893079265738800) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 702645108243398680) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 8855446061760190873654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 1098955282677268492) (lf 16712114419) (lf 16712114419)) (lf 3539313))) (node (node (node (lf 5033517067) (lf 117659019796566) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 6715398554930970476572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567305453124927516) (lf 122604942458892) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513900345131228) (lf 1098959680724205588) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 1117012565295038554) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1008911880922333248) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258149) (lf 122606955397162) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 8707628905994274553894) (lf 3408153) (lf 3408153))) (node (node (lf 51129237069837) (lf 1080943082922737680) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268019740704) (lf 9298239972726016966702) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911023) (lf 122610311200836) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 134148203872304) (lf 3440975) (lf 3440975))) (node (node (lf 15101075617) (lf 1116985076766146584) (lf 15101075617) (lf 15101075617)) (node (lf 63228026216531) (lf 8265069192104676802624) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 990868890009862156) (lf 16712130743) (lf 16712130743)) (lf 3391869))) (node (node (node (lf 1946296333) (lf 1135002774548742190) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 8043645193033766928412) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218653) (lf 122605479165972) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 93463052107812) (lf 2056439) (lf 2056439))) (node (node (lf 10537312389) (lf 7600743184681767469072) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184537) (lf 1135026964140097626) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040911015) (lf 122607894986800) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 93464394334250) (lf 3178789) (lf 3178789))) (node (node (lf 14832345229) (lf 8855274904083629555728) (lf 14832345229) (lf 14832345229)) (node (lf 15436792014) (lf 1135012667535654964) (lf 15436792014) (lf 15436792014)) (node (lf 16175186156) (lf 115455701016658) (lf 16175186156) (lf 16175186156)) (node (lf 3227993) (lf 97862441107506) (lf 3227993) (lf 3227993))) (node (node (lf 100617059377319) (lf 927825091356950552) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443482323) (lf 8855401038958056620110) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445145505848) (lf 990868890010124300) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 92369916657680)))) (node (node (node (node (lf 1335429) (lf 819744752580083736) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 8265069170114444247064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348761) (lf 8855446081551400173658) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 6567788569145960087572) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 963872585778118714) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530148) (lf 927837192024866862) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 106390194929471084095471648) (lf 122609640030244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 1062947375842476068) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330573028832560988180) (lf 92368640835600) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12550758555) (lf 9150404811357684154414) (lf 12550758555) (lf 12550758555)) (node (lf 16846250187) (lf 134148203995184) (lf 16846250187) (lf 16846250187)) (node (lf 3408183) (lf 828760191729549360) (lf 3408183) (lf 3408183))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 7084387493895012302902) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 666609717644263436) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 6980042832) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 9150666008041444212760) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139083) (lf 122604942131212) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 81370840170516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3422724115) (lf 1008919572671741987) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 927841590071377974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 105014501081126) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 6979977252) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 7895990169053459496976) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 9298086850338686091310) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 1004418177973239864) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 5369266224) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 8855139800492854706200) (lf 4362346513) (lf 4362346513)) (node (lf 16040714383) (lf 8855301948771138011194) (lf 16040714383) (lf 16040714383)) (node (lf 16712114405) (lf 9002758782482003574796) (lf 16712114405) (lf 16712114405)) (lf 3309941))) (node (node (node (lf 13624254603) (lf 136350717468792) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 8264925057125391384604) (lf 7583703087) (lf 7583703087)) (node (lf 139103322218715) (lf 1098983321835044876) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 91262686642212) (lf 1056863) (lf 1056863))) (node (node (lf 29139004497941) (lf 1135030262339436640) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 981897979739455566) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 105014769516586) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 945847186716229670) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 7084369458605781860368) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 1080963973643681844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129856946281) (lf 129755190755396) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211601) (lf 6980042800) (lf 3211601) (lf 3211601))) (node (node (lf 417827) (lf 6862972505321892069400) (lf 417827) (lf 417827)) (node (lf 12470512451469747699730) (lf 8265105220901695832128) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 6789203536828359393292) (lf 16577781943) (lf 16577781943)) (lf 3506557))) (node (node (node (lf 10537246859) (lf 113260637044788) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 9298023790048298139676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980353181) (lf 122605479460884) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 93465468026916) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 8855121781696298680336) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780440) (lf 1117024660258488432) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66528037642341) (lf 5369225264) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 1098971775351783466) (lf 3326245) (lf 3326245))) (node (node (lf 270351) (lf 7896071233846752313360) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 1117005965339246644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 6980100184) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 1098976173398556722) (lf 3490139) (lf 3490139))) (node (node (lf 819750800968704162) (lf 1080947480969248792) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 16376365266) (lf 8855419053356566134862) (lf 16376365266) (lf 16376365266)) (node (lf 140754200477940) (lf 1062926485121859596) (lf 140754200477940) (lf 140754200477940)) (lf 79169333919760)))) (node (node (node (node (lf 89070240874628) (lf 963859940656201752) (lf 89070240874628) (lf 89070240874628)) (node (lf 2885984269) (lf 8043744270026546003992) (lf 2885984269) (lf 2885984269)) (node (lf 1549304248486510616) (lf 9150666047623862812768) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854093) (lf 1116994973108994106) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 1080959579355742254) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 6980100132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 101162049536036) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094462613) (lf 927833891879370768) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941613) (lf 122607492431922) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 97862440861744) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 8855446040869469945872) (lf 1826967) (lf 1826967)) (node (lf 129757137682572) (lf 8855301946572114755638) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867109) (lf 76969035464716) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342697) (lf 129749620686936) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1384581) (lf 1080953531236483100) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 864783497901375516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029609626) (lf 1004403881369075724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 801722102901522452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 1117005968225271886) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 864793394311331898) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 122606687289382) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 6980042788) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 9150368766067990708240) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 8265123225404600696878) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 111063492804676) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 6979878960) (lf 3227973) (lf 3227973))) (node (node (lf 10805813393) (lf 92369177706520) (lf 10805813393) (lf 10805813393)) (node (lf 62127843434513) (lf 9150512904345811009594) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 765688908372852748) (lf 8121147507) (lf 8121147507)) (lf 3408249))) (node (node (node (lf 13624369291) (lf 837765199141748782) (lf 13624369291) (lf 13624369291)) (node (lf 4362477585) (lf 864776894657495068) (lf 4362477585) (lf 4362477585)) (node (lf 16980353243) (lf 860278798225293332) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 91265370996772) (lf 974959) (lf 974959))) (node (node (lf 10182836931262867980292) (lf 1135039058432458864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719529) (lf 1135020367070330958) (lf 106115288719529) (lf 106115288719529)) (node (lf 16376496357) (lf 1004423674591936554) (lf 16376496357) (lf 16376496357)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077))) (node (node (lf 10537361549) (lf 8264961079325340647440) (lf 10537361549) (lf 10537361549)) (node (lf 178127595151426) (lf 1080966172666970164) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454063665) (lf 134148203995204) (lf 62129454063665) (lf 62129454063665)) (node (lf 3227987) (lf 1098999263142838320) (lf 3227987) (lf 3227987))) (node (node (lf 3557072901) (lf 8043564126041450856472) (lf 3557072901) (lf 3557072901)) (node (lf 14430134419) (lf 8855419045659984740416) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077785) (lf 828739303156154380) (lf 66528306077785) (lf 66528306077785)) (lf 3408255))) (node (node (node (lf 10537246853) (lf 131952334995508) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 9150512887853136592924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 105014500835364) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 101158828245028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 6420169578360718196752) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 837765192095268910) (lf 1531963) (lf 1531963)) (node (lf 1621361844068098150) (lf 122609640030256) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522861) (lf 9002812842170206535722) (lf 3522861) (lf 3522861))) (node (node (lf 778267) (lf 9150449830861283524624) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 1080981565829988404) (lf 14698537163) (lf 14698537163)) (node (lf 7986896979) (lf 122610311299164) (lf 7986896979) (lf 7986896979)) (node (lf 3277149) (lf 101162049732664) (lf 3277149) (lf 3277149))) (node (node (lf 12416524455) (lf 7600878297068635340824) (lf 12416524455) (lf 12416524455)) (node (lf 134155184259220) (lf 9150593980134220103758) (lf 134155184259220) (lf 134155184259220)) (node (lf 140754200477880) (lf 747678904554389524) (lf 140754200477880) (lf 140754200477880)) (lf 927831143100301328))))) (node (node (node (node (node (lf 155653) (lf 1008885487811190800) (lf 155653) (lf 155653)) (node (lf 102816082649227) (lf 7600923333064909127704) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 9150566962934502342742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 81368424153108) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 864791194952532022) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412517) (lf 9150566931048665137180) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 14965669924) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 120952453464100) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 7600761199080276983824) (lf 14429905047) (lf 14429905047)) (node (lf 11584834533905444192282) (lf 1116988373152989230) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181262891) (lf 12818645040) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 990885382684442666) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 9150512881256066826256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772246155) (lf 1135026961187029044) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 134155384815720) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 1098979471933505592) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 1134990677302861848) (lf 2483200005) (lf 2483200005)) (node (lf 7315267597) (lf 8265123213309972791320) (lf 7315267597) (lf 7315267597)) (node (lf 67626206978075) (lf 1004384090159480844) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084829) (lf 828743699055116308) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10035389081661512728588) (lf 1008911880586788928) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855654) (lf 113260972589108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 134148203995172) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 5906137124) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458905) (lf 1116985076229275664) (lf 12416458905) (lf 12416458905)) (node (lf 12886425756) (lf 8265006131814288850990) (lf 12886425756) (lf 12886425756)) (node (lf 16175177963) (lf 122607492726834) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 101159633616944) (lf 3522875) (lf 3522875))) (node (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556239) (lf 8265105215404137693238) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724936101522781798452) (lf 990868890009763852) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3457393))) (node (node (node (lf 92369178460292) (lf 102265857007674) (lf 92369178460292) (lf 92369178460292)) (node (lf 855780147877691534) (lf 1116985077034582044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718605853) (lf 1004418175020449804) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549869) (lf 81370840432660) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013756563) (lf 1117010366271782998) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 927847087629516864) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1098983323579875366) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 134148204068900) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 927820693310439440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568816) (lf 9150593962542034059310) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040943823) (lf 6376063044) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 120952453726256) (lf 3244363) (lf 3244363))) (node (node (lf 15100813465) (lf 981877087944785944) (lf 15100813465) (lf 15100813465)) (node (lf 12396716473473078771728) (lf 9150666026733141884986) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130803) (lf 76970377740300) (lf 16712130803) (lf 16712130803)) (lf 3187075))) (node (node (node (lf 1140957195) (lf 1008901984982138926) (lf 1140957195) (lf 1140957195)) (node (lf 32439284441139) (lf 8855256896282189807644) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101304989) (lf 860285395295158292) (lf 15101304989) (lf 15101304989)) (node (lf 2105591) (lf 93461709930532) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657349) (lf 6715299469142098378768) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 1135024765116842070) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449927719) (lf 1099000916034355242) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 828755793683021866) (lf 3473695) (lf 3473695))) (node (node (lf 14832378013) (lf 7600896307069098344464) (lf 14832378013) (lf 14832378013)) (node (lf 1761487) (lf 1008911876090232884) (lf 1761487) (lf 1761487)) (node (lf 111225898279994892218925104) (lf 122610311200848) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539287) (lf 8117396152626348228658) (lf 3539287) (lf 3539287))) (node (node (lf 10847144912193109418018) (lf 819738698689445912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410953375891) (lf 9298239982621621616704) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943288) (lf 1062926485121695756) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123156241842243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369916723224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 9150449835259330035736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16577650839) (lf 9298167937122211463254) (lf 16577650839) (lf 16577650839)) (node (lf 8255135803) (lf 1062930883167944724) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 1116992774085738550) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 9298239962830412316700) (lf 64325255864341) (lf 64325255864341)) (node (lf 70925010280529) (lf 12818350116) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657969249) (lf 828760191729549348) (lf 8657969249) (lf 8657969249))) (node (node (lf 48932092846101) (lf 9150287701274697891856) (lf 48932092846101) (lf 48932092846101)) (node (lf 12550824107) (lf 8043600166933097791534) (lf 12550824107) (lf 12550824107)) (node (lf 15906726059) (lf 129749620613168) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 93465468403754) (lf 3391797) (lf 3391797))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 15906611403) (lf 1117024657037197364) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 666609715228344332) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 129749620490308) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1220741) (lf 783715955829489692) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 1004393985764278284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 945837291111579668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805715085) (lf 1135012670153392192) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 136350717116468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 134148203773988) (lf 3260675) (lf 3260675))) (node (node (lf 3959660571) (lf 6862972500923845558288) (lf 3959660571) (lf 3959660571)) (node (lf 16912957596) (lf 8265069182209072152622) (lf 16912957596) (lf 16912957596)) (node (lf 16980517101) (lf 1099000916571226162) (lf 16980517101) (lf 16980517101)) (node (lf 3440961) (lf 101162049536048) (lf 3440961) (lf 3440961))) (node (node (lf 2214797329) (lf 7895909108658213191704) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879407095822) (lf 9150593966940080570422) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980549875) (lf 747674507178983436) (lf 16980549875) (lf 16980549875)) (lf 3424627))) (node (node (node (lf 9597722763) (lf 119858043052122) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567320846489067548) (lf 1004423672578670604) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056891) (lf 1062930883168501780) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 1135026963804553306) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1080969474960392256) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 860285396771553322) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 801731996492890150) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 1116971880478572560) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526433) (lf 9298276001523035996206) (lf 12953526433) (lf 12953526433)) (node (lf 16040714415) (lf 12818645060) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 1062964968028782640) (lf 3457359) (lf 3457359))) (node (node (lf 8265006124671490523280) (lf 1134999475275661336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 50033618214931) (lf 8855365002464456196160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 76972793659404) (lf 16577880279) (lf 16577880279)) (lf 3416479))) (node (node (node (lf 9887580933094851559428) (lf 100066497314868) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 2072797) (lf 122605479264276) (lf 2072797) (lf 2072797)) (node (lf 2056431) (lf 93463857414180) (lf 2056431) (lf 2056431))) (node (node (lf 702645114753925252) (lf 7895891089861657165840) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614182553) (lf 1080987067146436704) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023655) (lf 12818350128) (lf 2023655) (lf 2023655)) (node (lf 3195173) (lf 990885382684278826) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 9150422809263519252496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 963883575726948404) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 122609640210514) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277145) (lf 990889780731052082) (lf 3277145) (lf 3277145))) (node (node (lf 127005338443943) (lf 963853888912785432) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832787605) (lf 9150548944137946316878) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955257345633878072) (lf 1062926485121794060) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 783715955024183312)))) (node (node (node (node (lf 1204363) (lf 837759151089598488) (lf 1204363) (lf 1204363)) (node (lf 3288686629) (lf 8855364980474223640600) (lf 3288686629) (lf 3288686629)) (node (lf 66526426882073) (lf 9150593986731289870426) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 981886984287633466) (lf 13892968591) (lf 13892968591)) (node (lf 11363716797751741530132) (lf 963865989043896366) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 106390194929471083827036192) (lf 6376063012) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050865) (lf 101159633616932) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330573028833030774806) (lf 819747500822282256) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845856939) (lf 9297978763947629002798) (lf 16845856939) (lf 16845856939)) (node (lf 16846250155) (lf 134155384815664) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 97861098684464) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 8855419019271705673744) (lf 1564827) (lf 1564827)) (node (lf 15839494346) (lf 8855274924974350483510) (lf 15839494346) (lf 15839494346)) (node (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 129749620555856) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11342585989) (lf 927831143905607708) (lf 11342585989) (lf 11342585989)) (node (lf 91276186993368266130636814) (lf 9298239960631389061144) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9224371956933029675210) (lf 860285394758287372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 1062930883168043028) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570207763) (lf 1008919577168183374) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 1008906383364194358) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 122606687125542) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 129749620490276) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 8043564121643404345360) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8265105211006091182126) (lf 516151) (lf 516151)) (node (lf 7584211047) (lf 122607895380024) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 115454224400432) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 9150287705672744402968) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 9150449853951027707962) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 765688905688498188) (lf 16980549861) (lf 16980549861)) (lf 3342709))) (node (node (node (lf 11476787339) (lf 138549740724348) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 8855220867485170778140) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810651) (lf 1099000914021089292) (lf 1810651) (lf 1810651)) (node (lf 1007735) (lf 801731996492808228) (lf 1007735) (lf 1007735))) (node (node (lf 10182728842672787832836) (lf 1117024657037197347) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023605) (lf 1008919577503727694) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 93464864260138) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 91265371078694) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 7600878292670588829712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 1116992771199516724) (lf 565315) (lf 565315)) (node (lf 62129722695761) (lf 129749620613188) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244369) (lf 129749620555824) (lf 3244369) (lf 3244369))) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 8855401031261475225664) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 801717704855011340) (lf 16577650871) (lf 16577650871)) (lf 3539325))) (node (node (node (lf 86321394720901) (lf 119857706909748) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 7896134290838605381660) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826911) (lf 1062954525352886292) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 1062942977795899428) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 9150269686876188377104) (lf 3691175955) (lf 3691175955)) (node (lf 1116994424628641944) (lf 1135039058768003184) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 13282196226605860044900) (lf 12818448432) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 6789203553321033809962) (lf 3162407) (lf 3162407))) (node (node (lf 778273) (lf 8043645186436697161744) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 1135020364117164084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255348851) (lf 14966128728) (lf 8255348851) (lf 8255348851)) (node (lf 3539291) (lf 1062947375842918450) (lf 3539291) (lf 3539291))) (node (node (lf 1035923583082487970) (lf 1116976278525083672) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14765670548) (lf 9150566958536455831630) (lf 14765670548) (lf 14765670548)) (node (lf 1153058410315284664) (lf 1062926485121990668) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 819744752043212816)))) (node (node (node (node (lf 1089541) (lf 981874339165716504) (lf 1089541) (lf 1089541)) (node (lf 7315218469) (lf 8265105198911463276568) (lf 7315218469) (lf 7315218469)) (node (lf 1549304248956297240) (lf 9298240000213807661152) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250171) (lf 765693306419363860) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361898509) (lf 1135009371618508858) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 1116988376374771758) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 14966128676) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 1062950674377408548) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393367) (lf 963862688898400272) (lf 12416393367) (lf 12416393367)) (node (lf 12953542813) (lf 9150422825756193669166) (lf 12953542813) (lf 12953542813)) (node (lf 7584194667) (lf 122607492530226) (lf 7584194667) (lf 7584194667)) (node (lf 3391803) (lf 990889780730806320) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 9150593946049359642640) (lf 1564815) (lf 1564815)) (node (lf 129757137682572) (lf 9150449851752004452406) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867061) (lf 828739301008506892) (lf 68727597867061) (lf 68727597867061)) (lf 3244397))) (node (node (node (lf 11342651537) (lf 1134996726765027356) (lf 11342651537) (lf 11342651537)) (node (lf 96218744414351) (lf 927833892684677148) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 105012756250636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 801722103438393364) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 1135020366734786638) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 927843789094633530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 105014501376038) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 129749620555812) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 9297942718657935556624) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 8855419035764380090414) (lf 1564855) (lf 1564855)) (node (lf 16175194347) (lf 111057050353732) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 129749620391984) (lf 3260741) (lf 3260741))) (node (node (lf 12953329821) (lf 819747501359153176) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192721) (lf 9150548933142830039098) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 8707628891700623392780) (lf 8121147495) (lf 8121147495)) (lf 3424633))) (node (node (node (lf 13624500363) (lf 864786796906020910) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 927827290380206108) (lf 7583834161) (lf 7583834161)) (node (lf 14832853149) (lf 1004393986301149204) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 990883183660941348) (lf 974943) (lf 974943))) (node (node (lf 10182836931263069331460) (lf 5756068777307456864272) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106115288719513) (lf 981902377785966678) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892455) (lf 93465468461098) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 828753596807315494) (lf 3522845) (lf 3522845))) (node (node (lf 14832345243) (lf 8855256889685120040976) (lf 14832345243) (lf 14832345243)) (node (lf 178125514752004) (lf 1116994970222805044) (lf 178125514752004) (lf 178125514752004)) (node (lf 111225898279995991999184976) (lf 134155384815684) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3277139) (lf 129749620686896) (lf 3277139) (lf 3277139))) (node (node (lf 10773348927598900822020) (lf 8264925054926368129048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16309248211) (lf 9150566950839874437184) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 828739304229896204) (lf 66528306077753) (lf 66528306077753)) (lf 3441023))) (node (node (node (lf 702640716170477700) (lf 131948912074804) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579237) (lf 8043744272225569259548) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 122606686879780) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 4563796004) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 702640710196887568) (lf 12282175639) (lf 12282175639)) (node (lf 32439015923739) (lf 864786790262145070) (lf 32439015923739) (lf 32439015923739)) (node (lf 1621361844068098148) (lf 6376063024) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359023) (lf 828755795830571050) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 9298023783451228373008) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 1117010363385823284) (lf 15772278987) (lf 15772278987)) (node (lf 7986896947) (lf 1062972122370768988) (lf 7986896947) (lf 7986896947)) (node (lf 3318163) (lf 1062950674377605176) (lf 3318163) (lf 3318163))) (node (node (lf 12349415590) (lf 8264961083723387158552) (lf 12349415590) (lf 12349415590)) (node (lf 16376365204) (lf 9150666037728258162766) (lf 16376365204) (lf 16376365204)) (node (lf 140754200461496) (lf 765693303332306964) (lf 140754200461496) (lf 140754200461496)) (lf 963859940119330832))))) (node (node (node (node (node (lf 286725) (lf 1080953530431176720) (lf 286725) (lf 286725)) (node (lf 129205167055019) (lf 7896071238244798824472) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856315822102) (lf 9298140915524447191126) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8389615675) (lf 81369229459476) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723143) (lf 927841589735833654) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 8855446047466539712540) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843297) (lf 105015306240036) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 6979715108) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870386017198226) (lf 8043483056850111528976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11585104751532957909034) (lf 1135002771930906670) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040960235) (lf 6980100144) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 1062942977796112426) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 9298086833846011674640) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1080987063388209204) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 1099008066416705644) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 1062950674377801784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 1134996726496591896) (lf 4630683653) (lf 4630683653)) (node (lf 7315169293) (lf 8855419023669752184856) (lf 7315169293) (lf 7315169293)) (node (lf 50033349713947) (lf 105012755988492) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558109) (lf 81368424251412) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 82209907429036952849072140) (lf 1008911876090257472) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 117659019165748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 134155384815652) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 120952453627940) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 828750302635278484) (lf 1134999474738790416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16913006778) (lf 8855301942174068244526) (lf 16913006778) (lf 16913006778)) (node (lf 16980484331) (lf 1062954527366152242) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 101160438923312) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 756690509505986584) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879407095882) (lf 8855401025763917086774) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 13724936103172250566708) (lf 76972793561100) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3482023))) (node (node (node (lf 1138699) (lf 105564391891008) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1134999475544096796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 105012756414476) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 1062930883168305172) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 1008926174237950042) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 963875884648546368) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1099008059235991588) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 981863889644191760) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 9298167915131978907694) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943791) (lf 14965997636) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 6979977264) (lf 3359055) (lf 3359055))) (node (node (lf 12953329809) (lf 1008898685709058072) (lf 12953329809) (lf 12953329809)) (node (lf 1513271053890756624) (lf 7896134310629814681664) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130791) (lf 76971183046668) (lf 16712130791) (lf 16712130791)) (lf 3219847))) (node (node (node (lf 15944059559941) (lf 1080959579020197934) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 9150404801462079504412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980386013) (lf 1004400583371014164) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 801734195516096548) (lf 2105583) (lf 2105583))) (node (node (lf 10537345173) (lf 6862873421732043227152) (lf 10537345173) (lf 10537345173)) (node (lf 106115288604825) (lf 1080983768611553370) (lf 106115288604825) (lf 106115288604825)) (node (lf 7986798631) (lf 122607492284464) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 93463052156970) (lf 3490079) (lf 3490079))) (node (node (lf 10537312397) (lf 8043618164838932889616) (lf 10537312397) (lf 10537312397)) (node (lf 1892559) (lf 1080969471201902644) (lf 1892559) (lf 1892559)) (node (lf 140753663541484) (lf 14966128720) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178841) (lf 8707691962986127622194) (lf 3178841) (lf 3178841))) (node (node (lf 10847144907794593103878) (lf 837753097467363352) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 8043744299713359953998) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 1098955282677530636) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 734170311808974864)))) (node (node (node (node (lf 1138821) (lf 783715955561054232) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 7896134288639582126104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951382) (lf 9150666042126304673878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 1098959680723779604) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 95668786331694) (lf 64324987297813) (lf 64324987297813)) (node (lf 106390194929471084095537232) (lf 14965833764) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 97861903990820) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598996) (lf 9297861653864642740240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824091) (lf 8264961095818015064110) (lf 12550824091) (lf 12550824091)) (node (lf 16040943819) (lf 129757338239024) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 1062942977796276266) (lf 3424565) (lf 3424565))) (node (node (lf 1826977) (lf 9150548910053085855760) (lf 1826977) (lf 1826977)) (node (lf 14832722061) (lf 1135039055815114804) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 666609716033650700) (lf 16846315731) (lf 16846315731)) (node (lf 3260771) (lf 129749620686916) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000375941) (lf 89620667072540) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 9150593950447406153752) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 1004396184787566604) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 81369766428692) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87970662170764) (lf 963883580894396494) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669491) (lf 138549740404788) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 5906235428) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 7084333429808762830864) (lf 6107144219) (lf 6107144219)) (node (lf 16913006748) (lf 8855364992568851546158) (lf 16913006748) (lf 16913006748)) (node (lf 16980484325) (lf 122607895085112) (lf 16980484325) (lf 16980484325)) (node (lf 3473729) (lf 1062950674377408560) (lf 3473729) (lf 3473729))) (node (node (lf 4362346521) (lf 8043483061248158040088) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 9150666024534118629430) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 747674509863337996) (lf 139104933028069) (lf 139104933028069)) (lf 3178869))) (node (node (node (lf 10403029131) (lf 123156577935456) (lf 10403029131) (lf 10403029131)) (node (lf 4362477615) (lf 7600842270470639566876) (lf 4362477615) (lf 4362477615)) (node (lf 15101305051) (lf 122604942589964) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 1098959680724336660) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 1080987066810892384) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 1116998271979421760) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 1004400584847409194) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 828753594659766310) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 1134986279256490000) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17248559289) (lf 864791188308672564) (lf 17248559289) (lf 17248559289)) (node (lf 8855513644349823500462) (lf 6980100164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 1098993765584617520) (lf 3490127) (lf 3490127))) (node (node (lf 303139) (lf 783709901536215064) (lf 303139) (lf 303139)) (node (lf 12470512453668972421186) (lf 9150512907644345892928) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1062926485121531916) (lf 16577880247) (lf 16577880247)) (lf 3441021))) (node (node (node (lf 86321394720907) (lf 102265520603188) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 8855301932278463594524) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810589) (lf 1004418175557320724) (lf 1810589) (lf 1810589)) (node (lf 2056415) (lf 93464394285092) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 8043465042451602014224) (lf 1237015) (lf 1237015)) (node (lf 864792845495894168) (lf 1117015864165466208) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16577781927) (lf 6375899184) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 93465468076074) (lf 3260709) (lf 3260709))) (node (node (lf 270363) (lf 9297996761853464100880) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 1008919572671742004) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181843694) (lf 1099000918718709842) (lf 17181843694) (lf 17181843694)) (node (lf 3359067) (lf 97863514849330) (lf 3359067) (lf 3359067))) (node (node (lf 127005875314855) (lf 981868287690702872) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443400341) (lf 9298122896727891165262) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 1098955282677628940) (lf 136905775554745) (lf 136905775554745)) (lf 79168327147536)))) (node (node (node (node (lf 1335435) (lf 864780748853870616) (lf 1335435) (lf 1335435)) (node (lf 3288686605) (lf 9150512885654113337368) (lf 3288686605) (lf 3288686605)) (node (lf 66526963769369) (lf 9150666044325327929434) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 765693303735009300) (lf 16846315739) (lf 16846315739))) (node (node (lf 927837190414786698) (lf 1008908582051905594) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11363716797751741415444) (lf 981880387553411118) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 140752589668572) (lf 14965997604) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050849) (lf 101160438923300) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330573028833030774804) (lf 837761899331797008) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16845856923) (lf 7600896323561772761134) (lf 16845856923) (lf 16845856923)) (node (lf 15772246187) (lf 1004403883919212594) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 97861903990832) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 9150566924451595370512) (lf 1237135) (lf 1237135)) (node (lf 14765605004) (lf 7600923349557583544374) (lf 14765605004) (lf 14765605004)) (node (lf 2007157) (lf 747674506507878412) (lf 2007157) (lf 2007157)) (node (lf 3260777) (lf 134148203937872) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1187973) (lf 981874339434151964) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9298275989428408090648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191345281055680184474) (lf 1004400582834143244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 1098959680723877908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 1008919572671742019) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1080963977402253366) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 1004413778718703654) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 134148203872292) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 8264925050528321617936) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 8855401021365870575662) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 1062972119954849848) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 5906137136) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 9297861658262689251352) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 8043708259921224646714) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863588) (lf 6789167508031340363788) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 95668450787374) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 9150368772665060474908) (lf 62126769446959) (lf 62126769446959)) (node (lf 16980353243) (lf 105013292859412) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 91264028819492) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931263069331474) (lf 1117024659922944112) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 1080977171541786702) (lf 66524279119897) (lf 66524279119897)) (node (lf 6778560549) (lf 122606955561002) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 1062940778772693030) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875768844) (lf 7896026197850478526480) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614467) (lf 1135007169977434164) (lf 614467) (lf 614467)) (node (lf 62129722695729) (lf 129757338239044) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293521) (lf 134148203937840) (lf 3293521) (lf 3293521))) (node (node (lf 1400995) (lf 7600842268271616311320) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 9150548936441364922432) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 801717706465624076) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3359103))) (node (node (node (lf 9731940485) (lf 123156241842228) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 8043708243428550230044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1098971775351734308) (lf 1958111) (lf 1958111))) (node (node (lf 3691175943) (lf 9297843639466133225488) (lf 3691175943) (lf 3691175943)) (node (lf 9150449853405433495704) (lf 1135043456814514296) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1621357445551800420) (lf 6375997488) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326247) (lf 801734197529428010) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 8265006115321614434320) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 981902372551442484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 129749620613208) (lf 7852679251) (lf 7852679251)) (node (lf 3178845) (lf 1098976173398753330) (lf 3178845) (lf 3178845))) (node (node (lf 1035927981128999074) (lf 1134990677303001112) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 134155184259220) (lf 9298140911126400680014) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284664) (lf 1098955282677825548) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 837759150552727568)))) (node (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 8855401009271242670104) (lf 7315218445) (lf 7315218445)) (node (lf 1794139) (lf 9298276037806919712880) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 44533509398543) (lf 927847087293972544) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424633258023) (lf 1135002774884286510) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589668512) (lf 129755190755364) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018049) (lf 1098979471933243428) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780629) (lf 981877087407915024) (lf 10805780629) (lf 10805780629)) (node (lf 16980123835) (lf 7600923345159537033262) (lf 16980123835) (lf 16980123835)) (node (lf 8389501035) (lf 122607492595762) (lf 8389501035) (lf 8389501035)) (node (lf 3440955) (lf 97863514603568) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 9298167898639304491024) (lf 1826959) (lf 1826959)) (node (lf 15839494284) (lf 8855364996966898057270) (lf 15839494284) (lf 15839494284)) (node (lf 13724936103172250681444) (lf 76970377641996) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3285391))) (node (node (node (lf 1253521) (lf 95668787241006) (lf 1253521) (lf 1253521)) (node (lf 131403384971431) (lf 963862689703706652) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 76972189843468) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 801722104512135188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161191059) (lf 981902377450422358) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1008908582387449914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 122606687420454) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 134148203937828) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 819734300642934800) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9150566940944269787182) (lf 1564847) (lf 1564847)) (node (lf 16175194343) (lf 14965932100) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 134148203774000) (lf 3293509) (lf 3293509))) (node (node (lf 15100813469) (lf 864783497632940056) (lf 15100813469) (lf 15100813469)) (node (lf 1513271053890756686) (lf 9150566947541339553850) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147479) (lf 9002776796880513089548) (lf 8121147479) (lf 8121147479)) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 927837191689322542) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1008892084880834588) (lf 7583703057) (lf 7583703057)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 91266444738596) (lf 909407) (lf 909407))) (node (node (lf 86321931657363) (lf 756688309945827344) (lf 86321931657363) (lf 86321931657363)) (node (lf 136902151184567) (lf 1008923975550238806) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 122606955855914) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 91265371340838) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 9150404794865009737744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 927847081589604404) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991999184944) (lf 111057050468426) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359063) (lf 134148204068912) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 8855220865286147522584) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 8855446067257749012544) (lf 14698569875) (lf 14698569875)) (node (lf 66528305946681) (lf 8707691942095406694412) (lf 66528305946681) (lf 66528305946681)) (lf 3473791))) (node (node (node (lf 1171471) (lf 136350381572148) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 8265105201110486532124) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 105014769303588) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 5369102372) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429659287) (lf 6715317483540607893520) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 927837185984856110) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449976939) (lf 14965997616) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 828755796904312874) (lf 3408175) (lf 3408175))) (node (node (lf 778263) (lf 7896134284241535614992) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 1008926169741606964) (lf 13893197963) (lf 13893197963)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 1098979471933440056) (lf 3375457) (lf 3375457))) (node (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 9298239990318203011150) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 81367081975828) (lf 2056315) (lf 2056315)) (lf 981874338628845584))))))
set_option maxRecDepth 524288 in
private def p35114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641ea449188ee1242247c477091d126e0db849a9f9f12047e7449f88fe127a1a9c1cb06a5411e24190469fdf075c7f7509189e2407a816c1b520593ffe3488ffea067071c81950238b26408a7f2c3551fc93fd61998ff4a00712048014fd1867e3f42123c33f048d093619f824c8417075c105420f83ae083a106c1d7041910d624084349f5b07647d642bd867a0af2160c33d05810b0e19e82c286370cec18d41f983aa07e2108c1d7042109ce0ec827284ef076413b41f383aa07ca207c483081d0aee19e82ba857f0cf415f427b83b209ea13ac1d904e909e60ec82788427075c1094fb18a823ec221ec481087910e62408438886f120421b443b890210ea24cc47f0931125e23f8496893b11fc24e507385ca41ca82cc1d720b13f862418fe09fdb07647f64feb867a3faa7e2c47f08c23f12847cfe11fd60f6c1ec8278a11b150c2b7508b822242263c186cd8f7e1b32843c2011cc91b863708184a10b02fc05d90472041420e0138362a103036c81e8362a0ff12dc2db47638f121d8a38ac7bf0e2941f62d1836320f71cfc3d95079a0ea07d2121c67b0486068283bc4f106d541d6048801aa0e70cf42e580fd057d126e23b86910921118e231849aa0e30cfc0468fd0a0df04b40a8506d83561e2c0a886dd8e6a1b7282dc1b720b5125623b8494a0d714fc29e84c0a0d30cf407e82baa0cf1e0c3dec7bf0f79419683289bf059e26f2832c2d905a22ac2831c02d00894186332866b0c950d861aa802701b240f41b04ab99572272a82fc1c5024d15f634a857d20bb1bf4260505b88ee1a44248900106913fbe28b84c09f8b071424d4ab9959e0b3455c41f783ee1bf627784eb0cf5099e0e982668d670964594457d8d2a3fba273cfc50df907a6273857d053e12ac0f486b30f21416628b805d0421415e33f859d0c59092e19f824aa0ab132427c5053848e41462a585470981127e350849ea09f26740358a88a09b2a04035898e969f26d403588f486a71a941a949e593f227948268b4f05b22d52826c2cd05a22da24f2c9f913ea279416789e8a09719ac33185faa0931a04316504781fe103a822c33b0b0a162418d435f80460d7a821c58707e91cfe3be873e8d8b1df4362504189b219142db503f86aa05347f28fe9207b1d04363c7270d8d40ee0df866f0cc611a424e503989e2403281bc6a5093940d629c833704b2020411b47a38f961f343d15033811a02ba818c5390a42158a817c685068d40b623b868d077a124a815c35506bf133c1af5029890a120c1b550278d4a4092382c7c50e09409623f81cb093d408e06483e8854f0cd41534fff86623ffa810c09506d5407e155900ca03b006c7db826f057d406e2418fb92033006c09981a0a02f1ca480ac7d90df9404e3c090118f9a1b52308cfc50e8d183e308860f0981403e287854e83eb07540fa500d83aa07da805c3390d3e0b7c1a9500986720d4a803c179014d4016097842c9f97121404a8fca876b0ed41b550038c2e0f7421c50018e621e1e3c487869fff06dc1a54ffd805e02ec00d4ff58c1a04c41844fef8a7a19ea7f6c593019209da7f4c2870166036a7c2c4cb03b93d8e2a1856c8bfb185433d45f98bfa19942fc4e418ebe1f6436446b19d3239043588ddb00a23fba358c4c31fda3e147208f7906b61cfc35886f11d32073c7fa8015096612c47fe8efd03ba0a147f48f629ffb086c74c435b86aa0d6a720cf791d3200a41aa81cf1fda3e142618ffd005a39041478fe50e7e1ac437881dc9ffb3a6401481cf1fda3e1426184b300360d8c39f86b10de2077414782851c8202f47b1436386aa0d8a7fdc1c3024d3fe60dc81269fef3fc40b380bb015601f27face9900523de27f9c31303411e763db879c9fe3058c056807c9fdf3bf410a8f289fdb3a6426c8f8304463ca27f5c5d5020a0afa7f4c30d04f11d0e3a187c50e6d3f9e08f811903413f96269802706c53f8e05a80da9fc31754082840e9fbf06ac0c284910dbe1f643bf4fdd81b63f6e37786c38f3e1b0a7ecc0f30b7e04542f58fd78d9e1e243e04fd58a8215b27e9c18b0312092c33882c09fa3150c1254fcf8c2610e27e6c05100f93f1e23f849e9f8715c409080ec8ae302ec0d0811b01d915ae2b586670ae1001e00380051f8d02ee05d80b903411bd6271800109f23f0c37a4fcb8a9a0ed27e4c33f0a9a092a124c33f04913e960ec8fa49f8f15e413346f7890a0ed2359c6b30ded3f163ec87a083cf1f143a14001800e000427181e69f871f143c9475d81fe0682357c6af0eb91e5627c86ab8d561e527e0c4f9094e167a122c33f04893efe3e286f49f7b138c27c4fbb8f0a1aee3d386ba9f73040c00d4fb78202006a7dac0fb00353ece040825501513ec6240837b076906060c081790c0e0c2c3178faf8e361f643e4434986620d227d6c0bd04ed00d601a801a973b01ac0514a0194020b541638ab894032b3c1658ab093f328045ce82d7059627e25ceca01173a0b245064a0185aa0b1c1698a009de336f46da82271de136f61118221042a36f27d5cd9b1d12087c7324fa99d7a3a0c1128da29d8f3b1c74582251b553e9e11382231ba13e1e2ad85591f0d3e9605e858904ed3e8e0ea84b704da07e27bacfa31e42156c7ba4fa38ab2155478f4fa184ae098449d435d86aa0d727cfc4bf0076006a7cec1b7068d) (ReplayFast.packedGroup 6 0x10ec21c905907be41d4124516980f603ac0b650a18d1a4284816516786da0eaa88fc06b22b542d634b90b4a1e7091412585470421298e8a28a62a19312543c186cd02293d8e296856a94c7447c531914717112d56233869721e5298e4a6911f22ce2e3434a90c9129a447c8b38b8d0d2a14b47ea8b730106298c1288f631609298e88f9167171a1a5423b8a6300d6069c55680a70d6e1ae435d871b20221e1439790d516d20c7c8a48b5d13ea0ccc09686ad029e03bc07980f102162df45aa84950baa0b6c15f864d04c60c228b3c25f077a45967998e7f22c7135c8b0c02922bf0d6c0ee915d8de61d028adc25f01020804053903522b3405435b515788da0e6a8aac347216604528a9cfb70581454604483aca28f1a5c2338496a25b111c866511f9722298c8968b89065e451c5c686a3155a447c8a7c0411299453630f843ca23f111c341914d0772447a8a6c06b0356124c3c0878520221aec803914b84a24234582514983860b9c8045147888e43344a6914580822ab28a1c12b02a143360d583bd04be01ac81690cd0f0a05e435d80a6a28303e4203513f877a0984862513d81fa0afa860c537218144ee6d08db9042a371a89cc255010244de1a490d9014d44d630c813b04e20c6a897c53904ae44ba899c205048944c67f6831aa25f43943d58562a25b409c197512b8ede1b4a894c1430875449e80886e0a24b11843ec51238c5e448636e87d4a23f40dc5b9511d844e36e288dc1310c1a0c2a88cc5ad0c9510a61b6837b17061814214862d0792165c23783f2a22f04c4216511581fa0b02889c367098144465c1861f21f5443e2a0808f1faa443605783910ded3b2610e8ec8a21742842495007a00e054a884c6a1216911ae0df846b0939441e3509024a20b04e421d510383921262880c12f088a181421650ff8e4e1f4a87ec05d072d43ee1bd843aa1f319141fe50f7960a083487ac2011dd143360d590cca1e7072c24e50f18372039c0b650bd97221a0419385210c3e158c21d8537217943be03c81bb21bd43b61bf805ea1d70dec7e550b18c0e1f7c29c82010f42405438d90b1046d0606303862f03021f2480a8236a13b06fc84e50e986f6050c30f843aa1cf10fc24b456583923f1a2b0c5650ca21582872c1a921c71a3c1a450e18c5e195c2b150df811e02ba86ec51b0739436e2998236a1b31af439850d7811a092286ac6910691434e05383ab21a301841b6839ca19f14bc2da864aa19b40b4865d01302a543261dc83bd171a2dcc863c52d1fa9431634883492187400424950c181060eaa85fc12d02a542f61bd8b72a17741ec2d347ab8e661eaa85cc1c9093942de80886caa16b072423150b38d9e1cc2858c179061542be3a386b6a15b150c12450ab8a9a0922854c6bb0db1429e357873ca14b181421547a38f4618ba851c7b10f594286317909f8f621e021a9c33906a54276234849ca137038409350998f1a1dfa84bc1bd20114256071801aa127070c804508f830a1e42842c0a70ac61afc3d5507989a641f2255c79f09554196039801aa0a718143e3503f810602a281bc5410add40c673e84d31d1540be341901d888e1242802c7a50ac53fde2a182469fe31c943c54fe983fe0c2a7efc0c90b2609e27ecc7b10c613f4e19f90848afb07542be4fc1867a423a121c33f04853ece19e901c9f3b11dc7ef4f85805e3fda5cec4c71f8107a60e881e895730cfc82941f783aa07da3f1c4151fb11f860ea90788fbf1a0481847dd834e2e72231c47f08c51f6e8328ab88fb311fc81b47cd866240ba3e5c027207d1f1e23c90048f8b06347e947bf839e3e123dbc02b1fe11e9e0138fe88f13171c2f9434b86620d2a11bc337046d0de61ab83788efb06cc7d9449388ee124a154c335055107960e881e484730cdc11c4235866e08d21bac35706e90a9619a82a485470cd4151430786660c1a11dc337047507760e781dc84d3074c134477386623e721a3c331068d0d16198834486870cc41a14735804e0d721e9c35907a50f3e1ac83ce87a30d641e8442d88f210b21d5c47d075510a623c84288dc71cd437147338e6a1cca392c7350e491c6639a87188e071cd438146fb8e6a1bea368c7350da11afe39a86be830b1e240c246db8f121b6a3a7c7890e9d1c9e3c487728d7b1e2435e46cf8f121b3a379c7270de51ad639386b48e131c9c38447578efa1d5a3d2c7a70f491d363d3874c8b031efc2c0470f8f7e1c3a3b0c7bf0ec11ec63e687ca8ee31f343b8471d8f9a1c72386c7cd0e191e363ec878c8d5b1f64356476f8fb21dba3afc7d90ebd1d1e3ec87468e371f6438d47118fb21c423cfc79f0f611dee3cf877a8edb1e7c3b647798f6e1de23aac7b70ea91d163db87448ed31f1c3b447538f8e1d4a374c7c50dd11aa63e286a88eb31f143ac46618fbe19823ebc7e30cc11eb63ed86608f231f84330478f8fba19823c6c7d70cc116063d6858089571e3c25546e98f1a12aa373c7910955061637381848dcb1b940c246e38dd2061236fc6e303091ab636f8184801b1ab400646a98d52003236ac1ab08ee124c3c087cd0daa04b40a887cb0c0e18b43bf87d90e360a1c184430586660c12184c33306110c2e199830a885711e4215440588f61012203c47b080d0ea623e83a8874f11f41d343ad88fa0eb21b9c35706e50dde1ab837687ab)) (q (ReplayFast.packedGroup 6 0xef4341902d21421e1432b900480c700340d58063134225ec36c893b11aa2e2446cc7850f4a1f7e12987de91ab111c0d583b7130a148446a88d894cf13241b148d9927614e419b868308ee18bc3e987c90f0e1e3424885b906ca0d9c4c785c30826257c47a82dd01fa010c0fa82c091ab181411889968db3268422381ab0d06148436c8985076e2e243c0878520221ec435d87a50c5e43842ff8605132e050c22a843b1f320e446f582211d611b668758fcb132e0db430287c721fe18ba031d12d00c50a8e22a843a80c7111c0d5800d00c62e243c0878520221aec0359007234e0292031c3b917fa018c30282a28dab00bc7e640638772018c5fe406780d6054a031c447035601ac0318b4901020944033812f0547305c118c45521d103de017807c80cf01ac0d581530db21aec3ee4063a1d63f2c60b836d025e1f1c8958152801b1a0c034800d12f62f8c5da8a71077a111c36a400d8d060034545890d14d2181c031843f08822a140338a5714d209641de90b080cf06d41de8a6900d243ac53d80830a6e019c16291a114ce099407b817702520a8c801849504ea3c5c1a78a45229226d42098a8107ae0fcc8208f710aae3dba033d0eb14f614dc0418a6906660ef423b80692012198c0338a6704ca03dc094843908760f5c1b68a810756170c58240f786121c8c068c74f0759019e80486670cca469452240638c0e1484850400d8d0611dc0348447001a26844b68333025a181c36a83b7130a018c49d853900ce03dc0d582dd11ea034c0a890110f02124420980d080cf04b4199847720121994333806701ef257c13283090e3a1eb42e180d186ca263a033c12d035611dc03386d302a20334069918f11e9019e096876f235a01fc37b836d06f61f1c4cb40639f9642ac1b6837b03fe265c18591a90859003622381ab0d0611dc034912d11b223545e28333025a181c36a83b917fa08c48d58b49010246bc8d88baf04ca0c2439187870db6061424880d102a603dc07880f900c6019c20d876d001946c616d8af2a35f2f14303812d088e06ac341847700d2402433291af0da61f240a8862d019a165c146828707f23f7c78951af8e3646b41848265175d46b6199871b0d5a0c240778263057d46ae0968fcb21560db41bd81ff182e0c2c3e391a98e4e1c8a118c12d0666028404f81530da61c6c3568309061603bc131826503fe2ebc8558b4904622bcc3c682db0b720afa151c7830efe1c5438d91a905460c1c33681df03fe091a8d4c71b0e8e0c241d5812906da10ea8d3c1790136054a8d2c1eb0496468e0cb82c08c2329ec21d80830a6e0db430851a185b629128cfc27504e60314801514387ae3f82855c095215503460689142a1c3401c4d0852121c1401e0359006a33b13e48cdc6ab0e71298e0df8a62a33300b400d5197a13e12428cac66d0acd43ee30990faa3270dec24c8497030e198c21d51918e4e04bc3028185080610aa8c7c0fd024d43160db90c4a253083c1058517225146363b08782a3173ed47db82f4a31341641ca47718ee21e028c3c34902a61b6c39851858106029a8c1c54323031a542b7515da2ba0d8a8bfc26b003501d60378075203545f60998135003545ee09d81a0856f0adc13b46118ac618441d547a18f42158a8a2c65b0ac5422624a9089022d1c0e29c80810ea21d1c35f87030f4245128bcc53901021dfc3c290150d761e948a2d035228a029a8bbc5cd0cf545d629d83aa8b1b163433d51738a7608da86ec06121b9451610f8562a22313e4376c6ab0dd943de0408539210936e634283489723020412a80a69713111c341849296d304b4303830a94c71a8424e494d8a1a0832034d14500d11d761108db88853120c3ae406980d2298c214914f171121fe342914a885321fc4a68069036a0ee45b9854122b62da412d90d50e621cac39387b1085243dc5c8442980d215048ad8a630c460c9c09b9173222245cc034854122b62da43488a630882181431784290a360e528b9c46f14c5456e351856e90ff01a4531887f229f1a8484e514b869218bc5aec7b10e5521fe4a68b8910fe2d7412d8b68a17b039406f801a970741d40d04b7d83d60b040cb8fd096bb21fc03486a3229521fe0da8a6316ba2da434890c521aa10fc3988787092a42f45c8844110fe2e0c0b081b913ea104c5be83d707e942f65ae8b69036a435439886bd217a43de03490c78d2a431a43fcb5d16d206d486a87310d7a431421f806914c621fc2208b83027245a47f490bda07e2dca7f4cfb106f6024c21b8b8d87be006a5aec06914c61a8c18e8b5d0ade150c29e90f6960b1d3c3c8446b8d2e11aa556c469037e1f62034c06914c615862348535837e1262034caad008225345c68b8914c6453c85e832316d206dc12e90e30e521c6c39886bd218a10fc1908b5d00d201848ad80a7160a01fc0bc808316e645c42a68b83049218347f44069929a2e345c4868d229e298c85e832316d206dc12e90e30e5e1e94862843f1b8e3ccc1cf806906ba146c39c85630ac21aac29a9054a2e3184c8b7c13921f5453e55683bd229d42f68a28b91171a2e24531894d036a45bc5b4913f04c210fc22090e317061cbc09c87a5217945be531831d16ba148412f860721622c148508441170645b48758b72a2db097c0da868d0a6e020c2b187a90d7a02a28b5c6630cce) (q (ReplayFast.packedGroup 6 0x401a7adc46f1f8225ec09b91691eb543fe12282051f6d2eee4bd846f1f8204dc8b48bbb1eb73d6c5064bbb91562eea7adcf5b200d42de13590749eb706b434083bd0cae11045ee90e90c3e10ec7ad8bcf06da1254041853721430eac827c74d0f09401e24c8be0826704cc071816c9f83188c1934f5b9156104c7b68bd69e3b09947fa472181f21c825dfc0bd04e52e361de904e919712443e8d09f0c59060655681808e4311ec19985c304ca0a9c114c7190fad0606114899d13420c74390880908de0ce44b68bbf0a4206042208997027245a43e8893b21620edc4c2837b072e10dc0398b8c8fa311bc09c91690902202446590e120ea43fc0d0861121410606290896d0d061f4449d8539040206023e8c68312da181c290862f0fa21e943e4871b1196280c2b1816f0a6e0c2c4c281ff21552efe4b686070e422024237833900d21484129893b124a0b9c16d88f512be06c413288cb140611044cb919f027211bc8b490a101c60f7c0b6843707223dc2501c6832215232e1db8a7113091c86404846f00d2402418e86630cd225b42908721119611044cb916f130a0edc09c90b122d245ac49d48cb92da181c341880900d23d643178f2b1eb61f4c718878701ce23d40d882c90922257c2098fc1131d1c8618e896d0c0e14848048683101211bc129893b124a1f1c4af82650e421c6c3e4862f088242dc4cb472192da20242378ff50612265c0949006845308a478e88cb14060c743904bbda0ea092a390c8cb0d022f0c303852115de097c5e182c508de0ce403482e705b628bc5d6826501e21c8460a919f1e422efc09c8bbc977f2f0c5a28201129a3b8a5dec46f22d2097c468904f21c24282390c25f178604c47fa8bb50e3e1c845a287150f4a413c8a282a69407110418e852104be0ef4237862300d22efc09c900322d2438413c8a0305ba43c48929064940704e42379003077a097c29090e104f245a419c806914060bd45de8a9d21622b0a5dec85321fd280e290825f077a06d434083390c460b6c89290a12256280c58e9179092a104c5de8f6d9eda0f5c3358438a257097c1de90b11626099478b5125897a12cc446889b0a62099479050e1827211bc07183df02da438421b4bbf8a42097c1de8bbf21622cfc1de916d14e22fd287fd075090206847db82b1200a19b412550a1890241d40d090a10cda401400d50a18492416421b83d7020d232e78e846f20120c7446588d11786097c30390ff21622d148508a2f1777039c5dd5123812a092a850c31d15de1f1c85050ff97860eec8278bfb168a2a145da8131182942865e1806921422eb2827c3bb14e22fea5dac201206a2ea646a830a91974024331831d0d0211bc0da83bd0882097c2908bb51752413c4658139087643c4870c3911e91232e07388cb177718440934ba984be42c418e900908de2ea45748a9d10a642da5dac25f0cc611bc44d8bbf027245bc21d916917760db48b580830a6e0eac3818b1c97530c74804846f00d242c45da90a117522c4c44690b78272401a850c46f05920994789827304ea3fb4071858907f52ed680486630cca0c7423787c710d22cfc09c9003200a10e48b48fb707be2ed2827c46f1046280c51490b102722784803d16922d53c762378657200e1a0418e8bc304be1484303862f0f921c6c78e82db15dd3c765e18069175a09947fa8f1d233e3052803c68100d20c745e1825f0a42181c7958f590c5e1f2480a8f5b1c62039c51782c9175a2bbc3e38b45040240d27adc28d04fe3d6c78e8f658b124102114c2291466235c30880e7024e0b9c579461188de064407d90f122d24192114cc1b036a1a0c46b846f00d208a42208c17027245a4308866b0cc6187c30d9009178a0b147b68c0f01e6104c8038f65092a1e0c38a8af305b62ebc132902d8b860a9a7b2c3b91ec9401e5e28b49041a09441008eea9edb0f5c21b840f07063ee2308c139036a11bc8b7843b08722ff41b683c907ae0ee40418c0f01e6104c24a87830efe1d843a384050cb60eaa114cc1b08de1844804831d15e60b6c5e28069175e09941148f1d1eda09441dc8b491ecb2ff4538cfcb20b242aa308cc1b0cd211bc1a788d7063a18447e08c0f08263d441288af30f8e2d22308cbc500d22ebc16482651eca08a67f682750b120fca006c00d045229c48928a8884530034114899d224a25ea114c00d0c2208a47cc8be0a00b0e0c0a0843a9f33118424c4a8586f62a127b7d0b7029d3ac634081a70a4201ac8424deb81f2170c8474bb584f20afa582c13d034129ee36d8150845308a4222843f034e449460a8a7b21d2097c30f814317f610ec1dd80830a6e0db41d58751209e1afc0534a858cc6199c21d8a8183261bda114c229224a097c7a2904f1b8e14841c98f488f8f0b6c80486650cce4692114c22914f51bee890815284530eec8928bfb045218141188c148453449412f83bb17f61a041148b450102148431787d30d7a1f72114d0ab1f9643ac82781ff06da305429087c704521bec3ba4a7b8c460cb2534c6db0e45235638e86fe8db304b4303912302a518460068be3224a306a031d12702a10036341800d00c62a2c48683bd036a184452b808104b21c0c32b843f08822a1430f814321d210ec53d836d22e918461de868304be148432b843f08822a1430f814321d6184232bc52104be) (ReplayFast.packedGroup 6 0xb4416c8b93025a0fec21f81530da61c6c18491ed0aea16926a6c73f1fc91bae14786ea98b70cec19e8c5a9a83084c6a646eb83ba15dc05a86eb0de21bbc3ac86c50f3e0f4c7f180d90b4616940d2867f0fc534ee19d833d177d140e19d833f2481084e19d833d177e140c19d833d067e09cc13a80150976084c62f821518c1140e281915d06760cf419f828f04e609d400a84bb0b12084c67182151a21140e131833b067a140c5df9243051e31a2281c27b1a820d6461e8c2b09c6074419d833d067e09cc5df8275002a31a42b984bb004a084c3df8cd30dd61ba428185051aa60e4469d525d8aaa13da92dc5e109f149662ad84f6a1ab093c86a525789ee49563cc873f06b5494e128825b164d30ae9178c2aa4a3096413089d4a49f161c260524d85160772910d2210f3148ae19d833d067e48ac106524b8e2a1b7a924c0f323923f5e7eb8110a42348445505247897616da922c33b06724852921c33b067a356462d8d18a4830144109508584be421291fc51700ba084a1bac50506e948f620b8c00a223132c88887be982b104c60a523b89aa0a140ee5239882a105c4c55237931e23d4209899ca46b0cf419c82eea46711f40448184a463239416788e89fb702cc1418fdaa45f0cf419f922d89e207e2915c4b503f148a62ed85a2a44f1c5c367811084f70cec19e80c90b2609ea912cbe305a22e6a911c97b04a22ca290ec33b067e4872662c33b067e2532659c167064932c65b38255160532b601e89f298f711bc0b64c5b8b1209d2615cc7b196232b46598285198a0a0c62d833b06720c9419381670c8a30aa65ec6f706d532ce65e84cb19664576014915d0f7d488639f8362a43f176c034521d80a2082a7edc0d91fb61efa909c57f016e0f4a660c9f113de11044fb4cb186760cf419c827504e62efc2c480b118b63314147802509aa077437886ef0d8a1e7c06c92130212176417989e5196130ae66082271855486e31181470651486636186ef03b9485e2bc85a2a42b1914193521386760cf413a85730b12168c662521193760b34551520f859e2a8a906c33d067e07ca8efc41523bd482e19986070f1948263888728a40f1a3c0d98261226d48160eb81d5048d480e35191488b231a6c2b4458d8b221632900c6070c5d3dfe7bf828f1d2d47fe2d685b520a147f60e4849ea3f7062c37b51f98a3615b28bac08922e947de33286710ad11f4622086050d0606ac3e88b88a14306d404190a1092947d60a1861f087147ce34985b10bed232e34188caa3e3022c00d51e788ca1a748f351ef838a118e34b8462a1b343641a551ed825a181c18447d983961f628f5c5d3058547a634184410925479e0df849ca30b06d41dc9184a3af0ba48eb51e5863a43ca8f1c20116d147862238152a3bf03cc2df8404a3bb1c5438f47ad8e3a1eb28edc55d0f4a19828ecd09f0c61475e34f90089ffb01440eb8ffca19706ac097844321961242534c1ab14d1471e16891c6a3ab0b4407885c10551369e6d38227044a3a1a6d3cdcd0446369a8e9d1d31b86088c6ce51d3844e089473d51d19bbe088474e4df59d863d741108df48ec716fc8e487c10f0e1d8c24a817108093ea608281a0976f181c3028bb69be73ea46f98227044637226f9cf55044237ca8e7c5210c61473622089b69407181450151cb836204528e4c5bf0bcd471e07890c8a38b031c06181a0a38328dc2088a22a37b03cc8644ec1844a3b02864c6890362105c86451b9835e1a141698346a3630cec09b81a0a22704e41c0c3810875305e331856e97872fd41dc8996856f3e8c15b4ba988de45a4099801a971b1a342908605088218ba11bcc17171a0ef48e2846b1ec6470c11b832122e2265c0348ba9064625ea5d4c96d0d1a09740db834921aa1ca449d871b0a9a3f2c78e905912be07ac1264b8d864211ac8e28c17133a2e342358f63238a470c8b88c15178604c460b9113133908de60b846b1ec647148e19171012a46c41298539046e0c848e0423780fe265c8de82010c1a04c45d48236982f3d8c23591c5238626848b88c17237211ac60d81b5169209441908bc521aa0c8c5f151c5a1de11ac7b180412387470c60d89a107722ff28e1d1c3077a0eec5fd51c3933a0edc4c251c1877a2f0c60a8131222546fe10d8c82a1db04d404990eca37b0c844b6502d81f240b288dc201223546ee039837f072d46e61908a70a36f058405d51b5820e068286ac2010c1a04c486a830b0e3a1caa8d9c051235d46c65a283bd127546768ce8362a35f14341075017a02e08da8d6c20f00aa014405751ab836e43528b8c45b22e146a60d990350d1e4054394834aa2272f0c5a28bb58c1a2ed2534c12d0c1a110c1858a6902a5433e236861306f6433c21a839507ba149c88947a18f1a1e828d3c083034e0ee48d0cb891f76029a718ce3102ce372a8b6c0e101d2006a8a2c02b00f944ae1eb840e813704b419981a72256053c04d91250dbd44ae36b91258d9a043a891c4d90b6d442e1ef83f4a1c315348915007848a065c1614f5b8a2a08425eec15102ee043a5ddc0d3034a05425c1c6050c5d06061468287054d0036006818117c622ac4bd846f1f820cec09b8bbb1eb60bcc30890f100c2401c237910b0a42097c8b48681115606d432b90f708822ca45ee848121c22e0a7adcbbb1eb60b84567510b877a)))) (q (q (ReplayFast.packedGroup 6 0x1944249408788fe28c42428a190cee19a41db85671469021604280870d51302e337846d0cd219cc2f9847f1462120c8e08d74945319bc334847f090619cc23683f1146235d42f991c09443284c2088a1693d711fc2408a25135a19a43398d750be628824f4c66f08da19bc6b38393033e11fc0c78485143228c41dc80af11ed1b166278227193919be6bd847f090219bc4d789e90d8a32744f58d0893eb2d7431549eb844208546278cdf02ce0c3463982831a4927a668489eb1b0627a466f8215193927ae1118c9c93d314341088051189e088464e46c588fe1204660466f993a302c6398025188a051c190866f0c8a27d46c1828309a234942c4827901620354361873d145119be6228323028e302c63980250c4635ec4d68c210cde19a423f8d850c96135414789f101ba27a436286910f6627ac2df85a6988b302c6398d7b08fe12046228d85051e27c44f78443135531166058c7313ea0a0c6928c451a77120c2409022988b0fd4605cd7b090212146058c9d188a19141f78d831ada3544268802906c61cdc50e87591a23005405e90291a4a12d405b838b0842358a622cc0b193a35ec3378669090236143258a23189e00bc1c880ed1ac602fc05e8d6d1a4a108414289ee9817059c56ecc4f1447288c64e4a2986c63542511c2211a1128862088a28943b00b407649eb8a3611d4240848513de27ac22189ab064214b44f389f30c1a14dc1db91da93ef28c44f8859d145d26be4d789f7144a111c51549f78886111451849f59af626b423f848113e227bc22089f70b6227d42088d74935b11fc2418481188a34d456e8a1b143a302c6bd8443088226b45118d110b622882688c669090619cc2fa8a2194420c8c4f682d5140d302e6a8848315ba311469a86690ce635d42fd8a210bbe36141f883eb18e635b401380b50e6a1d043638c0b01b12b76622819b031e2b74073812695bb2b746228d35033619a4241818f0ce63444627803f1aea049c2fd83f1209a177c6c24d2b811245ca688cadd0cee19a41c98d1098170a2464e4add988a2b740cd818f024d2b766bd84830902039c6058d2b0886010c56e4d2b808628fa605cd3508fe120c5bc866908fe120c0c786730bf6302c16a900917a534462b38d109a3340f406a47698ed21ce2622cd191889349e044853b202d346633b86690add321e30687ad1e393116622847f090634246438c0904ba2b7c1738bd2990f321c6224d119ace11fc2418485190e2fa460483bb007e262a643cd670906121464383b7077a00fc4bf4c87890612145f583b9007e263263bc47f090612042428c0118060edc5f34c4b8d1e0d12622c6770cd215bc2428483141e11fc50e8a1f076e359a617c1b70d22181422087cd185b2d743164c25989e13246258c2518ee31142ec85e11876321c1b18c2d0336120c339848502460bd47b29077058530b661487390d56313c2f08c3b09b207ec6198c2d042a138c61784f70a1a19146884c45988a313a63bcc4b189e31542ed8c45899231dc3cc873f190e0d8a612cc4b189e1324612802706c61ce43558c4518aa176c63b4c45984a313c62285d9004e13241b187390d5631da688c5510a613116612802709920d8c39c86ab18ee309401384c906c61d043638c4b184a311468890410b1230dc1418c289a2311fc24180d919c7105c666c41516f131162418481016202d40598c45186e164c1f44ca3851e077264fd0771859321e0148c2898ef1324241848520ee3ef46164c758d0618c2634c6850c0a452a632c1c305d6402262fc1d503f926c683385e6935f26bc8e689b098af1a6c2fd45fd8d2a17f2629d19b09ed311e264925a987348e491b4c35898e48a2613c71d06111bc62ed8418842731a413d821318a61bc461391628de3135c014833b06721bc490e9163242a317a611c4d700520772378cc35184630e4059828303ba1bc436280d9021a311a629c27b18d2135c014821318ca30d461180b30506315c629921918ed315e2bc82830166315a632c27b18d2135c014821318ea49148af8c27984e31941478d2a98eb48748b18c5f98be31d41418d2698bf321c10e8c5e990f0a0c10e8ccc98ef0cec19e833901b603640a38109190d31a613d82131a3230f4634921d19a631dc10e8d52990f0ca463fc5b105e531de0598283248a35642bc8c57804a135462b81dc98c336e4356872898b706a48c34c5786760ce437886ef0d8a1e7c06d921b0b49310e26b915c984f0a141418c76816f02dc2bf83d4977f48cc3c84b9389ae1c2601483628dd71a2c2f3834b0dcf1ccc3e14575a4aa4152281c2690e121b9a13dc213190e3234613833b067209ec6598c5684f7309c05985030f6615d46518579050e09ea2bac33b067248741938c7f0c8a327c10c8c828a07009c19d83390d8a1cfc2818ca3064e19148158c9e8a070cec19c87a7028e0c9213dc4d3004e0cec19c85a50c46140c1954213842609ec6134503828e420213dc27b06760cf45df82750b120cec19c832502d60fea109c2630426135c26a9242842734ec6a085030426316c62942139a8234ec1098503184609ec62180b500520a3c2bb81dd0dd61bc437786c50f3e036406d85a3034a15d2281c5031726316c6888215243a338a5c9c28f22c1140e19d833d04ea318425d8503042a317a2bac59704f6098c19d833d0672) (ReplayFast.packedGroup 6 0x31ca018c00b00060424240848500621cdc3ac814901b60fbc0178d6d1a2203b206dc0030216104c20a80310e821b1c21f8483090231cc1fa90231a4a002c001847f0902036c06980690b622dfc2228b8a81b702cc6a8802701b5052601887410d8e10fc6a884830902051c0b38c7307ea009c8118d250166036e20180da821700c439b8759000604240a4802f0216074e0b380ec8217002c1f78d6d016202f408540319aa200c41ae4149890210fc1fa84830016161c1f4801518e6408c69280b303a6354401383550cee067c0cd847f0ce612146b3848917d2300483b836b197e0b0c25a8ba50716358c1b886a903c2092c59a410b9a4a15fc1e940858c0a1a0c20981b10eb20d6405a810b07a602142bd86e30f161f5c1d191e8810f105c5f6400b9aa2002c018c0291939002e6c284d306c61cf43cf81490aee00c400580870b45018e2138062801736140a48031000615dc26983630e6e1d6405a800b07a5018e6b184e5071a0e3c66f866f1b0500c6001847f090600c40318ce31ae9018e018814907920fcc6c2859d000611fc2418d75082a105c2368c0c806331cc6c281490aee00c426983630e7a1e7c3a086b50e6e1d641aa8003184219a423f84750ce612142cf83571af60dbc6c181691aea17cc1bb80b1017a0f4c69280f30826074c5fd8a89010a0694097806286ef000c08480ed005e1b121b7cd7b0c0a000c33b866908fe19cc28d836f1ace069409781511aea17cc36d87d30c5e1a04246856f18350dbe1c9838d189e359c6b18049080201b21abc4210c52358c6c184e50722337c1d28c4e8293361426983630e7a1e7c24184811ada408c69285791aea05241ab85a2829336140018415082e0d5c23f848316f100c6001866908fe120c33984811aea17cc0188c15180900c623f84830902105491e400b882a35d2004c0f30362104c341908b0921000e0a48d63104a14046a8800b1af60dbc6b68421000600c46c2857707aa002400283770e8640aa018c0311939000e280875b0d5e1d1439e8377000640aa018c03118e635440058d7b06de35b40a48d6308422094280802920561cdc0f3875906ee02dc0258d2519be162405e830d04f100c66a8800b1af60dbc6b681491ac6108441285010062009c05a902b0e6e1d040f387590d8e0ddc05b83d501aa03640258d250ae6051c66f830d064a09d464e82dd051234d21b7c8251aa2120c24090231a4a0dbc639802701661944815436f890612048118d25001635ec4128d51099e00c407083ef07d236142b9862906b61cf43cf85a506af0a1464e400b801635b41f683cd18e5002e0a48d6306de002c4f48737104a3544267850106ae20a463983f11b0a15dc4fb482986de002400189e90e821b1c06a81470292358c0258cdf0092313c018802b007e3f321b7c9e90e6e079c41281491ac614041bb836f18e60f344da8d6c879b354401389e90e821b1c241848120460fac69288291b090dbe0a48d63104a14046a889e90e6e079c1bb84cf135a19a433983ed07e235b46ba85f31b0a0f341b749f78dd227ae26e902893d320946a889b7899e0d6a4dac8251aa2133c4d683cb136a1cdc1ad49b5904a354426781491ac614041ab8483090a41dc65f902903a2137437448259aa2288c6278d83090612044128c73004e26d48118d250166194439a49b587260fd2412c8250292358c018819b090619cc24283f107de35ec6b68c9d084200a41ae90770e6e1d6405b8d251f4a048c16048259446313c6c18825087e36146a884d3193a00a41b187410de626d41428d251a760fca4dac1dd193920a6059828701b120961c98d7a86df12142419077197e07443ac85770292358c1ab803107aa40a426e81230dd234d41b78c9d0bbe0a2c5b946e5896e40a2337c21f189d19463a086c701b2100e1418c9c829312142408149189e014c1c584b5205105262018d83029213962408485085b017428b838a883b02f42c4827888071204242850b071601741d28cde8803028468443a5843632720f2c01f016a0d6468c835e806300c46ba4087851e3272018c66f08de021c21f89ad184219a423a86731aa200c46c289eb0be6134c302865103ca1a0c20889b506b604bc0d5873d0f3e10742d184e51ada0fe42018401019a0544369876f0d5a1e341d2842c89cb120c240902307da34941438c72883b120c24083cb0af235b48118d2483cb00c46c286730cd217cc043862308fe27da018cd510cde021c21f89ad184211fc2418475090212142cb83f107d631cc6b68027016a100c2009077197e1b9439a87370e821cf47df86c70eda03640188a13144a1074302867f20ae1f3c3e487bd0f1a179429d84e505960792018c66f0906120424280311ac60e341c7836b1b06313c25a838b00ba052610f8cde806306ac0438683090a120c83b8cbf03a202d46a8802706aa19bc21f8c2108ea0db44128c4f0092052435480310d5a1f241cc851b0c612096242848320ee32fc0e88d5106aa19bc4d686770cd212041c98d670ace0dac6c184dd099e140437483cb14220edc51346e5804e0354361873d0e69194623f84851441021e5148c7313d2360c337843f135a308423f847509021214236846f145620944148a19146226dc09781ab18160fac6a88d6d1aea009c81580b508061cdc04286ad0dca1dfc3a68087075a)) (q (ReplayFast.packedGroup 6 0x3e52723c55b0ab23932722ce470aae3912919c67f0b3a179a90dc0a11b45486633c86712316006c16180c5182948560158044a413199c33885b30be547b634481b1082e12528f0c5b509b539561438e54a3b7056c03e513f805e44fa8e7c2b1201947368268559239941368268ec2a39b155c75951c1a3aa48241a351a986260164879519d86260842187c6790cee09dc13a830f018206828c9c0510489461e0c581631f9a09128bfc0d32117422c24a5179863e09e28b9c6790cee059c8b7c0bb01d944e613a8277063a44e28b4c08f0a9d457e24d90010ee545760e39008a297138c724512f847e19b433b86670ce20c9c197813702c644bc12150998c1a426289fc16701da44e600a807ca26f11b4325512f9fba0c6a889c079065d43ee33390f78ce217ca850c5c10bd542262e08228a103096c5665067a0ce12526a6c08d04891c1e3c2855d8f4a1572134c2fb04d23534383507d847e07f2656ccad05aa0b4c4d0803d146532b6034894b05b232b2826c55b1d69405e12e825316513fd6579825d159d3f8e11f854e9fbb030413b4fdb8af241e27dece611d563e1627184f70f261e647df873f00020d8a629cc5306c53dde27184f69ee712b47b942678166099a7b9c23f03e93d9611f820c9c9f097c48c43b5a0420ed2724c4c9233938fe20a92489c7706c4844476388221d8a60bc66d182d37d60ec917e9b73096487b470384be1c0a6c2c25f22f1360e0d991369af700547c24a038882280a6bac0251fb535b61dc90a09acf369c6fa4d638d02473a6acc1ab23c118460c486109aa31a3c8974d41836644e20fbd20d03ed34d612887ea981b06ac6064a2188862882328c0250ca1349626490828bfb0cec2fe4d1189c6311a684c02306c533fe19b923299f709848d44ceb88de45a25c8c1b31721338e0da913e99bf1a8c8044ccd88ba444a665c1a91b712e260d58b88998f116c87d435f88ba45ba1aac35506bd1dce3488772997f042c65f4cc3830e064c0574cc1849e211a65dc1d903ae32e6193832f196f04dc18d4cb5802641aa657c4d306c532ae25f801a98fb116463e4ca98b820a9a64fc051009a092264ec4931903413c1d64c7d87ae31ce09c843898db19c4336859520d5318e30b8c6298cb06440c4816c98c704e41f1845d08713176287838a8753020c1dc83a8989f02cc3a24c45988a0a0c1478f72988b39241428e3a984b30947bb828f1c7d309614282831c9d30862c68278982b121404781a0981b110c2484c0b903613024f4c41113d12316462841311a12e960d681b113390a56132829496f315142604b7388a2464a5b6c1ab0d22461a582c25d21c92b7604183bb0a6e0eb2541c051042129fe333866d0c9528c634985f2945704b434481ab088612443c1877f0f021ef438d90110bda3fd41438150945312045824a258d3e3192511c1c9015d288609789f6943325fc1db898c942706ac0a849f78356054a4f6c2cf059a28ba4f4c689239126d63c587331ffd099e2bc8266935b0a3c1438c888dab059c36a482981660a0c1b0482585ba049a3cec58707d11d6e2c485b68e8b00947ee81dc8ddb088c67846a987e20e7a337c30d057d194614481dc884f1a248654371828e01f20a4c015002201f2085c485090641dc085850118fa330c1118caa821740a425c84b513d6120c242810b098e19bc83b8149196a176c21380cd06e231f43548029050a41f2213c10b0cde120c240835707f2009c811907d050e1aa21b8c35500620d5c3288c7d005a02f421381cf0052006c65b836300a21cdc1b88ca88cdf120c24085770af219bc81186a888eb132c23a86ed03b91d0e1f483f88d53120c24286a88d8b16c419746af804a0362291c73b0f3a148a354d077195d19be241848520ee32e2328c483090a327a2f1c1fb201915fe05e81d3805e074a2bdc051061a08422b3c051041d1406241848506d612d426c86770cd219141d244a9891a33344f8448d8822105c4f6435780060d5c62c84cb18d600a41b187390d5631b4631847589964962213c481090a014c1c54421864601f2201d19b24b9100628086e887a30f4454643d5984a31021d2c56f0a6100c601884e5074a320410b8c8487a3110c60e43a5844200c4272821b19950dbe296832e806300c41b783a500060fc401083cb0442345467f802d07da33ec26585db0aee41f4145828519d6339c0918169079b02f407643cb844233c21d2c3cb0b2e018400186770cd219cc1d285f30ade067c23f818f090a02bc8e18c90879700c41b783f1194d0e962ed8c9686ef143410843718a0a1ba21b7cc6b0046000c26483630e721aac1ab8c6d09ee156c631435789061214271907718b90786364875f080d0526241848520ee32ea085c483090a41dc66340db8442340a042c50d0a61018e05e8278806301841cb400395ba000c6ba400b8bc61ef43c74003806235ec23780311af611b40058003006235ec1f88c731aa2036c39b83931b06133c1f58d6d06aa19dc334847f09061204242838f1ac6359c2b3850100c6104c81484dd20ee32fc0e886e907962a0c0698b7e80c711fc6a880db0e6e1d6400583f118e60fac6b680b5004e000c610848307a2018c085808514fe034c5bc410b8906121453a80d316d9021605a875907a612a41e8848308ea02141db8c1081b7354400583f10e6a) (q (ReplayFast.packedGroup 6 0x88c10a83b901a64b3c70f927915e949ee89f8061095e49dc83e8223042a097c48d88df1242034c1db92cf24f6387a77ccef91f794b4e33686770cce19c48e782429df34204727834d25a2153425884af09b64b4c5558ad71246088c10a92d9148616cc90a82dd156e4b6c18f8a83158209d41328ef8a5b72bcc2cb8af50cfe409c57683b923b3111c8ec8b88a5b3165c2578323063a2bd45418ac11c3e181c2d98283060e2bcc38d867f25af1f2431552d389b6165c8408e4f069a4b442a684af24ee088c10a825f12364b4c2da907d04be165c493902712420edc96ac4471712427c6b152d386460c744938a83122e1a0470f8607050618ac7d78306a5a319e433b913f02ce03dc08d8091009e0682967c4471712404c0ab52cd8aae179293bc25f122541f612f88f8a09b41dc81082449f7b199c7de904d20fa40240c492771b324ac60fe866f895e12b4338823f1eca19bc0fc5277895e00ac333915d2526452480484db24ee07f495887b700a606241a98671239a0e542d9912f07d607ac75e840f0bc248dc1288b48a597306c5198413181d4b265b8894b07722e1a897d2b904be4ab283ed04d008244bc7de904d1b3241f492952c780ba0e62897d04d00823ef4897904ca58b4a04961c25d04be25ea897d25303fa08fc95881eb0962473402184db225e16bc95652b19d3a490e10c8e68a30f19e433b91a90056461c2a684af0cda09140288fcd2542006c0b5838b238a10e2826cfbd0cce490c958835322ba42042a6904d15ae248c57683b925214ac69418e4f1b324ac47b9808d239a02bc0e087c524114b0602e838aa4873ef43339243005640248ae81c30089490e7de8e4f250602ac0569243239a393c566803f13920b4c5555243805612b433c86771d3a08647348f7300a246a40d08fb924854afe3459154a57b2d2412889a0a5770b5c47052b9a5724aec47182cb11c94aee16882d7127d4ae64af8069059223d295bc92504be2bca95ac9c925672bcc16b8aaaa563474c74e52af91f623840698928a55b4aa40348b5305a227ca954d2a925570b5c16589fea5532ebc1648a32a54f248c952c91b25470edc490525d956e2aac16489c8a4a7494c12e825f04a624ba7c3cf87254649727c3c25d04a63e1a951d017049e0b545a4501794160b5c5f14f87a02e275416b8afc9ef73e1c7be85571ef54a7656283b715954a3e4e482d9159949f65668aed14864a2457a520993922b341668ab69b33366493e4fbda41201047de5169895e12b48199169015d45560d79154a4e30a1c6fe51dba51e3aaa8dacb4b04a2268a89cc04f23b53ef690481fb09864734021927105d244e46b38fbd045a094493189a1204e37cc20b899aa27349c490482db0076010c0fd84b1227244fc94e84af095a153c1a686790cee0ebc1b283b32542005402791b4a543451494fc16b07294a7625792930a9a46a41228197012241d48a280cb02d60e541ef838aa5272a0c18e8fcca4e348248e681fb0986494c116927125254a064d0825b17c549c690491cd24a600ec0fd91872502010c26d85b524e14a667ef82c2a50307ec8d4854d007612b433c866d0cce19c417192810be616bc193836b2532065c1209131081d4a661228051203549969328eaaa52f04d409f832ca4cb08946cf521993922bcc20a8ae0a09b359c2ab904ca103499412f82531221393e840825d1c9d482625784ad252e4a641a6929b0a9e07d404780af005600fc90482f500e2486294dc34d0cf219dc0469033005600fc94e82f5253e0684158929b23154a7e819802b011a153425686790cee013c00d91c51fc20daa94ed033005602342a6834d095a19e433686770cce0b7c0fb91a91a9a06840288fb906d54a6694b9283011a00fc94c80af03760be4940c6670ce24a042f95299807e02342a6929905f14a6e0288d4ca53302b401b84ad0cf2199c33885f30b5e0cbc1b5806f20354a5e8e6908124ca08b426192971ace3ef48e692650a9a12b433891cf09b60e7c1b583eb081d4a5e1a686790cee19c401592972352485408e81a120ea12b481083db208d4a5e33686770cce07dc16e8044a52b0c748a252939ace3ef67de82251b3e3e146cb52919d6a08946d0528f843239aa946c3db00354a2e22d864aa513111c8af5283a5064a1e12e825315214a160a1831aa4ef49dc7615283959a093c54d52818b5e0cba93fc41711e53af675e82191cdd49f673a82171b5149ee4939279863e2a0a93bc2191ce5464e04891929b33089410c8d98a3831a2c0d791c0a4eb2f341dc8bdea4e73ad410c8e6ca4e346a417990b7064d26c62ce89b10929413e2998b71010601a45c38b710d1206d41dc904ea4df096c5ef8bcd17c606d4041926d87721a24827c3ad209e12528d4c19323520912006c00d183d49ae2ce867f035a49a62f387c10d9e0452933c14302720cb2932c92304a22a6a931c8f304a2277a87fc94b04a22c0a85bd0b7032e43fa85bc6790cee19c40d090b7058549865b3925f84b6252a92ecb67049e2c0a92ac1b124a9494e9298979049e24e292ac4170b8203c43449254a1034204491525988aa0f5c1f95255892a1e0c920c6cd0e2a1ef49205249927e238c4a49245a38e01a2921c54d06d549066548111050e179a723c5571f1939167238e44a47b105c2134f9584ca32a2726cf930aae) (ReplayFast.packedGroup 6 0x3a447624c45988a3adc70382871d1d4c26333807522ba042400082f5260f14bc980530584a62a3a8decaa9237a2a9a981c41315c54c060e384b30cf219dc8b48037015601c403c8fb7003645ec1964f95a5fe09445888f9516354bfe4ae896b1f2b03c47ca52fd8b3a19fc36586cf0f621f04827c62b0caa179a77dc9a3040209942ce8efa9cd3413c4a54db7932a094459e4d9d9cd2367410a8db69cd3088410b8e68a5f7266c97cc25116854bde485825114a94bd606981109d230a1c1478e90a5df199c33882e90be94b8e129825f12754afe129825f125549f612f8253126d32b60788687238e472c2ad87078d9e1f0485040758e0e32b47278075144700fc4e44075995a4a0c727808d0002199c511800109b2199c33885f325de32b4727810925060234383800109b219e47fa92e315da105c95f80f315c201d493e52ef995a393c941808d0e0e00043338a2309b2199c33885f317be04247fa928f082e042417c86b0995b1c1c0208043195a44ce479825b141532b600084d90cce19c42f980410e0e199c338928125de096c65692eb04b60104929803b09664bd407780f101e625744c681eb0586103c0649132a5eb096c4cd92bf882e4afa977c7070082199c97592eea5e7114424b52f1830e10e2977c97924a61534940853317be4bb620b926ea5cb0b641668bae8f5b1eb41834e419c820452383c25d25ca393c941808d0a9a000426c86670ce2288c2f98acb007e26fc5678417159e00fc4df8ac509b2146c2998acb253606c438392690efe1d1c29983ad1f2e05f42ee90c880eb06ec03a80ae8e0f06c438352eb88c2125a899cfdf20ea44cc00d52e5a5ca0004333852f213a0cba974c2211bd14b9e06683fa9447288c1c990b8a5cb000426c86670ce2010497285f325854b9612f825d12ee494c2a689710a664b9402188e8a5cb0edc929825f04ba06c420b91c724d2254c3bf81eb0e8e07f416290c902fa0eb293ec52f24f94b8e3338671058a4a3c2fa8ff4a5c3280c57352df81e232a285fc1ab217d4b7629789a2a59b257412d8b9aa1871a448618772a55703c4707c0d31c1d4a762df8406a4d31a3424a525d81e204427b7cc251c15383e0d28f6f022112ae71082151c1d045e25585a480eb12cc03a40018966045c0208000a30f46a40d05173805e45ca03bc0771f6d1c1e3468707092940667db82bf1fb303140d04fbf9fb21caa7dec3b7238d070634891548003045c7de8667038236f400081fd0cde08fc0c4900924a50006111822125b6359c6de8043007612bc26184ad0cf219dc0fd8db109c613dc3c987991f7e1cfc000822d04a2153c929820d041e498c1a6831d027e024c87f85711216034c6ca40018442088c00083631bc9405e20b868924d13e3608282c09baf0a146eb43c3828e0cba0e0c1171f7a12bc2568667078645247c68223042a405c2a7856724c63c441d084c303823c2c39c86ab0ea613f41df84171e1d405e33391490986405c0fd81eb047e3c0478881c11e0e1d0439c80290de61aac0ee92ab09f93e367de83c3095e00ac11182151f1a4a4c7854f8d8ab64a4c78843c3822e0f0c9298fbd042a088c7c69017845a130c80c8ecb1e223e147834f8d8086130c0fd823f1e023c440e08f070e821ce401486f30d56077427e82d50bb2405a1e1d2531f7a045c12f825d008623a410a82230a9a25c42618667078600a45c987410de607747c69193228a42744bb83b71e16406612091869f1b07ec0f58f7b0592254a1e1cf8d0ab63e3a0e0cb931e0d045e08b81c10786071c8b44e139c260a1470a43c387864a0a77cc46f21e10f0e0e08fbd095e15346de8399073e017422a838a8383070408b8fbd042a088c77c83c29ee701bc0ad90188787026425784ad24ba153c2b383a11e160f0c78387530e722e4a77cc11703823ef410a8223095e49742b38f0b0ab63c42534c12f0df62e0a0e0c11702ae3ef408b92831df2070410a8a43015a2b345768691011a19e433b807100ee29a48d490f3216e06840778fb91f6a2b844e4920908264552534c07700e2018433c866d0cee199c0fb8fb700360684514813b15ce29a456041c18a9a0854111825d25362b2c51d868d038206ac04680610cf219b433b807100ee3dcc0ef91a921e642dc0d08ab101de3ed47dc89bf158e104c2e190cb092a2b243c18761080a0f2421e838f23e93dce7858f731dc107062578671031207047858f7315060c3477082c31ee22ac414d82ef1ef94a6e12e929ca4bb199c94d915ca3cb499c21d5019838e199c8ae808d25a6479277cc079022d055e333856482ab05540b781569bbf167434086d70db61ef43e990570c6219549664dd98cf219dc7db9018822f3ef477c8dd88227045c0b881129bb34204727866709b6376496d82231b7a08847b991a924f24b748048ddf0f8a070c92e52dd848219e433b834d0342047412086790cee0d340d080ef058a153456b847d1486248c33689c901a6026c6ca8ac107de08141f8843918ba0e7296dc22304424b666b3855b1bd92f760d3844717121e0c3c086cd20222f7293dc17702a1376672784b1095e0c7493c82231b7a08841089059002a09e46ec82831b2a05a41ce5279a4ee2aaa77cce4f1f7a199c77c83532012068c0e181bd227e0184840854d1c9e12bc93d8aab15ae248c57689c91486))))) (q (q (q (ReplayFast.packedGroup 6 0x105c34484949df742bc0524e918a5615aa747ce8f1222093c48c4e8f84b609445484e0b820a0b0a000c0010ad614ac0004c75922609445474a35953e09444934155834a19fc223841700eb465c63a400182aa00fc03a8667204a0002187c30d04e90006187866700ea05548a48aed0002146c51a852f15e928d633391490386402493c8a2515e61674840854d05ba14cc23b8a3514860c7433f8ab71582170477f4a358b3a19fc8ec8763972a248a0aac1550082000426c86710cce01d40aa915d260e43da0aac155061e27cc03a800109b219b433392630a9a2724977931314664aa48128a1511e628b40da83b90a5e1a2428d8a350b3a280c8ec8a27136611bc6398c7d07921d8c50f4e0784a626e26c7c25f11bd0c3e18780411b1d364e07c84049b1f097c129800109b201d418792ef0cce45240aa88f511c21534989902511ca1704475847d11c6146c47883b71b1e1a1c299859d055a237418e8eff11cd363e29788f6861f01d41878c138cce4092187c30f000214bc03a81c702aa000426c84b1260245a401f80ab1d1e26ea187c15500ea000428d86670a660c3c83e831d064606f4804825f24ee4c3446f8917124e11dc3468a2505ba0ccc30392b7122a16742e090a30c550c3e840854d02aa01d4000825f24ee4c3498788df076e289495b852f124e0ab62ce92d48347068c2ad8e0b0442364a0d1cd8f0442381a0aac075204e3a4403a800109b20ab40aa908125de068c87f810903464ab495e92fb09b212c4257830f127225740788c1325ee0c74191827512d6083477d4c13882e06c428d80d302224bf496e430f8362094458880f10b8214bc80b859d1695068e95f92e324fa3dfc1648417195905561568e91021201d400084d90a9a068c0aa92c9170e49e45a992ef01e24ab4864806882ab068c2a682ad1d2201d400084d9061e266c5fc8bab035a11f40418aed066a03c416492ef183608a454380d300d6043c36486cb0a5e1ab48088c1d025e055433f859d182610fc71f83f307ae3022114c5c1066a14cc18e83231782307413286070cfe08a4654430f8002136433386710be60c3a5cac3b915ad0c3e00080751d220ab42a681a302120d04956830f172a2ec619181bd00192e568e189a11516034c5ee852f183d0c3e0d8830f12ba03c42e0852f134619be2ce9016861f105c28d830f063a0c8c33783b9173e2ffc07892fd239519be20b86890362495424a8b95176249b43c0430f882e06c428d830f07722e7c53c80f101a614bc08792fd17fd0c3e20b868924aa1f1c53241a38a9a0ab474880750002136433792ef03460c3c12f8948861f042412f8945076e49220d1c00109b201d42a6866f25de0ab4748851b061e097c4c1899d12b611f434385c10ae2068a836c2211bed15c6299831d064625a44cf86072416167496b41a3861e3a4400084d900ea19bc977825f133a260c23e82ad12b6199c0d19009058a19e433b85330ce224240d280d3263248e46ef899307ae44ac1fc8191032e00b42b84ddf8b821a1c0978c8712d20c7c4cf84451bbe054277fc60724164b5a187c0750cce068c80482c50002136433792ef055a3a4412f830f23860edc20b8cad12a90c3e33380010a3601d474882ad09b219bc97781a304be06c43469009058a19b4299895112be0c3c18e832312da26945018607132e1c8422e926708720f5c4c7430f855a3a4400084d900ea19bc97786670346097c80482c5036212c433c867720da06440cb830f007615c4622495183621a3420b92551dfe125418e83230f0225444b0926d8f621674303862a8347000426c80750cde4bbc1568e910212068c0de926d04be44bc4c1899d12b611f434393191d22000426c807525de2674156895b0b8206240c3866d0a6619c491c840f1fda0f5c4c98c8712d20c6c1a692b0990f0cd4643531981e22424069851b02224bf4297899ea4db01d40de81890346000426c866f25de0ab474881090a36097c897906d23860edc297841712aa24144c380f101a64bf4088506d8d1a04243388eff121a257c06980f1211648dc20783d7132e110c097906d09253bfe3469255082e23fc3e3c0d31c7519be156810900ea000426c86670ce219bc87b90088cdf000426c86670ce217cc3e342ad9d2201d400084d90cce49b4156908105b607f480481890cde3bfc97d92bd21fe0b5c20b86b09dff4b8c93e8eff1eff094c12f89289dff105c34384d905ae3dfc2ad8eff042a3a6a7bfcf7f1c750ab600084d900ea49b4748854d055a068c0c381bd26261f1c98bd2790cda14cc4918aed15e62b5c521806b0d12105c1dc80d3219612546b68ae70f020db421d9315a02210fc0aa531385b64c460f581fc8f8f01d474892b724ee4c3498783b70f8d49b633386711cef0b7c2fa47c78d1a06f483e80d305ae105c71d42ad8a9a3a4403a800109b214cc80587c7055a248c5768af315ae4c2c041841724d936ae73b82171b550ab63339009058a1f1c805854d256e1a1c985930d082e4c3c1db84950efe1d1c93b82ad188a033471d42ad8cce402433c86770a660aac15691a9034201fc1d6530f84be246a986c25f12414c2e0d881ad12414c268098490a1ef17cc17a4f6f8d122bca748c0411d21387670482151c393a4633393090002136487b4e8f861e071c8b49173184b31142ad8c251ede) (ReplayFast.packedGroup 6 0x11dc2a1854d0a6619c40da809f13fe285419a85c10772020c2478411143e0f6420783ad193a03bc0c887510e9a10fc371866120061094513448f81060ee4344853319024e6204fc1b50d120b1424384770a8615342998417091e4b241dc809f173e0cd42e080f1202e472c2ce86c917fe1c443c686ad063e0a9c1808bb8891f105c16284870a861534299848b24aa39a2245c1b51dfe1dfc3a38b9f074f020c1d64173a4de4e7424385430a9a19b4299867104be1a340b992c3238623d44c2895f249206c4211923707b2103c0c883a7092610fc801899723d2110c4d2832312190e9e3bf87810e361d1c3d883a706da10f44cb8f1d171a25b418f89a4884706c4346917f092a24343c08323063a1ec44d2896d0a422e34900938b132d05ce12f825d24de15340b988e9080b254c7de897082e71a3412f926f172a0b149ce854d0a6619c44a888e311ca23ac1db8405082223b41ec840f01de0644211848f02e606ac24583ad11ba1d2419187b111ee16746b1448f892610fc80188ef23d2110c47b832311b9108e33685330ce21e0c3bf87150e8e32a41d3826304ca0db42ca88e7087a165c2d6831d11de23dc3e888dc880b23942e083350a9a23ac16284770cda14cc4aa88ed080a1d2c3c1878f092a123c0b981ab087e0eac46e836d08460c8c8f288ee92ab153447588e30cda14cc338895522d2165c2ce88f707b20c7c4abc595081e040c13949558f821e1c24a817326992546346825f0a86153420b8bb712a2156c1db8a1912aa251407990a10e0e1ee44828711063a32a4132896492a3105c0d8868d04be121c9248eff24aa1e0c4ab87bd0b7e17ac2ab8950976f105c346825f08ee1534299867107b2103c88c855b076e25544a283350b82428438387b9120a1e34191831d18c62edc4c3511981de105c0d8868d090e4924845895124aa034c28d852111fe44644b0526f972a150c98992c5172a4e7498982c50a86153432791332393150c34481b1082e49bc4bc877322be1cb421f86cd0ec21ef499a898d01e6477c8e492e7022149be20b84870a861534299926e8c9f097412f88e912e20edc99a864f12e52e5617a85431b1e27242a68543058a363c56b9279256e4e7499a8923082e1a247278b95273240945708783148616fc3de83230bce16749cd4d8f8a864adc9ce854d04be4c3c6c783b7266a193c48e539da73e01042a1854d0002199c9ce905103ae0754122818b27464e9480482c527414e969d2880704b622a29d2c25d04be1fe29d1c8d704be20229d0d3a11172201c43d888b26ea20829d0c25f0fe21fec3fa87e7076e49529cfc001273e4cdc828539f80024e7482885431c9e199c0eb81d5048a062c17a9008a73b19c4828900783ae07540ec9006a0fb41f4521539b95ea097c4935399836a0ee424a539785aa457a7dfc4b70976153a095c5e7098e170407883370cfe069438886ad0f1a4754654812b1f7d4e560a89121a242415a70ac22f1c294e4e07885c11fad4e461698068a71f11cc2968a7ea71b4e14835538b887e31ca9c4c26d20d54e1e0fa82bca70b16b489bc66d0cce44da9c1c68301a6111c93d5381820a07d4161537f80f211bc0578cc3026605b401691f0a6fb065c05751378a5a44da9bdc66d0ce209b49b6d36d05854de608282c30b26103a9adc6c900c21ab403f80ae886b19b41eb935b08694dde28d856aa68b0f249a25375877249529b9c67f03564d529b8d35526094dbe0948f9ca6db064418d51198cda199c2389118a6d7023c9b4c079015d4d9e1ee837b08694d960d280d31fad1c1e20b81b101e21a1c92a80d30ab61c1c0885363825e4c8c5c153618da61c6c78e535f805e03b29aec5070a614d6e1bd84e9201d4b9e1e4859725cd4d660ea81d905794d5e28885668fc703cc845855b0fc549ee0d284910f061e04366901124f604429aac4470b3a4ca69948490a6a70b6c8ae535185a249547bf4b798a922de29a7c26d057d4d3606887c088d311a485c4c7387ba31ca9a5c1d703aa07648d4831a880b1ef4202859723914d2633392eaa2ff03c40d882c922fd4d1e1ec840ea68b165c2ca53438b5613029a0c47107f5164e0ec859309814cfe33386710bf54cf621f8630880b170c07c866d0ce21d8438a8404a6770f641fc53398b260fe299bc1d703aa3532327c1b11dfe1e0c3b084170b7e03cc2034405880a40b41e482630b2917b61ec90468bd317b432785e8a66b0f647f0449f838a127a939c2e103f13c3e7879272a5634ac41288b24a667025c0d0532b8b3a1a24995533188b610ea3d6c2650f594cbe54e825112494cb607f912aa657123c994c7830f021ef43d885e70caa415a98fc055041d2b4654f824f15a13c3e111931e9d7b3c3c75e5327968e2d34583925516294c96302812f0c5a4c8e8908150a64303cc8aa531f9e16085475a52efa5de2a6298ec06926322bf298dc607060d4c6616c87cca60f11bc1cf53018f7a1ec4827c59d209d4bf64dc824f137d4bbe1278acaa5bb2a741278acea5af0b5c16c8aa29e1f08541118f0e9f7f180c281c1e30a0536f633f91b90b3a3efa6cccdbd1b314ac64bb92a9849e24da93bc8e1049e23a222fc45f22093f5e7eb85e6a4db0c3410651978b82482a8b4c2c505b6179c2e088e4a1ef2c3c1328b18a147034c967502585ae1a2420b87c69dff)) (q (ReplayFast.packedGroup 6 0x6f480482c501e208a23e3c66712ca15944b293370846027c2a180010cda19c45438b8720a2271418f8bc1025a1f1c60491ff266a0f644ab47c78cce457416287c6938b027c4b2854308462e1c54380d3034a000499b90510cce45741628c1d0cfe167471f8c0913674cd4247496592ca108c04f90270a862e1a4b2c423013e259498989b316aa271250cc223044236524e2c2d70a8615345438bf913362eac069847d01e2026c18f8bc093672594211809f204e00042a1935d26260b5c2a686670ce22a1c4678bf9183a266c5d59051034a034c23e867f0b3a03c471f809b18122f041ec840f032206240819009136641141028f9e936719b4338859507f20c349688d9892cb108c04f85430f8b409c576445787ba47d2211c66708ae45743e2848f0a96199c9a984228f8b199c22b915d091e199c22b809f0aca199c9a9915d058a4cdc0008aa9148241443e2831f157e04b499a8adf0f8f03cc20a8e0f00c240ca3e2ca41034a2aa4069868715e2167471f933515bd115e12f809f0cda115c3e288030e96072c9a584630659115e22b931304be027c2a686670f8e427419186871306256c4a4899f08fa170429085708f8f150c22b9313225e027c2a690270d0e097c29986711306256c4a4890908fa069406987c724720f6420781911bbe264c4aac45520051f1e07885c102224e4c364859d0e22267c153831f04ca25a23e2c00120a11d2e333909c88af027c609930c84e306ac09692691fe20c120fbc45707ba467c2ca41738082272204fc09f0a861d2c3e3874b02e6027c9ce85430cda19dc3338041006e4a3c17c87c503ee353404684bf0a8e19e433686770ce225544b280ad00e22a0c00d8271238a16b42ca4965811a12fc3368671015e25440dd8325061a1914102859507c2006a4aac54300024d7488989508f8b12fc3388fb300e202340578d9d047e1f124a8d1d323a11d2e333809f038e4574046939d097e152c2a686790cda19dc338874b063e010401b903300e2462c879801b203e28a48e28c5d0b2a1f46323864507291d2e333915d038e023425f85470a96010401b82f50e964b4c6a690b7150640ca3a5c4bf23524a5c11f8dd9003644d41964173813e05cc3a5804113951d2e3a58173013e150c3e3c0411fe91d2e0b9809f0a9a1d2c1db804115b11d2e333809f22ba05cc9ce874b091d1d3611182151c3d1d2e333915d058a01a434693530e960c8c52280d31c76104c99a8ae28e9706c43368af70a42280c57483dd24ce1d2622a84388abb14843468b8925aa1e142ee855c82e7027c0b9874b04ba1d220b9c09f0a9a09740b9874b00821d3222cc45918e510163c087b10f061ef4202474d958a3ef4558474b82e6027c333915d091f010417a417384ba027c9ce8173091e1d2602089be891f1534336866726a645744e089bb058a0edc3a489cd091e104499a89c28e93199c0e3854d26a627041db89bb22ba023418f903300e245cc2d690f305563112247d3732656269c21f844118e627120b9c09f008205cc20b868d04ba027c9ce84bf090e153494d8aa305ae123c330ca3b0c9f06ec9bf448f8362034c84580f3266a2b1a0b9c09f0a96199c9a9817308473dcc81941738cce027c8ae82c526a64e74243854d02e62a941db9335237905ce333809f22ba0b140e39353082e02349ce84bf0a9a19e40b9831f0846156c1db9033147a2af401b807114563edc00d8a2915a5108e333915d058a4d4c20b868d0f8e43240799335147d05ce333915d058a00049a985430a9a4d74196826d02e60edc2ac8f75239a28f456d828502a905ce20b81b10d1a3bfc3c187810f7a1ec40b98a47080b14848274173882e1a343e3409f890e150c2a68667013e05cc202928115e6470c8049313037a2a2c4d0806b14662ebc07881b5250211dc897806901a6428c04d874a880b05cc04f939d0a86153433686670a6619c43448405084623cc4ff8a1504b617045059009030e06240de89b300d6123c9cc8d6d084e1e0c1b68a270ec210f41e483e31b26287a247c411268e287a211c40502e6150c21192cd0cc225e493082d1082e06c434484250e5a1dca211c417036210143448173013e4e742a18667201206f4211890b1296122e4ae82d101a6123c9c944238cce40240de8187082e06c434484870a8615343368533225e108c8e392c90772028453c842726aa2fcc3278bfe88472e7c1dc848a880b05cc04f939d0a861014479825b13924c4c5054405890e150c0d8840524c20b5c8e444058a86153433390092626061c0de931682e7027c9ce84870a86153433686670ce2097c0b992c3256e470c8049313031223d44af848700d2108c9a3923682e7097c12e809f273a153433686670a6605cc20288e911ca23ac80483b7030e06f446e88e30b821a3423b82ad11ee0c7c4738c8711de193e1ee8457087110160b9825f04ba153420281730a8644bc0b98951273905ce9ce854d0c9e4c4c6c7409f890e11dc2a1854d058a49bc0b9809f2502470c4d08baf146603c403487491516034c04d8bdd0e972f1418f8c1e8e930d045d8409fa4de027c1794661890e150c2a6853304b64bb4505409f82e649bc1628543013e23cc4ae894b0362105c2e080f1202e123e4ae80f10b3a268c191831f12164bfc0699226884b03c42e09240813f1a240b9926f273a) (q (ReplayFast.packedGroup 6 0x62415f4707882e1a240d880d326aa49ec405843f088641ac4cc92672005108e20b86890362268c87f82d726a909c6006842302e62d0c13880010a7e14f44328a26884709c4191800d084605cc52a80010a7e14f44168a26884709c40b9800d0e0e108c16b82d115f1108e4b2853f0a7a00340b982710e0e000418f842310ae289e9c284c08847105c9c2906b10b62164096826508452596006817304e21c1c20b81b116064ab458880d301e204443648711063e32a41328b1a8e0f0004333870726a62a6c9c2883f20d524e66fe82191c191c1e383832300020c7c2ae852d226e36642d68cb500fa005c8354707882e199c840893916060b6c03590252012109c1dc81871b6e331c597427184e2199c8ae8707091d1f8e2e080f1202d1c1e006817304e21c1c3f180010cce4d4c0e3867112ca27169bf81d503b20b0c03c937c92cb14fc29e882d065a255e26091ad03ea4dea3f1c00114aa4d7418e855d0f8f01e46cc47078cce09c48ae8173001a1c1c247853f034a051c333915d058a00043389353065a1f1c4328b47160241ac33f80d30b3a09b471f938116691f1e0a3832d00021a2420b87c710d62c1c83580d324f610fc221845716811f1e20b9373151d1c1e1628b431696105c9c18b0284e305cc0068271058a0b5c1688667201206f40c4800121fe2be433893590f8d09c60b9800d000219b429982710e0e255c2a087e310ca2d1c5298b2d161e41ac33f831d08fa170422c8b191602321c59d47e38a8225943f1893c92cb105c34481b10cda25943f6892911f624ac8358425063a116438f892d1e3a24d24b2c4170d1211dc2a0853312ca0c744e285c10cde2bfc57d939924161dfa337c0f10b8206c433749c58a8219b442c8b0b15f241ac1dc84592656110458649659496293c9ba8a4892af2d0c52a8b4b162211dc0d88689082e0c7419a85c11636181c87f874b884a1e3a383c27100021d2c3834931888e4c246ac474b834a051c33c86770cce19c43a5893710ca2d1c5878b0100d641ac33f859d01e2034c54c8e3f166a0f6420781910312065c081803b20123f0c08783f5262a1b2a3a5c4170e9624f49b989288e9715043a587e396660ee4993474b882e1a242a081a50a664dcc2238aff0772020c64e42718cce1d2c13887e3037a402416d8a990362105c00086670fc606f418e900905b631d454f866d0b3a24c43f6892d20d6181c22c88cb088224d2498c5410cda20fc549906b077211649958441152d1f8e00086670ce220b451c906b05b640240c4934f06591d2e00081a50e0e1d2c4328b47160241ac33f859d01a638fc99a8b348e97069420b81470002199c338874b05b640249ac81890f8f0cb49c482be8e971a2463a9355153d1c1e5a18b4b082e4dcc87f427194aa42040de82db201105ce006817304e242d400687070aa23e1c006870704a609743a58a4d02e606ec12e825310ba4dfa3a5c25d04a600343838b29164a2bf412e82530d0e105c0d8855101a649ec21f8443164610d43f18b208e0f00340b982530e0e09c40068173216a00340b980410cce0034129817304e20c8c343915d058a154454c9305147206c420b80d324f610fc2218a97086a1f8c54a4271801a05cc12982710e0f010454e4271801a199c0b9856504e11576288820c84e300340b982710aa21016020928284e305cc1298271082e010454c42718cce05cc8ae82c50d0e094c1388a99168e4d4c5878b010b8203c42ce85e70f721c4415390f7063a4d9452942718cce05cc8ae827126a60b141298405195a2be2202c66702e645741389353058a071c1298405162a21ac383937f14b110160d88667038e4574162868704a614849c1859d080a3bfc248855b076e10fc22085e90f761ec431586070aba0c749b58b168abb293c19690e914a109c633381c722ba094c41f8a9f04e24dfc51c427183620b14343937082e74b8c2a8925302e6409c93e41738e96097c129855124a605cc19188fb082e1fb433382710ab60edc498831f125a3dfc51590cf126909c612f82530aa2494c0b9832311f6105c0d890810cce19c49a89269257e1e0c16d870f2012062418f82bf125a3dfc13180d304e208541484173882e06c412f8253127a05cc2ae874b85ae3dfa2aec68704be094c336855d11f60d7c49a8f7f08821014248455d8d0e4d547bf417384a6097c49e855124a6199c299893102e60edc162855d201206f447d417384a6097c49e841703621a1c49883b724d210147bf409f82e623ca04dcbdf04b6266a006d3490136003404f854317be096c4cd804115d9026e04d87c7216a1f1c12e800d013e1d2a3e3c25f04ba003404f82298cce4bac4bb409b84ba003404f8667013608a4234874b80822b2a114c00d04ba097c04d809f0e9625da04dc32f001b199c04d800d013e159402089c68137150c04d800d013e409c516409b801a027c12f902711e100361a0809f0a86199c11487c71836072c04d832308d2003204dc543013e08a43e38c1b06a6072c2a68bfd08fa2a2c04d8543013e055c60d409b858a0d044d092b726262ebc034800d01e2034c18f809b17891f1e33387c70aca027c1148aef00821f1e12f8229013e409c4ce442381a603c40d2811125561b2c110870d052108a604f84230f8e1d2c2a1854d17f211f41148bab26262bb2114c667170e) (ReplayFast.packedGroup 6 0x41ac1199349126d08ce16c84172512457c47d844108b224d2115c66704b608ac9758b24845707dc12d8b2b0cfe494c2a08b1f035a105c9cc87830f021e2c3de87b10e664c7416b9377209d052e006814b1ec6494a0fbc1f71276096c59441f784a2093c4bd414b82e6003408b92bd0296078e00088692719052e000811704a220240068173271a4af208bcb55022d04ae9a48117819e045c095800102960104420938c8297003406781170cce45740958271091e0c7c2ae8667064600049a9814b10564e320a5c0d3029608049c28cb520d600640768dfd0a5a088c70f414b908a4e3208bc12b0a82033c1388251001a045c4c1847d01122524191825112120694490833705ae034c18f855d12d20804096814b05b6256c0788265030a1c8c182414b9c3644fc6ce41178256150406783230c4609c4128800d0a6611dc0d88689082e052c0f1831f11fa4ae43f787f3128a250449f8201025a03c408b41e38a820c8c12886670a6619c418f81e32012062415f82c1128a23f44a0826303be0224100812d0476235418241e385b631d20a5c12b019e0c8c13882510002078c0a587e92719052e16b825102961fd49c641e384a2000433c866d0cee199c33881e305b640240c482bf058215f42c4913683c714fc29e87eb144d04ae067832304e209440b9800d0002199c095915d058a0c7c0f18aed150e2e1c5e09353040204b45d5826525be477418241e3863e199c8ae82c50646188c19b866d0a6619c423b81b10d12105c1158a6110fa2aac43d887916b64d4c100812d16a61704078811716e22de42d681e303ee2e020f1c4772132303208bc5c1066e022467f87010f821e4411d90a10bce182430581e3098e045a115c31f0cce457419183370846123a0a5c1b10d12105c2128783092210fc37c80f10b8211dc19b80d30ae204442cb86c914fe1c4428d91d525be08bc11982850dbe052c1154423882e1a240d884770cce457416281c726a6290c56080d3025a49ec21f844315ce10d457080f302224d6c707412ba5f6105c34483231216069484086670ce243fc16b80d324f610fc221848b132a0b6c804818703120c7c7e78fdf057d033e095800d04e2033c211866722ba115c24746038c0a111409793948ae3034c0d285e71fae1f043dd81770db61c340a78221052d115e333915d058a071c29f80010ce24d4c427906b26fe2bc433f8aa90b3a0cb4520826d034a034c71f938115bd108e12889210a82260c23e8001100641ac4cf867f0a6619c44a482d70b3a0f444ad85c1084615c418e822312d20994905870b0525108e07889490b3a0b5c33f8909034a034c71f898b07b2103c081856b0a3600ec08780ed0d960fd43d8933c87a3199c16d896508ad04ae067817315da05cc006804125f5033e067827102e60034333812b0a7a150429f83d122ba123c006817304e2033c095853d0a8214fc1e88423065a071c33889c4884700340b9812b0a7a150429f83d10cce45740008423091d140e2ce86892651108e333831d038e14fc29e93531056255a1e8c68908ee0944000866d0cce14cc1e88457058a108c16d8503121e202c4a7896f12c213042e08c8708b22662281c689036211dc12883370a0623f44a0893f128a1fc430385c101e202242608791030a116409889468a07105c34481b108ee094419b859d0a064ca420b8689036211dc21f84410e961704212878f0c0e1fdc30189668e971fd44ac860398e61302281c90111fe181c2e0874a8847105c0d88251146a31d42ce842288af40240de832c884723e43f589170982181c22c88cb0882247a1e8c4170d1206c423b8251066e14cc18e87e9121e23f447c890509820b5c044896511fe170407884250f061e3c36f84910c0a04a421f9003120d04ae34484770cce04ac1e8831d0aba00049ae87c687a3457416281b1151a2984521859d26a61f8c532412b84a20cdc333853321fe242c4d1908105ae06f418e900912d60b6c3038f9521122572067c147082e1a24138833702e6003400086670256071c8ae82c5065a033c29e854107a2108c17a850308ae2dd45ab808901e2180c5c2870782862552301c443025e3e7222bc66d0d12105c0a3832d08ae06c422384910f061e0436687150f62166c3019297027600d2301c417036219b4383860306351c1e33c8677041e022c0d080ef0229180e1318fed25be2d44300c45523e9166e2238689084e08945c145038cda15048358457866e075c0ec886d110221cc22380f101124dbc18d44238a7e0b1420b8689036219b433882db155e2104223906b092209b43c193810ec21ef455389e9268a477a1e8c1470cce0cb48ae82c5082e1a240d880d326aa49ec21f844300822154575845720d5033e0a38667065a0bec8ae82c5082e1a240d88477066e14cc1e8887d10f22e3c555844726a6124493d8b530f061dfc06785c101e21c543de878d0bce475465486010c06166c28143d1828e199c196915d058a105c34481b10cda034c9aa927b15ea10fc1e89353183240140a191f5225244c2095c14704a205cc00680010ce2108c09582c505ae4ae49ac8c75065a2594835412b8a82105c34481b108ee094400085330e0e253c63a87f1128a1fbc3f9844720d6022424885730f061dfc3de871b23c625044b2893f0b8204ac85049658cce19c416d826d2012)))) (q (q (ReplayFast.packedGroup 6 0x1e3e3c787908f7b1f1c12c825517a91e3e3c782610f791f1e5908261166d1e463c8899a8f8325cc12b898c8f1f2f7c12a8b428d671e3c3598be304aa2d22359cfa10d651e3e3c789a08f771eec92888e904ae23823dec25916491eee50588f304aa277a3d6c9dd145a0964478474388aa1d0a3c8c93704ae25da3c7cfa112f51d862098b388e97105c20a8b348e43042461c470f817e0fca383cfdf083a0fd237cc0ed07f91b8617981fc8dbf19e433b80c11fb11b2e0e490de8c9f0afc0fd82c28c1706c480b454f897212f42a746098d160d1a2cdd2cb0c12166c5164609882e1054604459b8822287a2bec4e906d515c62c48276891f1a243458bde891727fc1678a0a88af4b9491244239c9a156c2ac8f9a82af1a3493d414b9fbe0fd201ac58902ad00363338001001a00d40a584570a86152c2a38e4f0386402416e811d0246178c1d582450122122c015914502d6108c26083f507c241d2245c543000236649ae864921f111a633c867708b3013c02681a088af00d40a5800d08ae0004840867108b217b483544599a6a20fa22bc0350296420421ac53f0a820daa211c85104be1faa1d5c6790cee08fc120918682e719e433b855d263e3fca0a5c03f001904ae132902c806b010c006c00d006a04ac1d58e07139104ae01a814b001a0004333853f0a7a0eac97e81c722ba04ac0fa91ad05ea2034835937b2212453c196412b806a0eac4e3814b006a00341d592fd038e14f48d6853f03ea272c333915d058a000433882f526f205cc7b1812a82e7071c338831d00f2108c23780af0266065c13c82c282570004196937b181610444d389bb26e6273201ac3ab001a00d4941817302562bca1e8c41726e500d60a5803507a206ec1d5885326fd10961fa83fd0b0e16da211c1bb097e4dfa1e8c03502960034000866707564b74429915d20d60b1417a9385148a01a4069885320d614fc333867115ee15941968aef04da111c004938115c50eae020814a84e30fcc05f80ec82af164c1fc40cf803244d48354035829600d4067815700020104660938c822f0b5c55140cf822e00d60ab824f0296033c0958035115a193c5394035829600040ab824f019e04ac01a814b025619b40dd8079198602bc0458cbb175100d63368667147620cc835856514da296c20b81b110660b5c281843f088200d4535422b83260c6a067c14b0cce159406783c2806b400c802803483c7075c0ec88a3250a223a0abc14b03c600340b9815714aa2d24333846904e210120abc1e302e600340ab8b4b034a219c5a4814b0cda42d4236827116862c9c9418689082e0b641a3915f0e5a110c3b08b3d200a08ac7e78035827a00d2115c3c907ae477c59b41578456055c0a5422b82e600340f18b4904e22d0c593841705b24a220f1c00d0756078c1d5814b045600340008b4d10d2071c1e8937f14ad0f46434906b0cce45748138b45088e0b1403480d3001226cc59c43ab825608ae7b1814b001a08ac02092dc846706249be422b8456052c0068001052e08cc8354297808220fa119c4bf0c9e010451c422b82960034333822b0aca06945928b4705b24c6439687290e1e1c6c000886520d6069458080d30b3a180c14b8b3b042a1c1c5b48b188457052c006822b00822b42115c4170d1206940a38001088e12443c0878b0f621ccc2cd93191646217483587070655052e000814b0456094412987e711e641ac9c2822b0296094412988f300021f9c83588df11ea003411488f707562374119910711e10eae47b867f0a8223ac23e83370a660c7447388e307a2181c10088e50b821eb2119c14b0456094447a867f04a623cc2a088eb08fa00043f3906b11be0cdc00682290a6619c40d5823311ce259447188e525724dcc2e0841111da1c1c1ec840f11de03bc0978605177d08ce22391e308461c8c11286db217d08ae006814b04522784470825f13be08ac88389dc8457000440788e104be277c83589b904524e142a089d70d1211f4407906b0a66278c11589a9037a0c7466f89d3139e0f44162860713a21c842e089d9190e318c4ed422b8a82275c1dc8083101e41ac336853300d62e243bf87810e8e40441d58a211ab20db44ed812907ba10f2114d27704a2096c4ea414b801a052c11490270002052c0068229025608ac128880902e64af483589a50a8226149978533174a26743418233121a06f418e8cdf12da01a41e882c50c0e08044af872101e209944c7830718c61c8c4cb813119fd08ce0a5800d045204ac1158251134a05cc95e8251133a111c0008683174a20248358541130a022423e8337265e08cc2b5851b084625b44b2870712be2f0c078812f17061ec43704423a3c608ee7d7920084670004128899d174a20248358b890efe1c6c8f1896d0e0e01a44cb90a3044a280a115c00d02e6052c114812b257a4cbc49d9107035a00342a0800110d241ac5a68b310a662d141dc86830456295c0de831d19be2c7403483d1058a181c5898721167215ac631851b14062cfa115c54116620ee40d6806b214601a2114c1f70456094412782290002094412787f924a641ac4be81b1082e08cc481866d00021fe4929906b08b225d43028441119616744a14233882e06c433f824f04a2111c248877f0f021c6c3d891e30b36258c38389748457494c0fb80010cda08ac49787ed127a) (ReplayFast.packedGroup 6 0x35542248d76808f2d1c263847d08f211dc1bc839307220ff4017804b1a8a357c6b8835b16e21cdc39e809903ce1dec1b9844b008e0dc2025c4c708fa11dc22484191a7a35243b3876b03ce1d543bc804b07821bc466a8099028e3f321bccb47098e0de46a28c4916e2028467e4379968e131c2248419187e0de43b5450588fa11ec23b8bed15b62fa21e2c50b09810de63aa8cef08fa11dc2ad80a10789012e23e8479009614141bc47a988fa11e423d847718020d945f8476d8d362c22378c47908ee112a2afc55b1a19106623d84770de101960328d4f00ca0efe5a3847d08f611dc6a285db08321dac3aa83bf0ab633ba032cb470abe01923a9cb6908fa11dc5a6455f8986112464a8b1d0ab633f2224c47b08ee176c1ad876908310f3e147916280cb2d1c261806508fa11dc1ad87390ea60efc2ac8d0680cb326c5a48b1d19362e4c39b87410d8e079c0328c71098600a41e78d6b07da35e46b98b930e7a1dec3b6847908f611dc20c8449030716748b140658cbe11f423c81750306194c12f855f0f521af405187dd043601943d38cdd06e6348c18690591ac10f3e1b190a708f211ec2bb83ce96e311f423b83c116d31cec1ad4b5b815a30525abc05300352d4602680530ded2d1e5a38d5a969b15541df4b4b817e006a5a4c47d08ee2e4c39d83c0968f344c652847d08ee2e4c58e87390ea6097c1e04b1d88fa11dc58e4407a4d246342034b41888e338a59fc68d09252cf61de83bb16dd2cee0db90c28b1b45e4006858c96730cf42e5867a855316e433882a903be092a59bc25b15492cd62a180d6966747ec24c4b31838a1262596c24f15452cae6d58221042a36fa593c3db20e92c9618a8f5a963f150c7e88b1f048d2c8e2c682749643163c2c5867a963f02441084b1d97260efc39dc7550e752c662c285830cf5019e0d38066962f185c9b34b158c2a0c6a589c0e301d641d2587c5c70b8a1302586c5370776158a583c1b3160d2c2e1729114961317242f94b07a1b202a2581c0f3082a4a7257fc69f22b91256346849495f71a4c3254495836a0ef424a4af9a4e2399a575c5a914612b7e0b6806104252b6e34e84969223244454d892304aa2b32569c50b07151f06276867a8f7b1f043de491195a6098412b891095a72a4412c8918826b039406f833f20ea068409a90bc957f481400d4abd959e24941308af2955f07541264aa7836626c23cec3fd0f3a0fd2552c1b306912a7e54f8b6704be250a54fc25d24bd2a5e25684b50a612a4e1dd9206951b069c0358a688e4b1424298417182e205bc39248e78e5a1ca438a871b11ce0a9a543c66d0cc615a253cc1051fc228fc94c4a738b6228c2536c2c3057a29ae07e82f894cb34ac8ba874f0e01042e085800294c3071406ec69d1f8d035e34d856e800b037400280d6847f08fc4ba4a599b9a086c7774a578992342215bc0c1056d29560db90d494a7094c85849d79b32275a4e8c51113a1260e26b898290fb06b443e4a518b9a4d1a247c687091d293e16892de949b14ec8a84a4b8a223d92524c69d0ac9117e309845e8bdb17342f64a418baa3e3251fc4f103e928f630d8ccc946b11e48c84a2b89d21302514cf2f1b86089c73d4a278d121242509cf2d188639ea4fec9290bbe17847af48c593fa231441149fd93fa207c20a88c093fb105c2088c0a93af3eac4d98ef10436373a4e2c9c513ae37b410d8eb493f704740d049ed95de2b7c20a89c693d30454859834293c7064421c49db88921de439d49a989a6009c4d449d7938a3c2a497c92f17c1258e4b18aca937327244df82571371270e4eb89cb0822270a4ebc41726051eae3d5893293a7104c57049d189d63f8a4e2c9c5043a44724e2cda1043e39b24d9cfab043a3bc24d8d0e30f571eac495437580960dd20a6cd9b1bfe053474249a9a1760d8a4d3c4d31d89265e41088c30826233a4c7c80d1096104c427498b843a3b8a4c2c4d51ec1260e26784c91d8525ee26584d109ae3e3a4bac4eb03e925ce0148fda92db40c426a84d71e7d25a610e8e1692cf3bac10e8f5492cb3d2410e8ee892c72bb412b8a9892bf0b3c4fd46df83b21b7a4adc02720f1256694882231bda088494849579cfe089c6e349559d0e3bbc10e8f5c928f3b9c10e8e7c92831c6c88d493f85a22e5a2f4c68b0bd20d2a49dc1b7035e207a47dc9ed11f60b644fe4937825e110c50949359b923a0c10d8eea92671a3c1a5492f97a61054504492b8d1e158a494cf291ea617747ab491f836e245e3488495200246aa482c68f0abe1eac871407780e201da481c0c907f12406302812f088a10aa47fd3230c5d23ee4f68bac91f313643ad48ef8d1226c23f1c6890822419c4f447258fc632a2199c3330b820b2c13287d70e321c94475cca911cf05dc18445e98dce17a2472c6e72465235616b84150b7e03cc93548cb8cfe105c80e43d185ae0f423f1cc270e2508ee11d8b688f8f1f8c3e3479b8d8e1e6a43ec1af034a240a3f9c1b709291f8e3f982610fc51b7e36f801a90f321e443e897b05ae23a243ec2d305aa23d243cc06912860b6447147f38fe62e6a3e3c9530f8e2572436c86d24620b64168895290db25ec47a82cd12bd1fce12c8b088fdf1a0c64e47e384aa2c423e3c25712551ef63de89288f8332c4130825915f91ef64a5825712851e463de87c11265)) (q (ReplayFast.packedGroup 6 0x1dc603e89c4885706ac2218b3f0ee210aa453c7dd008600fc48947dd91c601044dd47c9a08616da3d4c2130f370cec19c8cb28ef31cc43a783bb0a6e020c8b3808307761cc439786bd0f4a029c86e8b0c8ed7097c47a4767890645da3aac08d0ea706ec9b4460187ae18023a4c261077626c238fc1050baa3fac16181eb05f11036206836a8e17115c51946fb805a2d2a378c01504f209cc7ef84b71fc23f2c1b546e3866a03c437146e78d0a04bc2228c5a8dc3020c54946c185f20b0232ac6550611197e1288081014d19661438e8a8ca71a8c8ae462b85be172c2fd45e58d1a12541de8d848b0b069c88f4581872e2b4c1cf456992821ca22a9c52118d1141626489a689ff075c55744759fc240e221dc69b05c617ea20cc33d02023f641c0c5cb057d0dce8358568852733b41498d5306e648741128c3c86e70a4c6a98ced0432334a152c015001e03b2149cced198a334c10a8c8c84d306bc0d988f081b7036c64c41c580c20e7a06dc0db0006359481484dd096e352c26b802914ce392439c85d90d5613dc2aa90411af9036e06d8cdb042a340a06dc1c501b631320e2c0511a960714690830d06ee0dca0e2c2a51afe07141498373051e09a41bb42a59afe000c0188c4d054a0dce6be82231a050a9602889eb06ee0c346a58d651a4200a414284751a05071605a80b303890a4e2bc8577038b348469d8d6882ff1a1416a87cd0e5a4c0439540758d0601d20b8c9c91486034c55540f585960994303867f0b3a071438587c9052618ac07a871f043a0c1a07ac59d0c0e19fc13282cb038a1f24315851b0c5a10fc2e087b90bca131438582950526009406688e702e21f3414c85d90e2a0a945278ca9205a138c077817f01ea0ccc299855309fe0e041b98419087614141678a2c8a0b0b9c7fd443b839e00945048bdf114e2f4c8fc8665208e44ac1e48bd90b02111437486c101a910660ef87d916621b821b9c3730fb20bc482f89be8703111c06a879b09ed0dce5768acb059f1a8c2b44171859609940b841c58e221c6c475417b831240220bac5b32685054619f854b0cf504f6835856e808f04f40bd846108fa0b3c23c813d204e2f2402385970cb205d432984991662125c0e48a110d3a1a8434b898117ea2fcc5fb826105b205441a5417b827a011c1b984b309b205ec0c381c50832125c32f866308760e041f2865d073d1066228813c82f705ec09e4373827a0dcc0bd81c506d20e0609e86f1204e0b3c02385970cb211f40ba865308f62f1c5f78a0f089e125c28286a105b210645f5415182a227d21b9c13d008e0dcc2c28587089e4bc424c4373827a0b3c23e847b0dce0dcc1eb88ae86e704f40bd818706e6130422783808de31a5c22984968dcf05ec0c3844f0cbf10e4331849682f7113c24c413d88f611dc23e82cf17d211e45f883d7116a05ec0a0813d003600b4224417b88f611dc23e82cf17d211e45f883d702f622d41b483730e9119760158b568abf1a7c2fd444988aa0fd20bdc04709b205ec6c08d551942157c58e417b82f60b3c02384d908fa11dc2b58bf8870f1bec31642cf859e0e1c22a8a84883305444fa8608859f0e1c37882cf0dce1a941b28449078b118459842cf88f211ec23b865f0de211ec1c386a108f20d9460186a517a2054402382cf09b20f12167c47b08f222fc1c382cf0cce118420c83bf1665054602385970cba05d432985550ab20542378c38706ca11e423d847718021a74602443d88c2440a167c3870de21a9434b869d087a011c2c486650b2e196423c81750ca611ec1b28c0717a230143a98b31087e1d5416282cf227a2e8a3aac62d16ba18223a9c47b08f230145e88a1b089211ec23c8c0702ea05fc2b08b7714fa46e406991250e591bc621e86e788f211ec23b865f86ca300221ec0470b0e0e1c333866306f610f230dcb5d069110f621e86f6870f0d9430d92eb08ee11ec46084791802011c1b38b1706f60e5426c8b7915020dcc26083870875186e975847b08ee11e422a8c00889311e423d8bd105b2286a1e2c55f1b010a8e1bd839482f715642aa8d0682a30d2c37385e480cb13641e2404788920194979804700ca1124332844f2256062424c404780ca112423e847b008e054434e8b7317d9054603292f30891011e03290270892011c5a3865f08fa05ec0ba865308f60a8c5e3844f228e2cc424b853509322fbc50786a114ea072416c8beb12fe0d1c1308731120a1b6c314815107bb03341fe42a380ca2dcc224406580ca186c22440658de21124032847b08ee0d941b388c106e60f745bc84c1070e1bdc0c982a28de311f423b847b17d24964224461b88aa0fca21ec193076210f230bc69d25d515b623083f2889311e423d87a9089215b48a38c068adb1ea4813847b08f211245e88047168e197c0ba92eb0d42300c2b6843f0c52126448281c904c226222b6c47b089211e43d492eb0d42300c8138bd108c212640e4898904c23402224c7a906ca11f423c8449228e2fda224c47d168e011c3d4836508f23e640e28a11039226042b08a77204e2f2432f817b02ea1184975869d0d420ff45fa8bf3019a0b641308609120a1cc43148a7a883311f423c847b06d20d9c5f343bf86fa13021bcc14322990dce30b861b09810dc62a086f680971a542b64047968e011c1df84c70ea5011e5a38047098e) (q (ReplayFast.packedGroup 6 0x7f427885f918be05d40ef810b07a2010c02081cd00764cfc825856b003610640cb898300c22f7483b902106fa48b43dd8bc90f1e1ef41ca8b3908462fd416984550cfa2f6c8658a6e93070e7c1cc83eb06fa286c83b44198076317c00d81df0216010499f8419245a092428b914507310e26049838892f725ec4c18eab098a3aa2584c5a90b5e13024d0c10524590f465f58c5f03fa13c481483d10bf2475c34f818b0c5617ec91686710b920ed4124876b8a2e05d22acc5590ab6391a1e8cbeb03fa010c5f4856b07a247342118f7b0ed617842ac825304be44bc0f592bb161115667c585591f1d1dae3b5855fa27e4b6a1e8cbeb00862fa4813856b07a2157c95e931314e24ab48e18e9704463df22afcbeb03fa13c48148c5f0076010c5f49027067215ac2af8b2f17fa06f45fa859b12a244fc0b583f508162d0a2afc56b0abe2e145fa43d197d6010c5f490270ad60c7418f8bf31342268c4a588f313360f444854bf397d6010c5f490270ad62cbc51980691516306c60f92bd035a034c03592cf2626470c5f983650b352cbe00681fd008615ac5fe8951228a01440268053193e2cbc7874bfda55a07ac87f825105ae277a5fbcebb0bba3afa5facf8304463a625f9c00d17d607f40218be90ad648b49568a7b17e3327c8a24beb97d22fac2ab8011002a006402281c31f6a426a5f5d03917d62fbe34f862a97d740e45f490270ad62fac33285d52012070c022802b17da2fba5f5c4f1205240e45f4833917d640240c481c3057e0114008802b1b3208fc1868c2097d713c48148a3f17d20ce434c8beb001e024402281c3134e4a5c0d04bef8b364ad453d4beb8ad62fa45f5803900562fb44e492b312a12fb60168039239a108c7bd8e45051204344dd4beb89e240a481c8a3f03aa011400d8fb703863f4c0934be9a04e0ce401b8041038e457433286670cd21a6434f8be903aa28fc81c808d2066435c64f901917852fa60208037007e02642b58557002a00648a98183239a108c7bd851f0206103c05f8e45051204344534183808209ec5798aed15ea2adc20b81b10b8203c416890171d32060c7bc4be795da15941ed8665081d2e565c2825b17292f8e0818bdd87b6286a5e8c9f3058e282a5e4c78f0f76104c3c84bc58b96454a5a9c1b9026a049a3b5c4231c8a3dec086876a968711649464a2384963f2433890470af910be1b28fe1073e0e6421792c093db47145e180ae93870f6c7f041e183c204523c9cae1152a095c563475787b60fe228fc9c313d90f1e5a989ff05a62e6a13dc0411445074613d81d1078e089475543c786b6089439c8e610d563dda13dcea1179239620e8c557002a15ac13d835b1d563a9472b8d9f03a2138c27b87990eae0864735851f1d4e12241e387930f2f145c1ca47938132096c8a28a830a6a0c745ef451f89ee1e5c3cf87931d4a2d0c05f83f11d463ab41ac85770bb61ba428f859e968700445e28e0484f709ec00a80110e721aac27b84fd13d6138c2ec8e611b2e086472887b71af637ec5a18bc582d63f3401f804102e12d0e72d8e5d09320fd42448aed07b6010c2cd455796862f1426485570ab62f44111822506b61ce4355821909ee138c6cb8bc31ca12f465a185570ab62f142648bd11cc2138c27b87990e7e34246d48bc31cea08bc7c24bd19686155c2ad8bc509922e4c39c86ab0442085427b84e31b622f0c765455796862f1426485571d6a3b842718bd109ee08845ee92d897a31e6439f8bd117bb2f0c78745578992155c1118e5909c613dc3cc873f043239b45e18d091b412f6627685c906d52f4e5e192c697a313246848dec9793138c92b4bc5978a2f247838bc31bca08847554bc9978a08547554bc5844608948ed8bc31b3d2d0e6b38bc500562f2400d81d716852f260288b43844608547884b2f84a22d0c1dc8bc70dee2cba5e3d33f00192cfe59f8f928abf23cc4a582c905ae0b4c4ae89a112f2172c2af4bc59d8608646b38e73178700ac02881d700352ee61b584b507152ede23683fc9763172c1614bab8d3604f25d2c69b21f615ba5d1c24b1fa22e7e000935c961b14345864b978056048c05d80ad00892e56505841717bd2e3e1c683f2971b0da499a84c0970b49fc4cd4b819dba08bc77e43e786d2040c1f34b77809a1bda5bacf811dba2dc62648f8496d3150c7e88247032e408428683e7881e0f9c2604b5d80462d5e26484e318a52d36490841711bd1d0e3a183fc96973a6c2ed8e9e9693161c0324b479f263ddc76f4b3f814237c2599c20904912c7633286710add2c361bb820d00aa092a1c4c3890ded2c2e64f8abe9613458c8e64b03947e40e48558feb20ed2abe757855b1d7529ee6ed82211d31123653d8aab091a244a549cfdf1fd512362789029207228fc0ea8339006e071c819808d091a41dc54988ea891b023481983650a9a42ac64f8339007e00dc0e39033091a3edc55f81a1084604ec5084a93820a471422c801a950345b40934a7b84be176453d4a7d8d46423253dcaab0d4600342b74a77882a03cc7208b0294eb2924530804494d302341254371811e0dc2516c0ff143717242074a118a1a2a0a215c60d085527d60ba8b08934f03f480649898baa382a4c0cf23050638da4bfc61d06352506271925a91d711d483b48e78b962c2a45fc0f12496293a457c44514d1) (ReplayFast.packedGroup 6 0x145c1cc41d1814a2cbc2ab90e1049619c42be854700020f9a061c0bb014a016c2b58e4f204e0744015804505ba40e487080c304be4a920e8c56b0176393c813805b1be6359c2ad80c309e2178c16e82df256e166c5c2836502072b5c1dc8aec818702942b590e10ec62bb205dc0a500b601040fd85570186074400a81fb228a05ac05d83948187016c052804103f6155c06190e100860b142b5810303a3016c052804103f6155c061822d12f6359c0e88221044637947c28db08207005403091450f6e05ac24c839506da0ea44cd88f312f21a44081915501e603c44c6855f12b9040e00a81030a690ea612d8a0b179a2f7c0e0808307723bec1d44103933623cc2098be31319030e00a81fb21c247342ac825f04ba4b6c111914502d6059c3db916309320e547228283017625c44bb83b707ea03247b840bb85d20c740069059048d029602d8b2f0ad602ec2ab8011002a02948e6842304a6097c96d87b70186040c020925311c2451419c902705d21dac39041038ad6040c1d6c2532506409c54c4103884615ac840803f0206094c7038a9d08262f8c54a4103882e381a052c56b014a030e021803f2101029602d80bb0aae00442b580c3014a01140818aed204e292417b41038ad6016c05289c907a2030c55b82c502062b8420985ea8207016c05d856b014a030c2ab810303c22f7457941e18bb20bd2052c05b0ad601040f0866f143e277c3dd88f306ca020481382e9142a1eb4519853b077206d434483ad193a1d4421f86bf038a0292337c1e10082030c02d80bb0aae005400882c5165e15ac3598339204e0ba43af8323037a1dac6078c09174e2dec3378c108ed70d9404b901a8ebf016c35982e9204e010405d8557002a15ac95e91451be62e1420b92f88d67016c020856b03c21e4406182f300b602ec5f1855683c30104061805b058a15ac1ff81e105d21eec3e381c10bd6185c5e445eb8b8603cc720914083c30ffc02080c300b602ec162897b0ad6078451987bb13fe16fc81380f90b361eb44f991410d121d943af87190f720a9c2f385eb050a07420f0c3ff01e6070453b86b3175e409c2e1859b03c107060d781b1035a266c81389788187016c05d8557058a15ac2af80c300820b6c17187910d661eec53b81af035a25e2061c05b0176155c2af82c50ad627240618ae107a2070453b8af28abf262428cc0c91fc1070608085cb03820b0c07980c91fc22b821e8c1af03621f1456641c180220b1416f8a75159a07044b140c39392040400880c301923f845709219082629d457640c3858626242e59218817707ec51f405b8ad60f4405d804124a602ec0fe804303d6016c2af8f7a80b702ec0fe81eb0086016c1e889e512a21dac06180150176010c0fe81eb0a32010402d83d10ad60e3c29ad2c5228a14d45ca476b8186005405d804125420e6220cc3db07e9030e05d803b00b62cbc00d9075001a106205dc0bb06ca030c47590391fd6032451f805b07a22cbc2b58fdf1c9e00dc00d8205001a435a061c0bb00b60f442b585571482004408180c3122201143c9876b14451e4e05d83db0aad030e081856b007e1f6c4d08f7b15e609ec20b8be68177016c006805b07a22cbc2b580bb0aae07f400880150f2600fc061915309da0dac87092828f2702ec2ab8015002207f41e88b2f0ad62444022824b1f6a1dae0c5909a818715ac3ed89a11ef6486205dd07701763f2c0618a3e8177016c1e8856b0ed602ec2118bf515e62b343c7c2d5155502ee83b876b147e42ac02e83b10175047e323839e817740e42789029245e016c597856b0f1e47347bd8bed0ab2006c7db89b91c8a02ec05e811f057e147c02286650ac91e3e579921915c2269c2088aed22da417a3b5c1df00b60f442b580430082030c0f585190abe3dec9629133082a2e9c8e08bd48abf016c1e889e48a33016c1e889e517e9030e020804300b60f442b586b30f761e4420a8bf505ae1ef202dcb2f0bf24cfc3c981df09e2042c28c803b0abe1e3c83b898300b6032406183810ed648b202dcb2f0f261e3c83b85f900b613c41c4c37d02e9016e99f85190f261e3c83b83890dee062c06e83f508de016a4c1c01b0cba2dda3c7c55f0a3200ec3c9933f165e1e3c4c18fe10036327c916478f8a32157c01d8041267e0f44597856b24a60f6c64f801a8abf254428c80430082157c3c983d10ad60f1c0f592528ed70ed43b590aa878f0f1c5e882cd05922d9a1c4c5f907de146401d8793267e412c2fc8b2f0712425402d869d07e2125a1c4c4f102ea0e243c7836b1fc22ccc916455fa39a3dec2ac89b90abe39124dcc28922c514661e8856b0a3200dc72745198f2628fc99f89b9008a435c2fc81df021640e42e584f1165e146400d8fb31f6e16cc5ee8fef076926e61e8856b007e393a3c9c1fd0aae004453a8b43032e062c5978557002a00445e281fd07a22f74540856b008a268404689630f26104c4dc4b43965e155c00a8011178a07f499f83d10ad6092c4b18911007e26e44d0841317c61e4a597c1d50032155a4d0c56b084648245fa49838206286a28cc00f002a155c2788a3f0fc2106664f92c70491016e99f904b0bf20f44021804118be07f40e681df245e13c4085817508320e2483b878f1306092428c922d00b63ea24c1d22f00b208244d081a08f1f015402b85188833)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac12a883e82ef1164999415582ee00ac0aa80450382016c006856f22b6199433486951d1e2e8c8c98247240a2ef40cb914514222d4c7488b69061a47ac1784177805605540e0805b1c9e003484082470a1a4a4a0aac05b038202ac1d691b3007e068c0068177250647f42b7869515a24bbc96e92fd082e1d4c10482c502aa093c9448a3882ab055451d420983824b5c5c08b751ef105de006803f0346409c8ad89c915e62bb434481a3038200348ad805b007e02ac1d68339236602b403081b1082e05dc1918699148640240b892b3084e387471d8a7718ee108a0bbcaf502aa01e45214155882e06c4344805b00c2146c465815512621e0c2cb81770d9a472c5fb85dd042a3c320d1c1c103460dc410443ad801a092a104c1a3007e154402d8e0704a60eb454e8417155e085411082090ab637a48d98f08841337c48d98f0c83471544840848d0382016c0d1800d048e0c7c58641a38aa24adc24685510382016c2c683690c56082416e8989008a0764015802d034518ae2c681c121c21234813855100b600345d18247240a0244286853109b218ac01c8bbd0eaf45b43ab462b84be246c48a89211f7a237a2c6c1c121c2154402d8559952e0daa246c55103824a1c1dace4f06e30034534423f86d217549bc4209a1c229042be836b049613b48d141c1841228fc0e09183047e393a18cc3711fc108fe1da8a3f0382460c104823f008a00ac008906300b613c48149039245e409c19186990c5612343228c250631123634c858c863327245768af302e2105c18c43b5947e07048c190390412156481386990c56123403441c1841208fc831805b09e240a451f81d50382150c2ab8fcb076a23ac2058a510ec7149429584c08383082411f80450056418c02d8a3f09e207543b1876b1c9e409c28d939b13922bb40e085571f960e5c56b845507724b823b5ce4f204e146c479894b1346266c0e086830aae0e5c21f846f08aa242c4ca80d326c51d8e27881d5034749e412f88df0346034c83e855708de0e5a2acc55915551d7e7258e09050a38f2246c48d155115665518261122508fe2ac8209147e016c91784f12052269c0ea8039003608fc0928751215623ac83b903905ba393c59390ac8ea308f48bd8376847f13c44d3903904121d4458182bf047e19942b790931c9d1d460ea8a3f0ab200e400d9039019209ac13d46f1a2be248235fd21b1d5d17ae46f8a77123915662788209001e01144d38a3f012200548149039245e1564124820500ba01642f58279076a06840928fea8ab3016c0ea8a3f09e219c428385588bd7173c048820500ba016437881a1024a44f22f1d0510982143412445578cde2d241c683f4885f096c56743718b261c7a18ccd9104423822104d22f09e240a40208a3f011a016c1048319038e457481986670722435c7e589ed11d501be8be81bb034202bc0378fb68633010451f808d00b60c640e48499072602ba18cc5eb0412010481c8a3f03aa016c18c8535001a435c1b8805d0df6191432483f286e3010451f903904120c6429a800d00b6178c278902903aa155c1da43198bd6082402d8041147e178c81c803709e240a491781d506e217e400690d7085e15bc29884b10d7e3f2c1da88eb1fd6102c2ea867b22560c6235fc05d071a1bec1f9442f808228fc104805b006e0dc42fc800d21ae40e40ea8665085e017482c86b39f6e37d415f442f8412016c01b804106e217e43538a3f001a178c81c84f12052075421783b48bd7082402d8041147e178c0469039006e13c4814922f03aa17ac1b885f907f20ff400690d713da06243598665057e032400d820500ba1bc2359cb2108aa0e341da8feb0baa19ec18cc3190c4117ae2f18535001a17ac359867b0b9e175426083b509b219ba359c6330c6e0ff22f5c63b0c7e0ff229ac5cb23e50dc651f85e3011a40e427881d509b2130429885cf0b0e42b47d988eb00ba0dc2104c05b008228fc2f1808d207200fc2789029245e075484891cf0566082400a855921ae0ddc09d81a1038e14d41da85eb01962d24337c38d07f917ae51f81d509e2178c05f82f902ea2e3a29ac0410a6a08222f1c5070a1a435a29ac9c3207108260209039056628fc01b84f12052075402d801b0412156486b8c9f00ba0ed481985348ab3199c2a1800d00024d7458485f28a6b010481c8fe1147e00dc0ea801b04120acc27891cf058a016c0469029245e435c0ff820513da07240dd842f0a6a156412e87731582290c394812d0e360c2c895860d15cd15667f083c906ca15645628a3b15760edc096912b08562b222acca6f1766146c11d8be50aaf14bc5c6423b8d06111c11d4535959609745764469887e0e5a217c52b1719108e0b38b9726bd0ea6230839e83a312bc92340c3964a0d3c33d40a5964e032a02dc56b0176030c78789590056016c7278fcd063a416494f405b81863c3c4ac8bc30176029419f805b011a02b40e884f1239e40a40d091c5027609ee53888ea818702ec052833f00b62cbc2b580c3006e02340e884f1239e0ea41b2854d14e21bdc855805d003604ec5ad86cb1be6359c2ad827b13a62bb21d4c0a5018602340e884f100b602ec8e78037165e0ea400d8bd321ae36640568468841308242a390d6875302ec05280c3011a0744475907709e240a402d85e3067e471405689d7085e) (ReplayFast.packedGroup 6 0x4b40a380190026203c0768465058a0b7c42c80f104ca195415343a3828e006400983a307ee203c07680f910b61194249c2e9107d11960ec81d50ed6216442b82c904ca034c71c43f7944a0e8e434859d10ad0606173883e81f3215c0ec81d7063a20b40a18863025e0064009831f10d6111407c880f01da2eec06986d30db61dbc3e990a5079206042cb8919074621943418b83043208746ff43a388c20fda0c0c14310c6181418e882d088a232c8248865220e219a07cc85701f2409c43240f9863e21ac18e882d0286218c0c085970b3a21a417580f90745060618f886b0d060c7441681ab0286218c3028445025e0e1c035803f0fd903e638c86dd03b2075434f876b0bee21642dc85c910c2215c49b80f903010e8e0a188630c0a1a0c22181ab0f161f543ba84930c5a414c2cb83a310d2415c42b43a386da050c431847903b207540eb869f0eae1dac2fb831b10b216e43388193066a1f5c37b83a310bd050e0a189d2837f06fc232816c8a07105c2814a2384d60c6a490c68921412476492891d0822248250fc5b10cd628c2291c4f706b612962528522942b138c26584f893ff135c2648e8693bf009c4ef49ed804e02d44efcd1906c50d163428c2d0689274e0ec81d70c3e0c6a4e1c1a9034e1fe24dac54101ad26ce223862e934f0ef46dc49a185d207f24cac69b05d645723f9c6910fe51dc62968770931b1a6c2fa4331866204bc63049838b960b024b3c6830921237e23e88de92c7096c8c24563877a097c2b1449b8d06126c84f8b828fe726d43f9494b8362422a498c69922b9246e0148c52923337f470c82851c41242e6ce890a922b3b9473d821d1e5d17960da85e49223039c197490b9dca39ec10d8dc291e714c44eb48df8a762efa465c44303561a0c99247498a6e1d223e7c191024d1da63b4835c8f8f0cc451a873119951f1630286850c591ef612d806b18b51eee08683608f5b3af44b38e828f271e4c6dd82211dd51e4e10a821b1b911e463798c228ed7172c15e443b8b9610ea3abc66b0cc617da378c22500c21afe28d89b28cc301f44eb463f85664032318c1bd23ad18ae0788335224e2eea2f5c6810a4222ba2c6d0a9144112662308396891b08048c291591a55116e25684b706e510c6172918e885f40e4870442b837246c2213c63f0c6e19ea1e8c38d0ded0eb626c85e283c3071c80541c1825a10aa0c1c2dd20d1028622d838a80eb10c4310405b8306028434d856f0a86016c8138a491d1d016e03a805b0142060c34d856f0ce217cc26c8507086a150c4278a99076a09440f0892080eb016c05081830d3615bc33885f30a0e14b42cb8541086a14fc2a1866d0a3601d40ba8017107e215469a868323b220ac03c846f18fa160203ac05b0142060c34d856f0ce217cc26c850703824cfc29684350a7e4de42a085430cda146c03a89f483c300dc11980711f7101d623b8597058a20fc42a884310920cdc69a8cc10d06022401f81c7101a210407881b100ea122431887cf0fa61b340c2810f02520334069882b00f231ea03ac1b100ea4e0c220882b18fa21320c1c1e1250607840c180a100b642040e38645146219c41d68bd883c302840c181c100b643845ec86451461060e0e0818303c20f44727442385a60b2455843d180b602345d141e183064a0a0d1c4551ed9060e05081c100b60ce434f81a303c2060a1dac369249e286a0c1d081152e2e8c0c1902080132bd457689c915c205c400441e183c2016a0d1c05b0346078654b90288347016c0e380a10d3e068c1da833902aa07821dac67109da0dac1d6c08f2219078602d80a10d3e17cc0e4c4d90a61068e02d80a106721a7c24181838b9217cc26c853102ab141c284867a8143070402d81a302aa028401b8cc304660eb442883b503920ce40e380af182a47c40c1855f0ab1060e1d681a30142072481383b5007e2bcc0f081828393028401f81a3075a2b3417c83ad0346070457980a1007e27241e882d914ee2b841da8af500b6146c5208aab030636f40e4843f09310ed60e080a1007e068c1d6803702aa108c1da9282884727241e88af310a2071c34c915d015e4acc17a91f114ee157c57043ad80b614b405081c120e200348ad92dd0382028483891fd001a456c977803f25fa105c0d88ad1084633041d6442380b6146c548817f151d0eb60e080a1007e41c4006915b25fa2b448fe92ef049e0eb42238660875b105c0d8805b0a3601d42ce8b2c86e3105c07882d1239502860aa81a30382016c211800f00720eb4006856f22b6199435086951d1e0dc45d1822d21c2065c05088df12322d3498582d90bd61bc4895843f0b0102862178427082e0282217c25b137d028659f86bf099612340508de31f0a36ba1d6c9c915e6248c7279081204e43845768ad7082e0ee41d644238346108c2178aed204e393a217c1c10346108c022815500b610bc4918af310a212342088ae1001a42041258bbd048e2c9c04880e10eae14341fa84d90c8614c2246cb3f1bd23e24264802324422d1a217c1c10346108c49183b915ae4384840442380b60704022849f06e2055428d8e910a5a1494006856f22b6199474790e1240a2ef41f3842312322484493891d036e10440bf89128847108c213c25b1595108e12d8ac5158e0ee420883ada5d21afa1b8c925001a456c2174209908e)) (q (ReplayFast.packedGroup 6 0xf407c80d1266e0fdc17f83b90936201a068c0f9007a03440ea81d7266e48147fb82450fd619c42998667100e062c80387f5023e40248a491d7058a1f9c40492550fe1047e0eb87f9036e09747748e7f043a26c2068c03d03b207540eb92051fee0914338866d0326401c18d80d110a22114421822b1081034601e80f901a2047c9028671200e075c0ea82450316199c7fb8261111622148a491d7102622348f6877f0e8e2b72130c03d01f203440ec92050cda075c0ea824503260c6c7fb82611152223c115887084c30764902866d03ae075412281930636062c3338ff7201245248eb82c504c24914408426183b2098446b822b113509860ec925510422054115c26504be3c5a08fd2050ce2401c0eb81d5048a062c333811f113e212444390092292475c16288191176495443940d181f206d404c8477007a047c0ea81d70d2208ac0688261052e46ac14f9205048a19c4299807f200e0a7444340d185fe126c4288083240a19c42999007111603441668043104103463b980d10e6108ae01e80f905fa07640ea81d7240a3fdc122866d0456226217fc11f03aa075c7fb88b885fb1a440da811f04c243148d5829f1122050c4588443088220d419088bc853f10fc130877881f303e401e811f116a213c24d88cf0a6e11f40ec81d503ae4cdc902824510060fdc33886670cda01fc0c9818b200e0c6c4448897066a0a74452914923ae207c4688877035a1a1c19982651dee0c0c45f429d866a07640ea81d704c21a3c0d98f171dd23b4417e82ff053a0a7c847449b83aa075c7fb417ba40231a40bd40a1802e12f41cc80a1073d124e3428b3687ef03e401e811f07ee0a5614a880287ef03e401e811f068f0ef41dd88b4852f338c8628295876e1fea0c0c1d903ae32da0bdc7ff02861fda08fc0950a9a13fa07cc03d240a07540eb82450316199c7e3403d82f620b414b803d0302124c07c885d023e0a54432905b122e10fc2218863072e0e7c1bd852d10be0edc4334295a28e00f208fc03d023e451c432411f823e203c0bd803d0032004c20b886908da16c437c411f823e05ec4168867052e00f40c091ef10ca00fc3f6806b077a371a08fc297007a060407c885d03ae14b424f89c510ca12248d587310e4e047c236803d0a5a1a540c0839b01b641843258a7f06da17f42ff861310b6445c431411f807a14b40c0811e82f700f432a834710ce00f442b817b01f22174249829706861cbc3d287290e360c8442d8181052a146c31c83f710be0d7c87788630fda183409883bd061611966e3821b1cfd0fde29b83b712550d1e01e8473030214b41cf4297807a060407c885d03ae09746cc852d10cd00f607c885d007a096c14b87ec807b03e401e886302860c9a01ec03d10d60d1c220856110c90d1e43580f910ba124c634851b0a42219c1a3919519750d1e07c8663197500f6435849301f22174416832b0286218c222803d10ca0d1c350886704ba154a1a3c0f910ba1a14431812f088a1ef42b287ec807b03e442e882d10d61a14195814310c604bc22287bd0fda181424982950a3626cc47f849b0faa20fc399803d068e043440742958302075c4eb4181892603e414a818108ca050c19541818026005c14a807d092603e442e90b510ca1a441fb90110e5606041a343f78026005c14a807d216a2194416806101f20fda14ac2950c5a195623588648c5b03e442e80790fda096c249829510ae05ec1a187290e361cc435e81d90642216c0b5815b02ce018400c81d5230a217c66388631e3a21644c4879c852b03e442e80790fda096c0b5829500c2124c43584650d0a2cdc39886bd0c5a21948c282a310bd18b624980f910ba453c5b9886710be14843a4449381f221740db81a910ca1584416446590d6218c14a84650a4215ac433446581f221743428061115e20b40b180790fda096c63484411f32219214ac06101f2217428d829510d61a14232882d065606a40a188af10c5119607c885d052a12cc25e85310a3601e48a787ed10ca06cc12d886b01f221741938cbb028617fc431844110fd0a560ec86450a5a219c232882d02ce0a54622885688cb03e442e852d10ce19041c98061002e004c0a38b0500fa1cc485c86db10ca0fde510886302860c921d1c283029d0a5603c846b0fda0ef4432418190ae05ee07c885d03aa0b4c16a82c7101e21a4473885881f3215c0bd88590302203c1fb886905a20e8c07c885b04ca03d4527886b0e260c8c386882d01a60a521fbc83f057b07544d0417b8caa07640ea82bd057619940bd418183b207540c0818310b1060651283a301f2216c25f81d903ae21a40c0885704ca0b2c7b48ef51d1a410410e8f668747215c1fb886b0b3a21a4249885707ee21ac2ce8869074620b40de80f910b6076425984bd03aa1dac42c826519be219c29885211ece0a2c74943f787460c8c41643a390ae0e8c40783f710d2051c07c885b03b2006400982d701a603b4232862d1c02099442c865585b620fa316c1d703b2165c48c8285042a388a232c1d91c720a1470143a3874621ac34c81c3030240221fbc1d910ae0fdc147828701a60a3474682eb101d0fde2cb83a310d6215c07c885b025a051c0ec801903ae004c5aa8865035611941fb80ed029e246410b821b1bfd11962cb82eb0bf10fde369871b0dae1c5442b80f910b6) (q (ReplayFast.packedGroup 6 0x1afc6a8414581a2050c01e8539028a09640408eb0828b1a0401e87ff0c0a111429087a30fbd034601e82fb053e03440e58145002e075c00984770a9e078c419883104a243140a182df0ee220f20f1c1b5007a0c0c128806b0cbe1aec3c2872f171246ac456888f0c2a078a2a7c03d0102225c41c88a500d6050c0d388ff0cbe231c33e86850d161ae409788d311a2404430a81530a5a10fc2d8864a88ef0bec14f80d1028a00f423b8897107201ac0a1831f034e197c46388d30d7204bc16f853ba022019a23bc01701a2004c03e803d05f60a7c0e581d7036a11dc418825102860c7c41b883d0d7e280a23bc1b5007a0c0c035865f0d6e1ae435d874720221e145c484771122227444a917506da14ec21f852d073914ee30989f702524cc223bc143063e2332181c1b5007a01ac2c6865e85f70a7c0688145007a1fa43fd88030fee06ac044853b02861ffc22182fb063e1fbc40542fb849e43143fc429f81a2072c17d832d002e004c03e855281a300f40eb80d106060c74191829f21ea227214fc303063a03440a2803d03b207542a7829f116a225c43b82011a561bfc38e931b04ca22244c481830406230440f88d511a10a7e18e81d903aa19fc44886a511262624441829f08ee170444d89a110891a9625c83ff06d511de01e853b0d0606d423b83370f1a1adc81f467f807a075c87a454f807a1fec21b87f6860703440a2803d06061fec40187f9091b27148d5445f807a0c8422f87f714aa1ffa181c03d060612342a788d3116a0c8444b820114ca34ac1b686ff08be1c7488d88c68a9f153c01e448d807a227c4568321111e08045328d2b06da1bfc22f871d2236228a181c03d06062294342848d15490c0e01e83030a9f46ac246c7310d7a1df2181c1b5007a227c181888f0286228c8f48a030efe1e1480a86bb1a56087c8c2430385f63f02068c24f0396051401e81d5037a0c7419186a30eea452480489a1058a0b6c12887fb1016200c3f388090fea022429d8683036203420e5c145007a201c0e5883b04a200f445c830311520c7444c8437840234ac4d987008607233c45c830311b61a0c01e891f235643146a08731087e1104030874f119245d409c836d086e3be41eb8996860700f41918321115222648d582011a4d072e01e88070102051446788b903960c0c46d848d11521a4447f448d807a0c7c44c806b09190c0e03591a68397201c0c2c2510079051600b803d045a025c2b082450a9e201c45c883b0606236c0a293a506a627a442882e905b6226446b888b01ea21ea0a2c8db100e20ec0d3847d007a020423f8337097e006400b84bd10f6274c19c81cb0d4a27a444c8607025a27f446481450c42068433d80ef0b72061446f87230cfe3c7446b8b39111527f622887d893d3069c01e8143119204bc222806b00ce42a432f49d391b600f4454829d138b1cc44d9c74f14990c0e12288070ac220ec0d388b9007a005c009807d04a201ac32f86b70d7640543978d2b0402226418f88a9060621ec1a18d9b0512362a1d1cd9b07463702104c03d045a0822232c1d708ca3ba21a3d015043e34aa14ac347052926c652987f692cb294c44b493b807a1fe445184e7111d06560ca818d15bd245e22e807307060e5a482c445151923fe035825b1b05239e23788e5a2fa05b2465c05d0a2e083a462ca85219d1f061dd92a2862f0c5c1944379a3ea0e3c1bc44fd8ce2199c2fa44fb889e12740c4912a894313f425084fa89d313a43e048bf87c2162406548af88de04e436b837b00f60e5a3e6c2d511ca1f32153c12d01a606942e080f104ca0a9c38b87130db61c3438e814f0522086c1824885a5c64af23aec885042a1d72442ce6d042e3682431c8631d8d21ae254806890d3330c02f4867806e2c2c05748658442088c6f248638442088c6fc46598cb239e2430c4bf096612f425c88c490bf07640ea885f1cc60a0c76d485f83b207541478e5490bb07640ea8e131bf50c060ec81d50602221242dc411123d216644487f50772221a15dc03d045a07640ea84b903ae0aea42bc1af13d10aee15d9387032219ac18d483f83ae24d22c0c2f70fb6242a21cc4390b0120b643b844110e920460ec81d5176100d6258803487a3023c1e8480f8c264a2a1d5c4cb249905ce1d581728cab12fc32a47ed8276288a206c4ed0819141626b85048fab132c3284269836e09a23e9c5c515d51de622a8b168eeb34d401e474980a22c92393c04719ed1b8e116803d20e900d625b80348daf11547f44661858a27f20b9c51102e519562e78fb28c5b0b348e045fda15641322b2c1d70ac7259473f455383ae14b44eb44ff807a080443744e782622ed224fc08f0ded126e0ec81d501e203cc421898910950fde20b85e4861306cc48243038032004c8f780ec860341a440b42ff8a721a3481a84e70ac50bf645287f90772227a127c03d049e09443fc42df85fa111c16f42fd906e110441c42df888a231a14fc5ff0c0a181c63e8894853b1a145528ccb0fd107a618481e906150a5e0ec81d505c61daa130c93b114a06c440b42458d424baa101c1d903aa0b7c3b5418383b207540c141e9840607a2115c1d903aa262425f84b3097a12e4834876b1189047e00b81d70026198207cc2c518bd03468f687830e2a1e2c3bf8477066a49542e08a4f0dc621bc180878c807b) (ReplayFast.packedGroup 6 0x22a442b8365132d002e0d3803d096612f462f82c50086002c14b82e904c200cc04083bd103e222445280f10d1e2a9439687310d9a1af408780a301a6018441c85b10a624c1a019c0a110061f9c3fa87f901e2215c20983650ff9002e0d380430b2e12fc25990410b6e191c01988031012002c3f38555082e3d52019c03d0a72011c050833701020ef43f288d1103e1a1c0d68395073e25ec1bd806103ce231c05188970d6e183409890150e361e343568239006607a2005c03d0a72011c050833703b2075440188090d1a0e541cf837b0ffe079c3fb860d06661fd44c487fd0b7e104400541e7802e004c190807c834f05140bdc8510fd60ef442741458142035e2a080d701a312fc2599041009616da050c0d1028a05ec0d38295048a0bf40c280a1053a12fc0ea89a1208215aa050c1e701a205ec05083b904ae069c0a28295048a0bf40ec801903aa004c11789a111a215ac62f852d05b6234c42c80f50b3a225c0f1ce8b063a078a117c0d102f6069c0a28295048a0a720f3c1a701a205ec0a28295048a079c17e40a181a205ec0d38145052a091417e80a1045e079e901829c83973b3472982851db102860bd80d1028a095c0d38295048a061417e88b5097e12cc0f38a25208216dc0e580a083cf206400c801305420bec076883501a637fc00b84bd0972389c5c9873703ce0dd4714836b07160f5c22442fb807a0c7410088908543076400c81d70026399477182831c2e0fc40768eed02ce122441f422f903203440a2817b04ae069c14a803d048a0bf445a81d90032075c009822f01da0c74448825104023bcc73282851dc508be11782a101a620d423783fc845f00f40ec81d705f60a3c143885f15f208bc73c42fb83b212e41b5876d0ebe105c45d42a183ae076448c803d10ba08bc71b4295917222a41dc9027119d069e0bd814501a212fc00c84b30026069c45c83b9119e158423092eb0c2e2cc434b85b70df1069e0bd80d1052a453c14e8295229e05ec01e8255010203441508321034e22d444891ab04021ca480a90db2301069e14a80d102f6095c1a082a10642453c01e825503660ee444b8201034e34ac326868b0dfe08dc38e8297060e099442c42a1a29e00f412a81b30682020400b84bd064e32ec0a186630cda0e2c23782a10772234c2498731072e1af403080a2854300f412a81b3116a22f4458844123f231a214ec84f0772212214ac017002601f41a0832f064a005c25e8143071614b48ab425782f60514068887b10e60ee41228876849f061c58a417b8fe2093c3f4817b04ae202c0a28807007a12fc0ec8019096607540eb80130fd6268490188090b6e1f9c076859d01a60bec70a8918849f1fac127817b0fe20c743fb81bd04ae202c0a2880701a207544d08cdf10120b6c07a8858849f05ec0a288070d4642720bdc2950ff2095c40587fb028a201c0bd81b7229e200a0bdc7f90d0a069c3fb814303021ffc331866d02f610fc2208a63100505ee3fc8685049e0d2439587b123f205ea14ac7f904ae202c3fd803d0fd2270c195824f02860a743ff8729088a1b9c1a38c6884af1fec0a2880701a2005c25e8695228e200c296846d073e0e541c58143101e1fdc2d888090d12072c17e81b7034d072e00b80130841069e01e824f0402349c1a4414581a20a540a287fb034e451c40541a7807a14e42a88681204e4e9481381d903ae15849758f990fd2198c0c382a106361fda0a2c03d0a72011c12c83bb228e22f43408145204e227a0a2caa50e52451c45e81450c2e22ea0a2c1d903aa075c9758f990cca198c0c3818905860c6c44391971121034601e80d10a7205140e582590102095c0d38aa7240e46ac3949015043e40d212bc1b50d1a1c0a0d3c0d1034e072c56e803d117a227c191831f106a161444841cb834e034401e87fb1016072c3fc831f0fee094c21b41cb834e202c3fd8145007a034412b91ab0e621ca43a7901522ea34ac1b6845f0fd2072c10087f6834f03440a2803d06061fec0d382570919069e01e87f9034e1fa446c8b88860705140da80d10d1a00f429089a700c2188c2a884b3097a075c4794145807a034429c830304b20c2c1cd8145114a0e8c469414587360c2c01e830301a209640a285390ac220cc41e83a38a422a9a1cdc30b028a03441cd803d11a620e418e896487370c2c0688aad0aa212cc00b84bd03ae004c03e88f286170514185832316aa20e2185c03d0606020406882590a72075c1d1830b0736227a1d1c03d0102096429c81d7114a0e6e55386f1240d0c2e01e83030102034412c81450a7211ac419868f154e481c552851b00c21cc43a790c106da119c1cd4303828a1fa42b08802834f00f418e89b0828b03440a281a70ff6200c18187f6854304b401e808908fa07640ea89c30ff20d24398872919fe405490580ef047216e415082c30fe90c0e096803d04a6294c100880b1a561bfc80a871d0e520c2c872860d0ff21ffc22987d8834f069c0a281470659069e0688145034e00f4040825900d6029c35b9015206a00f41009147112d0bee0ec80d3053f38dc71182851bfd078e0768980828b03440a281cb034e00f4040825900d6197c90386b92022078c46990271159078e00b8147002601f40ec81d7063e2c5409483a310e1072e0a38551007a005c0eb801310160c7c03e93a50ff2)))) (q (q (ReplayFast.packedGroup 6 0xd6c647821519ad08be648821519b108ae68a8ca70442085462a8ce5044646cc6c34209921e241c220890883d3267c191897683cf020c29b85212109078e0129110839706dc20885bf0f99069e62a8285186d06161428c8a830735bc1478c928303060463c8c59050a319a0c0c9ad1a5a0a0c653401380262e2a0bfcaf10b3a2bba098c4c70996329a08fc5c31b2503e6293852f161d03b60078059008a04944fd40d1858a194c3ed4087810e285c2088a0e810f104c04340a182c63f32033c5db06b61cf439c879f0d562e72009ca5f088a2dfa005c00b0fe2019c00580a1002e075c009818511020344438831f064613fc417807d00d636d2068c0d10d1e431c43d40d1868207640eb8aa50e621ca436d871b01a220bc192806b02862c5443a8129030e28843de8877087e1a5c24e40d1807a0c84437911b22e221d2033c067007a034412a8259001621ec098887081a3002c3f8406780161fc400580a1007a019c09880d1063a21ec43784ff0a42139c17f887516e621da068c1310016188c43d832d105e1a042908143120a21d2033c00b01da019c0688fc1028620b2068c0ed0016028407c80d102861174542835f0bfe047c05081b310fe146c7ea411f807a075c44782011ce2458c78240d190e221d40d98c690a3603447ea40f98c460cba033c0a1002e004c8a7807d0d422dcc8a7854101f220cc451812f088a019c369876f22020db437b818b1f8d03e6311832b03b2075c0d9868506921cac3d880f9106e047c3de817f025217fc18d417f8d7e18ba08fc6a121cd03e60d986a101f2439c63440f983ae1afa076c6230016028401e81d9096612f40eb853113ae047c2b28167028e03b45b9909d207619f40c080f90a72148449d8e891e4238d418480b309961d1207cc03d1152232444c81b30ad20d22076c87b077a21da019c06b2341002e07c80ed014200cc2a0800b03b207542b7915b0cca082453681e682f729ac16140f9814226d401940ed806602844da804301da02840198c5f01ae0bca076c0f9014200cc0ec81d5131203b40bd90370ad619f433286950d42146c327826110c203bc0bf88ab22aa208a0bfc17f114229dc40b417fa2aa05fc413417b83b20754170906881db04c401940d78d4640da068c6a30cc61a5465d403381ae1fac07680d7100e00cc404868701a205ec3fc818300860bca0c1c2c503b207544c482e10ffa08e43f3417b858a0b6c17387f50fce05ec405831f06461fdc15387e882f7002c0ec8019002603d42ce81e30fed034606b80d081db035c62f87ea8067035c00581d903aa03b43f380330ed61fd416481a7274a0af43f5403381ae1fac16282e901ae201c9d287f918961cb436680ed0fce06bc14b87f501e2043c06987e923ce00ca076c0d7001607648398a250fea4e940e581a705da1faa06bc1d903aa035c0f4817b111a03b483482e110a503b60bd8185001603b20bdc18503d2035c00581d903aa060c0bd822b045e2624179422f845e002c0f48185030608ac16280a1049e22a4461868b0471093e14d8687097e00641de8257049e229212bc239118212fc00c824f96e60fa42b64239882a4c82117c00b03d206140c1822b058a05ec01e808101420cdc0ec81d71042205c40d85390d0e06cc1a1847b0b7e1ca43c68b07053a2dcc40e86050c1a209c40a824f08c508ae0d382d505ae0c020bdc183030a07640ea822b131203f483482c305c219947e288471096213c0bd885a8457060c005818501ae08e20c1c18503d2002c11581831116409c44483bd053508ae0f48185007a002c25984bd0456222c40982d7034e0d341a783f7111242742318531023d08ae01e822f1042203416d83530456179440f422f830a002c00982d7034e0b6c02241e9807a094411741cb839607640f4422f8016095c25984bd03ae0a6c11783230a62275c0b3816b07f90a7641083bd103d08be12b800b002e004c14e807d045d0a76035883b077a409c41c429b83b20a5678b8f4b050a39fa12bc29901ae002c9d2825713f20bcc0d342578016035c14c93a50473010c0f3422f83b2087e6cd8dc1050a3742101cf3f050a3c520f3c2f11402069a06bc1e70086035a0f4c29b1e460a2c73c40d781ae4e940ec81e720e607a4530817a83d300f4040884710a206cc0f4853919f61eac10f9206839707640ea81ca83d30b1c42141e781ae4e9400585d901db076400c84b3097a075c00981e71d16399473c82870af237fc07681671b36087c744896d1cfa0d6c39e879f0b3e188c29841e783ce3bcc4c080ed02ce086c6e841e7850a0a3c7718e2301da059c10d8dc081af005c0eb8013057a035c191877500fa275c3248adb02f6119206ec3b1072d035e15e8a250406002c01e88511086203412c82c9034e0d3406b80dd02f5069e0ec81459e6239ec1428f12801700f4005814504a2034601e8253100d002e050800b0a8203444da80a082631a8c81b80a081af00f425984bd10a21fac42a85390a62294c290811f108a2a9c18e88468017002c06b84b3097a14c42b240d78c8a002c2b240a7837243c407387ce808f06d4053400b897e12cc0058617228e16da005c0a101ae069c050803d097e12cc00b80130016233c02390410b6e191c1ca839f06f6079c464889900fa295419188a8808f0a5c0218c5f1116208416282e901e2) (ReplayFast.packedGroup 6 0xdda2b2c3130261158e116803d067e1904293852f04ae13022a9c6390c8206022a7c2d1141114e658785f48a2f013c03e44e58a961392283d193228911fe277863e88ef11fc23b42c9878e140412e825f12a60b244a145018a020974899450191d2097c505442b8856097c43644ff827604c227bd00d22fa3edc09844e995962b3c2088ac682bf01440af80f689cb19c43338001001a141c9ae848d961217d21bcc0510a2e41641bc838a87830cfc26c83ad091a14c21aec48907821cec1ae415f82be068225ec107026112a6316895c89270d1c39c448d8c760952202c40524a5122e2648c52890b049408e829a8907049408e81308903138c2ad84c924ad02be0e380ae88ff0b4c16b922288771a6c825843b030607e223ecc570bf21364587447784a22bf2233d17d0261119605e801a88c714ac5d54387825e18141c344218842196222fc289051a3a2a22ec2891cfd11667da8ff888af3a2c7d38f6088a72564224c9571e9110de6d28ec11d0906360c6819d015d10ae22b848b0e15109e5e782cd17411086147898088073a14776821d1eb110064a88a2887ef13540128ca287ab01c400d43cba0060e2a1d2ceaf1f2e0a147b543a39e1e158a1cdd13b071f01843ae83759cfe086c77443598a260e2a1abc13f06a704ec00d43478d5612821a1c33d01fa04c20e7c1bb039d0d061868fde866f135c41442878506458a133c28704cd0cce3d3903d195d0bf601682fc8657150437b8fcb263d0c2e02c81308613172c73b4307826245f417e43038baa041453c855f003647c409f813086032804550920f00d1000e00184e881db000c07642ff80062c8a17ec00322dd0b86001875082ef000c0bb41558006055215ec00308550a9e00184268187000c061406f800601ba0a8c00302a10a760018c20826b000c09a429b8006116212bc003164109560018b18849f000c59c424380063f9a117c003236d073e00191b08343000c7fe419b800647120c7c0030485060e00186fc8303000c33d41318006068206dc1b918ca049a05ac00303aa18cc31d852720b900c624489db06b5000e0c080b5006213240014031816a000c0c7835b0e7a1e7c0c18357006204c406d8c9707e2329c2bb9228831f063c39a80b4831f1ce43558181039e02d400189eb099213dc2ad8c848303060405a410b877a2b5205acd47016a19a433985f3016a042c6ae40b58262036c0cd818f049e02d41f88126816b093c084813101b60fac6a180310246323c63580b5004a1abc361822e849f120c23f8d47191e04c406d83f118d600c400189eb0952078a117c6ef0f7e000a0e7cc91030234fa085c031021601a20c1c13101b6324c1f68c58830300c48b1410b8bb6000a018c10b0062060409880db030605a40168123079a34b46448d1f1a3600a4814800309ba06162ed8e4883070d5c08580cd03060fe2085c13101b6191c0c2810b045e000c4f58c8f004e13241b187390d5640a425681ce845f0604644810b821608bc1e58c408217042c00184cb13d60614012813101b6191c1b187390d56285427b85d90aa2093c3ad84ad2051093e1178181186e089c10d8d29199e08ae26c822a845f0b8414d824f000627ac09880db02d60b844bd8647030a349439c86ab065a13dc186825504ae08ba127c00313d604c406d82e112f6061401283f10302093c6948d1d08060d8a0e7c75b0bb213e20c1c13101b60f241f583ed030500c614e8c8b053a0a9c69c8003098e27ac24084830302345c8118d330aee0d6409880db039e0a3c0188c3b1a5e0b841c78d370e120af469842fb802a084215ec4010e6d0a9e14e81811a2e04c406d819b0ce6162408581df058209d46458647061a334415384d9043a34da153c6690ce617ec3ad41858262036c1f883568303061414180cd04c6000c0c0813101b6191c4f59029191e12b425b802709920d8c2db87390bb21e520d3c8f111da104447a418586ae04c406d83f1053a069c0c28d38834f00c409880db07e2098c1538285034e04c406d82e107e20af2170c1310726036a15ecd150446361a153cc970cd204c406d83f10ce617cc001867708fe120c6428123192215bc2ad859a854300b402183cc853b042c14e82a105120d5a150c29d18b2323c0138c97000627ac2f08e48853b0b14339819b03be0b04150829d057a0a2c1538d2c857b0b14339819b03be0b0464482a7817a1b9413b42a182620fc406d40d9816609fc06c429d850209f4653429789ae09f48b0424f9a360a0c63541318262120c2429076826304c40018cbf049e176414b8a150f321cfc5c9850105371bb46ab4297849e176400189eb191e09862648574849f04c421f86770cd2093c1ca84d92082191425d83a484af1554687424f826210fc2418481090a14041cf8053177108be1178cf8845714340cfc6450a61060e24084830302408c0c18c6e8263000c098843f0cee067c125822b049e095c1308c8f185200c406687cb07f634ec644426184420f541118c5084af32146788c330e1200c43a0828f0f21093e0cf8677049608ac0018131087e120c240824f190a33c438480290e821bcc91d8ce720460fca127c003033e19dc125824e84ab08541118ce0849f04c44f5843f049e0e542728f0f0ab613dc3cc873f06b6323c6ab821d19ad093e4f591b3045e156c27b87990e7e)) (q (ReplayFast.packedGroup 6 0x602000c0010a86456c000856b000202442968326812300042b580010a860f7c7fb81ed215a0244116803d00762afc89a876287bf00048c183de88571d9c2e884c087bf000453e83de87c3170416588ee87bf00042b583df03fa07b4000854300760c9c1028abf065e10ac116803d0ec611bc1f083f487bf0004193830d008607ec7e8819707bd10ae286803b00860cfc21581fd03d608f4197832702c215b4117442b808600042a181fb1fa22c340cb830d07bf42341d2c6650d36193c17943919732153c5f04371836223a2083c59503360f6408342c98d4215ba10cc2191c350ab689a831b0c3a130212bd0590739091e19f8003204104ce0b58fcc8227158c1fd40a58ba6173c2604001814a07f40f68001022608b401e81331b32091c31885f90b620e940ba4247814a044c0998951008600049898041225d04ce052803b0002010408981330c622f1c5f84133a27208b401e800d17e2327c0de831d0646059c0b59009026642ac8b58246834f1c840d34247872a0e2c0e883fc8267003409940a580024c4c1a782e9001a07ec19f8247049602440618197235208b401e803b0dc6095c18e82ff042212d425d8b13014a175a12bc11300820004989834f05d200340fd833f048e092c04880c3059208b46f9803b0dc6359c0cb91a9007a25ec1c88371044a009c1b187390d56095c18f82ff0422032c25a84bb164e175a12bc2e705d200340fd824b00761b8c19f82470122030c0cb91a9069e4c4c116803d065a0c340658257164e0ab42eb87d909ba0fac82a85db10c50dc6089804100020ba400681fb048e0b241b8831f20b20e621b8c00105ce0ba400681fb049602440898041069e091c1648b251be6359c1a6832d040e0dc47cc82ad8b36097c2ad8721246e15d446e88f1055a23da1b8c00d045a00f419f83690ece130435484da85930034123813380562fc4949816b0f2d026e3a689388003026c0fe81eb0002044c4a8804100860b2204dc09b03f60004089803b06e211bc116803d07a6092c5de818b02650f4e116803d0a96151c1e0c17521f50dc66cc822d007a0cbc1928207062a0dc451884db161d0dc6349822d007a17bc0a88b088003010404d8371000205ac0b381fd03d607b40159139045a00f42fc904b0b6205d41fa83271fda081c18d43798a260602000c22d007a2fc4000905109fa16a419743718082026c116803d067e07ec1768507227e05ac1fe85b30bde17c42d885ab20a20c9c2b48ab88137010408992c50136359c1b889510bc237ca1b8c371001a07ec1258091031646a404d822d007a2ea21b8c043001a07ec12581970226026c6cc822d007a0bcc1978325061a081c16191eb0b9e4784260409b801a01045f8837903fa077c0f592c50086140425483d323aa1c5c36783710ac2026a1bcc041001a2fc464f802b157e07ec12390e1022605ac1ca837907be10b212ec5b50981026e04d825d0b190e96103832c872321949324225943236241128e0c861f17bc2f8818084432c3412341e98a1a1302089c22d007a01040218391022607a40fe84e503da07ac18782c923ae062c124850d04410c3e116803d09ca242c286823d04430f042fc41e983f60ba40f4864503f60ba40f48649007608b401e83fd21f60fcc05f8bbc83d346a4116803d17460cbc0c580911751044e1c88043008200ec116803d001a0e940fe81ed03d6044c897890b0a1a08f41e081e90c920c7c1918377002a1be20f4c2171216021426184b10d6207a4034842b04420a141878dd288573a5474d835b0e721aac250855b1d2d085e6f082211d3d07a624085e10bbe41b476241bf8f26368c10b8e6e8227077c006822d007a4b14280842b0952242c286823d06260f041e980f123aa170438b87110d9e1ee41b88a9f0902044c08a9233019a21f40d681bf03d112065a582211bba176c6f043d392a6097c5cd43a5801a0e440218041007608b401e833f03f646a41258247177a2c340cb809101620c342cf931301860c7c54b80850962175c05283ff001a091c04284d909862c34186824b0122062c116803d0df63e6424083d3074a15d6453825f13e51206870822d00d2470c2ba848104420a146ea44819d66396475084e30dea39221e9c5e5074b0e941e982210b0a15d46f38df7090236ca2c2c5db1bad0f4e2c283d31d5a176c75443d386b61cdc3ac83d31d8a12042ba43d38b32176c1e98eb88b0b397c2ed8e62874b0e942c282211b5e37c42408de28bcb179420b894904be2e1a2f2c5850442458c6f1459f801a07ec1238b0d061a092c0cb804305e626248f590208b1b097c4bb45859cb63a945578b711d750e46020803b045a00f41c983911f9616142cf81fd09ca07b464f8abf00fa1edc0b3858d0492065c5ee836a8b3f01041c98043045a00f40fd8507227e167c123800120a21f4c9ae459f94220c8404284d907f9161601d804122720e4c0068c9f157e01f43db81670b0a07f40f6859f0492065c1fe88bf2081170e74f82151e05167e0068c9f00fa059c1c9858d845a00f419f850d047a0f040cd83fa8b0b00ec020800d193e01f402181fb0496091c586831d06420c341798a9713124082254c25b04ba12a22bacdef04423ada2b6c2050acb08b401e833f04223ee42b244bd962605b2117c22f02c2056425e4569862a0602189c31300b2) (q (ReplayFast.packedGroup 6 0x21a227ad35922a50e4647d839088c7147c946840e8857031409844219f72103a1e5c3f503361e721e0c42b03010c0e99a907685bf0334210420d8d3615bc29f83c0839f2c3c10686330301060e1e584c082830cbc0e78326827f0cf418141299856060a068c141027e1882067c33d1f6e006c09880c5058502262b5800101a21a6c0678995038e402c23181d703b214b48878c170e4e13d41968143063604a401e80411492213c406885510862104424882b03620b7c044862a89eb00f40ec81d70082000418e88431082211413282011dc5118e06780d10ad6118c25b83c122b50cfe264922109e9033e06880cf0d3642342b585250a5a4c7c19f40cf81a215ac29680370a561a6c1978327182e15bc3a98cbb019d145634d8b1d0bf512a634d8b1d175613642fa43df84ee32e2137c9c715960b3455a425184a22b2a111cae5139a104c57841bb804e3622068c03f01a201040dd84a922b607de2a18974837715ac068807100f202ac056802b163a305c296804120e246cc0dd915b0d46457436f82f526da0cb20ddc56b0446034601f8233163a3a44020803701a206ec2a189750d820b0c05781d923e209bc83541bb81a200dc1198b1d182e01048ad86c105f206ea0f8ce8b04363bca0ddc1d50ad6149429682bf07be07c4936832f064e07dc3a940d1808200042a880d10376150c4ba82f50a27370c7968f2516ba3b3a0ddc041046615ac296915b037616021efc56b0a5a01041ef81f48a0f0c6c19645019cfe3ccc71589b91e4d080e1018e7c89a30cec09844a980f23d8c19742158002371473e821b1dcd06ee197856b03761d5410a449180023b24729448180522d5a23bc28b22c510ee000843a88d300046188d0b044e320a22dc9bb137e0b544e5443b88763cf21b7ccc506dd10ee0008946881b3a0c8b18f36880b39ec8b18f2487cf000448a43a58d2a14a409e436f800233248df8c308627000449a43118992131479e4305804e37fa167cb1d057d0b262688984814b029489e42b980b2467215bc30d04ea12ec5414207840e0c34148c0a50585034e069806884b706f466f425387ce32aa128c9bf08262b1a061c33900a2030a114cfed07f1030e9ab80c2844b27743a58b44844701e41b742138df6084c0cd42198a323faa10bc619063508568d78313198a022c098420d961e17ca105c1fd18ae19d421d40cf819e47c20fbc7ed23e106fe32284d902df0554298410f8a2a083205dc31f05e5026e30f9284800300042ad800b02de026c05d90811d1e1a6c167845b078102ee0b780ba813705bc2ad8001001a026c84082cf1d1d026e006816f0136012c04d803b008605bc2ad8001080a141c4428323063e140415c82d7021e0b6c200913f037e0864721409b82de15ac01d804302de156c00084050a0e221404d850105ae10040df81f71e02085474e41f78446490a0dfcfcd00a20c74105409b8002101419c855b110a144c01d804302de0b6c1a684a90a0203d42ce8251063a0ae404d89d710c608940e8931f05f9026e89f8fcd013505be2ad8001037e05bc296908082df06fc3228641000205bc0fb82e9061217d40fe85c703f107de0df855b000214b4929416f837e18e4320855b00160004006816f03ee0ce40c081fd0306153c0fc416f808606fc2ad82c503ee0c8c18f82db0a5a043e0008507110a140415c84a901e209441328a4f0e2e1c4c367870d0e3a043c148816f060907de00681bf0c82156c000856f24a503b68d7850d263e03b20dfc217037e1a6c2ad800b0a5604f42b784b7078106fe10b800d0592156c000915b1d1e07dc2a380430452105c0df825b0002156c10b915b1d1e07f401d8c1714f6002c197832704a648b20dfc55b0002085c006915b03ee0b242a38e8f008608a420b82f3042e456c193832f0002156c7478043045200ec16485470ade305c0058253037e149416281b1008619f4465926d074a03bc08a86cd0f0611a42484253a36601cc24042178002156c8408b9f152e101410b869f23ae18c41748189065a07f40fc8311049d085e000855b0a02094c84080430a0e144c44282b705ae1674485821709b2021215bc0010ab6144c28088850b3a094c2028339173e0d3c1a684771656232c18991af0a1a015410686f7026210340c042538002156c840803b00862e7c54b840523660e4c89c87d9227e094c8eb863105d21edc19681fd056e07e2129c0010a02141c289888505ae167412985c3095713640e8853084a700042898501110a167428382d7067242045cf834f05b612a407885c101ea182c23b84ab05720c741298bc08ab7010402d454f8a5e149c052453d827604c4060831a88ef09548914353838e0ce4055807700e201e41a9813084b721e4114825b08ed0f0629e83c0841b0c54106454b86fe1bda2a3d2b104b64aa2281c1b10a050946129896b04a22c6a129c25f04a624b2182c215060912a695f84a88a2746d412f82531279141e931825f04a62382280cf7f21fd130e5498fe085730ae426144e588da0e7a261d0ff24c6034c97b44a992ba094458842b984be094c95742b786720ae43318351056d0ae619c900903120c440c082b906350c2634f8308856f0a6c15b831a86a70d4c19644818fda006a188c66b06220afa1efc08d067f1d4c19740018002016a048c543045a00f419f869b161e) (ReplayFast.packedGroup 6 0x60c0819033038e02bc04580370466007451f813f06d612e427691eb003609ac91f846280db016c127823305f2023400e82ef06fa2044161808d049e0be41778233102200dc00e837f003617641c7806d0cde0782046c2f9049e29241778233102200dc16285cb067a00740a085970be2023400a808b07060e1402e806f126a28740e7825114e605d43ce8223000610fc2ff8344839f0da44fa408d8466204401b801b003a0234166833d030608440e7839e859b0f9450d414185de0be41278233102200dc2e58a31059a47c40a042cd85de0be4127823317c641dc24c836a849f007417c82ef0306003c12782a786fa002c15382c386ce05d2153c5d9003a0d940088045005a19bc31081e0849f040c34e849708a202361ac8c5d049d01b617782f90466204401b85cb003a168c87d82a7071a136c03682c3260e0f32036c2f905de172c19e84f1212228fc046824900de3fbc0368594854f330c19e826f21de01bc04586fb087109be03683f281970fac06541cf9022172c19e850b09b20ed412a82c30b1201945158003039e1c9212ac4f120ee01941d7825484232ee41b584330005078619f82df0a9d063622f8dff051638da0bfd2c9167a25141db894882af117471541178c9a3a1a047c45b011e0b649c8408f822e2b3a024cf331cfe3d2c23b8f26803b012421e801c80930e641cb8049003a08cc0ab83d1011e0d9c2a290fb267e02bc177881102e9055e1cb801d009205fc0ab818d030600dc0f0836b0afa12b425a82a70a6108161e382cd076e09ba0f0c3970466286c1f585f921f617cc534869f05de2044161855f0b1a0c3428c417f8ce2127c5ec4157809200740ea818d006e40e451f808d00de08cc7e584f106d6172c20781e1072e0fac518832e80db02fc50e404980b60e5c1cc801d0132060c1028211087e3a0c79b8dc91ea63d0476a802909022e4c8b18049126a138c3a0873904561ad437986ab0c923d5c03683ab20aa0a3c2ce817f02ae2732108c233042202bc0459033046600dc10cc2190a3d12668f5838f817a240a10cc1c7027e0bd48ae91af0cca2944231904109ea214a09fc13f03b22622108c2f90a3e29042368a510fb6448c7928ecf1e5a13d41f1914a840b075400e9039147e13c401b90331f960dac17c88eb04321c7c00d8519040a3f7a00ec05b073212640078183008a0074016863f0bb2155c7a38dc71e6639fc71584cb071e0d8c28682110e7a08ac186879f1e960b7c90b8f168c8738441418ecc8aaf18fc1cb80110306155c26c86430e4a02149ae8531097611bc32981031f961bdc51f8193032e260c13b85068ca748d418745578c7e011401683970022003c87d85a30c623f2c1b286f7235e064c32486210636155a31fc045005a0e5c0c1862d0c7e3d2c7a38e7f1e8638ac147921e8c9b38cc1478f5e8c7f003c3188fcb06ca46bc28f83128c63060c081462f89ea470a316c643095518ae19e85cb02a907de2f881f6853f0b7c14f45138052144a11cc68f04710f8e01483e28c434ce43a1461f8aaa3cb20ddc0230375144e01080251b190cfe289854f08ae156c4ad84a7067d168e33586630be50cfe2a7855b004e153c22b855b067e41e44d485790a423c822c0c8cb13ad0b364e08ab3059a2b122bbd2170b4615dc78c41cf8d26073a2bac4b10a61158e37b8bd88a273a1c79d8f5f12e63c7a231c463126913d633089291e5a176c798410b80ca0e5a081d2a702064a9c3e0810a87c7008c6cd4333866639e2008c01100890c6651f84f10bf90bde7198e8705063c7a0fbc5ef02aa05d20c1c089001e15442b5852b0a4a305c58e81f705ee0224005820d03ee3fdc2b583e30a5a022400785510306158c8ad853f0a822b4c9338318830702242b583e3071a1494296852b001e002c27a915b0a7e15045699267030513d60fb856b07c60e3458e852d011213d43608c65065d0f8e0fb8b1d182e15ac292852b0112003c2a883e305ef46bc2a180911fa2456c0cb86c105ee1f6c000851287c70224005820d07c61544044856b03ee3fdc2b1915b0a82002c29586a3027a15f417a9009031229422b1ce8f05ee158a1f1c39703ee15ac296852b0112002c1f186a322b604f49bd855788de0cb227ac00f005a0be427a43e38aea0e5a0fbc56b0112002c83181f707c60d9c2ab4319871a149429580890016060a0fbc089182e483458e81f703021a6c007856b0b0246bc11e915b0a4a14ac37b831882bf48ac0af445790c6115a201c001080502d629780b484730b6411c433183520cc22f1c59f0bc50eb62cf83ac826b06e409a461d8002255230cc00116d9184e2d586d68667009c1994035897600d22f2c1ab205d17462d587628b870eec86045ab8112002a2cfd3370015166601d80410016006a094c1df025111ee23d8dea88f311143e3433188f20cc212fc25f1d6116362ea8a788b030f8c8558a3e87c715ac2c08089001e2b4c044800b09e241dc47583e30ec516167e58a3e8b030e5c0fb915b0aeb15ac296846f065d15b66ff8e170436362a18cc4f120ee0c6481c45699ea63a0c79b84811da9158e3ed851283c7138c0f1400f801e01122adce7d1e7a089c6e2454f800237fc71a82271b15151e7138e7d05063c52294c6a32125016602a805904850e2e1cc838b08aa0e7a15fc2bf26b23eda28cc01b23e2))))) (q (q (q (ReplayFast.packedGroup 6 0x40841254319863217f4939429191f2074414882f2845323e4114435d876e0ef44b843599f4a3fb41fa435387762f2a049c093003505ee0bd82f080eb18dc2c780748697017c7dc43498a0a13542658f90868b28b47f082f0867f03fc20786650cd619c41e0406d80da09da185cafd16520b5c4ea42ef8902366a019c1b500650b7e02a830a859b01ec0398fb4853b0a6c07b40c1817a0a7204bc09701810b0e0e391628563062c25e42ad85620b0c1568a0885870b5c1698be08577185419242b180d22d9416c89f0855b0b5451742a786c61294245425d8b5a097209fc13f242109ee34b8649092d09e609481f484cf1aac2aa84a0849b153404a824c84ab0fe41fe8455204509460c080030bad093e3b4841a8473149c26042338a4228da10dc5a70946168210cc58520ed08462908681120908160008348827f108c09f419b888a264a0c6c06b144105960008f2882bb0a0473c4143951224341de8a8a82772bbc1de8924819f24cc1a5848f1835031e25d85748133026450440c38bb6078a056ca0708222832055c367077d026647483b9140901e60b2815d026101c670b8dff00df087471a401189223b5a004c05b0022084403780ad019e0ce410c8a490156031c015807100f22bfc34f82c506720224030818d013217bc2d985b1018605bc1968009101a213c42a882b10a2050c42681b10bd500264bd85d9003603040cd8be3027618741fa82ad087e137400484f90f321cfc1ad8204813343ec2f9809916a22f6210cc0ab015a08620f0c13b0559033e0f080cf00de1b142fc40cf80de084400880ab015a031c01582ef0b9601e403880cf03ae07644088325065e064458a41e183c20842109c5551c69081679e85551e65067e0b1815b0261031e03780110056011405580ad241a00ac81c8a3f018e0ac4080933f10cd031e51f81d5053604c400d813b018e09ea03bc03109ea01a2037c21100de067c00082f522ba199c331801112620ce405580ad0426078417e832d00ee086c01881d10446403453482050ace14f2111c4ad20fd086e0348aa105a226ea109c2f5002224c419c80ab015a3c9403c82fd00ee081406081c71425067e000806f05ea023c0088e7b04223c9c7928f2d19d202ac056807905fa0cbc81c8ecf0902458c2aa80310c8a3cba046c2791f7e0a7203bc4b303b212fc2db808c80df084c008802b042201bc8ae89310cca4d641a9406f802202ac19e802b00de075415d819f064901be19e8011015602b4015806f064a01c403b84ff0035084e000833d0022084405680ab042608660b382fc84270844162821303aa12cc0ec84bf1312210414f8853101a126c42585970b6e16fc85a860b109d084e00882f9042202b4055821900560054030821306a611b41fa4219840a084690a8010840b004401583d48183030421541e180f200420cfc089148201bc4298851101a212c11c8846831b0f4c53441838cd631f209fc9bd058e26fa062c3f907fa066c22a83e8815f13640aa86330a6102661fc85f9246a066c00d81d9011b0a7c420408b8ae21624036c0c50182134413a4031831a39ec712828f1e61008e3218e52803b0c344eb40118002008c008801d1b8e00c481988cb06e900c60088449002239fc0c19165008a00b4715828f00620e6a01bc6930be9008e0008023002239fc6e3803700223ccc73f8dc704363ba40c18477006308ac7a54023802239fc7938dc7006e00447a38e7f004608cc17c82ef1022176467a8f33003a2e4c39e87390f3e1aac50a8ed105563c5c01885f109b2142c1da825480633ccc26b8f4b050a485a011c023002200c201bc2271e9100c673f8f3317261d043798f470faa418c715402380223c9c17c82ef00223d1c2ec80111e66371c01184c906c61ce435587370e0a0a640c18e7f142a3b4415590630736114c78b8e2b0456099c7a54017940a282c1db8a088023016c0188017003a004401b8bef085e160201bc017027e00c2008c017003a00c41d880af002100c601b8031002e00748198580806f005c018806d015e022c00e903311962bfc1199027006e28fc10c89348063005c8138630802f016c046801706ca1b2c036801d006217e41be836702ea075c4c78934806300c4046801706ca1b2c0368183011e3ca4797861f0b3500c602d801d0a16023400b83a1013201b40c180310bf213640cf4031811e3ca479283e3071a0d74795401780b60234119806d03060784524801708020e7c2fc83eb11d6081200bc08d03c22924119806d003a060c01885f917b2005c83b82059306081200bc4d90a160ed400b912b15a500c679480311e490786036801d011e3ca47928a29006339ec26b8b930e7a1dec485842d071a107c79584890062112c31183c2811b0784046805b00da00741b383650422185c0478a288423002c10883890bf10846047851f1e51078600e808d00230e341bd801106ca0114016879c838f39ec71282831e2502360c181030ac2451c197406d803a01b40f0808d0d3e071c057808b0672060c1198cc3182a2f6453985f30b660844298838a8423143c1bc41e180da409c02d8631011a0a9c00e408d800202320e7c455221505064898aab077a2aa2046c2f500da023409fd027003a060c1b283b10a3e02bc6e48f37008a3a0c016822722c638bc7aa8313051e08ac7ab408da04e) (ReplayFast.packedGroup 6 0x8e06180430026000405c83ff007607ec0058023049e0d9407191c324b2043c1c7801b02820a842bf816902c20fcc1cb8fed00ae0c1a0a0c0c3008602e41ff80010026008c1b2824f03f6038c8e19259021e0ff45db846f04520b6c197410f80ba050414f8203040e44fc1ad8f231ba207c439b842d0eb20e5c90983ed1e9d038e7a38ed11e863d2c27185db04c1008e011840c80bb27fc73e84cb1e75004e05c80c303f6010c005801300ba083426c82f3020a4cd41d2829080bb030c05c83690026010c5d280e2804701a406885db0189004e00580c3007602e458e810f03f61544000836506d20ffc021833905d21a8c8ad81550a86050c29585d107b229440c88189032e068c0ce875b0026008c1f8913f00ba08544ff835b07c61cdc3ac810116ae296474341019d9a484c76940238eb61f2417b854707260f8c24584e30045004e81383390ad2040400580d10706068421280ed0026017489f8489063a08545ac8b0122c6421a0d0c39308de06840358dc505de36b20cec3d926760fcc636846f0541050e1d2825d0646287499d410f802a0f6c21041019e8e3b447998e7f09c627fc48d40e385e64cd42e840d19d0e458c79d40c5818a3cfa05cc0c30086002c05c80e30fa629cc50f85b117b214bc23680ab01a1038e05c8645018602e4021800b176e18e4324864104de0c8c07582f3067a000c8dd836a8173030c01d81fb001602e417480e3018e2a5c1b590e1020201940ce81f6820343ec2d1838b002a0e3c8d78cb881c71a6c24c40b9849e02e425580c301722a5c1b580c70076010c1a7827b000209540718327065e11bc874837481c744fc0fd90e106720b6c1a68fad043e05040d3806b01c60ecc11782fc81c70a5400582510716043c07181f1040e050a05cc0c3007607ec021800b08f210d405c84d904460bcc148836b02020e2a05cc0c3086a2c7423c803b0086002c000821904aa02e400d8a1d0716245c237839b06d5095612a829e84df09bc5db427b80020862127c27b204e1584197424b83d64382091c29f024508fe29383c0843321ac20642078bb60eba009c06901da004c20641f586ba49d41de8352832b06d41b841419eae3c6c1428e8281db03b479c4123824639f47138c4f1e29048e8b183331d1503b68b18e84818b458c74540c3818a030c2d880c5018611ec2f785f109b203b40048125023a048c0b7935d062e11bc0ca4123818a002c10640ed818a0bac00440c3818a002402d82e52072298409183f91fda2e94061829f028103461bf83fd06ea441450e40c5818a191410384ab018b00240918bb7040e0024091812502122a5c063805b01a2199c7e280c507fe0d940818f4b1e6639fc7a18f471c56176c012824e818b19e41b583b301890346103800900b6031c54b8123001603b41b280d101860f1408140d180720494906900d05ba11d41e283db0d4e0342076c2070012016c54b812300720424005836b071602c40fa824b01da0d241fe825507260a7c2318361042907d608e8125241a07d41708318840f002c10384d9043219c42a0853f20d6161c004904706d50866103918109b216dc3ad858322b60be40bd81230bda1f241c68218840f14b41558009023a0acc292852b065e0c9c17882bd040e305c11f8cb8840f03b411e820685570ce41a68009023a00e416e9039067e44e429282ab163e035c0bb433f801200e41a682b300160aac473832c855714ac292800905ba1a8c19c800b05563fb419f8499886a15ba155c52b001200e408e834d0d460ce40058c170ade000c0b9831b00324a5c00d423f855608fc12a42b3824600220d0ca5d14be0ee447e405d83420172068c2b30fc2006c0aa818101a20d0a0a8c5d302a10cce8b183331bfd125e4af8a04892319c4124448f825207e2130cf3304c23d1a23dc12320c50efe1df8b64836706cc86c80a288f310d48ad446987262cc202cc05922d9119658785fa88c700042b644278002156a1f4c3e9084d079e34081e68067000401941e185ae140a00cc01903c1117e2d588ae88bb01cc87640758a1201d2102c68504090dbe1b7846884831444120445b83b211920f4c1d703d11146005808910a1041e0cb81068897075427b44498992148a21cc59f22d5094e25882528867159410742e1802a0b82217c4a90ad5081e0eb820681db33140764387888a0e1a0f3c3bb03cd10ae19a847a884706a423c43a5874a15aa20fd0e11195106e3cf821a802726bc20b801287d30b6449f434b8322065c1a543e587160daa1eaca97018e178a02ec05d072d03ae075909480bb017400d4067898e019a061c0c31e850906120931e87a711c41fe43d1896e173c9c343cd8dc60f1e8288248876b0ed403443c38072006a1dfc1b512850ed618582d9139d06760ce86790ded024e0498b790ded030e7158f4b1cfe3d1c768828f01850ebe74382851e3d0d261a485051d5a131c754438989c6098205cc0b901c60e2218bc19d062d0e866ff91631c4d0e6e25b8374860f0cf408283068717006c049854a86bb0d744bc431786520cec18b438985e60f34327404180820e1601f8008869f0d3c353431782620c5c0c0437587e60dfc1f44225844a0e141ba89e0870b08943a58760870701a44a4841711c50d761ae897686ff1c3c1fe437995ee2bbc2238a4486eb104420b89d88497)) (q (ReplayFast.packedGroup 6 0x196c2de85bb01ca2fe41d3899a81cb13cc495851d02260394400880501f1044e45988b701f31ba47a887770899039604190d28097015402540df880239ec79281670585015601b8041001601542a4854504b90156072856b01be015401581fd0cce19c402180410646274419083e713ca058c9888073011a0afa072c04101be0154333866d03fa04a401b800b0b5e16a40d19051201e4a7a06fc05503fa0c8452589d680ab0c8401b8041001647fc02a855d13ad015601b8041001647fc0b1804102b600dc0218323005605dc63f800b05c60152022c045060a39f2022c029004a389a01bc473008a14b401b832105da00dc02080e50646494c4b68122808b00dc07280410646051c53f83210096494c0228fdf028101161fd8037806e0112024c45b057d00de0728321129a00dc020800b08ba03aa01bc3210a5e149c072894d00820c8c06f925305ee0124020832305ee00dc005846b03ea05fc320816708ca242c16a823681cb00dc02182f7006e4c4417b80e509fa0bdc00083230c4627947988f291e4a019c79640e581ca11cc17b8037234a07ac83083210441039623982f701ca03e4349822881f3039419080f902ce11cc020800b073a4164589824881f30c8c4f280e505ee00047978f311c4a3c9426690830e821bcc1fb8e7a81cb0c842398037044207b40898041001614bc0ca8b13045d037e296938f009503067158f33079e39fa02ac073059a0672022c167073d00de1e98159008a0c8401b83d305de1904060816705ee0c8c0cb80551216095406f80e480ab01541bb40e5832e0c8401b83d305de190406082d30c720bdc020800b0646095407286e304f241a407c8300808b090c004403785de0bdc1e9804106460c840b3816102b200dc098804501fa0022022c00b031e242c022894c831f199c33885f7060100de1e9815902c2059c33686670ce20bdc19181970482063c48582c1006e0c020c7c18f04f10bde020801305df0f4c0b4832102ce0862091c147024501e603c8a8308050bb67ef9340847f010400941f18082002c83241a383461a6c2d78089001608fa0d1c1a30a29025e0f886650cc6025a175c4d3195e41e439c84a70f290ba6000872684ab04fc1c0808e801f095400742e584aa120a038c25500e10b7e12a82de832b09540ca41ad84aa06b202cc25500b1030612a80c0815f0954057419f84aa067a0dfc255037d0b8612a83ca85a709542a9422f84aa08ba164c255061d0af612a844a8577095417e400384aa000a0bbc25502ed0a6e12a829a85670954214424384aa090a0c0c255030104c612a8130828704bc0a14097a2560f5c4f1408d84aa023400a809684af2a0c12b40b584aa02d201ac035064d0abe0d2925c85570b6430442a784aa06e4233429d888e2cea149d22d1fc241da148c06b14850046000801084b30964040804684371f54377879f05121774314821a85030fa424b8a1684ab0dbc03087a884a70a0490b400f870a003a0f9c4bb04a5038e3cd82548047008c24380e28333403425b81d5095a0f1c0f941078332041a13bc4c5054d033e7ff80ce84a712fc12942618b3e0f3204cc79b0539005e00b809883d316c457d41e3950e022400586950c9616b41b940c38ad6480c29480890185066e0dc88e482af16cc2fc415384fa098205cc447033501e600084371b96089c7ac4071837200fc0058039023a01e4472406f80de010c01f81b9086217645128e4f1e4e3d1c73f8e2b02ae00940f191111da21374806406f8086479c01f81b9024e00e407d933f00160e2c08140358372039c01a8127007e002c3084035807e0bb4175806f026e00d42d1831b00e2393c0738147017205060a08122817300fc06140718d3617cc2e385c523ee14ac0f4406f826e3be42f885ef05da00d401f80e7023a0af409b833b05d6051c00581090056013400d80b1018625ec0a9831b0cda1644727843b13be01c201ac0e7006a0004176803f0372039c218827705d63fb41a2830d017225ec058814702120a440378dff13be39f2148ce2d13be3cd2037c43b021227b40378e16851b00fc0059198850b4a7c1cc427184e22eda00bc03f0112005a13dc18b032e049a139cfe5051a106c39e426f83f60022134c03f01be0522007c485001d09860008f2284ab44fc0b3812102360a72128c3b506160b5416989e0847f16a41b9423983fa0022114c7570c95054e5928241030104d61b385d1072904660bc809d02a501160168045023204d2111c5f900ed087e7f691f5233d086612b89d6842b08543468f6e842b2bb43438aee841b275c00e82fb04e506ee28981ba840f1a4c07c85270919080e7f0840f092248b20fbc1fb056507c622783d709f6127433592f0835b060415782fe82bf08f40af41a38112004a087c10f1ea506867418e2f1eae0a3c206419d9f6e0bca0cac6410c7208fa0c8c521148d05be15d864a82ab03fc093414388861862057c66b0cc602ba0a0c2c91d121314743410f9d063c6c6ba8e2e81c709a40ca402384d2008c0d6897680af3cf48b18e88804709a40ca8a088027008c26c8001002602e402b85d90b9217c4539816f18560a4c1c48d0480af008c26c80130172002c25585ad06d208e2011c0b90046030c2e4801306ca28c406385a305d20b8c01d800b17c6496400d832f07be01cc237842d072d) (q (ReplayFast.packedGroup 6 0x2bca03fc089124a008c522806b0002431c56c91850d761cbc35c9011035646ac567831f158604b40a780c301a5008e0ae809515e6022449280d707722b640118acf036e121c102873100fe0d9422f87870a3e2ba4220896681af02545798089124a008c56781b7000200dc57b82050e62431435e844115d2117c0ba40958002121c020813b00c9008e243802302ee249409d83b915e6024606b8ad88047008c0ad8af2804705740de852102f62a741c28925036a008c04a80911df102560da852110a6018416681e715b2025409880918272280c574402382f62a741c28925036a06f4048806100f601cc0f38ad9012a3f2c011837d25260932048c9cb02f62a741c289250d1a06f424388530cae10fc220831d15d2024409c813102da33ac07780cd0872425c16282f51296041428f417b94a60c74561417781122bcc1db90ef15b105d681f8ad882b7022449286a30002056c0324163848a2bba0aec03715ed01fe00088530c2206e4073846f024e00e406182c5054e066c567807f00c21a440d9415b877240dc56c409d8112249437390c520b60ee404e8ad908460d94571411995de022449290c520b60ee456c8fb103260d9428f80390c2503ce0ad8af7148a04641e280f2823310f40ad40f395e62af40328acf19961cc436d89cb035210f449283bb15b20d945b98ae315d203cc22281190661056e5798a45159e2bdc5778b41124a00fc1bc800120b6431428f83b706ca2b62069c9cb01a629120acc32702a700dc192414580e61164134828c81530514054815d1d15052e50f846d03d1007e0dd85131b3e007c702414183064cb209fc6850c361f12094c607224241ba060c00100cb01947998e2b1cfe03041438f16818301942808e7f1e6638ac0138f4714ce1ce435580c11e9616240948ed1142a176482080710746114c0e8857a825307ec84840c18182019603283a308a6044e02086d480cb054c7a28f331cfe2e4c39c86ab0e7a1e7c0148f471e8633cc28d80651e9605042ed84df09c22e7425086270c4a04a2032c23f09b239fc799916317261ce435580291e8e132c7a18f27027e1784623827d029600b476884a109ba3c5c0ea8551017a162411580650225054e7998e7f17261d0437980291e8e056479383ab02a5056673f8f471e662e4c39c86ab02b2056c0fb8ed082b73ccc01484cb09c628547bb81410bb215443168f4a82b33ccc73f91630746114c0178133007e0fc42bf829482a70fc47a5414b88ee0fbc7a541419e6606147a1413f9282466c53340fd81fa3f72045c1c3019e09ec045413780720d5a089c09304c20a4a04bc44f012d02a614581528123064c158408f8002389201ac035065d008e27882bc802f0b1412d8037064e044c04782c50ad6305c0fe81ef03be024412d8001011221e458e8b7d04a2020409b914f0a4a008c15685d104da0c6c0ff88cb046a0cac38090150d7a1ca48d580a90772005c5af82d7179d044e04882c504b62792087c3b9050103e600583e481230b14044800b0d36024425b84bb096205d429c40918112002c162842e811f15ac162808f0d36096c09f85cb0c56263426c85cb131a02240058c17085e02442c483d0811f0b1412d808e81bf069416b92f481b7061c3e740cf838603f441240258bb6009414783f722221bbc253879f186902e603d80730d6502d6044800b071502b612181cd057502ae0008f61043a3bca053c20901722664221899e814700c4202400586aa1d0436381e51d02001413f83411cf10236028914480e3191c322804100e200743834071806e052432381d90cba0e52025cfbb092900f6116803d20a100de0258009006e18d40dc847101ce00dc04680ab00e2029a046c037011a11c4073832101f218f402583230b62028c2da81e3015a0104005846b059a06e401580610212002c14d8127033e006c16282f1035a11fc03f855f021e085448e81b309d1023623880a3006e16d40f185b10b5a06e4025804100160c8c333832123fe2de4046867101ce06e44ba817b01b60b3409340ad806e16d423880a30096010419181e31c9d02ae0c9864702d9028e3228036810f02d40fe4055891e07f2025c0370c8a00dc02a80f90156000402580370b6216b4239804300820c8c23583210146021c2ea89e504ea037a043c46b0646010401b804308e616c4025800101560c8405180230b36069c05690e30e621af406782ad028227940e286e104b2021c1258224819f21ac20081670296071a051c023058a0bcc2ea82b5034e0e7c030819f00fe028c35d872f019e02b649780ad0826105c5eb40e59e423a241418e34815700dc072804b0b5a16d4239804100160c8c235811303ea02ac1ca411387460c848c440e581ca000402580370b62010c0208323022621e448f8141846e0ef416c82d513e5044e01b80e5000216c402a8041064611ac02180230b2e044c3f9412985d21e82091c2e90fad039601b85b108d60c8c02580010082010c01182ad019e1cc435e872d0e2a01542cb80e501f216e437582371836267422980611722481c5a2807f02fa092c1548bac81cb010c01b85b1064611ac1568001009611cc02a80410046165c311814701ca044e11b86eb0b7203e631e86350301039601182ad019e1cbc3d287310e9e1af40728c1b133a2fec2e190d10dc103962cb85e90dd6) (ReplayFast.packedGroup 6 0x1740448551002e01b41b18f3b1b8a3cdc2f0810d169d01b63a087390de61aac3288e831d0e1784250405f9c5e023c6c58e271c66295c2f0849280b716b406340559d123d847ae80251c6900fe018857f015100e67d6827b00d900ce47b899f082e2692011c9691bfd00667d18216801b08fc01f90090d3e1a8c01984ab003200341fe4019807e402434f86a3006612ac0638a970cc61994020800b204e008c073832d003204dc01c831b0086090c02d80490daa037201ccfad01fa02f41608343008600e43f04023807e402434f86a3006612ac03a831d0956031c0008022807f00cc020800b030e070c0de800900be01542fc80ef09b200fc11582a112fe0cb202ac05f038606f402a8075943a00641bf405580660154255405f8082002c0e18009001a0ff41fa85870066136402f8a9703160f540fe81f917de12aa02fc6a3027900ce01b86450d3240240e1800900760412011c22309ea018c0548068801b11b400c800d0012036c13d80c30386049c01c82b3201203ec3338032801b008c804818b0019008e23686a3152e199c331803b00320e3404080410016008c1b583e51f961bdc00a8193032e46bc02f84d90216032a02fc46f071e141a011c6a30cca00ec00c838d01020104005846d204e0e4c1b280230a1a07241fc928d06a2102c16f402380160d2c20783eb00f10036804846d204e0e340408189001a024c8ad80c7152e00ec00c836b00be19ac20485d500460fe202fc189030e0104005838d072606042078075251a0c5402f40938082002c33880010afa024c2958a510279024e0df8048801b0e340408019206e1bdc338800d037e088a040c69f2012062c2fd933f0ac501562d5852b04b6030c3518c17065a04f40049009211a01540c4826d059d00fe34f8464803308fc1f8846f08da0fb41c6803f008217e400c808108f21562040d0271fc208e49168a7d00f30004024c62f00c90066016804100160d9c7e5836508f208e49168019095e0124152820e809301e4152804880f31994338807920110066063808501260e3c00c832c80f306240c58203197900fe23683ed01d2030c0e180e120121994333904700672a5c01f80f880470eb402a40138066056c57680790046004c20b89c908222b8408180d315ea02040a38683070a248c0da82dd156e2aac07a859d158218045738291070d00ce081815b15da01e40118013082e27240e1841115c2034c57a8081088e0e1449181b502aa033455581290c062b043008ae68027040c0698af502b62bb4040844700f2008c1c289230bca1e043d88aab20ae181457380130065040e08d80790046056c576841115c22b3404080d315ea0e14081878f0539040e1b28102823702040698af5159a056c576844700f2008c9cb8aaa8103290c03c80231556020408d82d70596272455b80e7019d046e04080d315ea2aac03c80230b3a056c5768385124606d408d89c9082e07842208ae700260f843f18ab722862b82009c15b15da0e14009411b8102034c57a8aab148601e401180e7019e0c7455b80f51581004e0818013023502060698af5155601e4011859d1486056c5768acd01020b540e589c9185e2b840a08ae6810301e40118acd05b2056c576841702120be40b2406f81ce01ba03cc079018100ce223803280f30514000815b15da034c57a8683070a248c0da84510206046c573860500f2290c14886e7025e28841c38acd0da6165c3b783091202440455b83c906da0fe41cc8fcb005e05241c58a9b06ca14cc040842b15c101e60698af502b62bb41c28103028a046c57384410002248c0da846f260e0e540308aab06fa01e4566813f1d0a0a3c7184079863a01e20a2c00101a62bd41c2892302b62bb40da851b028a052c573844118d22b3434f81bd047e40220a5c51b028a034c51e8531047e055a0a2c00102b62bb40698af50d060e1449181b514860a442238905234e1b645738ad704622b02069c45101a604b62d8869302961e2411f820681a704b44e4803702b62bb455580d303861a64236831f158240241c289230522290c55582dd156e09940a28ae726c228820a2c38512460a44000821f02763702069cacd02b62bb40a287730e621af436d8385006e290c0ad8aed12461144148818d12c62b9c0698ad6825b4acc1c2803712460a440ad8aed0046105c0b2815b15da11441c28109006e290c011923d15ce05c420b8215124606d417c831f0d322b04867812d15ae053c809939882b711845988008828b0b1416a82c7004614d455b413b801e451209cc55500c904d616882ae824308cc51940138026146c005845501a643ac1bd8779150a43a409a8af515362b0484b82010476290a08dc4550545026601f812102360262098c4f5004502960a280a4823302ac745407f896201fa05ac5410169043e2e681f2821701c43ad4107835e0aaa082c46d04e103ce0c4810681df2cd410540a5870a485202cc1d700b10276436810f0721025606885dd018902460638a97021501fe25d85890149008e0118aef204e008c577856100fe008c577914701e501fe0b18023804601fc0008091159e0274079403380662e240bc853b0f01024603f8af700462914000809515e60224492806b234e024204ec023090e01fc1bc8af7148a027408c8ae881af42bc8c240d388da231203fc07f012a)))) (q (q (ReplayFast.packedGroup 6 0x645c340418072013c02d80410071013e0b38039847e1aa2016c23f0012366c6ba8dc1005308fc00e807102b200e41964027a28e11b41f98037176e02fc01381d301c603d402f804d009e02b2013c00309c9004e7af8031004e006411f80090272004a013c0311d160a7c11f8009044e374411f80ab056e0c3403d400f822e0342004cf551e7a009c797800f1ec23a24004802d1eba310c13e8f2100e2116c005804d252e090c07c4027801e3d8400480e30d51003e7448029001e3b5c7ae84e30309003e744800903ee11dc797400b803a1072004c00b1eaa3cf4004805480173d5471a8f3d0086009c0848f5d0622299c3a086f31d12015402b87d501ca3cbc038800b1e9a27b40a38129003a0cb2005c04301923f7c005800f0039002671a80091e5e26e47444009801238d401381fb1eba3a2402b8ed714ce039439c85890d5601c450a85d903a201fc040832f064e0bcc039826b0b31020616d834d1fba09d414d812e80ff0074106807b85b6056203bc7370e721d643558f77020101be2ed84a080b70a9407a404b85920742024c07300f602942cc816b00960122029c009009601cc0b585990093012420c81cf1771012e1f8804900060e7c029816701ed00860258a5b00b600645b380010041016e02d914716d5016e0258a5b01ba00645b3805b0776020c29b825e80b700645b380dd01820ef45b2856100322d9c06e80c1077a2d945af8b7316c6296c8a3821116d5012e2b08b65018203741de804a8043051c5b280dd004244b45b5402194b6049c5b2800301ba01ac02d8b5f06ca2d8401080690b621a4c0b7843f2199016e06b8adc80430ef420885bf080e05f4010404b80322d9a024c0030729011e07381048083039c04c4017802e08aa010c3bd0096011a006cb8701b62c042738b7e800f093c001c0490006001c00b823f00b6021a003c00d0092149c11f846d0a5e000400183f306fe001c0fe84eb09de0b4a003c96d0c4603bc06985930ae6162c05480c50b4a1ebc3d987b50e0a1cfc379835b1cfa3c540ee80070042010c2cc82991b8a03cc0204049800201bc00b84ab047e01dc0378017095608fc006832f009211bc8dd80ea80df08fc2fc85b1002e00340ab8085015e1b1465c832708de0d642e580b90121000e00b823f00fe000c004806f144a1b12001c07f002e12ac03f863b0006149c0874003802e02bc001407f847e17e4000813080f3028c018809480bf1a648494059944a00d201dce4500be38ca01cc46f0a360c7410c40338072409c01940398066037c3e187650f1602f409980b50072031c02180c28073022434485c1082e24842f384c7011206c420b8a27087e165c078803919521c5c36783dd022100e604481b1082e289c21f85970d1204dc04980a7181a0ff406681350d921c4401c9259010100e62bc811f079202dc8fa875901aa1ebc09585a4806702f409980b500fe00e406381070e5a0164019803b048a027201dc039018e02d405e813301be01fc083872d00b21054040809700f20d940658715149e098c34585c1066a14dc09185ff0c1a035412780c31f32061c1d4831b0076028202cc6cd01e206bc08a4039807206e41974039816a0f1404480e9082202042f680bd026601fc3b987310db603840aa8039019a039c02c809301360ca2074c0bd02660594070c04305e1037e05e8133016a1ccc06f807f0c121dcc0d480890ac2024a06fd027011202f409980b501be031c07080e902c903860e186dd0822020407080e985ce030a070c5ed01fe055401c80cd01ce03840058093065a0b7c04dc937013601e206fc0b5204e02243688719017a105c0788a4f026e024c06f80e8826f0c74074826501a904ce05a82cb01d1017e10980648017002c1e140418082017a019c041006504be020929480930104024412d801604b2048c00b012104a6020813a814b002c05240a78082029a046c041011902e600580b8815b010405640e38082038a075c00b01d5049e02083be823701040a4410f80160972085c0410265041600584588207010428b40a18082028207ec00b0cb903ee020913881f3010489f40f78082451207ac04101ed03be005860e80fb010403e40e98082253a06ec0411285036e02089488037002c00d40d5808225ba069c00b0981032e0208986818f010447b40c38082249a05ec04112c102d602089a4813b01044d140938082243a044c041133d0206020899080ff01044be407980822662005c041001501d601380d50d861cf4692902b1eb901b600c801280bf01cc0e6829a80bb099c39c401f8aaa2d5a00cc56b002f14942958089001608fc00c801f008607f401d84f10982005c32a8015016a0c0a00bc5250a56022400584f109820034296922d0a8601741978161002d0176278815f193e043c2fe4017801a08fc292852d065e005c485823d02d208bc87e8432803f0064296808920c600344884019847e14ac29685250032007c0008089001611f4006800904460c0403f9122803f0004044800b0aa239ec7968f2509023b3c278806d09810066292852b0112002c11f804303fa00ec278824f08fa0034260801f0002019403680170a2e45140a48fcd009a02d4856836b013a0064261401f8a4a14ac044800b047e07f427884c108fa010c000801f0aa2017c02e806d880a071c2c480a280bb) (ReplayFast.packedGroup 5 0x9ec01180270086000400484cf033200443288d111d0d009e067832e80470014015801d03e2005600a804702350076092811d003a05cc002874900560a6c00d807d0ac205ac01b80fb05ca002c1bf82c90096016c2b38419048d0076002800300560474092829b00fa002c0008009002e006c0588147021201d421d40178002008a001c4690005002e00280e7005e040c07a804d048500160038001084e0f8c00284571be600246d385db0016299a002c005000e005c01c801d00b200140038017007200742a780010012369c0848027044e00b2013c9d703a20ae401c854f000200240848d9b004e00cc87883eb0062109a019c32f05ce06440364027828e01ac19782e705ba00cc290806c803b153c0008009000a04243238071004e02cc2138075066e053200bc0070d52005c002800708020004004854f1b4e178400e808b004e09fc01d401d800200240ac801d004e09fc03485b1006900ee2a780010012009c05984011b4e13143dd84268063079474040278002009a00bcdf3002e0c4a014c4a10a42019a005c0670e7214841a34005800e0004004800d084e275c6f980290802002c6cd80310a9e0434002806b018e148402b40318002002c6cd8427001237cc1aa873d0f3e00a420084cf13ae003435484570bbe094c73c801d00c60cb425d816904ad002e0148401084e26e42a780010012089c8b182970516370400584568053109c000800907c6359c53387390d5600a422480011ace04e40044029873e000421383e31be60024290802908ae40ac39c86ab00de359a014c001001237cc01c854f1ace0fac00083e314ce1ce43558521099e09bc014807716ae128420a8e531aea3b32013ce79044e3702010c5df00bd00664c58e78801b451c01d803108da001c00c8037001a0084013861503d201a44358601007a105c02780db0dc20d945b7403d935627c40a189ee804f054c006c03b08da001c00c8037063e04b4034886b008216d42d6821902364d7c1fa83c907ae009c20b8b59001a00f464f80f6804f01544d5802713e2279c0e089ee808311b400383fd01f20e7a01dc031000e00dc0008dc9011a1eb2018c061000e1392013c9f10fba0ef402a4019804e00dc00c811b01fa1f4200cc01900e200040668031038e191431a863d0c8e16c42da85ad073a275c2c08fef20b2054405d403184fe0a240388e78803300dc00c82a501ea009c1f88007073d006600c8001011e00c46ff827d00e2388a018c019000200c200cc019000208fc0048e330c4637fc0ed8e27007609da00cc041004d003600c800c80bf0064090405b80320d3a02bc019013d015600c89f2809f)) (q (ReplayFast.packedGroup 3 0x38c005800100120044000804520561ce435580150026031200ac5db005100460008e7d1c4e009479f400b8006001407c800b000201940228011000a00ac08580a1011a1d242b0828500920ec41af836505c1004600080090f5a18741f3843b14ce178402e400b800609bc00280e300020194022800b011a1584142841f00a5002e00080090c3a10ec00f80108007002c000800500060024015801d002a006c028801707ce1eb408480450876133c1b187410d8e03640118623004e04640388018804f177c13940238002001400180090056007400a801b00a210ec267800b008a1eb400b83630e721aac3a086f307ce) (q (ReplayFast.packedGroup 2 0x25b4006857f02260fb43d6811907ce10ec2ef89b720f615da006c0050002002c001800f007e002400685f901460e8406281a1021a0082008c003000a03e4005800300020014007803f001203b4051804501a201e406282eb1cfa086c713400f80020014071800b03420044000800b000a038c0074011800a) (ReplayFast.packedGroup 0 0xe001400080090006002c007803f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35114 : (runProg 6 (evenMask 217) (s35114,get4 s35114 0) p35114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h94 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R (R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108) u116 116)
  have u68 := (R (R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108) u116 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s35114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4033,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1025 22),Z4989,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2192,Z5853,Z2192,Z2192⟩,⟨(R u63 Z3125 63),(R Z7040 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4418 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z5181,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4756,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1466,(R Z5427 u90 90),Z1466,Z1466⟩,⟨(R u49 Z2706 49),(R Z6387 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z7432,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z738 15),Z4878,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1905 102),(R Z5578 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2935,(R Z6703 u116 116),Z2935,Z2935⟩,⟨Z3759,(R (R Z7679 u108 108) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4110,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1088 22),Z5045,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2300,(R Z5942 u116 116),Z2300,Z2300⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨Z369,Z4530,Z369,Z369⟩,⟨Z1361,(R (R Z5222 u20 20) u90 90),Z1361,Z1361⟩,⟨(R u49 Z2509 49),(R Z6227 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z603,(R Z4780 u20 20),Z603,Z603⟩,⟨(R u94 Z1536 94),Z5458,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u22 Z2768 22),Z6436,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3594,(R Z7499 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R Z2988 u42 42),(R (R Z6910 u82 82) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3826⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R (R Z4198 u20 20) u90 90),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1171,(R Z5069 u20 20),Z1171,Z1171⟩,⟨Z2351,(R Z6064 u98 98),Z2351,Z2351⟩,⟨(R u94 Z3218 94),(R Z7113 u108 108),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5255 u20 20),Z1392,Z1392⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6286,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3412,(R Z7288 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R Z4814 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u127 Z2840 127),(R Z6546 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,(R (R Z7541 u88 88) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z789 79),(R Z4929 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5702,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z6946 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3863⟩⟩,⟨⟨⟨Z247,Z4346,Z247,Z247⟩,⟨Z1202,(R Z5112 u90 90),Z1202,Z1202⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6114 u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3247 63),(R Z7186 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4736,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1428,(R Z5300 u20 20),Z1428,Z1428⟩,⟨(R u49 Z2596 49),Z6344,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,(R Z7381 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u94 Z709 94),Z4837,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5536 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2882,(R Z6619 u116 116),Z2882,Z2882⟩,⟨Z3719,(R Z7566 u88 88),Z3719,Z3719⟩⟩,⟨⟨Z934,Z4964,Z934,Z934⟩,⟨(R u106 Z2119 106),Z5748,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3091,Z6981,Z3091,Z3091⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,Z5008,Z1065,Z1065⟩,⟨(R u99 Z2229 99),Z5857,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u63 Z3137 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4454,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1302,Z5188,Z1302,Z1302⟩,⟨Z2465,(R Z6184 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3270 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z565,Z4764,Z565,Z565⟩,⟨(R Z1470 u30 30),Z5432,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2731 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,(R (R Z7469 u104 104) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z743 79),Z4889,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z5582 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R Z6884 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R (R (R Z7749 u98 98) u104 104) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5049,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2316,(R Z6036 u82 82),Z2316,Z2316⟩,⟨Z3194,(R Z7087 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z378 u4 4),Z4542,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1366,(R (R Z5231 u20 20) u90 90),Z1366,Z1366⟩,⟨(R u49 Z2522 49),Z6236,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4799 u90 90),Z618,Z618⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5462,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2790,Z6444,Z2790,Z2790⟩,⟨Z3614,(R (R Z7507 u88 88) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),Z4906,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1999 u35 35),Z5645,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2992,(R Z6915 u82 82),Z2992,Z2992⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4222 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5088 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6083 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u94 Z3223 94),(R Z7157 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4698,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z5263 u20 20),Z1397,Z1397⟩,⟨(R u49 Z2544 49),(R Z6294 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7293 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z676,(R Z4822 u90 90),Z676,Z676⟩,⟨(R Z1630 u30 30),Z5506,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u127 Z2849 127),(R Z6555 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3682,(R (R Z7550 u88 88) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z793 79),(R Z4934 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z6954 u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u22 Z259 22),Z4362,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1260,Z5136,Z1260,Z1260⟩,⟨(R u102 Z2389 102),(R Z6130 u98 98),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),(R Z7190 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4740,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1438,(R Z5305 u20 20),Z1438,Z1438⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6354 u88 88),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3467,(R (R Z7404 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z716 94),Z4845,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z5540 u90 90),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6660,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3726,Z7577,Z3726,Z3726⟩⟩,⟨⟨(R Z941 u20 20),(R Z4968 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2135 u97 97),Z5824,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3095,(R (R Z7017 u104 104) u108 108),Z3095,Z3095⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4066 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),Z5031,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2248,Z5861,Z2248,Z2248⟩,⟨(R u127 Z3152 127),(R Z7054 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4482,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1309 u30 30),(R Z5211 u20 20),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2477,(R (R Z6208 u82 82) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z588,(R Z4769 u20 20),Z588,Z588⟩,⟨(R u94 Z1480 94),Z5440,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2739 113),(R Z6398 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R Z7486 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z747 79),Z4893,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),(R Z5586 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),(R Z6896 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R (R Z7767 u98 98) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z5053,Z1133,Z1133⟩,⟨Z2327,(R Z6046 u88 88),Z2327,Z2327⟩,⟨(R Z3203 u30 30),(R Z7091 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z406,Z4630,Z406,Z406⟩,⟨Z1375,(R Z5236 u20 20),Z1375,Z1375⟩,⟨(R u113 Z2527 113),Z6246,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z7274 u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),Z4805,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5486,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2801 u86 86),Z6464,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3618,(R Z7511 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z765 15),Z4917,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u99 Z2016 99),Z5651,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u106 Z3003 106),Z6930,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4242 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1185 22),Z5097,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u102 Z2376 102),Z6096,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3234 63),(R Z7173 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z465,Z4714,Z465,Z465⟩,⟨Z1404,(R Z5267 u20 20),Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z6304,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3439,(R (R Z7313 u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z694 u30 30),Z4826,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1648 94),(R Z5516 u90 90),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2859,(R (R Z6560 u98 98) u116 116),Z2859,Z2859⟩,⟨Z3688,(R (R Z7557 u88 88) u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4953,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2105 u42 42),Z5738,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6958 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3877⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4378 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1280,Z5146,Z1280,Z1280⟩,⟨(R u106 Z2393 106),(R Z6159 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3257 127),(R Z7198 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4747,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1442 u90 90),(R Z5309 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R Z6364 u88 88) u98 98),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3495,(R Z7409 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z727 15),Z4851,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z5563 u90 90),Z1886,Z1886⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6675 u108 108),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3735,(R Z7616 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z961,(R Z4975 u90 90),Z961,Z961⟩,⟨(R u106 Z2181 106),Z5828,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3110,(R (R Z7028 u108 108) u116 116),Z3110,Z3110⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1080 22),Z5035,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5867,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z7069,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,Z4502,Z353,Z353⟩,⟨Z1341,(R Z5218 u20 20),Z1341,Z1341⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6220 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3294 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4773 u20 20),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1491,Z5450,Z1491,Z1491⟩,⟨Z2750,(R Z6410 u98 98),Z2750,Z2750⟩,⟨Z3579,(R Z7495 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),Z4897,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5604,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2969,(R Z6902 u82 82),Z2969,Z2969⟩,⟨Z3799,(R Z7828 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z4174,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1154,(R Z5058 u20 20),Z1154,Z1154⟩,⟨Z2344,Z6054,Z2344,Z2344⟩,⟨(R u94 Z3212 94),Z7095,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5245 u20 20),Z1382,Z1382⟩,⟨(R u113 Z2533 113),Z6272,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R (R Z7280 u82 82) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z648 79),Z4810,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5497,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),Z6492,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R (R Z7527 u88 88) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z785 79),(R Z4922 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2039,Z5684,Z2039,Z2039⟩,⟨Z3018,(R Z6939 u104 104),Z3018,Z3018⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4318,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨(R u106 Z2381 106),(R Z6104 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3239 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4723,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R Z5290 u20 20),Z1413,Z1413⟩,⟨(R u113 Z2572 113),(R Z6324 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z7319 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z703 94),Z4833,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5528 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2875,(R Z6566 u98 98),Z2875,Z2875⟩,⟨Z3697,(R Z7562 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4960,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2112 106),Z5743,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z6969,Z3071,Z3071⟩,Z3881⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4409 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1286 u90 90),Z5169,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4751 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1446 u90 90),(R Z5418 u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6376 u88 88) u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3530,Z7421,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z732 15),Z4856,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z5573 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6691 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3745,(R (R Z7647 u98 98) u108 108),Z3745,Z3745⟩⟩,⟨⟨(R Z969 u67 67),Z4980,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5832,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7036,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4034,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,Z5000,Z1038,Z1038⟩,⟨Z2193,Z5854,Z2193,Z2193⟩,⟨(R u63 Z3126 63),(R Z7041 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R Z7210 u82 82) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4757,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1467,(R Z5428 u90 90),Z1467,Z1467⟩,⟨(R u49 Z2707 49),(R Z6388 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7433,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z739 15),Z4879,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1906 102),(R Z5579 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R Z6704 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,(R Z7680 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1089 22),Z5046,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2303,Z6030,Z2303,Z2303⟩,⟨Z3177,(R Z7082 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z374 u4 4),Z4534,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1362,(R (R Z5224 u20 20) u90 90),Z1362,Z1362⟩,⟨(R u49 Z2511 49),(R Z6230 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R (R Z7251 u82 82) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4781 u20 20),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1542 94),Z5459,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2774 u38 38),(R Z6439 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,(R Z7500 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z758,Z4902,Z758,Z758⟩,⟨Z1980,Z5638,Z1980,Z1980⟩,⟨(R Z2989 u42 42),(R (R Z6912 u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3827⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R Z4202 u20 20),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1174,(R Z5070 u20 20),Z1174,Z1174⟩,⟨Z2352,Z6078,Z2352,Z2352⟩,⟨Z3220,Z7116,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z447 65),Z4682,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5256 u20 20),Z1393,Z1393⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨Z3417,(R (R Z7290 u82 82) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R Z4815 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u30 30),Z5503,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2841 127),(R Z6548 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R (R (R Z7547 u88 88) u104 104) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z790 79),(R Z4931 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5703,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R Z6947 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3864⟩⟩,⟨⟨⟨Z249,Z4350,Z249,Z249⟩,⟨Z1235,(R Z5113 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2386 106),(R Z6116 u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3248 127),(R Z7187 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4737 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1429,(R Z5301 u20 20),Z1429,Z1429⟩,⟨(R u49 Z2598 49),Z6346,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7398 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z711 94),Z4838,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5537 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2883,(R Z6620 u116 116),Z2883,Z2883⟩,⟨Z3722,(R Z7573 u108 108),Z3722,Z3722⟩⟩,⟨⟨Z935,Z4965,Z935,Z935⟩,⟨Z2121,Z5750,Z2121,Z2121⟩,⟨Z3092,(R (R Z6996 u98 98) u108 108),Z3092,Z3092⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4046,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1070 u86 86),Z5009,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u99 Z2230 99),Z5858,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u63 Z3139 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4458,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1303,Z5190,Z1303,Z1303⟩,⟨Z2467,(R Z6188 u82 82),Z2467,Z2467⟩,⟨(R u63 Z3271 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z569,Z4765,Z569,Z569⟩,⟨(R Z1471 u30 30),Z5435,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2732 113),(R Z6394 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3563,(R Z7472 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1923 u97 97),(R Z5583 u90 90),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2952 113),(R Z6887 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4122 u20 20),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5050,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2318,Z6038,Z2318,Z2318⟩,⟨(R Z3199 u30 30),(R (R Z7088 u88 88) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u68 Z380 68),Z4546,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1369,(R (R Z5232 u20 20) u90 90),Z1369,Z1369⟩,⟨(R u49 Z2524 49),(R Z6240 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7255 u82 82) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),Z4800,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5463,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u102 Z2791 102),Z6446,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3615,(R Z7508 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z762 15),(R Z4907 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,Z5647,Z2001,Z2001⟩,⟨(R u106 Z2994 106),(R Z6916 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4230 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5089,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6084 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3224,(R Z7166 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z455,Z4702,Z455,Z455⟩,⟨Z1398,(R Z5264 u20 20),Z1398,Z1398⟩,⟨(R u49 Z2545 49),(R Z6296 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,Z7305,Z3433,Z3433⟩⟩,⟨⟨Z680,(R Z4823 u90 90),Z680,Z680⟩,⟨Z1631,Z5507,Z1631,Z1631⟩,⟨(R u127 Z2850 127),(R Z6556 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,(R (R Z7551 u88 88) u104 104),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z794 79),(R Z4935 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2095,Z5728,Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6955 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4366,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1273,Z5143,Z1273,Z1273⟩,⟨Z2390,(R Z6132 u98 98),Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R (R Z7192 u82 82) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4743,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1439,(R Z5306 u20 20),Z1439,Z1439⟩,⟨(R u113 Z2633 113),(R Z6356 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z7406 u88 88) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u94 Z717 94),Z4846,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),(R Z5541 u90 90),(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6663 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3727,(R (R Z7613 u104 104) u108 108),Z3727,Z3727⟩⟩,⟨⟨Z948,(R Z4971 u90 90),Z948,Z948⟩,⟨(R u106 Z2168 106),Z5825,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3096,(R Z7018 u104 104),Z3096,Z3096⟩,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,Z5032,Z1075,Z1075⟩,⟨Z2249,Z5863,Z2249,Z2249⟩,⟨(R u127 Z3153 127),Z7055,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4490,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1310 u30 30),(R Z5214 u20 20),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2478,(R Z6212 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3291 127),(R Z7225 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4770 u20 20) u90 90),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u94 Z1481 94),Z5441,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2743 113),(R Z6399 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3574,(R Z7489 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z5587,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2958 113),(R Z6898 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,Z5054,Z1135,Z1135⟩,⟨Z2329,(R Z6048 u88 88),Z2329,Z2329⟩,⟨Z3208,(R (R Z7092 u88 88) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z414 1),Z4633,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5239 u20 20),Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R Z6254 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),Z4807,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5487,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,Z6472,Z2806,Z2806⟩,⟨Z3619,(R (R (R Z7524 u88 88) u98 98) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),Z4918,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u99 Z2022 99),Z5660,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u106 Z3005 106),Z6931,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4246 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1186 22),Z5098,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2377,Z6098,Z2377,Z2377⟩,⟨(R u63 Z3235 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z471,Z4718,Z471,Z471⟩,⟨Z1406,(R Z5287 u20 20),Z1406,Z1406⟩,⟨(R u49 Z2549 49),(R Z6310 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z7314 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z695 u30 30),Z4827,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5518 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2860,(R Z6562 u98 98),Z2860,Z2860⟩,⟨Z3690,(R (R (R Z7558 u88 88) u108 108) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4954,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u42 42),Z5739,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),Z6959,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z4390 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),Z5147,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2394 102),(R Z6160 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4748,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1443 u90 90),(R Z5310 u20 20),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2658,(R (R Z6373 u88 88) u104 104),Z2658,Z2658⟩,⟨Z3496,(R Z7410 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z728 15),Z4853,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),(R Z5564 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R (R Z6679 u108 108) u116 116),Z2912,Z2912⟩,⟨Z3739,(R Z7617 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R Z964 u67 67),(R Z4976 u90 90),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5829,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7029 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z3995 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4098,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u22 Z1082 22),Z5042,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5869,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z356,Z4506,Z356,Z356⟩,⟨Z1343,(R Z5219 u20 20),Z1343,Z1343⟩,⟨(R Z2503 u108 108),(R (R Z6223 u82 82) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z594,(R Z4776 u20 20),Z594,Z594⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨Z2753,(R Z6412 u98 98),Z2753,Z2753⟩,⟨Z3589,(R (R Z7496 u88 88) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),Z4898,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5605,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2976,(R (R Z6903 u82 82) u88 88),Z2976,Z2976⟩,⟨Z3800,(R (R Z7846 u108 108) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4178,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1155,(R Z5062 u20 20),Z1155,Z1155⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3214,(R Z7100 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),Z4642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5247 u20 20),Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R Z6276 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),Z4811,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5499,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6538 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4923 u20 20) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2040,Z5685,Z2040,Z2040⟩,⟨(R u63 Z3019 63),(R Z6941 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1196 22),(R Z5104 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u102 Z2382 102),Z6106,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4726,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1425,(R Z5291 u20 20),Z1425,Z1425⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6336,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z705 94),Z4834,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5529 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2878,(R Z6567 u98 98),Z2878,Z2878⟩,⟨Z3701,(R Z7563 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u22 Z881 22),Z4961,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u106 Z2113 106),Z5744,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3085,(R Z6977 u108 108),Z3085,Z3085⟩,Z3882⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4410 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1287,Z5170,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4753,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z5419 u90 90),Z1447,Z1447⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6380 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3534,Z7422,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z734 15),Z4857,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),(R Z5574 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2926 49),(R Z6692 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3746,(R (R Z7670 u104 104) u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u68 Z1004 68),Z4983,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5833,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7037 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1063,Z5004,Z1063,Z1063⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R (R Z7043 u82 82) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4426,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1297,Z5185,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6180 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4760,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1468 u30 30),(R Z5429 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2719 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7449 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),Z4881,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1907 102),(R Z5580 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),(R Z6708 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7681 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4117,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1092 22),Z5047,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2305,Z6032,Z2305,Z2305⟩,⟨Z3183,(R Z7083 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z375 u4 4),Z4538,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1363,(R (R Z5227 u20 20) u90 90),Z1363,Z1363⟩,⟨(R u49 Z2514 49),(R Z6231 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4782 u20 20),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5460,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u102 Z2782 102),(R Z6440 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R (R Z7502 u88 88) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1993,Z5639,Z1993,Z1993⟩,⟨(R Z2990 u42 42),(R Z6913 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),(R Z4206 u20 20),(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R Z1176 u88 88),(R Z5071 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2358,Z6080,Z2358,Z2358⟩,⟨(R u94 Z3221 94),(R (R Z7155 u104 104) u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4686,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5260 u20 20),Z1394,Z1394⟩,⟨(R u49 Z2542 49),Z6290,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z7291 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z669,(R Z4818 u90 90),Z669,Z669⟩,⟨(R Z1628 u30 30),Z5504,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u127 Z2846 127),(R (R Z6551 u98 98) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R (R Z7548 u88 88) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z791 79),(R Z4932 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2055 u36 36),Z5705,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3045 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u22 Z250 22),Z4354,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1236,Z5124,Z1236,Z1236⟩,⟨(R u106 Z2387 106),Z6118,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3249 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z496,Z4738,Z496,Z496⟩,⟨Z1430,(R Z5302 u20 20),Z1430,Z1430⟩,⟨(R u49 Z2607 49),Z6348,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,(R Z7399 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u94 Z713 94),Z4841,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z5538 u90 90),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2885,(R Z6640 u104 104),Z2885,Z2885⟩,⟨Z3724,Z7574,Z3724,Z3724⟩⟩,⟨⟨(R Z939 u20 20),(R Z4966 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨Z3093,(R Z6999 u98 98),Z3093,Z3093⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4054 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),Z5010,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u99 Z2235 99),Z5859,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u63 Z3140 63),(R Z7051 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4462,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,Z5191,Z1304,Z1304⟩,⟨Z2471,(R (R Z6194 u82 82) u98 98),Z2471,Z2471⟩,⟨(R u63 Z3272 63),(R Z7215 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z581,Z4766,Z581,Z581⟩,⟨(R u94 Z1478 94),Z5438,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2733 113),(R Z6395 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3564,(R (R Z7480 u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1958 102),(R Z5584 u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),(R Z6891 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R (R Z7752 u98 98) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4130,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5051,Z1129,Z1129⟩,⟨Z2319,Z6040,Z2319,Z2319⟩,⟨(R Z3200 u30 30),(R Z7089 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u68 Z390 68),Z4550,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1370,(R (R Z5233 u20 20) u90 90),Z1370,Z1370⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R (R Z7256 u82 82) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z621 15),Z4801,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5484,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u102 Z2793 102),Z6448,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3616,(R (R Z7509 u88 88) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z763 15),Z4915,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u35 35),Z5648,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u106 Z2997 106),(R Z6918 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4234 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨(R (R Z2374 u38 38) u42 42),Z6088,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z7170 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨Z1400,(R Z5265 u20 20),Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6298,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7307 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z4824 u90 90),Z689,Z689⟩,⟨(R u94 Z1644 94),Z5508,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u127 Z2852 127),(R (R Z6558 u98 98) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7555 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z810,(R Z4936 u20 20),Z810,Z810⟩,⟨Z2096,Z5729,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3875⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4370 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6144 u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3254 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4745,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1440,(R Z5307 u20 20),Z1440,Z1440⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R Z6362 u88 88) u98 98),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3489,(R Z7407 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z719,Z4847,Z719,Z719⟩,⟨Z1871,(R Z5560 u90 90),Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6664 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3729,(R Z7614 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z950,(R Z4973 u90 90),Z950,Z950⟩,⟨(R u106 Z2169 106),Z5826,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3097,(R Z7020 u104 104),Z3097,Z3097⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1077 22),Z5033,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2252,Z5864,Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4494,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1311 u30 30),(R Z5216 u20 20),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2479,(R (R Z6215 u82 82) u108 108),Z2479,Z2479⟩,⟨(R u127 Z3292 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4771 u20 20),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u94 Z1482 94),Z5442,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2744 113),(R Z6400 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R (R Z7491 u88 88) u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),Z4895,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5595,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2961,Z6899,Z2961,Z2961⟩,⟨Z3794,(R (R Z7825 u104 104) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4158,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1150,Z5055,Z1150,Z1150⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨(R u94 Z3210 94),(R Z7093 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1377,(R Z5243 u20 20),Z1377,Z1377⟩,⟨(R u113 Z2530 113),(R Z6256 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7276 u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),Z4808,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5495,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2811 63),(R Z6484 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R (R Z7525 u88 88) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),Z4919,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),Z5661,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3008 106),(R Z6932 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4250 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5099,Z1190,Z1190⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6100,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3237 63),(R Z7175 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4721,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1407,(R Z5288 u20 20),Z1407,Z1407⟩,⟨(R u49 Z2550 49),(R Z6311 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R Z7315 u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z696 u30 30),Z4830,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2871,(R Z6563 u98 98),Z2871,Z2871⟩,⟨Z3691,(R (R Z7559 u88 88) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4955,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),Z5740,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6964 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3879⟩⟩,⟨⟨⟨Z284,(R Z4402 u90 90),Z284,Z284⟩,⟨(R Z1283 u90 90),Z5166,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z7200 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4749,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1444 u90 90),(R Z5311 u20 20),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2668 u36 36),(R (R Z6374 u88 88) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7411,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z730 15),Z4854,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R Z5565 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2917 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3741,(R Z7630 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z966 u67 67),(R Z4977 u90 90),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5830,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z3119 u116 116),(R Z7034 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,⟨(R u22 Z1083 22),Z5043,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5870,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),(R Z7077 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z357,Z4510,Z357,Z357⟩,⟨Z1355,(R Z5220 u20 20),Z1355,Z1355⟩,⟨(R Z2504 u104 104),(R (R Z6224 u82 82) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3296 127),(R Z7236 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4778 u20 20),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u94 Z1529 94),Z5452,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u22 Z2757 22),(R Z6424 u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3591,(R Z7497 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z4899,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5606,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2978,(R Z6905 u82 82),Z2978,Z2978⟩,Z3813⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4186,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1167,(R Z5065 u20 20),Z1167,Z1167⟩,⟨Z2347,(R Z6062 u98 98),Z2347,Z2347⟩,⟨(R u94 Z3216 94),(R Z7102 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4646,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5250 u20 20),Z1389,Z1389⟩,⟨(R u113 Z2536 113),(R Z6282 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7285 u82 82) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),Z4812,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5500,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2834 127),(R Z6539 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R (R Z7529 u88 88) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z787 79),(R Z4924 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2050,Z5696,Z2050,Z2050⟩,⟨(R u63 Z3023 63),Z6944,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1197 22),(R Z5107 u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u102 Z2383 102),Z6108,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z7184 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4733,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1426,(R Z5298 u20 20),Z1426,Z1426⟩,⟨Z2594,(R Z6339 u116 116),Z2594,Z2594⟩,⟨Z3458,(R Z7338 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z707 94),Z4835,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5530 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2880,(R Z6568 u98 98),Z2880,Z2880⟩,⟨Z3703,(R (R Z7564 u88 88) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R Z888 u20 20),Z4962,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z2115 106),Z5745,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z6979 u116 116),Z3086,Z3086⟩,Z3883⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z4411 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1290,Z5178,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),(R Z4754 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1464,(R Z5420 u90 90),Z1464,Z1464⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6383 u88 88) u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3536,(R Z7429 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),Z4858,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),(R Z5575 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2927 49),Z6696,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3756,(R Z7671 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4987,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5835,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7038 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1064,Z5006,Z1064,Z1064⟩,⟨(R Z2214 u35 35),Z5856,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u63 Z3128 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4438,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,Z5187,Z1298,Z1298⟩,⟨Z2454,(R Z6182 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u67 67),Z4763,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1469 u30 30),(R Z5430 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2727 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,(R Z7451 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),Z4882,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5581 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2946 113),Z6712,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R Z7685 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1095 22),Z5048,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2313,(R Z6034 u82 82),Z2313,Z2313⟩,⟨Z3189,(R (R Z7085 u88 88) u98 98),Z3189,Z3189⟩⟩,⟨⟨Z377,Z4539,Z377,Z377⟩,⟨Z1364,(R (R Z5229 u20 20) u90 90),Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R Z6232 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,(R (R Z7253 u82 82) u98 98),Z3316,Z3316⟩⟩,⟨⟨(R Z614 u108 108),(R Z4783 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5461,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u102 Z2787 102),Z6442,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,(R (R Z7505 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z4904 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1998 u35 35),Z5640,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2991 u42 42),(R (R Z6914 u82 82) u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4210 u20 20),Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5072 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z6082 u108 108),Z2364,Z2364⟩,⟨(R u94 Z3222 94),(R Z7156 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4694,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R Z5262 u20 20),Z1395,Z1395⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7292 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z671,(R Z4821 u90 90),Z671,Z671⟩,⟨(R Z1629 u30 30),Z5505,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2847 127),(R (R Z6552 u98 98) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z792 79),(R Z4933 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5726,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3868⟩⟩,⟨⟨⟨Z258,Z4358,Z258,Z258⟩,⟨Z1259,Z5125,Z1259,Z1259⟩,⟨(R u102 Z2388 102),Z6120,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3250 127),(R Z7189 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4739,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1437,(R Z5304 u20 20),Z1437,Z1437⟩,⟨(R u49 Z2609 49),(R Z6352 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z7401 u88 88) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z714 94),Z4844,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z5539 u90 90),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6644 u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3725,Z7576,Z3725,Z3725⟩⟩,⟨⟨(R Z940 u20 20),(R Z4967 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,Z5823,Z2125,Z2125⟩,⟨Z3094,(R Z7000 u98 98),Z3094,Z3094⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4062,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),Z5030,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2238 u108 108),Z5860,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7052 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1308,(R (R Z5208 u20 20) u90 90),Z1308,Z1308⟩,⟨Z2475,(R (R Z6196 u82 82) u98 98),Z2475,Z2475⟩,⟨(R u63 Z3273 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z586 u4 4),Z4767,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u94 Z1479 94),Z5439,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2738 113),(R Z6396 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R Z7481 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z746 79),Z4892,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1959 102),(R Z5585 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),(R Z6894 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3771,(R (R Z7766 u98 98) u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1130,Z5052,Z1130,Z1130⟩,⟨Z2326,Z6044,Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R (R Z7090 u88 88) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4626,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1371,(R (R Z5234 u20 20) u90 90),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R (R Z7273 u82 82) u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),Z4802,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5485,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u102 Z2796 102),(R Z6456 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3617,(R Z7510 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z764 15),Z4916,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u99 Z2015 99),Z5650,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z3002,(R Z6927 u108 108),Z3002,Z3002⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4238 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1184 22),Z5094,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u106 Z2375 106),(R Z6092 u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3233 63),(R Z7171 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,Z4710,Z460,Z460⟩,⟨Z1401,(R Z5266 u20 20),Z1401,Z1401⟩,⟨(R u49 Z2547 49),Z6300,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7308 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z692 u30 30),(R Z4825 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5510 u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2855,(R (R Z6559 u98 98) u116 116),Z2855,Z2855⟩,⟨Z3686,(R Z7556 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4952 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2104 u42 42),Z5730,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6957 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3876⟩⟩,⟨⟨⟨Z275,(R Z4374 u90 90),Z275,Z275⟩,⟨Z1277,Z5145,Z1277,Z1277⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6148,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3255 127),(R (R Z7197 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4746,Z512,Z512⟩,⟨(R Z1441 u90 90),(R Z5308 u20 20),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z7408 u88 88) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z726 15),Z4848,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R Z5562 u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6672,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3733,(R (R Z7615 u104 104) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z952,(R Z4974 u90 90),Z952,Z952⟩,⟨(R u106 Z2172 106),Z5827,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,(R Z7021 u104 104),Z3101,Z3101⟩,(R Z3993 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4078,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1079 22),Z5034,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2261,Z5866,Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R Z7068 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z349 u67 67),Z4498,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1314 u30 30),(R Z5217 u20 20),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6216 u82 82) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4772 u20 20),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u94 Z1483 94),Z5446,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2745 113),Z6404,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R (R Z7494 u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),Z4896,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5600,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2965,(R Z6901 u82 82),Z2965,Z2965⟩,⟨Z3797,(R (R Z7826 u104 104) u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4170,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1153,Z5056,Z1153,Z1153⟩,⟨Z2343,Z6052,Z2343,Z2343⟩,⟨Z3211,(R Z7094 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),Z4635,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5244 u20 20),Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6264,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7277 u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),Z4809,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5496,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),Z6488,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),Z4920,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,Z5682,Z2038,Z2038⟩,⟨(R Z3013 u90 90),Z6934,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4314 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,Z5100,Z1191,Z1191⟩,⟨(R u106 Z2380 106),(R Z6102 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3238 63),(R (R Z7178 u82 82) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4722,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,(R Z5289 u20 20),Z1410,Z1410⟩,⟨(R u49 Z2551 49),(R Z6312 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R Z7318 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z697 u30 30),Z4832,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2872,(R Z6564 u98 98),Z2872,Z2872⟩,⟨Z3694,(R (R Z7560 u88 88) u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4958,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2110 106),Z5741,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,(R Z6968 u116 116),Z3068,Z3068⟩,Z3880⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4406 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1285 u90 90),Z5167,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7201 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4750,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1445,(R Z5312 u20 20),Z1445,Z1445⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6375 u88 88) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3506,(R Z7416 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),Z4855,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R Z5572 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6683 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3742,(R Z7631 u116 116),Z3742,Z3742⟩⟩,⟨⟨(R Z967 u67 67),(R Z4978 u90 90),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5831,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3120 u108 108),(R Z7035 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),Z5044,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z363,Z4522,Z363,Z363⟩,⟨Z1356,(R Z5221 u20 20),Z1356,Z1356⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6226 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R Z7237 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4779 u20 20),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u94 Z1530 94),Z5456,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u22 Z2762 22),(R Z6432 u108 108),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3593,(R (R Z7498 u88 88) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),Z4900,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5629,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R Z2986 u42 42),(R (R Z6907 u82 82) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3823⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R Z4194 u20 20),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1168,(R Z5067 u20 20),Z1168,Z1168⟩,⟨Z2348,(R Z6063 u98 98),Z2348,Z2348⟩,⟨Z3217,(R Z7104 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z441 65),Z4674,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R Z5254 u20 20),Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R Z6284 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R (R Z7286 u82 82) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R Z4813 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5501,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z6544 u98 98) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R (R Z7530 u88 88) u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z788 79),(R Z4926 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5700,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),Z6945,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3861⟩⟩,⟨⟨⟨Z244,Z4338,Z244,Z244⟩,⟨(R u22 Z1198 22),(R Z5111 u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z486,(R Z4734 u20 20),Z486,Z486⟩,⟨Z1427,(R Z5299 u20 20),Z1427,Z1427⟩,⟨(R u49 Z2595 49),(R Z6340 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R (R Z7378 u104 104) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z708,Z4836,Z708,Z708⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5534 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2881,(R Z6611 u108 108),Z2881,Z2881⟩,⟨Z3716,(R (R Z7565 u88 88) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z917,Z4963,Z917,Z917⟩,⟨(R u106 Z2116 106),Z5747,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3087,Z6980,Z3087,Z3087⟩,Z3884⟩⟩,⟨⟨⟨Z300,(R Z4414 u90 90),Z300,Z300⟩,⟨Z1291,Z5179,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4755,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,(R Z5423 u90 90),Z1465,Z1465⟩,⟨(R u49 Z2701 49),(R (R Z6384 u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,(R Z7431 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z737 15),Z4877,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),(R Z5577 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7672 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z1023,Z4988,Z1023,Z1023⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨Z3124,(R (R Z7039 u82 82) u88 88),Z3124,Z3124⟩,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35114 ok35114)
