import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s37645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7674692309255023198258) (lf 57349)) (node (lf 270353) (lf 1116992771199516696) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 1135007169977909302) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 13289119814) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 3424633) (lf 9003074060844199149628) (lf 756683911430455428)) (node (lf 128654404575370) (lf 7379535384781250838556) (lf 128654404575370) (lf 128654404575370)) (node (lf 131405532717255) (lf 8265123247394833252438) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028053) (lf 9002677715489687502856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114909770817673) (lf 1135030264486920288) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716797751741530132) (lf 1116985074618597416) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 64327135158293) (lf 945860934504169484) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245805) (lf 7231952416195958210572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 9150512881256066826256) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 1117005965339246638) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922192) (lf 1004406082942500914) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3350935) (lf 9002857866071852417044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 873778601320824964) (lf 3539279) (lf 8707709980683172020280) (lf 873778601320824964)) (node (lf 1368103) (lf 1117005965339246616) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 8043708267617806041160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913375466) (lf 1099000918181838922) (lf 16913375466) (lf 16913375466))) (node (node (lf 13624270987) (lf 79168327147536) (lf 129755526299716) (lf 13624270987)) (node (lf 130303739125901) (lf 927827292662120476) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 105013293342740) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 7231970428395444469768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 7600761199080276983824) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 94565516607532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 860290892853379092) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345131196) (lf 8560172032700990390284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478020867438799962124) (lf 774704900767711256) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139100905906333) (lf 900819985864507444) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 891817741928415288) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 115458653700116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 9002920936257845018680) (lf 13221666949)) (node (lf 3825541159) (lf 756690502795198492) (lf 3825541159) (lf 3825541159)) (node (lf 99740291233317385788735498) (lf 9298140907827865796680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 15571083368) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049477) (lf 107213926809644) (lf 115462277578826) (lf 95118293049477)) (node (lf 368681) (lf 6862963506918730334248) (lf 368681) (lf 368681)) (node (lf 123709085524113) (lf 882810539452432392) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956283577) (lf 7674755336560062316552) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371454885892) (lf 9150359758868735950864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825541145) (lf 1008900882047959084) (lf 3825541145) (lf 3825541145)) (node (lf 16846119115) (lf 1062930883168428052) (lf 16846119115) (lf 16846119115)) (node (lf 2056431) (lf 127552744914956) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1008898681950502936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 963883575726948404) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 8707709970787567370278) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 8560172059089269456956) (lf 13356032135)) (node (lf 12416524425) (lf 900805692213280796) (lf 12416524425) (lf 12416524425)) (node (lf 7315529797) (lf 981897975981359182) (lf 7315529797) (lf 7315529797)) (node (lf 16846315731) (lf 6789032397843495747592) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 109964249923656) (lf 129757942218856) (lf 13892706439)) (node (lf 102266796662930) (lf 9150404808059149271080) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410953392339) (lf 860268902083624972) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 963849490866274320) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 100063074762798) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499271380) (lf 1004406082405629994) (lf 138553499271380) (lf 138553499271380)) (node (lf 8658034785) (lf 7674647256766074994708) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 136347495284760) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 837769593765707830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 909834883244310596) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 8707691958588081111082) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 108863597101106) (lf 155659)) (node (lf 15100813469) (lf 1135009369000722456) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 9150485882748046737466) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 1062958376529264710) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294115631236) (lf 3187075) (lf 9002902928456405270596) (lf 900812294115631236)) (node (lf 4094009387) (lf 9150422815860589019164) (lf 4094009387) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 1008923971792142422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554908754132) (lf 6936741458422261956616) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 936836693155233932) (lf 702640708586242064) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11437233557518980268054) (lf 837764092583591980) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14295916741) (lf 14966423564) (lf 14295916741) (lf 14295916741)) (node (lf 139105067180221) (lf 8560117989505461846028) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627475) (lf 9298113855443775946768) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 116555749425198) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450596896) (lf 1004413779524010034) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 7674728341350577111096) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 1117009263874179096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 7896161336625625464904) (lf 128107132035209) (lf 128107132035209)) (node (lf 16913375404) (lf 14966980688) (lf 16913375404) (lf 16913375404))) (node (node (lf 7453250302387237781643) (lf 1116999919636250640) (lf 9003074065242245660740) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 9150539909450900865052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 1004379691844468744) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 6346436645261274316816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 7379535393577343860780) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1004410478975811604) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 8560181039900245147660) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 837755296490422296) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150084252) (lf 1116992771199516724) (lf 138551150084252) (lf 138551150084252)) (node (lf 133056612319426) (lf 12348809272) (lf 133056612319426) (lf 133056612319426)) (node (lf 3440925) (lf 134150351650836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 8707800052675719594040) (lf 2617319431)) (node (lf 57728185999399) (lf 756690506821730332) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768011) (lf 1117002666804641864) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225898279995991999184976) (lf 16376127604) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 774704907479523466) (lf 13086654510) (lf 9003074068540780544074) (lf 774704907479523466)) (node (lf 335889) (lf 837761893560336424) (lf 335889) (lf 335889)) (node (lf 123159329751184) (lf 891787499385962504) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445854497302812360888) (lf 8560226073697495678984) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 900799095143514128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 102258474123310) (lf 12416630952) (lf 12416630952)) (node (lf 138003407855771) (lf 1004400584578973734) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 9003074034455920082956) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 94561087356952) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 963886874261880884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 12617244732) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 7674755365147364638780) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 1116978477548290076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1495254455284170764) (lf 9150593980134220103758) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2007157) (lf 7674476113383164837896) (lf 2007157) (lf 2007157))) (node (node (lf 1140973577) (lf 963886881576763476) (lf 1140973577) (lf 1140973577)) (node (lf 1089973376620322962) (lf 7896107275837910876200) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410819158163) (lf 860285394758287372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846119099) (lf 6936723446222775697420) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301641) (lf 819734304535265296) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109979) (lf 1135009369000722478) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553096568988) (lf 891817740988891178) (lf 138553096568988) (lf 138553096568988)) (node (lf 1056865) (lf 7674674278363839266836) (lf 1056865) (lf 1056865))) (node (node (lf 1826967) (lf 113254932578328) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 9298059833138968330294) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355080093896) (lf 945863686705791044) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506491) (lf 8707709972986590625834) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 129754318340146) (lf 1204357)) (node (lf 352291) (lf 1008916274136809496) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 954865383100809274) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194667) (lf 13557555274) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885804043) (lf 3441021) (lf 9002920942854914785348) (lf 2885804043)) (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 1135024762163953750) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 97865662087176) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 900799095143333904) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 963864884029014060) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1062926485121916940) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719037) (lf 7453331359479384997900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 117655261069358) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564843680) (lf 14966734898) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 8707746009480191049784) (lf 9463472261)) (node (lf 127005875314855) (lf 119854284357656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 9150539933640156676168) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449731119) (lf 14093639762) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020136461) (lf 13087146008) (lf 9002947965552190685254) (lf 3020136461)) (node (lf 385069) (lf 981870488190664732) (lf 385069) (lf 385069)) (node (lf 62128917192777) (lf 860280996443275272) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872528070710259515448) (lf 7748515291257270468616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29139004497941) (lf 774698303832293392) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 900814490990870572) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553951382) (lf 945860935041040404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974943) (lf 111060070252556) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 1008892084880637976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529727008) (lf 1008908577555300404) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852630117) (lf 1062950674377728056) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 97867675353126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 127555697705016) (lf 9597689991)) (node (lf 7046766601) (lf 7379472334386467536924) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173196812426) (lf 8043735292514105196622) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 1062977062656868447) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 109964249595956) (lf 134154378182736) (lf 5301739535)) (node (lf 1466419) (lf 1008898681950552104) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 12818907144) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410180968632) (lf 127552476479496) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 116558702747780) (lf 1008885487811018768) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513960) (lf 119852807651374) (lf 16644513960) (lf 16644513960)) (node (lf 15101288605) (lf 945847187588923430) (lf 15101288605) (lf 15101288605)) (node (lf 1827007) (lf 91269397528596) (lf 1827007) (lf 1827007))) (node (node (lf 10551960966120767406094) (lf 94565516541976) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 109964384813188) (lf 981902372551442484) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 1062952873400983612) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 127554489745446) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869320014209028) (lf 3457393) (lf 114361826410556) (lf 79791760605869320014209028)) (node (lf 90068884532267570048622626) (lf 900805692213329948) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 8265105231896812109908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 6789068426640514777096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5435957257) (lf 1008923977362178134) (lf 5435957257) (lf 5435957257)) (node (lf 33538661834773) (lf 927833889731887144) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056162730178) (lf 860290892316508172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727732084797) (lf 6789167508031340363788) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428900450345598996) (lf 8043681215233716191248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 1008916274136809518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 12819185706) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 8707691946493453205524) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1318945) (lf 123151745187864) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 8265096208204882935862) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 127554758180906) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 7453331383668640809016) (lf 1597575)) (node (lf 1409192) (lf 963883575726948376) (lf 1409192) (lf 1409192)) (node (lf 128106595147973) (lf 9298167921729048674362) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 1062960575552520266) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 3383707) (lf 9002947964452679057476) (lf 10403029131)) (node (lf 12684992683) (lf 9298059818845317169180) (lf 12684992683) (lf 12684992683)) (node (lf 5436465169) (lf 1117012562409291866) (lf 5436465169) (lf 5436465169)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 79172353589264) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 1116987273641312300) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 860280997248581652) (lf 16443416725) (lf 16443416725)) (node (lf 16980549869) (lf 8707709956493916209164) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537050976269) (lf 1008885488885170192) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1117015860944044078) (lf 68723570745373) (lf 68723570745373)) (node (lf 843811) (lf 860290895269298232) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 114359142055956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 8560181064089500958776) (lf 10000375941)) (node (lf 126455112851590) (lf 136347495825432) (lf 126455112851590) (lf 126455112851590)) (node (lf 7181295691) (lf 963880278936961096) (lf 7181295691) (lf 7181295691)) (node (lf 131407344877774) (lf 1098993770618060882) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 95118293049483) (lf 107212853608476) (lf 9003056051943247773766) (lf 95118293049483)) (node (lf 7583686697) (lf 1134992876326748188) (lf 7583686697) (lf 7583686697)) (node (lf 101553901350691461298454544) (lf 860288693024784392) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905775554793) (lf 9002893888271801679880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004465157) (lf 7822194185559232315408) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 8265096202707324796972) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844702937114) (lf 14966489108) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105583) (lf 8560226075896518934540) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 92362064068632) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 1008916274136809524) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 882810542942093372) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 8560118003799113007142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 9003074058645175894072) (lf 11208351879)) (node (lf 15637749927) (lf 9297933718055750565916) (lf 15637749927) (lf 15637749927)) (node (lf 5436432397) (lf 8265105228598277226574) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 1099008066416705644) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 107214598438966) (lf 127557442535506) (lf 9731956875)) (node (lf 102816619585683) (lf 900812289283096616) (lf 102816619585683) (lf 102816619585683)) (node (lf 102157552558725185994768402) (lf 1044909887320743944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599027) (lf 6272559594774731063308) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 819734300642934800) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446281258) (lf 138546787024942) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980386005) (lf 1099000915765919782) (lf 16980386005) (lf 16980386005)) (node (lf 8658067569) (lf 93468420816916) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 109955994992664) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 123152819290164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 891820491177246788) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 6936804527508742930474) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 3309941) (lf 127555966140476) (lf 92918464454789)) (node (lf 129205167038635) (lf 85769423585308) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 981901274516242516) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676543674628493180980) (lf 7748299118475156291592) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 114908697059465) (lf 119859854573658) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524332597) (lf 963862686750916648) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227619388) (lf 93467883945996) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1269787) (lf 7822347307946563190800) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 954876376337989678) (lf 4094124077) (lf 4094124077)) (node (lf 1827035) (lf 1062954526829281322) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 7674692292762348781588) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 954863182198259736) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 963870383332311094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 7231952437086679138354) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 103366038880306) (lf 155653)) (node (lf 6509830161) (lf 900822184887795736) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 7822320309438543102010) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 13288333382) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 3449251) (lf 7674737355146901635140) (lf 900799099506311300)) (node (lf 1053944578930204810) (lf 7822257242551085383708) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 113813078204559) (lf 981902374027870294) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863572) (lf 6789149491433807593480) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 720655664502898824) (lf 136352529055856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966136852) (lf 1134999473396514856) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 1004418175020449804) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599029) (lf 7453313345080875483148) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537361547) (lf 9298086833846011674640) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 1135020364117164078) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457250336) (lf 882810542271004722) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3211601) (lf 9002857885863061717048) (lf 1089541)) (node (lf 30239724216359) (lf 963886874261880856) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 8265069196502723313736) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371817644) (lf 945870277333106768) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11476885643) (lf 819734300642795536) (lf 134153572876356) (lf 11476885643)) (node (lf 12684992653) (lf 7896161312436369653788) (lf 12684992653) (lf 12684992653)) (node (lf 62127843434513) (lf 105015709261880) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 7674692286165279014920) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 7822122127965194256400) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1135001672419278892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 1004406080929234964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056891) (lf 8707745985290935238668) (lf 1056891) (lf 1056891))) (node (node (lf 10478020865789331144716) (lf 85764994203672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916332482716) (lf 954863182198259764) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990891) (lf 936853738202202168) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 8560235087493820203028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3318163) (lf 7748569360841078079544) (lf 1613957)) (node (lf 2751782921) (lf 6862945485923151052828) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 1008916275210747976) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 15839256684) (lf 8657969261) (lf 8657969261))) (node (node (lf 6346382602072256233604) (lf 94565516541987) (lf 127556905664586) (lf 6346382602072256233604)) (node (lf 368657) (lf 774711502401011752) (lf 368657) (lf 368657)) (node (lf 123159329751240) (lf 882780300131205128) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905641238713) (lf 111059801817096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117108525670547) (lf 79168327237648) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 1116987273641852972) (lf 8120639529) (lf 8120639529)) (node (lf 14698504347) (lf 1062972117538930708) (lf 14698504347) (lf 14698504347)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 92366493253656) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 981897974504865844) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 945860937725395004) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 7748515307749944885286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 8707746011679214305340) (lf 7305658333200028598407)) (node (lf 15637881001) (lf 954848888547033116) (lf 15637881001) (lf 15637881001)) (node (lf 5436383245) (lf 9150566958536455831630) (lf 5436383245) (lf 5436383245)) (node (lf 16846315699) (lf 6936606350433440595976) (lf 16846315699) (lf 16846315699))) (node (node (lf 927820697673220230) (lf 1008919579315667022) (lf 134155988795496) (lf 927820697673220230)) (node (lf 133053390700723) (lf 8264979106917989695528) (lf 133053390700723) (lf 133053390700723)) (node (lf 133605092925651) (lf 666609717040283660) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315707) (lf 8559955859918876213260) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 981863889644191760) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 900822184887795758) (lf 138001394393267) (lf 138001394393267)) (node (lf 123159933780124) (lf 882810541734133802) (lf 123159933780124) (lf 123159933780124)) (node (lf 1056889) (lf 97866467393556) (lf 1056889) (lf 1056889))) (node (node (lf 1826971) (lf 138546786975768) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 8043681236124437119030) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 1004413780731969604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 7231970447087142141994) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 114361155321906) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 927851479636181016) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 9298059835337991585850) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 1098987173548294214) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3219847) (lf 7674755369545411149892) (lf 1138699)) (node (lf 3020251149) (lf 9297996768450533867548) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297806) (lf 9150593984532266614870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555110105300) (lf 93467615510536) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 936836693155233928) (lf 79167924404240) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11437512781245968695318) (lf 900814488306303020) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16443416787) (lf 1044940126306500620) (lf 16443416787) (lf 16443416787)) (node (lf 16980598973) (lf 8707691942095406694412) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698111123) (lf 8043744265628499492880) (lf 14698111123) (lf 14698111123)) (node (lf 4094074909) (lf 1117009263874179118) (lf 4094074909) (lf 4094074909)) (node (lf 17248821457) (lf 1004418177570586674) (lf 17248821457) (lf 17248821457)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7748515317645549535288) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 981902372551442456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 8043735289215570313288) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1062963868517261392) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 111063962566726) (lf 1155085)) (node (lf 3154468903) (lf 8043744272225569259548) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 860268901815189512) (lf 7584096337) (lf 7584096337)) (node (lf 66528306077753) (lf 7305793433487435923464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 756683905322778640) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 837764096207568940) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 891817739512496148) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 8707754992490189996044) (lf 1007727) (lf 1007727))) (node (node (lf 10537361557) (lf 900805692213133336) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 1135007169977434164) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 14966784056) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 8707908119275567382548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 9002947957855609290808) (lf 4764803079)) (node (lf 57727112241161) (lf 774704900902060060) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212802) (lf 1135017065582559304) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 16375513183) (lf 1990771) (lf 1990771))) (node (node (lf 774704907278172292) (lf 109964249595950) (lf 115462680232016) (lf 774704907278172292)) (node (lf 925737) (lf 900812289283047464) (lf 925737) (lf 925737)) (node (lf 1008921229322158224) (lf 1004413776705437704) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284664) (lf 8707800026287440527368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558702747794) (lf 954842291477266448) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 109955995041838) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 6936723450620822208532) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 94561490010136) (lf 221199) (lf 221199)) (node (lf 117111478853765) (lf 981901273039798324) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 14966816828) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 111061815083046) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 111063291478076) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1134992876326207516) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 76974940848136) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140957193) (lf 116561319690324) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286643) (lf 8265042157312772997160) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605361377491) (lf 1004400582834143244) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298289549712696230074) (lf 7305658327697637818380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 9150404794865009737744) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 954873077803057198) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553499222172) (lf 909832139498405930) (lf 138553499222172) (lf 138553499222172)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 116553870114840) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 8043708257722201391158) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355080093864) (lf 945863680263340100) (lf 136355080093864) (lf 136355080093864)) (node (lf 3522875) (lf 107763548586026) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 134152364916786) (lf 1597573)) (node (lf 417827) (lf 109958679560216) (lf 417827) (lf 417827)) (node (lf 12101532530700077023300) (lf 9150539925943575281722) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584194661) (lf 13556768842) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033385995) (lf 3506557) (lf 114362363281476) (lf 5033385995)) (node (lf 4094009357) (lf 8265042150715703230492) (lf 4094009357) (lf 4094009357)) (node (lf 5436465225) (lf 9298276023513268551766) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 9002812823478508863496) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 954842291477086224) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 981879282806931500) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1098983321835044876) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249050861) (lf 7674692288364302270476) (lf 17249050861) (lf 17249050861))) (node (node (lf 8043618171440365453450) (lf 9298122862643030704144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 1008926169741606958) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1044940128856637490) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 7674755343157132083220) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 9002893914660080746552) (lf 10000343173)) (node (lf 127004935774343) (lf 1117012562409111576) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249731208) (lf 9298113886230101524552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110620845065368920025317422) (lf 14966997074) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 136352529055768) (lf 127556637229126) (lf 80999653353768227677749252)) (node (lf 3154485265) (lf 1008892085954936860) (lf 3154485265) (lf 3154485265)) (node (lf 53331750363153) (lf 1004396184519131144) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543863466164280) (lf 107761266884616) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 774698304234946576) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 9298059827641410191404) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 945837291984273428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14093889000144529899614) (lf 8707773006888699510796) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914654638229) (lf 85769423388696) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 102262098051124) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1062972119954849848) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 6936804525309719674918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 129754720993336) (lf 10134560903)) (node (lf 57728185999369) (lf 7822194192156302082076) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 8265096221399022469198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1099005865245966440) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 117660831105076) (lf 8707908152260916215888) (lf 5301723147)) (node (lf 32439284441139) (lf 92366493302824) (lf 32439284441139) (lf 32439284441139)) (node (lf 63227757764691) (lf 9127583752) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389615707) (lf 129751499767816) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 79172353769488) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 123151745187886) (lf 1531963) (lf 1531963)) (node (lf 16980336853) (lf 12819152934) (lf 16980336853) (lf 16980336853)) (node (lf 9445859000902036996286) (lf 8707610881700160389140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 1116987273641295896) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 1008923970718318644) (lf 116561454579844) (lf 116561454579844)) (node (lf 15503777959) (lf 1062972120223285308) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 129753513033766) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 8560226102284798001212) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 954848888547082268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 963886876006727764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 6936642379230459625480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907356971112272592904) (lf 117660831318102) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325524299827) (lf 954855487496159272) (lf 64325524299827) (lf 64325524299827)) (node (lf 8043744303020015894674) (lf 1004406080392364044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889558125) (lf 6936741460621285212172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428896601853558792) (lf 8265042144118633463824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 109958679560238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 11409285162) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 9002839851673342902292) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 7516618776) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 954863184077553718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 1044942878508122180) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 129753781469226) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 7674692312553558081592) (lf 1204363)) (node (lf 11544100996) (lf 981897974504865816) (lf 11544100996) (lf 11544100996)) (node (lf 110514274869385) (lf 1116994970223247418) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 1062960569982378058) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 3408255) (lf 115461874925636) (lf 11476770955)) (node (lf 11611234445) (lf 7896134290838605381660) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412361) (lf 1117015860944175200) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7674674271766769500168) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1116971880478343184) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1135001672419229740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1004400583371014164) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664527037) (lf 7453367388276404027404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 9150593946049359642640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 136347495825454) (lf 103916399599773) (lf 103916399599773)) (node (lf 106994141370981130044981282) (lf 846777891391242296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 8560226080294565445652) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3391835) (lf 7674755362948341383224) (lf 1155205)) (node (lf 1035927981128999046) (lf 138546787516440) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214667) (lf 8265123239698251857992) (lf 5302214667) (lf 5302214667)) (node (lf 62129856946281) (lf 1099000918718709842) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720901) (lf 1116999920441557020) (lf 9003074066341757288518) (lf 86321394720901)) (node (lf 385041) (lf 9298275991627431346204) (lf 385041) (lf 385041)) (node (lf 123709085573321) (lf 1004403881100640264) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775554745) (lf 7674737322161552801800) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 8043555114444149587984) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 954857686519414828) (lf 8120639541) (lf 8120639541)) (node (lf 14698569931) (lf 1044940126843371540) (lf 14698569931) (lf 14698569931)) (node (lf 2105567) (lf 8707800028486463782924) (lf 2105567) (lf 2105567))) (node (node (lf 10537312397) (lf 92362466721816) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 109958679560244) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1004410481660166204) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 7231970444888118886438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 7453367414664683094076) (lf 13355835527)) (node (lf 101716168335497) (lf 85765397004316) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315480645) (lf 9150548944137946316878) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 107214866874426) (lf 129756465823826) (lf 9731956871)) (node (lf 133603213631667) (lf 1008898681950601256) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 1062954524547579912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 6936642381429482881036) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 900799095143563280) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 837769590141796398) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101239453) (lf 860288695306485802) (lf 15101239453) (lf 15101239453)) (node (lf 8658067553) (lf 8707628896098669903892) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 116553870065688) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 1135030259721961524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 891820484734795844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 7674674290458467172394) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 129754989428796) (lf 110510650499205)) (node (lf 129204227498123) (lf 1134992876326256668) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967751) (lf 1008922872280514644) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520417976457) (lf 1117012567442522202) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 8265123222106065813544) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 891817738975625228) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227553852) (lf 8560054939110678544396) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3959660571) (lf 8043708236831480463376) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 981897974504865838) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 103364025614356) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 981884780365135896) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 8265123229802647207990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 7674674294856513683506) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 9002857882564526833714) (lf 286725)) (node (lf 794657) (lf 954865381221548056) (lf 794657) (lf 794657)) (node (lf 57729796874311) (lf 8265042167208377647162) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 14966898758) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 3506553) (lf 108864805060676) (lf 900812293645844612)) (node (lf 128655344099466) (lf 8264979100320919928860) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405532684431) (lf 9150566962934502342742) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105330) (lf 6936723444023752441864) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7674566190327676371080) (lf 138551552344176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 94561490026540) (lf 1499191) (lf 1499191)) (node (lf 1531287650685304852) (lf 12818939916) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139105067245757) (lf 7674674273965792755724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 7896161305839299887120) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 981901273039798318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088922144) (lf 1004410480989077554) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3162451) (lf 7305793459875714990136) (lf 872488965)) (node (lf 56628540203047) (lf 1008922871206674456) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 927851481917931592) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717868) (lf 13960208464) (lf 15906717868) (lf 15906717868))) (node (node (lf 13624369291) (lf 954870333050617872) (lf 8707908145663846449220) (lf 13624369291)) (node (lf 15906349229) (lf 8265096193911231774748) (lf 15906349229) (lf 15906349229)) (node (lf 6510223433) (lf 105015977697340) (lf 6510223433) (lf 6510223433)) (node (lf 16577650871) (lf 103363220307976) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 702640714223419408) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 819749697698054188) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 882810540257738772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056887) (lf 9002893890470824935436) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799912972) (lf 85765396856856) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 138551150198956) (lf 1008906378532012084) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925315) (lf 1004418177973239864) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 127553281785876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3375457) (lf 114361557975096) (lf 1105927)) (node (lf 7046766631) (lf 7379454319987958022172) (lf 7046766631) (lf 7046766631)) (node (lf 120410416439435) (lf 9150593976835685220424) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194641) (lf 15838576735) (lf 7584194641) (lf 7584194641))) (node (node (lf 702640716170477700) (lf 94565516730412) (lf 129755928952906) (lf 702640716170477700)) (node (lf 925741) (lf 92362466770984) (lf 925741) (lf 925741)) (node (lf 1008921229322158224) (lf 1004410478170505224) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 8707773004689676255240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 819734300642885648) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639513) (lf 1135001672419770412) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 134149814779916) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 1116985074618007576) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 1008919572671742004) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004418178241675324) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 107763280150566) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3342697) (lf 108864268189756) (lf 1122313)) (node (lf 15637749897) (lf 1008892084880785436) (lf 15637749897) (lf 15637749897)) (node (lf 7315529741) (lf 9298140911126400680014) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 7231754255613330292744) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 113262784806990) (lf 134156257230956) (lf 1187857)) (node (lf 133053122240658) (lf 837761897184313384) (lf 133053122240658) (lf 133053122240658)) (node (lf 118211795902611) (lf 1004384090159480844) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250203) (lf 8707529812508821061644) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 1008885487811067920) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393243) (lf 954865381221548078) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266031145116) (lf 882798991828877354) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 8657969249) (lf 6936804515414115024916) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 100059182432280) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 8265042165009354391606) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608430249) (lf 936856487451033668) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391803) (lf 103365502009386) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 9002947954557074407474) (lf 1106053)) (node (lf 123156108116112) (lf 954873077803057176) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120437257) (lf 8265069188806141919290) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1004417079669555274) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3391869) (lf 111063828348996) (lf 2885787659)) (node (lf 7315234859) (lf 7600959364060951412764) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125265038) (lf 9298167937122211463254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155217544) (lf 79168327057424) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512781245968597014) (lf 927836086473179180) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14295916693) (lf 1044912086343999500) (lf 14295916693) (lf 14295916693)) (node (lf 141304224719085) (lf 7231970430594467725324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 8265105194513416765456) (lf 12550627467) (lf 12550627467)) (node (lf 8389107765) (lf 1135023662652096558) (lf 8389107765) (lf 8389107765)) (node (lf 15101206689) (lf 12819251250) (lf 15101206689) (lf 15101206689)) (node (lf 3326217) (lf 8707745989688981749780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 107764488110136) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1008923970718318616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 8265096218100487585864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211023) (lf 1062972121565462608) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946296333) (lf 13086654488) (lf 114362497499206) (lf 1946296333)) (node (lf 3154436111) (lf 8265105201110486532124) (lf 3154436111) (lf 3154436111)) (node (lf 6510223377) (lf 666607518017028104) (lf 6510223377) (lf 6510223377)) (node (lf 13872528070710259515496) (lf 7453367386077380771848) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 29138736029715) (lf 756683905725431824) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825655849) (lf 7822320301741961707564) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 909808494965243924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007711) (lf 9002902897670079692812) (lf 1007711) (lf 1007711))) (node (node (lf 10537361549) (lf 954848888546885656) (lf 10537361549) (lf 10537361549)) (node (lf 1564855) (lf 900822184887795764) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1044940129259290680) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 115461069619256) (lf 2617368583)) (node (lf 3825541129) (lf 774704901304713244) (lf 3825541129) (lf 3825541129)) (node (lf 981897982089117834) (lf 9298276015816687157320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 16376389748) (lf 7852679251) (lf 7852679251))) (node (node (lf 774704907479523460) (lf 13087146030) (lf 127557308317776) (lf 774704907479523460)) (node (lf 925713) (lf 954855485616799784) (lf 925713) (lf 925713)) (node (lf 123159329702032) (lf 945830694914506760) (lf 123159329702032) (lf 123159329702032)) (node (lf 1121531563521933496) (lf 115457848393736) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 116558232961156) (lf 963849490866225168) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 113254932578350) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101288661) (lf 1004406082137194534) (lf 15101288661) (lf 15101288661)) (node (lf 1958111) (lf 7231871355800711905300) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 819749693805658136) (lf 778267) (lf 778267)) (node (lf 116561655931074) (lf 1008922871206674484) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040911015) (lf 1044940129527726140) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 114360350015526) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 8707773033276978577468) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 819740897712701468) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 1117005965339525198) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 8559919828922833928200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 1117009268907638868) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 900812291967615016) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 860288693293219852) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 7379535378184181071888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 963880277192015918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 945860936517435434) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 101165002326036) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 117653515960344) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 8265069186607118663734) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108541313192) (lf 1004418178778546244) (lf 128108541313192) (lf 128108541313192)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7231970454783723536440) (lf 1138823)) (node (lf 11611218053) (lf 1117002666804314136) (lf 11611218053) (lf 11611218053)) (node (lf 12101424440460528091144) (lf 8265105217603160948794) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389533805) (lf 14966931530) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033517067) (lf 3539325) (lf 8560226106682844512324) (lf 5033517067)) (node (lf 7315365933) (lf 900805694897848348) (lf 7315365933) (lf 7315365933)) (node (lf 6510223439) (lf 1008926170815397978) (lf 6510223439) (lf 6510223439)) (node (lf 16712130803) (lf 6936804508817045258248) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 963849490866044944) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 1008900880973807660) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416773) (lf 1099000914021089292) (lf 16443416773) (lf 16443416773)) (node (lf 141304224653501) (lf 103363488743436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 8265123208911926280208) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 119854284357678) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1062972119552196658) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 111060607123476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122437) (lf 3408215) (lf 7674737348549831868472) (lf 1122437)) (node (lf 100066833784966) (lf 123152819290136) (lf 100066833784966) (lf 100066833784966)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 900827138327379996) (lf 129755660517446) (lf 86321394720907)) (node (lf 7583686701) (lf 9298167905236374257692) (lf 7583686701) (lf 7583686701)) (node (lf 62127843385361) (lf 860285394489851912) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872528070710259417144) (lf 8560172030501967134728) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46730922074117) (lf 6862963493724590800912) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279136281) (lf 8265069181109560524844) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 12819005460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 9002920912068589207564) (lf 2105595) (lf 2105595))) (node (node (lf 10805813397) (lf 1116978477548142616) (lf 10805813397) (lf 10805813397)) (node (lf 565315) (lf 1135009369000722484) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1098983324787834936) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 7674674288259443916838) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 134152767569976) (lf 11208302727)) (node (lf 12416524455) (lf 8264916049926136627228) (lf 12416524455) (lf 12416524455)) (node (lf 5436432453) (lf 954876378217087054) (lf 5436432453) (lf 5436432453)) (node (lf 16577896691) (lf 1099008064269221996) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 13087146036) (lf 9003056057440805912656) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 1116985074618056744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834460741651) (lf 14966390792) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615675) (lf 134149546344456) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 1116971880478523408) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 7516618798) (lf 33539064487979) (lf 33539064487979)) (node (lf 14698586269) (lf 11140849702) (lf 14698586269) (lf 14698586269)) (node (lf 2105473) (lf 9002758786880050085908) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 3490037784) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 117655261069364) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1098983325056270396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 134151559610406) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499207) (lf 3178869) (lf 8707800054874742849596) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 963856087936040988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300615) (lf 9298122900026426048596) (lf 114912858300615) (lf 114912858300615)) (node (lf 112434676557187077582389300) (lf 7231790284410349322248) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 79724190736521) (lf 1135024766928781398) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 8043744278822639026216) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 882810539720867852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598984) (lf 900799097828081680) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 1117002666804314158) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 14966669354) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7231970434992514236436) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 136347495333912) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 9150539923744552026166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1044942872669577284) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 134151828045866) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 103366441533496) (lf 1597579)) (node (lf 1376388) (lf 1008919572671741976) (lf 1376388) (lf 1376388)) (node (lf 128107132035271) (lf 9298276008120105762874) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016824881924623630630956) (lf 1062972121162809418) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3506559) (lf 8560235113882099269700) (lf 13624254603)) (node (lf 15906218155) (lf 8043708243428550230044) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434569) (lf 1135030259722092640) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880279) (lf 101164197019656) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 702640709794234384) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 837764092583641132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 860288693830090772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549821) (lf 7674728317161321299980) (lf 16980549821) (lf 16980549821))) (node (node (lf 10477894764999764770828) (lf 1116971880479064080) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 139100906021037) (lf 138546787516462) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 8707800032884510294036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 111063023042616) (lf 13221601413)) (node (lf 126456052375686) (lf 6346436651858344083484) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107521035) (lf 981894677446475848) (lf 6107521035) (lf 6107521035)) (node (lf 7584211053) (lf 15570821224) (lf 7584211053) (lf 7584211053))) (node (node (lf 95117487743109) (lf 107213658374184) (lf 114362765934666) (lf 95117487743109)) (node (lf 925743) (lf 774711497971826728) (lf 925743) (lf 925743)) (node (lf 114912858284177) (lf 860290892048072712) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905775456441) (lf 108860778528776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83417800140907063963435012) (lf 8264916043329066860560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638497305) (lf 963864885774172204) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846119123) (lf 1044916484390510612) (lf 16846119123) (lf 16846119123)) (node (lf 2105535) (lf 9002947933666353479692) (lf 2105535) (lf 2105535))) (node (node (lf 12684861589) (lf 819747494782369816) (lf 12684861589) (lf 12684861589)) (node (lf 1614019) (lf 1135017065582231604) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 891817742196850748) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 7305757421183091310630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 7674728343549600366652) (lf 11208417415)) (node (lf 128105521160359) (lf 819740897712652316) (lf 128105521160359) (lf 128105521160359)) (node (lf 5033730061) (lf 9298122896727891165262) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 1116999922454822970) (lf 134154512400466) (lf 13892722831)) (node (lf 133602945163411) (lf 92366493351976) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020455122562727954) (lf 1098983321566609416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 7231790286609372577804) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 927820693310439440) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 900819985864507438) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980385949) (lf 1004403883382341674) (lf 16980385949) (lf 16980385949)) (node (lf 1056893) (lf 6789203541226405904404) (lf 1056893) (lf 1056893))) (node (node (lf 1269911) (lf 123151745138712) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 136347495825460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1004411581708681284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 101166478721066) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261111941) (lf 3375481) (lf 134153036005436) (lf 110512261111941)) (node (lf 102266125508746) (lf 7379517370382741323804) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912858267791) (lf 1117009263874408532) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641320661) (lf 8559955857719852957704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697043081) (lf 123158389456992) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 981877085260431400) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158341) (lf 909832137485139980) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675347516) (lf 8707628891700623392780) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107144219) (lf 8265069165716397735952) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 1008919572671741998) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 1099000916034355242) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8560136008302017871892) (lf 3293443) (lf 3293443))) (node (node (lf 270361) (lf 1008906378532012056) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 1008906379606097974) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1098986074036666436) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 101167015591986) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 107764085456946) (lf 90119)) (node (lf 10805813393) (lf 102262098051096) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 900822187572265018) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250187) (lf 1044943978019749958) (lf 16846250187) (lf 16846250187))) (node (node (lf 900812294115631238) (lf 3539321) (lf 8560181070686570725444) (lf 900812294115631238)) (node (lf 1417261) (lf 837755300114546716) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 9298140915524447191126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355885498580) (lf 91268592222216) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 936828446616682632) (lf 1135043458626453624) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 819749693805674540) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531287650685190164) (lf 9396019212) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980599021) (lf 101164465455116) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698127515) (lf 954842293356625936) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1008922871206674478) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 891817741525762098) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227913) (lf 7674728321559367811092) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 116555749425176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 9298086864632337252424) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371817644) (lf 13959422032) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13624500363) (lf 107212048302096) (lf 9003056050843736145988) (lf 13624500363)) (node (lf 15906218125) (lf 954848890426392604) (lf 15906218125) (lf 15906218125)) (node (lf 7583965257) (lf 860264503768612872) (lf 7583965257) (lf 7583965257)) (node (lf 9150697582724241866934) (lf 8560136001704948105224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 9150287701274697891856) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 9150404810258172526636) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 882786897200971796) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 108861046964236) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 819740897712504856) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198940) (lf 100063074762804) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 12819300408) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 8560226100085774745656) (lf 1006706695)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461643) (lf 9298167929425630068808) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584161873) (lf 15839518828) (lf 7584161873) (lf 7584161873))) (node (node (lf 774698310208405636) (lf 107213927350316) (lf 134153975529546) (lf 774698310208405636)) (node (lf 7583670289) (lf 819747494782418984) (lf 7583670289) (lf 7583670289)) (node (lf 114912791167120) (lf 891817738707189768) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153058410315284712) (lf 114358336749576) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85771907383428) (lf 837748699420803088) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297257) (lf 100059182432302) (lf 136901614297257) (lf 136901614297257)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8707908114877520871436) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 1134999473395925016) (lf 778273) (lf 778273)) (node (lf 5704851525) (lf 113257214492724) (lf 5704851525) (lf 5704851525)) (node (lf 15638257863) (lf 12819333180) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 9002893904764476096550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 8707755018878469062716) (lf 22541666230281)) (node (lf 128105521160329) (lf 85769423536156) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315431437) (lf 1008919573745631310) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 7305541231908302716936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 1117005970372755534) (lf 9003074085033454960744) (lf 1140973581)) (node (lf 133053390676114) (lf 7600959370658021179432) (lf 133053390676114) (lf 133053390676114)) (node (lf 133605361361107) (lf 860280996711710732) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846250171) (lf 6272640659568023879692) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301653) (lf 79172353818640) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 102262098051118) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499271324) (lf 1004410480452206634) (lf 138553499271324) (lf 138553499271324)) (node (lf 1056881) (lf 7231952420594004721684) (lf 1056881) (lf 1056881))) (node (node (lf 1564823) (lf 109955995041816) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 900819988549009462) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835670185) (lf 936856481008582724) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440955) (lf 8560136020396645777450) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 127555295051826) (lf 1138821)) (node (lf 319523) (lf 981894675969933336) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 8265096210403906191418) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 945866978798223434) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3416479) (lf 8707773037675025088580) (lf 5033271307)) (node (lf 59927477723179) (lf 7822320292945868685340) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1117010363386036310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 7748434226463977652232) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 819734300642705424) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 954857684640055340) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1062954524816015372) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249050869) (lf 7305757406889440149516) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111115) (lf 963849492611383312) (lf 14698111115) (lf 14698111115)) (node (lf 4094009373) (lf 1008923970718318638) (lf 4094009373) (lf 4094009373)) (node (lf 17248821409) (lf 11946156082) (lf 17248821409) (lf 17248821409)) (node (lf 3178765) (lf 108861583835156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 8560172056890246201400) (lf 4630683653)) (node (lf 100616656707719) (lf 117655261069336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 954873079682203720) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 14094426194) (lf 7584210991) (lf 7584210991))) (node (node (lf 3020038157) (lf 117660831105048) (lf 8560226107782356140102) (lf 3020038157)) (node (lf 61026049777679) (lf 963856089681149980) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 1004384089891045384) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943288) (lf 7674728314962298044424) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46730922074131) (lf 756683909751963664) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655833) (lf 8265042159511796252716) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 1004413777510744084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974959) (lf 7674755338759085572108) (lf 974959) (lf 974959))) (node (node (lf 12684861595) (lf 963856087935844376) (lf 12684861595) (lf 12684861595)) (node (lf 499769) (lf 963872580610506804) (lf 499769) (lf 499769)) (node (lf 7047258181) (lf 1062954527768805432) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 6936741474914936373286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 9002956965054864048184) (lf 4765048839)) (node (lf 7046897705) (lf 6862963500321660567580) (lf 7046897705) (lf 7046897705)) (node (lf 1053955576127045770) (lf 7896161339924160348238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 1062977068226936936) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 136352529055790) (lf 129756331606096) (lf 1171471)) (node (lf 11216124825265393434640) (lf 963862685005758504) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1728595) (lf 1004418174752014344) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 9002956938666584981512) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 981863889644142608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 116553870114862) (lf 136351858475176) (lf 136351858475176)) (node (lf 16980386011) (lf 1004410480183771174) (lf 16980386011) (lf 16980386011)) (node (lf 1958079) (lf 7748380189865518874644) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 954857684640038936) (lf 778263) (lf 778263)) (node (lf 954873085387358340) (lf 116555749425204) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781959) (lf 1062954528037240892) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 9002956955159259398182) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209030) (lf 3441009) (lf 7748569363040101335100) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 837755296490618908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43435743043599) (lf 1135020364117442638) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 8707493781512778776584) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435957261) (lf 981902379597906006) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864371) (lf 8265069178910537269288) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092909203) (lf 1004403881369075724) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732084845) (lf 8707610877302113878028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330320810210796666888) (lf 837748703044780048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 981894675969933358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 945849386612178986) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 8560117993903508357140) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 119852807651352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 927841586313281590) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355079848104) (lf 13154115652) (lf 136355079848104) (lf 136355079848104)) (node (lf 3375425) (lf 114360618450986) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 7305757431078695960632) (lf 1204359)) (node (lf 11544100996) (lf 1135017065582231576) (lf 11544100996) (lf 11544100996)) (node (lf 114912455614661) (lf 1008908578629353530) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194605) (lf 1044946171204460618) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3359103) (lf 8707800059272789360708) (lf 9597722763)) (node (lf 7315234829) (lf 9150485866255372320796) (lf 7315234829) (lf 7315234829)) (node (lf 7583965263) (lf 9150593986731289870426) (lf 7583965263) (lf 7583965263)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008885487810838544) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 94565516558380) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295802005) (lf 1004393986301149204) (lf 14295802005) (lf 14295802005)) (node (lf 17249050813) (lf 8560136003903971360780) (lf 17249050813) (lf 17249050813))) (node (node (lf 15944730714125) (lf 981863891120898064) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 123152819290158) (lf 68723570810909) (lf 68723570810909)) (node (lf 827427) (lf 1099000916571226162) (lf 827427) (lf 827427)) (node (lf 3277077) (lf 8707773011286746021908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 108863999754296) (lf 13221568645)) (node (lf 126456052383911) (lf 1117015860944044056) (lf 126456052383911) (lf 126456052383911)) (node (lf 6107553867) (lf 8265105225299742343240) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 1062964968028889170) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743115) (lf 963877533110681628) (lf 134153707094086) (lf 95117487743115)) (node (lf 385065) (lf 1116978477548830748) (lf 385065) (lf 385065)) (node (lf 62128917192721) (lf 1004400582565707784) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710125199416) (lf 8707745983091911983112) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46732801155093) (lf 7600833256674315042832) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 927836088755142700) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844703002650) (lf 9932890132) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105591) (lf 114358605185036) (lf 2105591) (lf 2105591))) (node (node (lf 10805813389) (lf 1134992876326060056) (lf 10805813389) (lf 10805813389)) (node (lf 581699) (lf 954873077803057204) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1099000916973879352) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 101166210285606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 8707908139066776682552) (lf 13355786375)) (node (lf 11342766217) (lf 774704905331245084) (lf 11342766217) (lf 11342766217)) (node (lf 7315529803) (lf 8043744299713359953998) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 1099008059235991647) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 138546787147828) (lf 9003074071839315427408) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 837761893560385576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 1044940126038065160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255135803) (lf 6124985642184786214924) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1134986279256440848) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 136347495333934) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980336797) (lf 14966636582) (lf 16980336797) (lf 16980336797)) (node (lf 8658067577) (lf 6936741465019331723284) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 100059182383128) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1008926169741606964) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1099000917242314812) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 97867943788586) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111943) (lf 3277173) (lf 9002947960054632546364) (lf 110512261111943)) (node (lf 102815948431499) (lf 1008892084880834588) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 8265123246295321624660) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434528969722038816768052) (lf 7305577260705321746440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114908697059469) (lf 1008926176385433690) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 8265105207707556298792) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020102025499227619436) (lf 7305676342096147333132) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345582600) (lf 9150485859658302554128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094124085) (lf 1135017065582231598) (lf 4094124085) (lf 4094124085)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 7453331363877431509012) (lf 3195139) (lf 3195139))) (node (node (lf 270365) (lf 900819985864507416) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 8265105215404137693238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 6936804531906789441586) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 8560136028093227171896) (lf 1597587)) (node (lf 1409156) (lf 113257214492696) (lf 1409156) (lf 1409156)) (node (lf 114912455614601) (lf 7822347338732888768584) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1098989372571549770) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 107212047761424) (lf 127556503011396) (lf 11476787339)) (node (lf 103915460059277) (lf 8265069172313467502620) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 1135043453861691504) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 702640710196887568) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 954857684640104492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 828743701672427540) (lf 1761367) (lf 1761367)) (node (lf 16980484285) (lf 107761535320076) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799962132) (lf 1134986279256981520) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139100906021021) (lf 1135043453861691438) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 9002947938064399990804) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3490139) (lf 8707773031077955321912) (lf 1220741)) (node (lf 1384489) (lf 756690502392545308) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 9150566955237920948296) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 15570108511) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293082253) (lf 107213658914856) (lf 8707800062571324244042) (lf 95118293082253)) (node (lf 7583686673) (lf 774711498374479912) (lf 7583686673) (lf 7583686673)) (node (lf 123709085573265) (lf 1004406080123928584) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303956283625) (lf 8560181037701221892104) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83418980840614172431630340) (lf 774698308261478416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 981879284283686956) (lf 66524279119897) (lf 66524279119897)) (node (lf 14698569883) (lf 1062954525352886292) (lf 14698569883) (lf 14698569883)) (node (lf 2056439) (lf 115458116829196) (lf 2056439) (lf 2056439))) (node (node (lf 12684861581) (lf 900812289282998296) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 954876376337989684) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1004411581171810364) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 103365233573926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 107764756545596) (lf 13355901063)) (node (lf 128104447402121) (lf 837755296490569756) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315480589) (lf 8265123242996786741326) (lf 7315480589) (lf 7315480589)) (node (lf 16577880243) (lf 6272523563778688778248) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 927851487487967304) (lf 9003056058540317540434) (lf 13892706443)) (node (lf 133603213598867) (lf 819747498674798632) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222074355730) (lf 1099000913752653832) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 7453151215494289850380) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 954842291477315600) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 1008906378532012078) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980287645) (lf 860290894329774122) (lf 16980287645) (lf 16980287645)) (node (lf 8658034801) (lf 6936777493816350752788) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 7516569624) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 138546787516468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 909834889686761540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506487) (lf 8560118005998136262698) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 8707908141265799938108) (lf 110512261177481)) (node (lf 128655344107691) (lf 819740901605031964) (lf 128655344107691) (lf 128655344107691)) (node (lf 131405666967695) (lf 1135023662652325972) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664576213) (lf 8707529810309797806088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817677) (lf 1117015865977405536) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716799950966136882) (lf 1008898683024703528) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 46734814781461) (lf 909804096918732812) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025498824900668) (lf 6936804511016068513804) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 6107389979) (lf 927820695592353808) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 113257214492718) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 860290894866645042) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8707709960891962720276) (lf 3326211) (lf 3326211))) (node (node (lf 6509830169) (lf 100063074762776) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453701) (lf 1116992771199991862) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 9002839868166017318962) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p37645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12262be8488890f15f4243448d8afa123218ec3ad06390c861d6832086470eb419144f1878613c21b9c3ab06e50db61d5836c86d70eac1b544f9878613e2279c3c309e50fe61df83f88a6b15ec29a45338af614ca298c57b0a610c6e1d6831a863f0eb418f43fb877e0fea1fbc3bf07ed0fce1df83f287eb0efc1fa444f8782113a228c3c108a113de1e184f68a5b15ec296452f8af614ba2a5c5790a9544361e0910ca3d70efc8f551c78786471a89ac57b226945061d69140a24b00f489251238082448a901c171240321243d0c8830f4147fe08e814e8f631ec40e851fd805e0f228fdc141232e0f223eec8830fb947e60c281c0a3ef08d48fac00d043947ce33b83c9100221e27aac11115c13d367a68f54a3e31e6443c51ef8ba2172436451ed80aa018421751eb80c2174c1fd43c9876a0f228f4c5a1003208e28f3c56f0ed2161287fc18d21fd479627d84f51f413f0e3b4813323b242fc8f14fa19f42140427e8f889f433e84281909a89eb0f0c27a4f4f9f8a140c7a84f4d9e9a3d3c2818fc29e9b140427e8f4ca3c707dc1bd817b033d42762818501213947860fc91df90a2067c3d6c7f90f59477636f836c8b1315bc2c451db909222064418880a3b315bc0fc8584937b0d0c1a283311379475e2e485ea9e6b116c2338f3495c30ed4017813f232e0f2227ac66509e928065708a009f9f0f0c1de851c9f8f15ec35083e90a653d567aa8fcf09fe3f1a8eacd471c7613fc6ff44f5824e13d28e9c42f086611d41fd51d18782182c2d451cf80760a9c10d436f87560dba3e5c7ed0f952b861a0832f15c1473602183d29403280419689c4a397047427b51c980aa08ea8e3c5790af613c28e2c5d10b9a1d4a16ac21305a9470e27f8eb298272aa41bd8c12a3830f0c08e84f4a37f1b7c1b751bd878613d28ddc5bb0096177c03691b990c61e2e421878aa36f16a42fd8720846f172411b437187560dc28dac3ab0dbe0dc2141c60b014e0a0a8d9c55d099946c63ab866f0df13bf610380bf02113bce77e8ef3051a3c6277ec29505123bf27f4c2931fd146be2d785de84df0844046826ea35b10cc217847b07f546ae8d5909f081242128d5c40f080642ca8d4c40f0b5e0f22730c255063e08f25d4c0ef01e239824fad11313ea0cbc1a28ba893eb444c4fa833113c9469e01f8146a34b1cfc39a86cea3470eac32b865b06e546861d586570cb60db28cfc211012a09d28cec2a3233120064218800a337010c10e479990861e628ccc03b043d465e401879b8fda1e6a8cac0430435464e2ce859f0dd5464609d819e891715dc25f80dd0915463e3ae83b0a31b3cbc3b58752a3171af436287528fa30254139410d91121f42083c10d03ae041a8c4c03f0439461e06e8104a30b461484b85b521ad46162d885b32131460e2d4867b0c41460609384f8a2ff1e143fe517d8042446416e831ea2f7424c2338f36a2f300ec10d5177813a11328bac1d903d604128b9c56f0b0e067485fc8472117223c3d34f2f8db61b642d440cd8c0618e2064c0c9001e033278ec09d089d3b2e76590971e3a422a765cecb08ba116c79d4ecba17e119c7974ec19d5e3b2c22d8ec0a2e305f429c4f1d88be116c78e516f813a1142734ceaf1d96119c734516d8bfe18928b5c7f5109b213c42651698072449c01051678dae05fc1ad51658af20eac3748752a2c701041e851618bc21b1a8afc665024e0b928aec6550b521a5c343515b85ea140c0888140a2b3170402783dea2af028c2d0859d050a0624010478591161e128aac039028d1b4626085908d9b1b4439b86cca2a720cc44c879ca2a31dd43fd514f8e3e18a28a6c45d2079085e01a8216a297119c829486990f621a28a4c4671e0d451e1558fdca28b1bd433c51438c8217723bdc77b10ee19e28a0c6a502c60c7a89fc40b20a144f60758e9ca27700540078082a273005400780fd010544de2808113028144d635281630a6144ce0fc81d10b0a1ebc44c88448f2f21b43cb51318d721afc3a9512f807a0f420a8c1750d6a052e3d1884f110902260a880110295021e044800d010d16462bb8590a2570f04895512da24e051a895c60b014e113a894c6e706d9449e08c811703dd00162de80050bbe1ee689387b88f8315f424547818f021f02406c7bf100b210c40647758eea2012002c005000216f4115512791122172891c3bd22451f0e44487c290531dec414485f8b760f723bcc77910bd201e3bc88068f77222c3dd5125877a108c1e851238a360f4a890c7bb11161f1288fc8890f711f1e43d87c6a23b212c3c8c8730f21446e0ae8161004144660af815b0041445e08d82e4a22b01cc03c8020a2270cec193833914013fa614b828b1fd14446323864520ad443e32d82e4a21b060c0c38450a217442c81f8467204d442e22f845d20614426233905a9ff744248858ffb05e6412a885c2f905d64032884d00120360bbc83b51078032168411e51058802103c75e5103a0be10342058ea6a203167c16d823ca1ff1cf439a827706e1227e44f88cd0576229a87ec11b0042169c17350fb857a0b344a350f98c8a191c83f50f5a1e643d487bcc43095a25d287ac4a50952124c4be48b386720cec45950f3894e12ac24b8c22913f0af4166889ea1e3016402e81eea1df0af41668954a1db00f41e950eb8072053a874c2050761) (ReplayFast.packedGroup 6 0x4c2e0ff8174a6131a3c358530782aa4bda982c18103814c0e83d864120f14c06092812103dd4bfe2748566a5fb43147a1845d21414bee270852ca5f3123c26152f78ec2492e0ff924aa5eb003400a80caa5e707f41c6875d06720ec2977c3ab030a07ba976c18506e14b9e2ae92e725da4bbc978c49718d14bbe25592ed8aba4b8e9718c9aa5d74bac64d899d094231b2975d2eb096e128c63452eb9336127c4c052b982b24ae2973c4910aba4b7c10380dd25ce01fc08552e98c020a02973d2e71936129c62252e7895612946245277873e49da972c4ab25c7125463652dfa5be266c255899ca5c306148df52df895a12bc64d52dda37e4b6e32d8686a5b305f48c852d787f2123a96ac4e10a6103a60bd81f501d2066c07380eb0f4f1e9c3d0816c81d31ea43d287a10efe03a40b652d3809208b2968c1c902d94b3e09881f3033d4b360fc84ab24b14b2e36986faa5931f943cf52ada55a067a963c03301054b160ad831a903b207442552c385a6459a960c2d306b54afe08d82e0a57b058c29952bba40e456c37c51618eb6458295cc69306154ade00b8146a49b493440d52b590f616a2959c18b03dd4ac63d5819ea55f1eb40d052ad8f561fa2955c7ad0df1030e01c80c2a553138489a52a78efa1f22952c5df0ef21ff2951c0650442175c13452a180ea008294fd12702994a76373827906e149a61d59268a53700cc7308020a53341f47bd850320bd4a5e8ad9206a52b077c08546d184161db436852938b9e0fe2939c1f9026649cc8ec529182360532947c20b0eda1642946c5a30d0d4a0613b9280a51700d410f5289906e2122943c1a1250b1eac3fa51a1a3421a1a941c833108a1622940c2d9004149fe0c08183222949f60328174a4f706040c18020a4f305540ba48199076206293bc185236949d62c49273a40205da938c259231149be34e8752a4db10dc935c63108e149a6371836f24cf197c3a95265807e087a931c609050949863738370a4bf1954343525d82f60dec0d0525b8f22212c2c152598eb6162292bc17b0daa0d7292ac60104fd494e1028582a4a31bec927c85b0fe1493641b8524a49716249008174a4930c844fa5247807a0f3a29cc6d7086e14e2922c079017a041a921c3b1237605d2920d119064148fe03f8106a47b035c239523b8dd2152a91cc0bd016e008291bc693246b0564292523380220b92918c03901892f763718bdca45f036c0854bdd83120b7c1b94b5797ba0af45ab521b8c2a1d640be86d3086e1bec90d85388f63422c3d847ad8f5a2252916c88b034148ae0bf8538a4530f942d4522784720c8a8b0d1610b1148962e48238a44708242c852218ba60fe290fc1df020948763698538a4371fb4449521987c6122290bc133033d48561f1848d0e8e14ca909c1f90b1148464268588a41f45ac2c4520d813a032a85fc1a1217e1622905c7730ff547ce01a821ca3a713048e4c20b0b2146ee3d187f4a353134429b517d8b9247228b9c2a322f145c641487fea2c31bec8adc85b108d44ce40087b28f971f2c3da4e6180a2014c0f74a018efa1eca4dec5c70bd5215e0e88856913b16d48f9489b87c614ca44cc6d3109d225e3ad9206911f049c33282e6911b216c37f488b8156041a444c3c123a5220e730823890f70eb48be48778ade44ca439c409237521c60fc91728b0b1d842c2486d805246a242fc9bd14011f462fc87d0909f15c48b84843876e217a41fc02f22b51fe634b916084e308441384275842209d2139c21104e511061dc844087b30edc1ec43df876e0f7a116c20f045908a610782288457083c1154227841e089a16bc21305ad136e1dd84da87b70edc1ed43dd876e0f721f0c3b707c1135e1dd84d689bf0eec26f44d98776136229cc5710a7111c62ba84708f5f1fe43d747f78ff21fda3f5c7f90fd51f863fc87e083a3213c0e8482f909e20ba3d5c84f0f55207e427881e8fdb213c41f47a3909e1e8a005c7ed00151e363f6878c8faf1fb43eb477d90861df2435c87310e12076439881c905b220c41647d991061f6241bc883106d2046441881090b7223c446483b911e20ea415c88f1055205644788148fcb223c3f24855913221523bfc8990efd20e644c88389067226441948179132205a3f1c8990fc51f6e44c87da90b321b443b481390f6204a3e7c87b0f9d18ce44586329047222c41147cd91161f323dbc8890f6d1dce4448772904b2224412473391361cca42bc89d0e65215644b87328c6721ac319459b90ae166a429c8550b351ede429859a8f6b216c2cd47b390b2166a0e8c7b503a11ebe3db81d08f4f1ecc0e8477f8f5e0742005c77f00151df63be800a8eef1ddc00547738ee6002a2c3c1f90ade161c423888f0f4e05ec0cf888d0daa1be442288990fc60bd41ad52098082145c1e945378ae214da291c5730a4514862b985208a4b15cc29244738aea11ca26ec3bb09b9481e2b785848b0315bc2c045838ade160a8f3c20523cd085e12b8216a3bb0eac8ee50ed877a43b28e6c3bd239946fe1d591bea3970f0c8e5519f8bf2467a8bbc3c122ed46063329180a2df0f048b74f1d87823c728acc3b722b1458e1de9162a25f0ef48975129875644a2247c57d091d48161e090ec87a30ef41e843cf877a0f3a1e9c3bd07a50f361de83cc88a70f04229444d87821132225c3c10895)) (q (ReplayFast.packedGroup 6 0x6ec2ab84f1025108ce1d691070e8a1d3c00a8233018a16a42ab93910c1910e62dd877507ba11ac1d6859f0c96168c11e87b71e3a005421c88431ad510ee0149395126a25041e48d2b087525062dd83ad0ffa1de46bb443b875a13ec4a0804b0b7600a41da83ad26aa21cc42e816b0eea33841ee814d08d6043c00d80170ee608f421d859d089e33f2663c325198d34ae2dd9395126a0eb46958d77928246ba695c04b0052218c3c593ae84ff09b471e933d272a3764660804b0812094c655827f274a218c6c1878b1a5633d401293ae9a570a8c14d8db9275a358a655c3ad23ed24ce1d6800d042a08d2136ce3d0e364cf49ca8d77047e09541368d9d1bb23304025840904fe218c3c5821f004600fc036816b1a4909fe9ca8dd9267a330420485bb04aa367411f871b0bbe17743558641278637da136d395267a24d41368d7704aa09fc10f8029272a4cf449a8d7704aa08fc01f803b126632ac0758ce1274e33ea655c06b00e2012c0b58d2a92673684676804b275d09fe99e8cb9043e4cf413f8cb103d6076401f803b1956329c08193a5051632d4176893305762c12663c73d075a1d2c36489f4926b10042078cc684db09b4011821e84db1e34432827f267a4e546bb823f04aa09b449a8d931c0f1c6431449358f1a219449a4d5b875a27d249ac3ad126a250635489f4926b35dc11f83ad235e16dc11e866b801a087a136c78d10060f2439e874b0d92466443283b5075607ac0ec8103128236d465c8da11ab633b42dd935504220a2c075866b126a24c413687b4928307ac0ec8103271e119c22e8e071c3e382c6638d690d560a2c07589409c3f4d54355916d1c3d381e72a8e071c114e3e67d8d131c0f1aac9aa4d939b5e36842dd93989aef0eb411a800d043509fe1d583ad04fe4e3c13e471ba78a37cc2d98e4f27261c6c6bb8cd7853a495238dd3c51be616cc72785b51ca64e54703933d19ae100c1d58dad274a364c9d68dcd054a1c6a9e2d33d272a0eb42d585af0b5a37646fb8cc1081247dc9e1d33d272a09546ce93c3278a49546b181eb03b24dbc10f93a119ea040c01f828b12660bb469253c5854a0a746dc8d6327424eb617593aca7874cf466093c301d60a9c67a533d84ae4cf29e1c217198203ac9b78cf4a783167431053bf8d064ef62d18620a777055c98493b9829605c29dbc5ff1e394ed638c8682a76714ec2784f558a063d529d8c6ab16ad4ebe075806aa75b0eac1aa842f17591e3e2d18684816703ac3b9878f01654eae00693a9802e05329d3c04b02d601b29d2c3ab075a0b8c170859f2747005c11e53a187560eb46fe93711b054e7e04d8284a733368420091429c33182c0538284908716ec1db87750f6e210c2fc85f708d6113c70c53978bee1eda0a0c79902814e4e12a9340a42309548c447df8b3a113a12dd2110fbd08de6a9873d075a1d2c12d804307a24e5c11b842327264d04367885f1b4d4e4e6a9939727324e4c668539d87560eb49b8539384b6473402183d1272e08dc2119209273a145469a804b047e0ff41d68e3d1c9216ec9cf85ad10ca4e4c2ef539f804e08fc1d6878d00da05ac1a58da6a73b1cf43a582550d9d4e6e414880aa733354c9ca8e00846f4e541d69399046e10c29ccd395075a10c412e85e713ea368a9cbc25b00864e5c1e8539386964e4a9cbc4251c4945d6198890e84b7473424881eb0e9e4e54246873d03b2096c01b803d079645d42c890f484b7096c1e85395875a4e362e980610479096e248938d03ce0eb43a585150a1214c48f5825b25d7096411b425b89221cf40ec8591271a1d2c3638431267a01fc12d92eb2727369c72486ab1c794e461d6844b089a4e3e2ce801504794e363a781eb075a12341f283e704794e2e0419389802a03129c3c47522550f662dd83d8a70b14ec8b7538380ae0fe29c0c6590d054dfe28a90eca6fb0eac1d6937b824e199417453798bfe18829bbc03707a14d6e1d5935a964f0cbc5935255875649523eac64f02224dd416a87d5021a1e6443a813f068a19da9bac331065e04fc8f88676a6e70aec5aa53718cb60b8a9b7c2a723314db61bd8bb4a6d714640dd8088a6d3006c0a653678cb21a1a9b2c1bb21d54d8e32c93618e321a229afc1c103324d76537837d14f54d6e04d827ca6b310242dd804b07bd4d5e39e874b0d9d4d5620085bb235d4d4e2e383f889b7194c08a84daa6a32d2c15e8bbaa69f144c9a6c11d02994d2e5d0832f13cd4d2639e874b0d954d1e1d583ad05c2004410e5345806e109c1e85343806e0f4a38dc71b07494d061d68348a67f1cf43a586c6a67b0eb402a8234a6770e348c75339871a0df45d6533786fa056434982d3064e0c2c8c793358fb61fba933c66324cd4cce19d866f20954cc605681f503414cbe25f87390b214cb68ed86b6a65707742a5526b81ae49aa914c7c1091a110c914532988ce3e22993c68f02ae1492992c76b0d021b2a95dc75b25754c8e3b786caa643036406d8020a63f05ec36a835aa63b0e748da531b8d460c8a3c8c76f098e16420cbc1f5108a212c3bf8791032e03ca98cc1570d1e148a8add15b0dfd4c5e424884b110221ac35a872f0c911f862c4830d0fc2214298ad11b0a6545a604d9168a627026c06553118d220cd43575307866a4c1a186c33502aa1a44186530f82c614d2986c6d322c1) (q (ReplayFast.packedGroup 6 0x383605581ed0aee076c2be846308ba383426484c3007e040c03f821ca44334e49ca8e4727324884710539988ba48249108dfea72b34e49cc845f007e0f4c9ca53999a72145c22f939588ce378a9c9c1950dda1592883c5bd0092092c1154daf837a15dc2bc8519220d09b6207826c908314346d7483d8aee15e428a883d10814e4672686ab1b5537762bd857d0b7a16ec6a791eb1bb9131602584010b5e15dc2be84c501ca08da9c7c57b0afa355c8f58e04a71736f471953758c02188a9aac65b268f046c173533d88ce37c292bc29d24c9387e13091f29b6b15e42be917690834dfc2bb81db03c615e48918db4907b1c742b047eb809e17041ee46778c9a387c89b4651a3b61ad2026c64f0f3616d41da82f5107e044433c867703e605f432882d705aa14dc1c38155107a21043ee87eb0f5e0c340269256a61f480c90352eb8af615f4975477b8ef61ffa975c05708360fd2910c7190aee15e428c8560a43f10949bb51f78b3e0b928f8c2a5043d46062bd85790afa1134225801b0b4613e28bfcc7f057a2e328a2c5790afa029c3058452a20f1c742b24e558cb60b9a729c5790afa113400783d281ab12ac50f40d381a603543b94e4f8af615e46d04e3986460d2a70fd1f10cf1382e19082e29c13493c37c4dd5855608aa6d7c57b0af236ba6e7c11b234d370e27d850309fe34546818dbd8cb2471a6dac1c10ac536be08e84f29b430f0c8c04d93854a0862499c5dd126601aa6c3c2a524c935fe2bc857d1af717fc2254d7980ae0fd26bbc75b0dfd35b6374819106e1194632886d505ad35ae35891db240d35a603092209ab709448a14d5383a6487a6a2c04f045534fe2e383f69a774e6c26b4d318c021892695c5ff089d347630584509a3315842b58d13830e152a43cc5bb0812012c1ee479985fa24d40cc88790f3244da687c5bd25a5342e3dd877699db185461745f58bea2802674c0a5014e0dc2673c6a5261d338600a844e99bb0fcc1fd80570865336e13b818d06d5331e11582cf0f9e1ef265ac01b0195329e45086b0976b04545da46758b8e19d25dac65309b92eae00482d684e30aac1384933857e08aa46bc23307560d541558b4891431fdc44347d785ae1f5c3da467588ea0fca026c20f012201340054225883a17a20a0ccb526fa08cc10783ab075a228c9ce88a105c20b8c9a3801b0c96168c1428141126635146898e391af60ed48ce84ff0bee37541d78db504c2098c66e8bb51ca505061d583ad05c20b8c2d1801b050a192c08788a1273a228c65a8233194e331c0a0919d19ea19d4673414191464e7445083ad07560b8c2d182e100360a146538cc70c96043c3078cb526fa1d1439e8721044a358c6b681411abd089617d82330bee089437a8db90ceb0aac281802f05f60eb49ba8b46844b08cc10783ad16b22eac46b822506621edc43a8674998f183c11987450e7a338468c919d0e42348417c8cb0994f0eac1d682e105c6168c00d8285268e2284307939d114608cc3a2873d194e338468e8d19233a098c3908d211a761bd415586411739329e1d583ad05c20b8c2d1801b050a192c08793471142183c9ce8cb526fa08cc3a2873d194e33d46b1919d0e42331c6dc4cb18dea0aac5ac4ca78c1e08cc3a2873d0a06329c8ce87211962370c6b68cc785560bf437a8b58994f0ed4119820f19da339c13082630bee329c5da8d0a9963140c1da860f0466083c3a2873d0e4205046cc8d5f04c2098c2fb8cbd1b9a2ed643685bd22650506281802f07560bf437a8935176a21e41bd814091434e7465888a3198e33a469f8d0f0a06228466d8dae9a030a6c9ad4cdba33a0ebc6e748a1876a08cc1d583ad05c64d1c2d1823f04c2098c4508cdb1c9e34ac6bc4ce9876a4df41198cd726de340467384fd19d233b49a3823f04c2098c6538d0b1a57012443685bd05561fec88f822a99d30eac6748cfd854a33ee38f83a499d30ebc6784cb5996a16d42d88cc799ea4dbc6fb4cb587560eb449985b326e232c6689936f1ca932ae018938a9283004400d80c4926b1404326914492670b449d048a387560eb495f48a187564e7a421c475083e131a3e5c4110b76012c2ee806b09460f7238dc5bb0c7e10142ee443b80d646e42ee4439887200a40128cf4887333040168ca687bf16ec2ee42339aa60eb49758232846f00a41e4917f00d508ce11b8d53046632ac12a8da684ff17e43e5919e84670eb411991f684db094c01488030ffa1e343bc806d066a46ba119d395267a38f413f893504da4e941198cb508760f7c65382a3053610e221dc29d054a10e665893ad19790f7e2338cda846709b49d29395267a38f413f893503d607641198d870872382432083df020633ec075843a87bf0a8c14d83de88770eac1d6896712de0b4c4b44439853a0a941efcd69275a36f2119c26d274a08fc99e8e3d04fe24cc38d81eb03b20eb411983df020633a421d80eb11460c9c45043df85460ebc6bf423384fe00a438d9395267a38f449a823f04da25041e484fb009616ec1da8933042610ec153829b198e08cc072806b0f061e3421c88650d0e1aa48d74233842600a49ca8935047e25041e484fb009616ec9d283b51ab61aa49aa887310ba05ac3ba83dd07be11ac28f84390d1208cc421808b00361dcc0a691bd022a34c2421c3ad220e079c0f08021018a) (ReplayFast.packedGroup 6 0x5322a65d16b18850b0616282c0a9930ac45b954c783220dcaa62c61b18950b0616082b115a5530e0308238a9530b14a5454a7858a529aa60c5bd220e52fe3dc85dc861b1d8c0fe830c92ff25fc24a8998a97b07f4a5dc3b111421ad2a5cd46d18f552dea368bd8a96b45ac63d54b3a2d628d2a58c671026e3ea2a57c15702aa2fe2706c66f1c19441676891051d6552b61588b96a9570ac45aa54a583fe1a440aa8761294952a616182b112a5529e16182c1125d52962c48849293f1e843ee8881282a05c417a86b0a12f190484b4f9ba93e3e6aa51c2d3282952868668641219d527e32386451f553e6e7ce86411f35527610384c30215526e09b86710605526610584c2a92f1ce43a386cea92b1d5c33786b090af1a440aa8856a927081424d9468a9231d84a47c1ff0b11523606e948b897a042aa44c15b05cd521e2ac8088a2b3448411548058f7e20148ac54858ab2130aa41c6151665520623d8638a66b11ec03083f6861b0c3499a83b0939b0cc44e6547f83fa51a2784d02f08ce3c22a3ec74f0e9a0b941718361023e07baa3dd0e31f4a0bd48075479837a0222a3bc2bd139151d615e8b04a8e704c4a38d2030b1151be1eb8524957b0af41658abca8db0814a34546b83ca040a8b5d1e722d643a2a34c76928cf483c87451b9a37201aaa32c93f28c70aec58b4b0b857a2c2a58cc2bd1631518635590e4a8bf0af41668930a8bb06fc064545ba60213e2a2cc7390e8e1b1aa2bc13714a5515615e8b1aa8a71a4435a54518842015c69f44a189422cda494c2cd059624a2a27d1db0b11513615b8b16a8970dbc08f911490df1d7c437544988f6130a437c6910c921ad4440886ea88f212c4358648a88b511419d8339147151165ab9443868a27caa20c38d168950fe337833b204550f65ab833913a53c46788845b1e193c6678c9062a877026c063543996420ddc5954a4b857a292aa1bcec508ba39baa1ac1d303be040a864d0a9219211747a454338ce608da78ccf1908ba41b2a18c029081e012488393c500d550be10381c0a85b11dc78e542b80ae0fdaa14c64f02220b5a9f2d3e51689507e1038102a7cf04449f353e5871a2c82499c0490ff6200c3fe911f0f1a1de44994ce98e8233a4140836c8cef140433b47d585f61f5293ac1ff24e921ee2d3887a926b0bf449a47998b621e626adc5ab1ab5161e1c18586a173170c85c526d8b5e4f9238dc5ab0e3514e606b926c82ff05fc29c45858ade1612148c291283d4d8e28593629d77057c75d4d0f8496343a98fc387263d509e0fc925890db0ed443647d184221f42874c76921d1504601a941084ff04ac13f542583a6077c0845423875206141b95421807a4832a0fc08d0bee09caa0ec53b08a1506e893814ea833037c24452bd8d4a4af2a0bc5c30b8a1d4aa0ac69106154b362c4881d08e5456e3b2861522b64b32a09c01b002203fc0db80c4a823099410d540f8b4217a2a06c05f07e9502ea05840d080e4212a05cebd07fe3aca86ac60308a542e62fd85a8a163172c1fb50838e9e1d1c2bd81610a663b2602d81ee9d7f129425484a713313aee11783209d6b3ad407880ef1cd53ad676380eb1e6d3abe10380db03dd3aae7558eaf1d92102475f4eaf9d563aec75784051d693aae8418eaa810f098404350839d92420c75f4eab9d763aaa841cec90822420a75fcebf21293b262068ec8a15f42bc20083ff21a942be85c840b2161421e2de822a9d93103c20190ae9d7f104420390869d773afc76484011d753afe20583ff1d7d502613291f2a80f499c17354058afa03740f7540383fa05c2a00c3bf0ba63cba457c8af0b514ffe2b7857319152aa64da813715514ff61bb837b14ed4fee1bb837b14e94fe630580a70aae11429fbc6350b514fd63a087c0a7e702942a18450a7e31dac36352b38af24aca9f7c1f9033d06860fc81a0a4bb07dc92e53ed8ec24c229f5ce21228a35f29f4c2551b254f9e32782d4a5071d840ff928326314f9620091fc898b20f426242a18542031a262c5d7098a4e829ebd1771c2913169eb84c48f97130c71444c5a71e0f542eb842f1be24e2c9cf85af005e0f243fe877910061e343fd8775005e4e2c2d7938f19aa094426287cb1c514f8e32d8684a7c34c24419887ca7bf095410e53dd84c202129edc4ff1c654f6624b8aeea7174f549c58df10a0639329c5d3d909f64e2a9ecd3d509fe37c29ebd3d11aad4e9e01393a6a7ab13ec8e653d385f64ec29e8c25723e54f3e1bb8a06a79b09548cd53cb805e0f243fd810d02220b541868ae0a7931a041d447958f0a1e529e3c1bb0ac54f1688f8782a787168c31353af8c020a849d6c09b05014e963c6880ea74334e413fc27f26de09fc0dd85770af2158c13f85190e7606ec3a185770af246743908566a73f10046f853999282469a13fc27f1a114e5e10885ab272d4e561728372a3770ce4729c1711aff46ec1d8427f84fe35fc7298d38a67b08fc8cd4dbd8a1636f2729ce4704fe394c99e52218b7a16ec9c74e538a2e394a706c67118fd37761558cc69a9f006c0a3459b8236051a13fd3951c8e34e413f828724c909fe69c92091c8248842d6884101561d0c0f681e31c1a378c6f68ddd0772193401f8d871b76499414e80a906e2359c10885f904fe166c1aa87c71b0a1f4408d90fd05c20aac10e822f1a9d)))) (q (q (ReplayFast.packedGroup 6 0x51d458c875f0d0a515433793090d662c4432095af21c956c6ace95b12a661564a3a8a4b16320ea434294550cde0e5c30a9080ab632c64ace950129e556be315860f0bf656c2a80ca4b03e61d7c3a3954928ea04c4ad7866927762c440b1932d2a0214c430185fb0a1e144c7d38f9508b63e22996c75f161654842ec932cab635404a878b0aab5f1d7c52581f32a9251d4ab29455026256541ba95aaaa03058ca8055958e821ce4aca5565872e5592ad6c88f226956ae0f992071092211c3d0908b2b5353840b855658cde5594903553983fe04c40cf81c92a7154067e39500ab3b567458c95972b4a2c42ad3c83b0e6556963af954928ea04dc33881fd27752c4615e8b10ab47170c2f5531f857a2c22956d31f070e05ec956559dab3a53ccacb868728ea568c0448551239644d2ad1d4b1163156862e185e8ab3b058c58c9597095656748a082d12b4146de15e87390e9e1d343a091c5118246dc58d55a183fe1d942c488490fb25524a3a959f826e19c4180559d8386565c58c9475026e19c4a3a832503fe1d943a3858910921f6418082d12b3709541915599ab2e2c64aa486870112564ca3a5597857a2c3aacac7212a6717ec31251df83fe54cc90191d90392477a9fbc63727ed564e3388f72ab231ce43a385e70d8d563e3ab866d0d6156362a78b3eab173e247c784031cf5506e3a7874d28353dc619c8e529edf3dc43208f6eab133e9c3208fa4ab0f1904850414b8296500aac2d053229345248164e5383fa394aac1c1370ce254eaa39c15503fe0ca4a394e5382620e2c7295287a50e0ec2ac0c5310a5a05841fb557f87860efc2964b27868a2c9aabec3c30cca16a2a29c7390e8e4a8e2f386ce8fc31f8498392a328a555ee0d680caaaf31964298557780620212abad1350691480e0ff813324064762a73c1d3040e295c7e18b2b22d60b6ca73557382ae4a0c984850128e1272e1fd842e9343515c4e589cf02762682ab8c2d10ccd4ca67d393291dc11ade2a58b3e8d671adc39286b2aadf1a3c35a556d89c614b2ab5c3d7210955a6006823caacf1d6c2c05467840a0e2ca3355659092211c440885b0d621ca48d8556386722d5aab0c37522d5549629995250a59557e04f8280aabb313461986711779556e8669093080242b240cc17f103214e2aacc54b03ba14d2aabc1370266296a349c1ff02aa54e20acc1590d2555563d6819eaaa719cc5ab52cd892a4b32a3fc391068a463a417c3c7026e19cca3f8507105e224aa3fc6730dfd49361a2947e8d270f5c349924caa830f1c09b86732a8205c2aa8c7dd0615553e1c6916aaa9b1d5c979838d0cde2232aa5c6ab219940d68239035080240a2aa4c3450676272a857d0af214e101484452bb80fe10ca6b5c75703fe4aec3948d6aaa8f07fc6bb5545911e1472aa1c7570cda1bfaaa0c50710561e7aa9fc76903fa483e90792f2aa7b1d8433786b10e521bdaa9dd3b90d61496e09883950eae19bc30d81a30f5a1bfa1acc7610b110c2642488450fba1f8c18482ab06b103ce92d80f2aa73480c2c1542782c60c8a94bc131072e509c42488470f42422c0b781c927dd35de94b8d76aa6f12c44375535aa6e54d453c5537826204cc5e75535826e2a9aa2bd53328ae2932a99c13102662c7a8f0d1e10b1124de25b849f126d4e960259359274a01aaa51c96912de0554a51486f8bb221baa87c4b12a1d20164028d44a61705543af93072616191c3d1c7a3110a514aa93c4b12a4d54c60988aa8a49b4934239552f82aa53faa96c207280954ae09b8b20aa530e4c8b5552783fe511aa2fd4a928bd54960ae84f6aa473e247c784011f4954862588b0aaa3f42bc84c551d83ba0c8aa8dc15528291e1603587778f0a1ddaa8cc5d9040a511aa8bc38928d954563b087e183fe1f82a89c7650b1146ae3b28580a20b46ac882551196162cc24e4c9c9057a2742a87c5d9288d543616282b113bd542e02591b907bd54268938164aa0f12fc8e455058d220cd435a54478eca511c2c455039da219047695501a57a0f8c31c54ff8ed2492a6bfc1fd02620e2c6bf8172a65f082c99754fd824607ba446c88d0fe153ee3b2924aa21712fc2c84f03a2163c2c780845b1e0550dea7b9436a9f30e2c8b554f788b63b0aa7ad0ad0806424aa79c2bd16290f862e083e0a9e313dc29854ef82c60c82a76c7a102e553ae44086aca9d3005c0415465a952519288ec2030b1244740794d458b823512a32d45f28c9539e1ba836ea9cb40a474d84032069538e0fb8393231d529e8708f4108ce427aa4cc1032932041aa26c3c721412b0e41d87f0957b3b4c85084032169070e16081c2838b04c40b641c3838a2af4a2641a38346070c0d247a98cde1d643d487ab1102224c8d886ff0e52529a0e2cabd158505de248859082e705dc0e28172a65b4cb42c454e18392067aa53c6410d5d24a6a53892915860b2449f45878eb6161aa44d4890639537e29891eaa9bb062488a54db8ec6490a8bad4db22ea0cd419f8958a9b725ac5ab832912355366a6c8b57174e0cd44f954d9a9b20cfc19589fea9b32ffc1948a38a22344448248641208d535e19c8adca9ab2bc424a8afe9d07535474f82451d05535612882431f71534e4e1832f15bd534651783d7143d490e0fe9242a99f027406354cd911e0c8a522cad9137e04c452254c9858a) (q (ReplayFast.packedGroup 6 0x40823f0cfe91de51ade19a87e08ca30554348949e8a430d643478650882b0e2c96c418199ba10aa097c75b1cad024e0c08b17163a1ce44e88093025e2cc458984150d6e231c31b86350b5219f459084a506721da40fe858910a21fdc979946d168a0dd4aca44158e722cdc20a8b41041616442ac854d09222c845a28b3f25e614e440f87f4882b2cdc06b857503fa2cc431587470afe126c3b481350b122cf44228817247a0f5429992bd0a5a054c0f28b2509c21dfc1978b3f29fe05f4032949d14ad04be0498181118e2c7458981c328a65644192867d0d024f949fb873923a62d0459b849528d9024e0c089d1162e1ce459d8b1301262cc40978521082a1adea838b40882b2c941978155167607f43b484a508291486592832f02aa2cec5988b370a422d0459081fd026e05c43ce87a1102e1fcc9798b45092614e4ac64521966e2c94197815516762cc40fe876909361056a959470825f06044e88b3b1626024c0e18b1d0e7204bc5a0820b2216060458e8b3b0126070c1a3820b11862cf459881fd162e18ac59b86b700ca124c1eb8157247a206c3d08811106e05bc20a84ff0a411ade0c08b1d1676024c0e183470416230c59e8b31166e0f5c58b80d70e8e3aec858815703fa1d0431588c50b86033435b849324791ade2b9881b104220dc3d7852102f2133c26886b6918b060459d8093118a0ce459048c596623a6481c840f079a4092461c7390e8e4af4a778591103b172c99a412f868e274459881fd118e2c5c39c862b0e8e1da40978b3d0d961b3c2e18135166e18d42d4867b16422d1419c954e826b126c1eb881d0b1104be1a38b3b118e1d3c3a0874d0e721d1ca779141238a04bc31a80dd0b5255f432d8ce716421b2499a833904be539c085412f8e8e0d1c75d90b12579024e0c081fd038608fc58b87390c560ff48e9807f16821da40978b2502aa0cbc901809314ae2cdc103948c825f2c740e183470386514c58e409381ca231446184950ade1624a38924b108a04bc09a8092aa3f170c2f6481d903a48f2a80c1f707160ec2857d0af2a3d51de3fb837b21d1515619d94f8963b2c740c089d0963b2c740c08b42963b0d1458e945503022c84a2f855d1689518e2cf85a30c71517e0fe876326760e3465387f123631ca442d91b0a8ab55240c08a570ec62c84a26c13107164c62a1cc57502fe1b5cad3531983e64c641d8532d83fa0e2c72983b103921fd43d59190a31f04cc0fe8393231e4c663f987f50f421eacad447ad833e1eb48d852dd82aa1a44a9d4b1d830227440c08b1d168547660ea8530963b060458e8b40a2a7454c98c4b1d963a4764aa481810e821ce4a99855f22d60dd4a1c8721030a4b7298fd179043600d40834b1daa92060498f4a4f949e29341bd8b1c949f0e2c1bb8a4ea63f295ca7c8b20a3b306045a0954923b14c3e3488ca6a3b306045a28b21071a4762939c75b026256aa90dc1e50215477e0f28108a3b319bc6b54ca7868a4bcc3378ca68fc307fc1ac91db0fc12c4e0c0893f0302518a3f0c7610fc12c362718530961702247b646238eae188a0c0c18128ed188e0fc95648303517c39c81810416188c2ad8591149615642a684bf28aa2c34a3a839724362c4a311c1810c46157439c945f0302474c58583cd2b2e292c0448133078e3e22311c62328aa565c39c945f0302474c8ef8b0a8a0b14b4287842e830314140c0855f23b251d2907c4ab0eca483a900c7f725e5024e40b80d7247a49ac3bf804b01261e120c0c18128e9477e1e68615289920b62d2863883030ce48ec9597026e53cc0ff81c30a0a12ac3b28589109220b43d081810e821ce40b881552b620d1ca298b0b2a660f341e385071ece19a40de8720a3b353cc0ff84ab0eca162442887f725e65152282d4f30a0a51d45258765038606043a391d90d025644a9094732b620d1c99251d9949604c43b29455072e0ce4ad54505949653ccacb8505067251d28dbc17b07024642588c0891ef514163b291d9108e422c424882d026607fc0e1818128be1d3c3a0874d0e721d1c93992032b5601940e4815502ae0dd40ce95b1162202ac1a3914129de50d40839453238a4cd467384cf0cca55f428286050cd20dc48db8387263d395e0ff8137261d33a690092068303517c39c8e570b3e168c31c95071632552458c94f303fe33a42558359108e216c42488810302157ca2a94750c2a54f20c0cb1929e656ccad881ff038633a4255835910922204a2f82070ebe395c2cf85a30c7203742d3874f0e8e565cab98b1102c650140c18181222a042c23d853299d32c64aa48b192b6656c452581ff0ebe517c72b859f0b4618e406e94752a02565c8ef86712b4a0dd41c0932d16224c7c1f184bd05b633a42444e57ab3a2c6459395b12b6653ccacc855d1632567459395b12b6653ccacc855b1632567459395b12b6653ccacc94550c2a54cc348875f0c561a0cacb866d2b1e395c43e88550aa21b4c589c2bd16255666a3a8b192b3a2c9cad895b329e6292cad7945502620d2c2ac9598ab5f56cca79945f0e7218ac8e995af161556d6099953aab6712aca5294748f4707fc0aa875f294a04c432387a302e156c615e8b06ab5f1854437c4a710dd188e2fd8622ab3b5674ad8855b2b5d2c3615e8b0cab5f53cc0ff8b190ebe56c4255858910922204ace95490abe) (ReplayFast.packedGroup 6 0x98c12c95d513ea0c8475d815b2a71575681e90532997116c816510380ba4a5250ac04b00923f22277cb4b142a041c05f8739239213bcad094492996041c92283d1017e3bcc3a090d505460a6c88183711571532e6258a95188631245098bbb0c470cfc31154a1a9960e4c62550ada15a528420884051d7952867688407216542b676390ad08124332a24d4a10c8e191487053359fa60aac7f94a159696577cad08a14a6071d3c3a6912c942b13bc5a59449017e02dc50a84bf28a64c0c99a55c9816e02f43a7874d0e8e0d2c12a948522320c8cad7d4fd24714cd62778b4b016e02fc882945326a229ac99a95a9a0d6417ca90c45b20f54cd61518b4aa6072d2c2e5933504d20a8c192952126a2565453593032b5d5486a7c95a92a422d5aad4ca6b2aca17648709561a13e116c86154f9a0f2417c2078ea4942b5124261847b0e8e2d2c27780bf0ad6159c97d91052bae2d2c05f9351142a5652808c64120215126a2484bf0416040c06d90b101b2514c277910526a2529c97e864118965724624945f142553d63028284a89351243a3946b0a6644142778b4b26a2130c06e95dd2b2a575c50aca6b2b5256bc50a88b582625752277cb4b116a49141e895a109dd502ea0594f51d8d43567639093081e4332277cb4b116a041c90d8ef3017e1ce48e490d501ba1d1c27784890a663aac1e095d72b5253e438e95610cb64fdaab0c7410e8e0dbcad2911115724072a7cc7410e72558439044ef8e821ce43a383bf09de35a4ae382a327ee196c39044ef877e1d1c29883f127ee13bc91c50d596961d1c86a85331d5656549a894f9064a27d4ae4831f2a0643ccade8dcf2bc305ac7cc54f99d5653e4ad455b3a126433c22d90bca1ab518c2e586390c0a4c74ad948b59696435406e95dd116a2d2caefc21507a1577610380bf020522d686a847b116a5684aeb55db8a3a158aaecd5db0509575e88295b7a6a2572419c95bc916b435423d84bf09222d2c3a388b50ac65684adb91052b2a4d44ad481f92bad56deabf852d09da14cc0b09539a47251aa45ad0d508f612fc06e84912bb2568431a863716961d0439c874705461c84adb850b0a5a4414aca93512b5207e42c18847211654e445a85a8abb31d1ca3581030a6607c4aec95a12209576e00d82e6abb356549a895a92baf160c423908b071654e6ae995392b7957563b295aaaba751fc621876128cd573e2e583f2a8d70754a35548581b6057c03150d5a1aa52141e655cd96ae0ce4adfd5bf14714356a3195cd28c65684ae790b10986082c2a7855d0ab2040c06c90d501124414aca9351294e4bf49948641027630baae8d46d2771573e06d94992b9b1d0439c84c30ab246743438720ab970054006822f2232018aae4d5b9189156be62595af1425571e71c8268ab8b0af45ae49d7857a275a5c5c2bd1715570e1788ffeab83408c7b282f51fed056651789ff02b2287a441c74f0e8e496c4418268ab7f0af44f055bd857a2762addc1f703fa26cc15e89a2aa6354c409d8a28ab730d1419d8f9393e60af44ea4f879f263e7422d8f86ab6f1d0439c867f0e4156ce3a390b100c2005c13482e72b4956c651a82bd13b94c5675d887aa56b27d44568ebb256922ceabf9314915b22cc5ab8345115956be3ae944c85bb16a416e923895170ddc1c5838d1515486e0ea921a9fd34ff460c8a85072e2ec250aca151fd2285a4d8c1fd03ee08144d855a9942231145dc8a93186e1d8cad3c1571ca55696acd834a9caf196c72b559d854e041a9dcd3b9188556663b187671891565654a82bd14c12dae61782bd16d546b68d685cb085d06961c59501250a0692ac7c2a906de0a12a9ec11b2a7956367fd8b5696eb2dd415e8c48aaf70af45ba557394d20af455b5543aa862aca437c2bd10dd55965ef839314f1550e15e8a64aa7b52b4990543f871a50faa95c1f707165404942819aaa430e2c1c68abaa9cf0e2c1bb8a88a95b169c172549f94d6527652d839316b152361c5837714bd2ae655c8a7906f62eca55cc38b06ee2a1a416c5a1105929ae55c82bd07160e345354ab987160e3455c52958e9e1d043a687392529522e1b983a6a8ff51b464d54538c06113a9f2c0dd09852e6664d82bd17314ee615e8b7091a32f6415e8b52916b22d41c588d08133026404b81ee86c3048c1b082e0a633016c1fb52dd813255ea95cc2d325714b6605181eea52b471411e527d89fe21b292dc5c30b9a09a28efc3fb08612d2e0498b4b2a193fa64d5862313cd3bce0e992949697024c1588b4a9caf55f428e4b4b96963fa40498b9b1cae299c8ef8ef30aba52b2779c34503fa081c2c2916b10920de43d08b6724ee06143028ef2a3bf2d2c72b8a671736024c5ce861b03fa0e44a3f87f50fe2213442d95431712477c2ad94aca3bf1d5c9034e5796962e6c04991df173a395c1c7925b0ab252b292dc34522d5480e032888a9caf2d2c5cd809317121d8c1a28e56a3bf2d2c5cd80930162496c5aa518f83aa477a885c345231d3fa6a5480929fc3037403f948a8f5b1b4c0be87ac9de71d3c3a68281013603640f7810302a649f25a5c2c5012521be5a3886f1695395e1c78133263123ceabf88f299bb055c347833f2b052c76110834b04d12c5e9dc86b4962719b496e48c58bb24142461c49f1415206e40d829505123f8240dcfd9051a))) (q (ReplayFast.packedGroup 6 0x297695a817f00fe4ddcaf88a5d2b7a1764ad094a694bb2d4495a95ef28c6278caf983752be205fc15e875f00fe5684105807900ca1d1c13082572bd603e49818f6f2486054c0aa8321168e04c452e49e3ab9a51fcaf892b516a257bc416817f04162d2c032874f0e821d34ae483a7053257ac07c94dd06e607bc168875f2b7622d415e87f30fb257d47c989e30cde0bfaa6ec18d29b957d60a99242a89709dca255489864a27d412b94892b4957ce3a087390e42156434355f1aa6257340bf807f16a25684105807904c257ac7b780f9260557be10580dd097e0422ae4d40904c254a68108641203d53860f994b30fe61fd43d087ab29c205b2a59c76707612d460bf80652b92579ca228b5129661d8c8b594f7abde23425a8c74702fe5724af394f7288a1d0439c83750e422d44a76cf93071626ca5fcc13129da21225a8c7632b762d44334806523ce21243d0888102e605d49f6953502a6055428595a50a622fe2a7bd44529be53dca9495b0a9ef0194a6d815302aa53dcad2c2612b49579eae695e6aa8b3954aa255ef9afe550aaf6c0a329e957aea0482612221579e0bf940904c23f2aae4c17f00ca2e64adf957316ae5724a2287691afd57265ab817f2b7e2e6403295cd29cd569612b8320a9cf1d946bf54bb892252eca3695b0a97701943a7874d020207bc0a994daa56b05fc07e82dd01ea03ec5a580b7017e01fc03c87472812098412b82a3053644549bb94bb03ba062419092b4a9771d3c3a0874d03de0dc488c92b593ea444455c901b1f663f6480a901f0556102c5b9525b8246445245ac76307610b761df94ba82ff0b745a5959d256a0b742fd80e5047e2d2c3a08747092212f42609463105a18e42db85cb0b9a496c19295c9054a0a74a1a946b06e25694447934705ce006ca29854b285e2d2c143817f15723f947528fbf05562854663417f916a1d7c0bf95b116a32344a26954282ff1d7c1028589108a20e4a3482bd291a2d445a4817f169922d645a94e716ad4ad616e95e7020e56842fd8b4b256a082c25f81030c72188438f80d90b9608542ae945307a24414aca9351071657a678a906b2ba7117482f52b5abce041c26195e7286a1d045a582dd053a0a941b88215020e5684248946b0bf61d3c3a3863701ba11ec23b94052bba02a41e881f1220a574c19292b4aba74d44aca93b92bd22ae4ae955e98eca544c42887f72a0154a64d995291475579e16e82a7169557560988f7aab8f0af45c355afa0ea1904839553988ba3e32a98cb572b7e04c4ab9530d8c2a4c32277c4ef0a95458630a9160916b2e645ab95bf116a55caa7bcc0114fe54a45fe54df94d65592a5dc3c1105a527e06e8488a8ff0af4a4f4aa9aa622aa2433c497153d1dde3b194ba89df13a42b543df81b6018a16ec4ef16961d1c1ef83bf05ba018494a821504aa1ddc25e93f7020e02dc98a477780c24a542e583bf0c7203348f58605226a4504093888f24724c84010818d01510b76a6f83df0b9613bc5a587410e8e09a43bb810724363bcc14d82a306e20d2cae382dd111e518c29882e7002e0fea3bbcb4b29be0854134832507be172c1df84ef0e72474c072823f0e8e124425e841728c618e4066860510ce1ddca1a946b05520dd41a583232b5e51fca7b8017024e14c48d654f786ea52dc1df932105ce02a41ce802107d657aa3bbc0e5082e181443383bf0e72474c1fe8b4b0e9e1d343a380bf016e03dc07f82a326060d2c1829119064607bc091923905ce01141f58d6d09f21dda433ced3214243847e9933528611dde3bb94f71d651dde30287770be22d2c14395610b56159c376861d0ac6219c27d911f046e343c7e24777aa06579cac48641041e009c84f90c31fe2436403583b5012a044c3bb54df87be0efc2778b4b0e8e1074083921b2a720974030929524720c7c16e812729bd54e627783df083a486c20c874704c60c844fa8883a05a1ee6822846120a50b762e583bf0c6a0f9c16e43df89de0ff411f8b4b0e9e1d043a687390e8e54e4218842f097a518c10a91cd07be471412a8639019a1814441943528d60aa43dc831f2bca57547358ed308be3b0aaead5d5288a414c81e845f1e0d57567e595d52b1157966e7839b268d57560b58f9305f656bc28a90e4ab5f19047a0845f21853f2e829864120a11ee6072874f0e9a4a543dc80171d5e051a441c3df04aa2d2c10a84ef2a7210bc1de843107fa039411f874f0e9a1d1c05f80b701ee03fc98187b91d764464ad788828f7327d494a9053206e3a748288f6d008a16ec01391b91ab50f7e5a584ef2a7210c425e842f077a124439c91d307fa039411f8269064a0d2c18292bd2b9257a47e58e871da63b4475e85bd0b56013c11687b907bd3f2e5a595e51f960aa41ba947f296e57ac1d0946d0ec65752af5d46d0ec656c46448c9d0d1e329a7e5c605225618e42db92d31f963f4c22f8eecabd3540c50a95e72bca343c11685c1216557963df911f0f162174af255e79fa219047e955c981ee03fcae455e5942a01ac0128f431e4e3d04af1c5bb1ab5577e01280271dc154e6072823f16960a1c3a39539020e486c131825905360c844fa904520a640dc74e8fb71fba191402585c11bb95736adc95ccabab56c464495a7156552f63b194bcaa731ce43a7874d0e82505c2778b4b0e8e12f4211882d019a) (q (ReplayFast.packedGroup 6 0x2d2c21a80bf00fe06bc307862b01ba57bc77e849109365114adf82dd2b61126e0bf8173169610d4adf80bf2bde56c43b0856f01ba3bf423b849102b2081c03c874f0e8218ac24d88b128da49fc1028375280a16240a98163223221244228a2f015220dc3478523289621542678a070a961b5c518449b969610d406e8efd092205fc0b980bf2bde56c4adf81af0c1e01fc31582ddaa3256f20acc43502e606bc2fd860f02fe01fc03985b7216227d43a694632b7e18ac3a395b105ba15bc3b08a1313be27fc50f869101ae126c102949302b2162442488451102215435886f11476155c2af95248b6f05fc0b98b4b086a02fc03f81af0c1e1d0431580dd2bde3bf4ad8849113ea3e4c16e82a5053a51b497693ce886b05fc0d78b4b0f4e16dc3d381af16960a9caf78435169605fc0d7807f13ea01cc94a81732b421d04adf95bd06963e4c2ec8fb9054a0a7480f8b9f1fbe0aaca4647a782e605fc03f81af0c1e18acad895bf040a1e9c5099445094a53b4a3647a7aa1e56f224ec49d1186284224ec4b1093a287216ed5b12b7a56fca9b89d682e706bc2fd817305ba1d362ae862085bb05cc0d7817f16960b742dbc2610bf61d043a3932f28c618e42e682a5053a569418e81dd02b60dc417342dd82e606bc5a582a72bde0b7421ac17f29b206bc2fd86390b6e01fc03990b1252a039411f8b4b050e1d041a582a5053a2e7c55c8fb31fb2405c15582ff809e331a16ec2dd169605fc0d7807f2b42183c0328741069627d4152829d173e0bfc80f85d92b2a4d4409894e085ff18ac15e948d10dd0b760b98b4b02fe06bc15395ef00ca1d044fa82dd17fe0a9414e8155173e0bfa16ecb5702fe01944fa95732a620e2ca70417382fe01945a5843505ba02fca2281730e9a1d8c4f1815302c61e9c64488d10d1e07f46539583193a157c63d474d80ca1d1c64d876917c105ce0bf843516960b74a2280bf035e01943a78741054a0a74976874d0ec605cc4688bfd182e05541bb94da82e702fc10380650e9e07fc3d388c5105a49fc0e0812b19d205ca462c20701ba501477e927f09222354a5288d88e9b081c0328c9b12062d1c93f87690f4e501216ec74d02fe01fc21a81af00ca2d2c3a38763288a29745cc94f7118a0b7455c8b5129b50b760328747073a0b745f0c7a72b4923160328741054a0a745cf84a511892e7e1b8836d29ba048ca564b99ab2a35fc9a84a5d82fe10d4a22874d0ec601fc03294df14ba53dc252924c94bb5284aca48c583fe0d64983885114fe51dc5f042dd8e8202dc07e93af05ba4c7492d836c8e9b10d40bf8ab7193601943b494451afe2d5a21ac17f00fe568452e874d2b9a10d45cc88c527712e663af8b4b017e06bc307817f00fe0194315874703fe543c98587a72b4a571221ac07f00ca2d5c5cc957b0eca12c421a9275026e157c5c5474dab9a1d325a8c1532b492976130817e8f4f054c8c78491249510d63b281ff0962162442887f708691d360d7817f00fe019431587a70ebe183ca7b82052a1e1d34aca8bf926a11e9e5ab8b9929ce55ca3a6c4ab06b10bfe5ab8ab71736306c3d38c6c835f2d2c95a817f00fe01e4039874f0e9a0bfc10395e7288a29744588f932b7e284c93f81af2bde1574ad090b128c64ddc51d86850cde42bc07c81ef173e0e6c5038b5102c65344796908908ce42ea5a8c34b13fe51f41698ffe835f05fc5a592b505fe579c52e88b124fe01fc50995bf1f26511451a8b51035e518c50f8bef29260e3451d4b5191621d040f2918f29760dd41bb82a92896281a52ec17f2bce4ad417f9445040e01fc03c80650e9e1d3439c8a5d2bde1574416927f16a230040f780f92391300610381531ede2e7e0f2874f0e9a07042ad929e96a32d5c6248b9b18da327c24992f30fea207c29c8551193129760bf95e716964ad417f9445040e01fc032874f0e9a1d1c52e81af28c620b413095a524fe07bc07c8b4717de1d8c5a8935118964c3c5f34b518ec62e7c5a84bef8e821ce41d087210abe1a1a5cfc68517de2e7c5fe930f19392e7e24d8b9e97df2fbc9878c6e973f4ccc9838c0096a323445e38ba709364c1a5a3cb9925ca54bc5ff4a5d82fe579c5a592b5288a01943a0815303ba07948c7849114ba4bdc46888fd29760dd41bb82a92896305a52ed4ff1731278e3a395a4886b0af49798b9e835f0374103874f0e9a501497795ed035e0aa217fc9e3288a278c95a8b512bde20b4a31817f00fe56845a580790e8218ac3a38a5d086a490c7848f931426277c50f95bb116a1fcc3fa87d9103e0984ad289ff05fe57cc9bb839d09262d1c50382e3247a10041698ff885ff09843428a3b0cde0bfca1f82d1074e0a64a6e83729e132d4495a95ef28c6278c784924386ea57cca6f4f0982fe01e403f92b516a201ccaf790b113c610d452e80650e8e536cad28533295d10d652e95ef105a2d2c032862b02a607740f2918f09223c2450989b313be53b450f95bb116a15d406b87f503a2207c0bd926b247a281c21a94d12236415e13b80a89e13518c78495f31edf0dd4a6d47a782f607cc09885750f4d3c26a6f94da94bb57bca318065169656fcab98b572a6207cc1c58d7f02e61d743cf8c9f211657cc1ce819f02f6306a4f1d2b516a257bca31817f16961d1c4f195f3073a522452e4b479e12415a3d3c0d70f4d) (ReplayFast.packedGroup 6 0x319a2a3c0a50a8e064a55dcabb1f71413e5b2837b14c53eb686f84ff1f59411ea6a84ab27b140ae15b82cb17112dfe15b8b7e9f732a3424b8a949edf082c25f91869ed713040834f67856e0b2c5cb4f5b8c0a0aa2762c50923993b064e182bd137117362e686389d73119422b8f309d63411474e841120a13a6e2e594809403013c5004e8f855632d2740cacd057a2bca73ccf671ee613f47b54e53822613fc5704d9b9d8211542308ec4996b092ca184c9f993e140c27f904e993f40cc280902a993b19343278e8e9893312473a8e7909fa3a02624cc490a0613fc7674c499d7214047584c25807214348ff4c1d802232d2600c64d0cf12b96572837b1491233657f82bd15a122f645e88bf85960adc46648bd917e0af445e4acb95960af45764ae795da125c5734bf98c6a45bca4f4be1a0523a6c2079046973f12546124b2b87e642c44f18b2b0a7e420a5cccb991d4e3a842058ea297332e64208840f20b92e66830840d20e52e4624080cc96a3428487284fd21b52cae85889e3002e13da44ec02f0a062272594c16b2a1929763328a5c964f05ac7ad4b1d8c0a18e255dc4a709262a824e9c9d3071e0dec59449d394a20de454049cd964e27344e94a89a06a102c2029024940f4c04279496b92d6295c1bc8a8693c71d1c2e595812b9d266e8798c4291bf11b446f496b871e0dec595494ba0fa1aac83c410583aa07940824927877e0ef4217490b877e0ef421648a1824e147237dd5550df513be0c584ee85ff170417f488d911a0df41c98a88911b2aec1bd8c1c8f5b0e3444695008f531d84a2793ec8f4f100c78f47a38c0611dc2254777a82a07241ad46d7859a3ee2315cb5112490c36101830c86b33d1422f90c6861b02b485f430187163dea156c8a1292908b678280eb1d3507ee027822c826b04d45a582ad0de216dc1808b9f061a07ec2568999067e327c1d081fb095a0d64424855f0fb21d040c2836f05a20b347b7833f2b3d0c06156813521120c04186c55d0a450c061569089026a250c51d85b7061a0c04624896e86032d2c1d089430de21d8c3a0818506de0b440ff855f240e261c4248671026e1f64180430d826a2d2c15686f11476422418685b7128607fc2558c9c861b16dc4a183a10e8206141b782d1095607fc1ac88490fb2157cacf8e52855b0c3409a85b70de20ab44cc833f0ec60aec5338d7f01d63002186c2cd055b04d42db86f10ec60ab451d8943061a18ac49287f307161f6436b949b130d1b5e09a86f112861564a2a8522861b04d4156830d16a216dc4a18a3b0de21d8c15e86d70ab24cb44a546d7857a148c485946c861b2d441c58942855b04d42db81fd0de21d8c15688d91476250c337830d124a537c8858131130e1eb49dd899725521e9a186c66f03fa1d8c5a88131072e1ea40cf81c902e254ec8d8879e855b04d42db89690de20ab41ba81fd0eed0ab609a86d70de216dc4b4834b055a0c344cc85b7066a15640448be0861b04d437885b712d20d2c1568999059a3ee43ab930e855b04d44b481550de20cd43a089430ec607f43d1862b124a254c3f987ef07161f741868d9b2a36528c156877f05a205e41b747a3826a1bc44b4894303fa0cd43b186510fe62e423bbc691066a1ddc2eb8155066a536c186806516391b5e4fa81350a4604d42db8bf90dae04d44b48b9913311b5e09a8523026a45d436b87610b6e08144b489430f4619443f982bd0c551b5e09a8b570dae26744cd896b124e1d94503496993c625a27accf5105563d628e5d0152042116c80c50bb872e1eb20d2c131034942be24c8c66973f04d42db908913321bc419f8b9ea11304d42db8a3b12861bc4a2f88d898030cfc3b18c009fff0e047bd4fdf859a3dba7dcc2bb17393dbe15d8b889ed34114796d54b21a13c264c38e53857a252a674c6412669339e2fd8620993f0b3415d946906ee2d9a64ed46906ee43ec4b74c4986ee45aa60dc85b0ded300616682bb1186299a4f1c2cd13c52ffe3b4946697f304d43784bef867e16da290c7610a412f8616682bb14ce0e2c0988f64973f0b3415d945f17392e6625694a4972354045a8c2bd12392d1e1f192bc94bb049c27b496d86ee25b251dca3b06720cec48d4a3b96ae0d144864a31a50a22d21f0c04f07c1263e018808292d3263c4b449898cde19c44c44a07a5be51ca4f1c2bb16c1263e15e89449287263c4a149d787e2018a4ccc2cd26e5263e15e8966921712ac4a948d992ae0af44cf48c5880642da16ec2cd05b9230e0988e5310df0724a95474d8e9a25d23d1c953123a25143d18942905b21bc3d3c82d1299148e3d3852290df0aec43747a7859a1e9a437c2cd1721148e2918998905b0af44c747a785762e5a3a6c2bd12911bc637890ef05762e6a378d0ef13391b5e51c89e1057e246a2dbc5b7059a0af4485462b92ce540449245b792320aec4ef4523857a254224ec49d01d63a2c1558e86893b3bb41558ef889373b1caf09044886b00349c442dd85762dca0d7c7410e8e55620bfd04b1ed20bf480d417385a64ab20acd03720a21004816413582fe01fc0398b4b0c5606bc30785fb02e610d410380bf02b20b748589463105a49fc3a68f932b7e56c43b0849b1426277c50f9445040a524c09a8375071a28bc0e08a3b19ce14342ab91ca893756fcad895bd093a546216ec17f02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc4c584af190514a65188b93092214a45bd8bfb8ae615c4641857518ae163c257898b05963f8457a4b7b8ae615c48e4898b059a320a518c5290922392c25c8b9317f628c42ba83e30ae2318415e8b7a946315d42b88c211462492c2c885090e6e1ce4215842d0a6617ac0f2807f091a25ec1668c609463156c2ba8571039a071c0ea81d7041614cc03787470ab212346328c6314362a744bd8393068a28c49984c218aea15c461081d503ae0824299806f0e8e12346288c6314362a74099952e9843492c2c887370e721db4299932f19292fee2cf8bfb0b221cdc61084f107d25492610cbfb0b221ce4925859d0aea15c42ac85090c4230847e383e903ca058c215848d17d617946328a1b18c20cbc1a7910d8c2a36c2610c59f0b3a15d42b8857318ae13e41f2801b08a2121a5fdc5750ae215cc0ea81d71f8e315c1f28637091914a62948b9317f60f0c25c85750ae215cc24889970e721dbc3b68971221a30d46108c3d1882138c245848d0c2a0fbc2f485a90bfe3942886c5750ae2124488185e90b8e12342538c60a20712e471f4997972612442b891c912e114a62b884911c962e4c5fd852912e3265c4b88c3c932f12a425389968a5315b48e4820b0e721cf43b7876d260232542b484f309ee122c24685a30a5244340f74c958aea15c4a618c5097f715d42b88bfb094e308406e8971895e25c25fdc5750ae2318461e80dd0952265a5c9c56f0ae2543c2b785710aea317c24894d5172615cc64092bd17f63254257899501ba12343a38bf90a660414881807f15f6088c6aa554b81ba12a44ca4d33aa9637ac2818d32aa9713f4aa54e3589f638d2aacc48709121d1caaac1e50a69554e2b9856f191215cc2b78491293e12bc4c6554b8a02349a91dc191247554ee2b78575153e13ec50e8cff026637846938459029200e467b4e179c2e11546fa5537930a12bc63954c38aea15c4a614d2d88ae37e267fc4fd08c611542818cff1a5a309470741af835e121aa98c6e10dca16a2a97c345162f1cc40e381cf0e4e2c5aa57c0dd09194e6e02594af27360f6a8b8c5b522e1546e2b9856f186e129c6445519932619b44c8550f987653de2538c94a9df56842f485c70919054639881c7039e1c9c0a84c2b985631043368c3ea9bf037477e54cd8b8a1a742d454c398c619b46324e359c6a0f3427e8df4904719b463544b9a99a11846f794df09720ff420894c28973533431f8e4b0aea15bc22b8e311c26482469b8501295e209c412882310ea12e449a846501ca372468381bf29db00f404e80c4a9cf00ec10e54dfa99a11846f784651a0e142487654d987fa0f42a66ce45299a4dbc68354cda99a537c8e684fb1c96142471894af104e208ca6c54e18bfe16a2a6fcdef1c8a537c23182a71a0d537e22a94db8c4a17fc70954d98aea15bc32380ef097111062ba8571012a17e422054d58aea15c42b9856f19020f8c62f54d18b3a1892a66c3fd08161044a618deea7bb00d49ee54c3a6ee334aa5fc76f271152ee2328d06a2e313f41e49171295f15c42b9864d09ad52b66f7840b1c7d528e04e8020a9431184722549ba7365222a49c24d0001025e04b809d0f810f662ba857307b152262b8857302261362a40c04b07b50b5632982d4a8ff0a74974426f85260d54155826ea8fb0094035426d8b7a01243fd826d223e4b4aa3bc043043d4a26a8992890a49187637a85b10c3951a633d93f6a8cf0eb434d87529a3b029c68e543f80c250faa2ac0dd0e721232878d0f10479512e8828c30a87f174c1fb54318d4214caa16d26705c530c6aae942d176e19bc618542d8cda554aa0dc6610cba1d4aa0ac5bd297d4fb614c93d984c608626d5c6570caa1d4a5e1c6df06e52f068b786e70c160dc25dfc57b0af215f45e08bc309a22efa6d3cdab1b4e07ba9e7c6970d2a16a29ddc61f0b514ebe826905509fa40b293ac6a524e94e2634c86c6a6e71a64999c3e311364cbe0f2848ca65b0f8c218530f8bc23cba985c68127e14c0e38f942e80e319ec9f8406f8d3214ca000c071000201ba6bfc3391afd24ae4958ad3057624ba784cfdf1e114bde1f995cf25df173c3a952e1a82e17a24ccc2612335231699c92e08e9b428c4628ed485bb0b743a649439332250a495c2cd057a24aa970c3771815429e32c84f09273171c2f442c392720b341618b3a9273261c16289389f5b3eb485352b580820f3a704c38d0eba3824979529f8c0e112a94ad5ad228149d60b192bd226a437ca66526b8e6a1cfc363525b8e7e1c0c9f8524d898a3902925c76f0b21490e5e782cd12bd48f62ce85fd231617aa8ffc04b0c8216ac12885bb081210ea7b3c1cb08e128fe51f82bd14913c161df8f04919b3d9c4665035988e0e4c5494a89a06a2a2481783ff20712b5615e8ad4926b16c449a479980561e622e6c6050b9930960dd8c24961b1a7458651b1866a546a8d6c69d2ad945d6318923ca2171dbc8e950f38d4a53ba86fc5d3298542fe301942c9e670e7c97047d784261f5a493c92723593c6e23d90b09e0b172c2d44ecb9d963ccc230846508ae3c6a780cf0508c211947804f059e0a119c814502788ae409a847c53f03254226301844a9e673ccc22c8463211d3cce79184551e65420e79b90bd08ba424a5b9c5c30c712b2e56582cb056e2dca839c03328353ee625384a50926) (ReplayFast.packedGroup 6 0x322a37dc56f0ae628b4095872d0ada07340e3872705a2046c9568021182a00cc01c83ab05b622245e98bf70cde0e5c19493ff0df6462c7804d338ae615bc0e3923b0f8230543a393f72ae24ab2274c4e700fa14a42b9856f09222fec63884e9088a5062274c5290922099c03e8173085610b42b7857317f623c428e8d330dc200cc5c784e9091a1d1c6448667095e046c950898c89d315cc2b780dd09d22632699c03327ee121c246844301ba03842d485e50101139e03e85290ae615bc24883c31a9e34cc63884e727ee14ec2434d4f878601f413385290ae615bc24883e307ca31c427393f70b52110c3e08b8f01ba353c274c2bf191105ce03e82670a5215cc2b78491077a05cc70b8f4f07c60f9c63884e909ce0f2c01093f7088a037c3e04f4f877a15cc2b78d330a1231c270bc17304ce0ff425c8e4b0aea15cc70b8e3f0832334c718939b1c0539463378bd29c2f109c71f417382e6392c294807d08920ef413384b9092238fc20c8487293e12243a38d4f03ca226c2b9856f095e32226a7c5730ade26341f18d3389d64cba0b9ce4b241205ca224c4fb07a6010429d81739a6e1404718407d84ce14a425c85750ae615bc2488c5911c601f40b98d4f220611248768066889305cc1339103083215d42b784b90a5215cc62c88e300fa11241fe95311a6613ac2d48e0319a6384c02583db1012204c22084571ae618047224d338a960774699852e889305cc2ba856f11c615cc62c82670a5212e42248c531a9f0f2c6108d33883238fa0c5c18b0041112625c8e3f0a5214ec22440678ae615bc2ba8c591f8e17940828a1d15de25f40338cd28893099c0b9841909f6481403e85750ade15cc62c84910a5e04144be8cd301da341a0b9c07d0ade15d413385291c961244219842d0b8e05cc62984491a1b37bc27e853b1c6111262ba856f1c9614a403e8267092210cc21685c702e6314c6868e4b0aea15bc294807d04ce1244219842d0b8e15cc62c817318a6112427694c29a1b31ac3398bc496fb2bbc2f38c68889315d42b78e4b0a5201f41338491086610b42e3857318b205cc62988e32a62152c0ee85310d3250aa0b9c56f0aea15cc62c81c72552138428e855517da154c0958a9f18d605cc91d8c0d255a10861698bc482e715d42b7855318d6238ca98857318b2155454f812b25522fb427081c72256150c210844f0b4611240088bc505ca0dcc0b98c0c889315d42b788e30ae6316488d85310d322f143378c6888431554111c00f1a9d01f62ba856f11c615cc62c82670a5212e4928807d09c214740198c21084237d470b846108c639449db8d0c80fb392c25c852904ce49442ba856f11c615cc62c856d18a638fca2891d900fa14bc2968d3303ba07540f3815d299a152c224929a80fb15cc2b7857518b214a46298e4b04ce494424892bd08562fb4a50807d00662bbc8be8f4f04462df28ecc5750ade238c36e953118d617848ec54a18ae615bc2ba8c5911c6314ca50911b02c207940ee8e4b0a52099c9288491085613ac276853b298631ac3368c690bc2179c2d4808129aa02d47658601015153562ba856f18a654ec72554c38a52392c2ab953aa943392c2b9856f0aea3164037942b98d219c45e252518aea15bc471857318b2106c01b8c2107a547663368c68984313848d692fb0a5e1cfc35081dd223616a4224854a84cf15d42b7826718463084203d32b26ee380c2038cd29843308425c9250984315bc2ba826718460fdca1591d884cf14a42b7849118420f0ca8d84eb04ce4fdc99783ef0b52110c3e080dd27eb25cc2578c42a65f4fdc243848d08860794a1885a884cf3084294951b09c2099c1e6932b9bde0ffc7014267984214a4a8d84eb07860fbc4b8951b184214a427083cd22061244a8d8c210a4e37bc2068cd304ce1f0406e856f0a45099e39c951f2b42099c3654c219842546a928c5c71c7d476600683d1221b37bc2068cd29c6b07740f293f50a953086294849117f630843a38741090231869958530984312445fd83ef077e14a4a9884b91c7e12445fd8c210a5615b40f387530a5207943e0844307de0efc89a856f18c228445f285e9188646343628c4726f20cbc8864c6183ce1244630912f26ee041475f4c618ada17a48c68c518c4230aea508dee984312445fd83ef077e14a4298873f0d3a120c3e08971888616a2241c1df0906152a294c56f12e215c424885290ae632042ba8c5f17f65354a874bfb8a5e14b40f2874709192deead08e3e92e325c4518c5730ae228c464184a717f630d2518c49116f525c651885290972392c248897109f6308450d94c307c60fbc2f48e349437492c34c91d892e328c424885291c961cb42ba8571038e1c9c62885310a5a07549258c2b0ab625c454e8a1b18c6319463083450726185464ad251076125c662884910a5214c40ea85910e72492c0f2852d146212e42b883e307de1f044b885e926f2394464a912f26ee3dba64ac4b908c237d2615c571192a31e41f184a71855314629484910e6e16440ea852f2446472434c8a310ae231442ba8571039a071c3938a9d12f6286c6318c65068a0e4c9988beba50a0ec2518c4910a5212e472585710ab215743b691c90b2207545189135184214c434c8beb18a30f8c4b84beb8aea15c46288a9d14362fac6318b9382660cbc58b4a318ae2)) (q (ReplayFast.packedGroup 6 0x15cc2b88c83190a321c03e86690e621c9c515826711ee175c35788870fee4bcc5e848f78c8e38fa0bbc17309121db43b781af00fa19642cf87390e6e12440bb83e30a6244d42f481e50f8223dc4b883cd295925c603e86690e621cb42b88727187e30f46208be3141e0cd43588e3f10fe18fc60d48f78b4601f42488515069627d4310916f1e0236c2244c56f035e15c424881730e6e1ce403e86590ae632040bb83e31876168c254899501ba1f048b787370922463c29841af82e601f42d181af0a2a01f43878c50835f05cc03e870f035e120c2b9856f191232342d1862112f1120e0b9807d09031c3c3b7868a835f05cc03e870f0cb21ce439a8737092205dc1f184830f824de41e68c2a82ef5554246417380fa12440b9817712e206bc32c8655090255641f184891c6a14c2244c07d0ae215b42b78c771876145433e8489295a175c5bd448180fa06bc32c89710ada1244244848117f515165498bb9026228420d7c49112e223dc0d7856d0a8906be1e183c1077e06ba2a2d3f709724cbca9885a908861f040f585450ea523de4b8817702e601f42b8856d0ade124447b8c770a1614545fd83e307de30eca5693f70b52260439f874b0d324b824c0c53103ca079c3e086070ea525c60bb85730ade05cc6388571190215545568553191a01f4334872d0e4e12446448615094e12bc37b8c37131a224c3d5897105962bda4b8c1cd038e01fc1c9922c82ef05dc4b8854d146125c60bb81730ae631cc25384af1852474c4c242678ae215cc1a28a2a82e705cc4b882670ae215cc2a78c83095e129c165898b186a2bd41058fe088931124722497192e205ce0b986a909f61a2c03e49798c2a39124b8c5730ade099c2b88c8100fa13ec2ab8aad0e322f4c09d8089122b01f46a0846508c2338c9bf8d268df70644374836e82e705cc13385730ade28b4133817327fe15c42b78573190201f437d8aad122a155c64649158ae605cc2b7826717a60e34376857302e615bc133807d27fe2f4c09b86fb155a13ec344891519ce322430a8d41037a374248ac56d1b5632840de8ca491370e5c22246fb826606542b9856f11e215c464084fb0e5a15b40e681c70e4e1bec64686dd28d22f4c04483391942347c35d875282e7099c2b881c70e4e15cc2489223239205cc5158aab13162f4405681a5867206920b9c26700fa19a439681cd0e4e15cc2a78173113626bc48a839325564cc244dc26700fa19a439681cd038e1c9c2b986fb1c1229d237dc669090b0e4c22242678922099c0eb81e501ba121437d85910ae215bc4ca8c97113612a461d489b8d32226a37dc48504ce079427d807d0ae215bc35481770df630ec92f889a914b10ac9a184308df7121413381770ae215bcaa5417784ce075c0bb453588c63442242c26703d615b403e84851b56124429a8545090e0f0499745458e7e149c241453583d607942b684910ea614d41df83ef2a6114d629a8545090d121613381e50e8e12142994445a556485a133c07d0ae215bc24882670df61d1c222865917f614c41f181d50b22543a37dc267092212341f189968a530f04a7044899b561964294426784ce124424683ef0f82110c1e0807d0ada12242d489710a5319540f3853089130f0432c85a88893118431f8df484cf01f424882670cb211163a3957f27ed0ae64c18e1b08aa37e2133c74717f614c42408e3480fb1244725852900fa099c222859103aa075c15c86fb08921f0424487470c6e18d41df853109d616a237dc2b900fa1244222859103b2075c0ea85290a9a4724133856d0df6229425c89710e8e4fdc275853092e354c43a987c10d3a25c237dc07d0a5215347ef42b980fa14a424884450a9a47242ba897900fa1244222859103b20754294854d0a9e47241338e4b0aea15b437d869900de1b1c50d853d0ea6339c15c841907990ae6725852908920ae237dc6fb095e26424bccc55095e25e2222c52900fa153422285751302315415e8b78930315d4725807d0ede1db42228981132331bc3368c6c9303111403e876d0ede392c2ba8981057a2e0a4c1c45708c237824c0c5750cda0af45c046fb930619b44c044458922099c22284e98e721cdc9994445892214a413387372afe12e403e876f088912e62cf83ef265d122e6768c32888b17a4881426780fa15d42b98267088a1ce43b7876d18b6324c64784af0c2a12e44c8444580fa12448e4857310590ae667f8d2d1bc105ce2b981731325099e03e85291c9615d42b984910572111433682670b22153c0eb8c5d08921f02133ce4b088a19b415c807d0a5215d42b9876d18ba099c245844988923432222c07d0a5215d42b9844509cf1534627444580fa14a42a6852900fa0ae42488573088a1db46398c75095e18544c284b989164de472244458ae607340e387272392488c2a78985154631d40568a2307260d1494342b980fa14a4725857309221ce48e4854f0a9a54dc133c6a90cda54640b9c4af192101f625c8e4b0ae615bc133807d088a38fc0b983e30572322c3388bd285730f8c2b9856f19122e3c2f382b915ed05ce248807d1c9614a40b984451a1a099c24384890e8e079444d9552888b05cc03e82670a52392c2b9856f0922139c27483bf07c60f9c1f28c712a62147424185530aaa04ac6468aad1a66110c22284810b521bec33393cf1ca2) (q (ReplayFast.packedGroup 6 0x1cd42d18659089e31820bbc15100fa019c0b6854d07a6003c1e6937f077a05cc2b681d303aa07642c78fc704ce54c4695854b0cb24ed42d486990bf61d4a0b6c07d02a24dfc0b6871904cd05b60a8807d0a2a124439381c7039a15c42ba872d02e6019c9bf866918ca05b492593bf04cd0546248806702e601f4334872d0aea15c40e681c70e4e15cc0a88c5702ee31940b6924b18c606bc03e93bf039e0ae20d7c6690ab6142c89a8a9d035e12220e7c173089645dc2ff83ca82ef05cc03e8719057245dc1e5416d84122a74105897b072602b40bb41518922019c2a884b902e601f43968575039a071c393857302da167c0a4815103aa073c54d8fc71519073e033854f02e601f4334872d0aea07340e38727039e13847e38c1f184e121450541cf80ce153c0b9807d0cd21cb42ba81cd038e1c9c2b98c5d14321214273416d80ce15442a7817300fa1cb42ba81cd038e1c9c2b9816d039e2a6c2a6818e839f019c2a681ce831f31746278669031d073e03e86550cb2195c2d1849100ce153c0b98a1b0a6207742a58f1d277e0f2a0b6c4910ae61c9c0e381cd0aea1cb403e817300ce05441e1854f2a6216a42a684910ae61c9c0e381cd0aea1cb403e817300ce05440a481d90cd215b4341876f0a7605b415c85fb0ea61a646278c5d031f121450c416d80ce082410581730aea24842578aa082a3052410486690a9e15343418a1b189e317450c8485153505262c8924b0e1e1534341406782e601f42ba85730ade31640338a9f029205441f4816d031e28740c8c5750ade314c54f8133039e1b0c2f38aef178a022419e8d1e831f175c2ba85710ade317c2b98c590cd207340e3872709c244d45f68a1d031e19fc33e8bc518d631a4098839726224ac4442418f8ade15d447185a90ae631642b88c5f09c244d45f685d72a6219a43968727065e063c634931110fa21fc3ed885b23620b441c38191084230321c3c8e32a62152c8e8855306e631ac60683870df1063e270856d0d321b0c96a8ca303ba44c4301854a82db05cc2ba85710ade317c471857318b205240a883e92a62019c54f807d02da1a640c784e10cfa4b545e281dd143a04c42a585290a3224520c7c5730ade15d40b98c5902da1a640338a9f00fa19a439681cd038e1c9c629818f00e231ac5e2889b1439063e2ba856f02e6314c0a8857318b205b434c814907d2019c54f88e30ae2317c03e86690e5a15b40e681c70e4e16a450e81330112328469e818f18d646342fd8c670c7e35020c7c44506ea0e641c38b35181a09e46b6416d8ae615bc2ba817318b201f40b6818f03ba101c34341cf8aea15bc6298c690ae631643348731038e073c39395b5064a0cbc5f692db2281101e32c86550a61063e0b985750ae215bc62f88e30ae631640a4815107d254c4203854b031e003c0b6807d251a113a203c07d02da4d9a0c7c07d02da0f4c033856b0e32063a1e5c4830a6a37e20c7c5750ade05cc2248c6682db05cc2ba856f02da28720c5c18f031505b62b9856f0aea05cc62c857118be05b4586807d0aa61a120b6c56f0aea05cc2b98c5902a215c462f84e1226a2fb419788e302920fa4a9883eb00ce2a7c03e86690e5a071c0e78727092207740ae854b0a2a154c2198c6b00ca0ccc24186f711221e840b6813117890cce01894a282a315bc2ba8173184612e41e6851500f905262ba856f02e605242038c22829305cc033807d092205442ba856f0ae2317c2b98c5911c60ccc62992bd17da2a7c3348731038e073c3938a1d02920cbcada8c6886670f2c61041498ade15d42b98c59257a2fb450e832f153e15c462f869900de4bec0ae8c530266052468f86c311490526020814882a305cc2ba85710ade317c4718067153e124421584e92a6210b4032857318b24af45f685d700fa287419988950d32054463448958aea15bc50e85d7153e15cc62c857118be15b429992fb03aa07940f38c5302662c5c63486c3226241cc68f4333866a0ccc5be44e98aea15bc2b98c59257a2fb42eb857118be1a842f092fb143a31a45c98c5280cf019c2cf84e880cf23c403385750ade05cc2b88c5f0aae31ac0c388e30ae6316403e86690e5a1c9ca9885a90cb2344c89a8f1d22562fb450e848323461bdc60688950fee071c393832f06fa0ec2478c56f02e615d42b88c5f0aae155403e86af8b461a22274c5750ade05cc03e857118be155c2aa8688897305cc88694ad28a24caa241c46508c233da033c1730aea15c42b78c5f0aaa0f4c01b800f00fa0f349bf88e30922019ca9882671a564d8c6894267a9763912033c5750ade15cc62c83e900ce22920bbd2af0df105ce0b987370d5e55fc24884e90906099c0bb87390ade12e42d484430f82037475f93f48d5f15cc241856f11e2099c0bb81730e72124464484af094e263461b80dd2451120e133854d090512261c986ae84cf05cc2b885730ade12441338c81091213a461d448984ce15c42b794f684cf01f40bb81730eda099c354868484cf05cc24488f704cd12260b984890e7215c42b78491192e4dcca8748f78ae21dbcab18a3284cf05cc13384898ae215cc2b78c810ede3212133c26702e601f42b8856f192e1b046d4426782e615c4248876f193213a42538c3e835f0d1419889fa82ef05cc244876d0ede06bc0bb82668d5f1be492788b484cf) (ReplayFast.packedGroup 6 0x1a94a13492184f221e63738372901b34ec9ac47cd88ea50323e2c7c50f9a0b3a2edc879101a441a114c2450c8216f42d582d705561f143dd877904520cc42ed42b9804a0ae248ac6070a82114247bc475287d235e05084790899228e1558acc8fbf167c2f447d78a824a7a39ec47507a2003400787df07ed19d6155822a89b711d41fb435788460f320a8c32f24f105061ab8e4302a2371c0a0826f04664674a3b919b0532341411f8d7105560a443e287bb1a8a380423283e9082e38921abc15106ae371a138c2a528ed05460a0826f03b207841ba81511a6a09c433a84db03324dfc6824675a6fe070226dc4db0756296c15e8ab88b7f14548e644db84e2054469a82f1273a3632141ca8b26b909c60a88d351c920bf41ba814104de08cc3a2873d03b20784a3b82710e42335c1538d711a0a0aac0cc81c114b509c60a88d3505fa08cc138936f1a02390c6588d7084e3054469a8375075607640f0935f1a0905460a0920904dd05061388d3502a202ac0a08e43078a07640f083571b8e070414181991b1a4e749be8e490a3a3e8417e8a728507050472183571b8e335c6b8835505050d5e1d58cfc850709c469a815101560eac0ec81e11b8e070414142718282390c66b8d7104660eac6c388a31b8e36341aa82ab16920bcc1c68e490e322da20a8c1411c864dbc682414187560eb40a08e4902a24dc46c641518466079c0f581d903c205446b8835704e21f143dd803b233a371c26d82eb043a369c13182611c7a3344155910689b7467446b8dc684e30d5c0a88d7111ee17dc119828f06aa09c21abc4671a090b5e155829082a30eac0a842d58e3a1a220a0c14109fa38bc2818d35023a13ec23393651a0905061d581411ae2054670c845b1c2105062d9823303ce1d2c0a089150a62119c230845b1a0a38947088039013a06ec06280e501fa33440248243046e3a3c1fe84031c7a19d4700414188ce34d42fb85b3078a0ed41198d05028200ec6c6864f02220bd422d87d71c2238bc0a8879310ea20fc49a81951b8e0a8c9064151841e043441287b705aa0b5c5da84db0b8216fc1ab922b02a248d23ebc2f50222193c01d85f70b660ed4119820f08c2116c7128e11013a14ec22684751c0217043db87d70f260d5441f8dc7032a0a8c0654915823a119c22d8d051c2214ec28693850b4613da47bd19d1b8d23c61698ff691c715ec93748a5a4ce0ba244dd41d0a39225628a83d29123012c12185c100d64f1496947af82aa1eba43fc4ab2619035606a8a35092e287206ac49501a920ae90385071056211a43ec35106410d6e394835a861b12b41864843809220ee2d7840f046d20d62cf868882e70e0c0b947db84fa027c96c47c98d361b3a3cac53d09e11dde64f8e788e5b1cb47a48f2508c23cf2398c11505a91cb6396846308ce435a396d0a908ca4262393c72708c6119c8694727a14a119484a46838bc616a22c8d50903dd163e2d985af0b6a439a2b6d02d209a13fc7b64535a2f611942308f1e8a5314a475c90bd08be3cda294d0cf1e86116486244e98b3a17aa273c5a50c4112262ce85e8890b0eb40ad94fd09071a6c18f414b8ec6055c0a5956e887349ec0e0422b9a1608aa141c2f1033229ba137c23307560eb414184891ac6120c21c8cf50282360c13784851982090c1518db906aa2d6c564830704c63672137c4390282360c244848304de37dc1d583ad1be619045b38b6105a62d52242c485087205046c18cf50912120c6b1828307560a8c1328db906aa2b22242c233048a139a21cc23309d212246b1826f1bee120c14887c50f761f243c580ab046607ac0ec8d451bb214a46ef84651bca11d42428cc1020610e402480eb00d60ff426344858912358c1378df709060a443e287bb046635146ec85291bbe11946f284750f9a0a0c14394511be6190424282ce8a5309bc22f8df6891309bc6fb83ab1c32377c244845f19e913a612182451982139ea048df289130a6c141c26f1bee12249ad8cf507560a0c22f8dde891309bc6fb83ab075a358c241828d16122c1c2448b05257e0b4c6c14489891236e41d68b0707562c2469284e71b060b4c58244e787560eb49bd939d1bd237f41d283a30a02157c587448987562c243a2873d06ea0df41aa8b1b1b064e74390426f8756122413792551ac6120c1448b0906ee2c12137c48906ea07640f0829d054e358c2418cf504de360c9ce88a31bfa34940e082fd0332296a137ccf506ea08cc1d581d903c20eb41aa826f16b61f1418387bb1b3a139c8c48d250382066452f44e7846609841318cc1220e37ca25cc5bd0bb912266dc82a51b720eac67d448581ca03bc4218de4890708cc1558d62889300d41328084888b449c019814c88573e9c85084ff21b510860fe8201122d101e9dd872087d3010c1e843cb842202343b94399865225a21c3c13f0f2a01b219ec20f14010ae607591fe84cf12ac59a41cf8956544a0e6c75b1aed071e82a904d09fa140481692091ed906be08985010c9a13720c7d15904e505de4e18a4902622b720b9c32b05a61a4436a817310fa52520b9c7db0fc61dda0b6c6990a59054641d8834829319f42d4407d8b8e0fca033c06702da15442a7807d02e61cb42ba81cd038e1c9c2b9854d0292063c54d414980fa0544033816d0a9a0f4c0078173092205dc2c881490e6e)))) (q (q (ReplayFast.packedGroup 6 0x6400e83bd0026099413084df1e3e427c81683bf018e0a8c01643bf877a0f0484683bf210a006403f80fd2126527c20288de89bf137c009821f078216048358f15054e54822c0c013043e0ef41e0919d054a007a26fc3af00320984783801904c20f0481e936f08b6414a1ffd065080241e21e1d55b07fe102c85943b38ae615c426f40f3895a080c07942839326420c84684591e3d08ee1418a8a803f4bf400f908d08be3c7a0b4c56724760e9a00fc45b003d00b61de86b4803308ec0b483bf077a00b488285a10bda00641d9886b15790ece11d81690b420efc1de802d220a17b400c83c1211a117c78f83b3205a0ebc151905e87670efc1de8263220908ee1df83bd005a00641e0908d003a16940098625157a117c78f80cb037e417c14a88c7057a230200cc019005b05a446582bd11c1007e2338f308033006420183bf02d20ef488285a10bda098c81b83af20ca0efc1e090ab233a1174793401980320efc1de910502d23af41d9802d1cd622f411f826304b23a7474381fb0f7a1f1ca07801f233a08ec74882eb1d490ece1df83bd220a05a42d083b3047e17b21d9c3bf077a44141d9825923d10ece00c83bf1d7a3a1c0fd87bd0f8e1efc027820f07823b0c1e18ecd077a44140b483b30b42004c2f6940f04c63a7410f823b003e3a4408a82eb0efa3a9404a82991d15007e009821f050e0f0476185a7003e0b94173869b06a60c848cf81d503ca3a2c14d8103113d08ee46482bd11a900662d38305003e0b941df83bd220a004c10e801904c60efc11d8403201240dc1838fc884773a4474e83071d0d006600c85a104b208ea273c71d0a3905a645f816888df3acc761845b1da505a6485816908de0b342c084e710e2185448084c1115516060b483fd077e0ef421788bd057a0b342f383b30786160443886110c2621dc842909b04b2098c7e2902d041e17046a283af0f76417c429871d0c9a428a43bc5a7077e0f041e1845b1d864304855804b046e13ec27e8687218d21c60b483fd077e0ef421788bd057a0b3476990b52142012c014806b0f06447c6a282591fa516061df83bd085e22f42d286250b0221ae13182a5109740b435ac3af20bd16061df83bd085e22f42d286250782098c15282a70b021ace81e83af20d5160622e8581075e3c1a324c5b5046d11be0b48765077e0ef421788bd0bce175c485849108de46ac425886b0d66192435a8615120d1ad61df83bd085e22f42f3846f02d2242c24891ab108e422c1e083c30d6a23ec91d85530aae237447688bb03f246dc5ab46b5a356211440b88cf057e14e44548bd311cd1ace31788ce88df05a4485849108de221442691aa88df0efc1de842f0bae169c2d285a108de1a34347957f0d6a23a43598345115d1ace359867111a51ad6237868d2afe1a3c39481690eca0efc1de842f0bae242c24886b50d6619a47e7812b2356211498b88390c2a23d42a9855f11de22dc0be884f08be21c235ac68d2afe1a3c19d88d28b03574c78a446f82d21d941df83bd085e175c35a83bf077a10bc45e85e7115905a61df83bd085e22f42f385d7121612441fe83c10786240c4798c0d114e2f4c26088e511fe23f40b488f9086e1604761908d218242ac424804b110211bc3564169877e0ef421788bd1216175c2f38c0d114e130447e88ff120623cc24883c1078648ec46d81691172155c48285552ace23ac424866d29d505a61df83bd085e22f448585d70bce303445384c111fa23fc5e988e5120623cc24883fd07820f0c0fc85891092211c440908b0d6a1ab40b48ec3211a4304855804b08df16d427e823682d305ec1de83bf182a4214759846f10ee05a44584c1588ba4972479c68d0d1e23ca606c0e5113d2fee39f87350d9507ee2e081fa97ef3e848518fa909fe43725f6c6c917c71cfc3904bd3877e0f0425e949e97a306f428e47b182aa1ec496748ff97a223fc3b2890297a31d7c3b088fc976b09948c4428387260a0a545c28315164db25d9cbb317be0df4a364bab8e261c1c3a94ba7a83613da5c9c33b28d92e3e1cd91f897070c842e786a527052e060c6905696fb424c86885031f312c060fc91e095ab2b545804b7b8b9e1a649c14b798416492a562cadd057a2b12496c5fb0bfa1d4a318c0d70c624b32164c92d0592259a496c2cb059a24b25b4d535136604ec4f94b5b8d364c9258bc69b161f1dac36744a1927e12845a04b098576299a582c971024e44d257bc45b2075297e3b7922293ff27fc1978a5e95eb44d49c64acd89ca05744c04aad8d9e1dac3444aab8cb213da4c8c0df13212a8e33d85a8953f2f642568966953b2a743239096953b425432290a4953751848704a7580fe47ca52fc32713e528ce0988f5885930b2456e4a31a1f256ba516c4e50a3927fe5d3833913fd28ae79f84fd1e8909ce2e7869907f5001e14682ab0bee421c00382728e4f1c9c7a3872714563ce21ccc3990b6d28ae39384611e41288e29d8566943715ac2b38a198a761472507d2ff0ad513be277856694171464a3c4a0185960adc164895293f717fc81e49af81ba03642274995a28e3eda4c9c9951325265e14d93ac932b115422e8f36932742f42318f3086ab0d545d582749323111c3e0498d8e324de24c5c7190c4126163b786990d9d260e3b587210e7e4fc24c0c6990a6125e63b7950692e3) (q (ReplayFast.packedGroup 6 0x1f1610b8c7485a3387c4878c2b05a207a43a487c5249a08841918349121e04ac9268dbd1c8208fc41e8ca719aa330666085af1be133066f88cbba442103c49993db10d932162db81371e111f166158e4105ea0b4466f8c85047e09546ac919d1a2a03ac6588dff28ee0a641528d7d18de0aac32087c4996303ac747845d27d5321617a82d1233645cc6c98c8498570bd41688263233a466c10e8d93001a30ac642cd1518de119c6ff4c2b83d21d2438e86c30d0a0d342cf9226921f372c69c8213042e210413f8c931b4a0eec08a940924ca361c9388cbb233a0a646d98d4b19de35740248025011a0b5e95382d6860f003495b42538d3a36da10bc1db042e50240f68307075e334408182531a7207a41928749063e085ca0482ed196232dc075816b0ea30c9c48742539982085c3a887430e763214615825904a53216660865b03b6085ca0481ed060e0ebc668810303d20c942bb87490afa0c8488982e5002208742f38c8521ea38a2668ccc1042e0c943a181e903c61d2401d919d23320a6c10e8d2306e20964176832126e23602183ccc1042e0ebc01f92710a324a44192874903d20c846d794090aee15e46a68d81060e4f1c0ed81ed020625a2660c1e9064a1d24660822106421cec36591129983085c66082fb05de0be466892711a92353408d81bd234d33466578d169983085c6ac8caf84b21724129c21d001a08e210bce4104fe4e8417d82f7198249346ab938b271e375c10b82a3054a345472c82b927a2337a10bd4771bfe100493688030f1a085c1928caf04a6337a660c3250e9207a411083210e761b3c8894cb19b0246746754c7185ea3d52129c253004e01b49d38c70995f36dc6a3816b19bd329e653802f005232ba653cd29004e3312652c57b0afa3282651c1e90e92462493885e7249132862e383fa993f0cdc19c89be990f07b40f481db03c6321a64eccd5080637c264cc033028d325e2e485ec99271a7413f4c918af615f403e4c8d997e100c6df4c8b8c8237ea643cda719aa05ac69c4c858aee15f42f384ca990715ec2bc810f022613cc71d4c779af6370263ac1ed03d2076c0f18da698e301249c7486b82ae21aa637cd9505ea3962635c5a30c49319e15e948c98cb10c48974c638092012c9c74c619bda393c6c24c5d875615dc3b686df154526a61c9837d1351316e0ff813125a24b3a62bc6150f5931463ae86f5815a069233cd0df25790d5632785b10dea17dc33c88750f8604341aa452d8a5a05742974c4f8d864f8a620c6990d9530fe0be92ce987714542194c3780be3b2261ac5e10b5130ce053860b050130ae11091c50b924932614c0e10041309e2558bfe95872b0ca7142a181360a8234ec263231114b629692bd0d3a0b923e2c28b0f8a0a4226ec11309b90d961b283a698471b7439047598eb218549654c218e8e1ce43644c1f8a1a4702288c041023a14440a64aa38b964bba156c33b055a4cea009c0131545306e00993ba8d07004c341414980260522199c0130665101e0098406982b004ca984c0d802653320c5c013031510e6009843897f3004c93d4bd380264c3a595c013279d2a2e00992409457004ca344a0180264a024cdc01329b9264e009927e9323004cae5492b80264fda485c0132171241e0099320920b004c8b44903802648e2480c013231923fe009918291fb004c8ae48fb80263cba449c01322311fbe009911a8e63004c88a4021802600822d4c0130b511bde1c994e3249e11ca316c62d0c2a1d64369873111261bda185c7f30fde1f743f1830a91f3055ca7f48f5897a461a46ec39b028d0f060f083c084db091c13647958ec62372330c6610f291086102842080e31a5403848f38c6a264239ec4170e79019e0338de691df019c71548ed80ce388a475c0671c4d01362b8804c91d3172c59547ad8eba1eb2328c59f1cad0cae195865091cf07e494b475b8eb6551a472c3c51b3523867dc899a91bf2fe4a5748dd868a569a0d2c1fd0349236e1a294bc91ab1a7c98a48d38eba329a467c33f28bd232e19c944c91930e5c93948c788124e9243dc69f10f510560fb841491830cfca52483381ba1f02397cbc307450d6e255946c86170d6c18546ff89f60f4c2b646fd8d360d22239c6ff0e461bf21ebc3d7102e20cc239872f28dd22fe00986810e7e4c3c9f848bd86de0dac30493ac917706ec04e9230851b0a346ee48b98d2e175245bcc9d1d26194c767433d8b820cf2458ca01125522be2a586dd0ad522b62da83c89157102481248a99d32100474f48a78806103c81c489f8bce09a244cc76f2545221634d832090ef432479a909108be3c92438c75f0c5a50e2435c1ff28e1212e2d7926d0b7644ca358c33f0f4222040b882fd0d611fb61c6833b21d11f4e0ab94028e63207c3f68497086e3d9c90e4677804e16b433b46b3aaa21f9a308c3272675169e26184cd01ba123a2d2c393259e4a1497945a1886e22620cfc1f702fa067a2c0c6d30eba1be226fc69b26450f060f18752877b28ac78f401d8d360c7200cc3070e621f4c3dd81fa80270f041de8019117a095c7e28261205a099484f801d0026137c8f8821f21420a641148fea89bf0ef41e08019117a098442543c189be0f042d0858120d5168626f801907820dd470f86b289bf117400e43bf8b6a16c4850402d830a0daa00ec013043a) (ReplayFast.packedGroup 6 0x9ac28c8ca7042e13ec005808f0092091c69c8c8702260e1a047c2170a321454653813d1c8209ac04784fb0776002c2bc857d1a72321c9c7811315c2012c09f85970b2a164c2d987931c8e1dd441287731af60f7426e843f1c2904f610b85d7274209b404782170bae4e84136813d107a367a09ec2170bae4e84136850105ae36f409e91cd1bd904f6262824b0bae4e840b58c63004e01b43c48797001615dc2bc8113027a127c0ca85ab0aca1c64723450187fa0f346f8449f82d613141258c63004e488403687830f1a447c4328d0f0662177a16bc2170bae4e8416b826d898a36f466a81ed03d2076c0f18da71c6609b493e4217842e098c12a8e412742355c910849f005e16bc28085f51b7a085c11f8263274209546ab849f1c82002c2bc85f9199e13fc5df8bcb169e0aac6599145086e332a2fccdbd0b5e00bc65d45f5842e08fc13193a104aa355c24f8e410b5e00bc1e29221192617d466a8c6304fe140c64191d51962471c6e191810b46265c71080951af917d610b8263274209546ab849f1c8216bc01792210a0313ec13f8cd4893f140424f8d7503da002c0ed94770536040c4a1449f99aa085c13182551aae010c7209221274208fc2bc857d004e318c24f8d7b07a6142470a8e330226025224fc21704c609546ab82ab1c82441c3de87c7042e098c12a8d57055607b4720800b0aee076c2be9477169a2d4c5aa82870c82127c3e88e2d1c3a13246da8102812b0ee410780950ce9140610b825504c6355c720800b0a024dbc6458b5505560f2c6b34501842e33140f682630016076c2bc857d020633e428080eb1af6258c4ae84371bc514066628cf91c82002c0f681db0206322c0758966869b0a6c8bc426b87fa324413542c98b3e1a1a135cc9d1c09085e0ed81ed043a00ec08182c9001717d400540b384c6466a005c2170f8a002c131821d001a48946ab400b8f8a085c059800b0e761d2472086c71aae4e3c12a93e922e60d34187826a842f1f1400585010092090c10b947723364674152829904c639049108d091c8e35d407584538c820a3210bc45304861f140058c931a72009c05982170af615e47268d911be216d46d08cbb0a3a39049f68263114635d2280c7c51c3e3352229c7c5192602cc10b857b0af2114c6cb8da123a9114e3e28c931a72085c280850318c109fe12285f884d71f146498d390166085c65b8c6f057233aa059c7c500161c742298c4f1c824884926865b107a09fc1358daf1b7a387c9f18689194e1aa427d864b198a16bc12280b28c9739041258cc088a7085c6c8427f87fa09fc168c515079909fe005871d0f8a085c6c88df1189e387c720840f19a909ae0058daf1a7102ce95283c8811f14546f8400b842e002c0478dbd1c9e365a047c00b0f8a085c0478d971b16387c65b80b31c824934135883d1b0909ae12592210f8a324c10b8d1b004e1df2059c7c5042e098c8cd821d1b0a00ec67585790afa119c6ca8d7b08ba3622047c00b0f8a1d0c0f185790afa02cc1b8808f04c6466c10e800f002200ec1738e550b4634546ff845308ba3882047c74303c602cc1b88dcb001615e42be93a104fe02ac2fa826b008651dc1548d7b112a38840478cde84d74e8401585f51c821f14649826b1c7635f466f8dff23aa0eec0898211011a318c905886c84ff1f1470f874303c602cc1b88dcb001609fc02188951c9909fe72092210f8a324c1358e3b1a2a35f466f8dff23aa0eec01d936f10da4f7c72c87fb1ab2447c9cb824b25a6192c18282e284d739043e2865b1caa0b8c008821d068e4b6c342855f0e322ae43208e468167372c00587c51926076c0f183cb038209fc72093a1244202cc70f924d04d608fc1688ca91a06009c41e8cf90efb16bc27f85f9881e24cc43642d183da1f140ed8e1f0796040c8a282d11996117416bc83d19890b469d0819901d618aa135c1ed03b6040c45840b3879609ac3e293eb1a2a023c70f8cde811f0664015808f1c76044c1dd87c518c60b4412a8d59041e0a4c05942d1a33611746ff427f8796451400587c504c6466c10c829d10ee1f14361835080171f14649857b0af20b5c6d0827f27420bf41688cf307963584108800a879700ec14d821e801715e42bd87c519260b5c6d0827f27420bf41688cf31b8a044c32683bb1c8216b491083cb0f6a17d465f802718c6002c04a8db51b8117d670f87c485a315e42bd87c519260b5c6d0827f27420bf46e281130c9a0eec72085ad244200ac1688d61042202341e587b30efa318c70f8cbe879715e42be85f70bf231dc6e942d18af215ec3e28c9305ae368413f93a100560bf46e281130c9a0eec72085ad244245146e0808f05a236eca3b919b279a0a741308d571ba632fc10780490be90b462bc857b0f8a324c16b8da104fe4e8417e914505a10b5e10b8d8105fa346a13fc7c504c608740068ca500765024649919b194e09fc17e8dc5197e36ec6798dbf191a0eec08985010b6a012c1e487fb05ae374c1e58d61228a117c6e042d78af215f46bd82d188ba370213fc7c504c6087401d8c93233615e42be8d2919ca119c6a18d7b08ba34ba129c08d0422012416b4217842e07b40f481db03c60b4417982f104a633446d342539a8e094c13f4cd1a74230ae361826306a10b466e5821703da07a40ed81e305a2369a487c2692335))) (q (ReplayFast.packedGroup 6 0x1fe1438c331a62007a011c5dd00fe0a1ca3b823f011e0ff401180c9058d02be75482971cc5008e1439477011e0ff49b7821f001e008ca3f8ca3196e32ec05880af05633c5c1598f0c816301240358783223e0ac448e910701623c5a651c28905263b9c77d8e5f05663bd24b5ccb11e2501fe1439477011e0ff403f896b19820b1e3f08c3319460ad614a82931cde3d1c7778f2305670b1c15a82b299830a1c8cc496b80fe0a1c9b7821f286a004463586250c0217f41b882e712d618049b781a6997f3ba414b8fc0834f069c7f24cbb9f5e0a2c7744cb79d120a2c731496b850e0dac162896a996744ac00f408f811e52a2658c0ef01d63a8a654c2f916ad2ca6594829505263c2a648cc9105120a4c7784ca7858a27fa652c16b1f4d023e143827d011d2ca677f82972041023e160828728ee023a0d3c28b1e29023e59481a7050e023c3f08c3319473c6414b8f10811f095403f8b29034e088414386250c023244932950d19460a2c047816b1db5324677f828b1fb12ca61439477165203fc07e80f7007612f41108233050e4b740f78c9102c63272651ce8902d63d5a64ed1eb085d324659480fd19174e342174b29850e4c7c143947725752c9e4578562903705ac7bd41a7850e069c13ec2590431069e0d3827d052a0a4c14385dd058239bc12a9265052a0a4c7858b291dc909f60d3829305120a1c3128601058209541d78ef0834f0a1c8bc8c8b01fe03f407b829505120884119828704aa4dbc64880b504fa07740d381850ea6206ca86427d80760a54144822104660a1c0f780590fde224c13e950d0b22206e7468b271035324601d828725ea09f46484c93844208cc0f788930bbd32363b5872099174f4464582870866465412a8c8d19230ebc40d4c8d850e041c01d8ef324360884119809b04fa15f40654c8b850e4c7c03f8c87a6de041a631c89303dd097e12f8c6299071da40d24c8187220e3c54c4c77836e06b40f74c75804e47fa161cbf7058531c6204950a858f0acc1638cb498df05940f74c6d8b7a3ef2631c0552aed0b7e16f85a898c32cac21f4c4f891e1322063c03d018d30de2fc85a88bbb52a403f82c0856701242de8251005216bca6085dd056646e221dc0490b7a10ea45ed463121509f69d6809b0b3a22f413e4923898a08f245ec021047a062416c88bc923f046c01049099246247c486813b1211247e0998137123d248e489895f0262248a600ce5505c6056c5034bcba8ea2c825dfc0a503dd2eae46a89f4974f005c27c4b53815200825a6c2790c192b8608f8164954716741424a07910a0c842e285e893db1a64ac049bd8292078a4b1c57905c915262a483c092670634496c1890041241676990e11fa64cd465a452b8a564a4a480cea508064192478d42306d9229606f80d90995228e19488f090b304dc19c8769071656aa420c5270a7a14fc41fc24900163c6a02cc05d00b207ba41ec50b214d1ffe02194d884cf125c13347db8b6a47f23e8c2510b7a24ca3e5c2f527cd1f1e281883f232e22b23e2c51926c900ce019826c8f7b028c0f741c583ee0ce40e246178c2e520c59846178c2e53123dac51506ad002e0058c368f67002c551479b801650b23c9c00b12591df60058ba68ef3002c5d54591801616423a9c00b0fb51d2600588a4888b002c2224485801612123a1c00b140d1cee00594068ceb002c970409980160262325c00b283517e60058daa8beb002c97b45df801643c22cbc00b2479164e00594668afb002c757457b8016505a2bcc00b24cd15de00589048a03002c98044dd801649a2268c00b1cc1131600591c488db002c8c5443f801624021c3c00b226109b6005912c84d7002c893424980161d4a0f7c00b03dd07b60fb837b17d6478a0f4c00b2836516a0f1cb2b0d95076e00581a7225905d60058c3707ed023e77482571cc5002e136800b08c609aa026c265239d002e005826d078a15f42bd808f07fa35e4702939f28123902005c26d011e002c0f681e903b6078c1c38e29083e10a47028e41244216bc0268e332742394c27f926d0ff61ff488f877902ea493470f8da7049246bc19a81fa82eb393413684fd0b5e49b440187ff0f362164236404d870e023c71484291c82107c702826d00ca002c2bb857b0af2133c6de88411c9e393469c8d91005e140c936843f0c9e1fec40187ff113a04343cd88590d5601349f3883f260e05540f98c8122a605d2236c26d0a0600bc09583c5001615dc2bc84cf226e300428e9392887f09b46de8e4f1c9a04f46c843878aee15f43e542d780aa097c912426d9be20e1c714873b05ae1d246f8808f087e4d143638e410afa15e46bd92eb1c0a3854236826d239e0984323939118d909b61368d08893f4b94978443f9be20e1c7238e2908ae38546da84651a110e1e04785770afa109426142d7907a37c2136c5790afa119422c8e471af63852135cd090af215f422a93d6848f05f45804217937a10b209ec5b518e1023e10b8c75011e085c09e9189190d04f666a808f001609344dd408f811e085c00581e90e761d243658b5713ea4e4419082591c81023e047821718e9023e047813d1c8236f410b81ed03b638cc1238c87007e328c04483cf0376040c13582dc848f002c2bd857913d627bc26889ec811f335410b81ed03d2076c0f18da71b7a38cc09e8e410a2a) (q (ReplayFast.packedGroup 6 0x4ec4ea47058e0a19d2660c3730dc6338a3d3c5f90c96147230dce6b0f4e3c9a011c61b19820a1c01193d919fa3352689c7470e721b2a688c6e30dce1a0a686c5c72861342e37183729a031cfc6804d0996561b1a67ed50d067233f2682d1ef0d921a6c11e4d018c1a32da67cca3502622aca65dc8930695008e65d802299ef1ba4a6346eb8f261baa67ac07327b933be34b823c9997050467b40998132032a602c18903de047c1b94295802a0a525f2c13121752f0e8f6823c96d345046b44b4b8c9646f2159cc0517ca0acc5dc48f19996258a40ec1d903d6040a3a9c00f043d1c26a9a8b69144d0d7e94a91ea858317e4342429780160fe2120c24d04823a1a057ccff0132064a011c0af07d20a5c1d694a91982041c05794c90582008c882870906be09a46b4881d0d4a335a1afc3ad295250d4a3581070582008c1438255068e2d2c1af83a3283e15f423e84c30e161db4662435f875a33d4335835f263625c41fc4709815e53246609105295251ac14b83ad286a041c011828707520e94a0f857d08fa3c6c1fb943f0d46322c124858b0985186e0118287229d0a5e05783e929523304a1a8107015e53241608023050e0a5c882938d04d2186c384941f03d611f498c84c30e161db43d9470987461b7c5e1915f19de373c38495ef08ea152caed4709843e003400891f707ed186e14380232952041c3a983a307561b7c3358f1b0e2e335c3d983f90d320d2a14bc0af29923304a54943528d6041c0118287220a0e941d483ab283e081c2be847d01b205d41fa859d0b3e173c10f828100220b941b986e90986156ca78428ba71a4412057d50d015e330467c8cfd06720a2a057c28700460b04a548cf91982186c478870928ee33f408384c109220ff419282552a1a34040de82970abe04dc0574d01850e0b0430d8347169633e466088f1004652a41d69435074633d65e1831319ad1c261d694350e121c546c39533260609241d18bc319970c64189826891e3186c1d694a90582330408384bd098250d4a358cf900460a1c31483a50752507c06c8ccb04d233d411888f106e60c642d48d01292e1b3430686890aaa1132680cb4b0ee20922665c3ad00460a1c1a3825516961dc4645837306260922645c73f06c60c8a30dd4a905823304a1a80231916507c10381eb0c361c2c38b8d01199609a2680c4c50bbd332e011861b198252a46458107097a507c14394770e3a036c1a5842f120b09cc9f8461b850e0b0466094a9286a322c103941f03d651dc06c8cfd020e12f4314861b04d254342ef859d089e0ce4781461b858233e466094a9286a322c12a83fd050e18a4a3b8023037a0a5c1d28cfd01ca543409b8d0106e6457c677851d1996186c48290a09a033304a548c8b283e0a1c314947701b2245400f4c8b850e0b04a3b8d011915340e01f953c9a030b0467c8cc12952008c14383a9074650d45e182551a0633bca3b915f07fa373c14b851d1a01340e635807e9917322c1344d01aa1a0b14a9a4753a8d6507c103839f03d61d4a66bc70b19ad33fe07f80f703dd33f616294aa99f725c498d89ca99f333e41438c33198251dc00f4cf9850e34c24b2d28312c933de65b824899eb1cfc1b1831e91e30e9416d88f099e7156c2644c4d80160fd260ec3f922092fa660e91548a5b457c29641298252008250bc5fd0dc616a2460cc4711823132471c8e30d4216a2460cbbd142e23045f44959921a0cbc4ac4c4585f62d5a159c17318890a5e6798297056533be8d1807e97bb2f741b98ce38dce16a2159cce319de39fc1598f8c99e7338c7718e5b05663b72652cca51da533be77182971f5533b601d943a99d704dc672c6731f51338e76b82971ea5337e28091bc99af1c5c1244cd59e0e0a5c8294cd1aa723e5a667cedd1dca116c76f4ccb858a31fa145cfdd05163c1a662c7b307ed32fe65f8f8b1cfa100c7c84cbf997e103c2008e76997f39d42048f82996f1a8c34f85a8994f12ac6534cb18c0e0922653c4ad12fd2ca644a86cc93131aec3608248854300c415049019ad244123f0c6010b510a5600d8164843712ac4b241a793e62f549418bd8816326244af40af80460dd416294b880470a1c01180af034e02c410d9179001e1f8414082938b3a17b2144c90120bd02be011828728ee33040d387e10162504412c8263043e2ca4006800f050216741498cb1015e0a242018cb707f243cc65342939982069c14a82931e8502c60588cbb806a0a1c10f40b18512069c660828728ee32ec05880ae99770a541498f231cde103c7a34289804653220d3ccc1050e087c007947f034e3304143821f001e51fc14482931df1206e40d8ea4996f419c14b8f0e9963418c14b8f0c8a57017c2954ca383b207ac0854c91997a357c7478dcc92971fbca0645dd93360dc2058c0b1052e3c5c2078f0c816341fc2079062811f2cac3644023850e086414380231982023ca08946524ca0ad2047c0b1011e177413442b192964072058c08f07fa0a1c131826128ee3304058821f001e51fc15846278f261de431342c784c2098c21942b5a86a50ba158cca3197632dc158828b1fce0acc7f140b1811e0ff415a80af197e0ac414b907f0566418a03fd233043d008e1439465050e008c2f382632822023ca3b9199043e51aca1a801100fe1f846488c6b0c5227d48da82e70635) (ReplayFast.packedGroup 6 0x363600e832c9a1b22141964c0d9a1a16a46068d8c9cfb192c278433d82260cf273cc29f06dd39de13c85a89ceb0fa48164b4b80c22a2a57bccf70acd138e271851c865b0cb44dc4a098ac62d2c45749b795ee40c48139028935326a44db837b1411016600b80588b23235c6a7844d002a1642738c4bb04e533b6676946303d108e62628238882350fc2084e619b0a0b9272dc2490af618e25d4c24f1da108b65d4822c9cb315ec2d44411a1e60fcca0685cf0641103634c83f8881743542068ed108163aca206c411081a427a72bd2610b51394e00a8017211e002a02cc015032601624f2ccb706390d06014802f1ce10cde3028609070d09ae13590ea865b0cdc1a0832d13c9394602c92249c9f1afc35c843f0bf21a2232bc6570e061a22726c5c70bd93926091837097b73614173421b895e086a5decbb106fa2f6a549c3931525231699c88c51779391e25790ae9c87125c6294e418316353a71ecb81004138ee25584971789116676d84591eed38d66e885cb1aad38ce30f8d56830f061c0e04e2f8e1a1c046654a4f83ba293a716c4a517b13816702851c97bb06245ee4e2ba4d613ba714c3ad1b0a4b12680c7471a01389e17394630e75389601791fa9c473b0416582b713bd2cde24a8b369b0b047c6c24e2184d6053247fc701098a23fa3e4c76f0f9135e61a883490ede1a6c3634ac59af22b1270ecde50291334650d801e999f333c668845f08ce3e126fdc7931bf5386e658844a9c2f053470ac14104d515262a48d708b4b05f42d24e11a21e196c6a1c123023e350c171475f8ebe5242702c53f09f1380665884509af30b2c6bc46c98ed61b226ffcd132b4537f625589fe941b28345db8131151d37ee34086209bef1a246f9d4630bf132c63018cb09be313b44c04ded8a7613ca6d7c78f0c412e3e1038b8e9af30adc5aa4c9f97b212545e34ad995b2327c6d74d619af24e0c31b883293771abc3104343868635844dd4de98d021b326f3c5fb0c71228608d88a09bcb182430289889bc70eb434d879294b31b0452c4ac9857a2b226efc4a709262bc26eec2930c4137663b5808e9baf1dbc3634dd38f2618824dcc9b929a537460388c1a9b9b514c227844d0dca26226dec76f099128fe6de82cb147d372e8158e809b8f347437d8e18958f167c2f549b9857a2b1c19789b89aaf1dac6ab4dc583b207026e1c5970c493706495848c9b7f1cfc3a085d4952f405c80f901b1f663f6454b864705fd36f651f82b714cd36ee65b8a8a99db14742a684f894df13ec5374a598d761e4c0a44a4f83aa07021aac2f306a90cd63ab833486f30de45274389871229621bcc38906f11f1e01787c682970d140a546518b461942167c023059d2c4e14d8cec8f630a749ba44c584421312115c1f30f61083e107822a866b0cd4589475f8ebe4c5a6dcc1fd2375331e0118cc68b2f17ec2cb4db784965302049c023012536d67838459207914d629a90a11e86118c8674af79b6a118457b4db5a07e11548244db380420b7e0c482de9b6335b46d04be58a3a155427c4ab583e62f9253bcab5071a0e4c53b4daf8682279a6d5c893063d369e2a585090ad5369601f90fc9b3f0d0c56ccc9f15b12ad655a838b17b536762b585670a7e14726cdcff51daa438c8518e8f1fa90d661ac90e49b2f32dc1904d958a12152a273c39d111e139a6c8c33b067228a26c6c64b0a61362e14c948a974b09dc1b949fd974a27c419389fc974b0cbc19c8ba493ef4d2c193833913ed36260a0843e9b0f408480d846120290b7e16f83709b0b048c0f74adb834a2b6a6c1c1410bf1360632d86889afb006c0c693949af7407c1288e94992b01242de828c952f3ecc122901e950b2a149fe838b17612a169fe8a8482e729c40b98a96952707dc5494c4783fa0e34549c75d1929068e6238a93206a538c94281a29847308c2b142b38566311a16fc27905be0dba54cc7ef0a6129f60a0840482e72a0454c817314f9028e05182849aef29c41c98bbc9aeb15ac29e851c9ae314043be4d678d322c3a6b1d54928790bfe15582fe9ac30d14ab14d5d820203e40f748e391c60922591d43f220929365268b229ab32cac9854d579656342438082489a9f0294226423980b208e2472c8e51d651bae1b1873a830f061c3754d4d8bf21a1a526c3931499352e0a0838696670f5499346eb83c20f040c286ea94a32ccc1c98a5094b30e341c58a588e5f1cbc1d444c5846613126a4d40d1a910a5e3d982969a93437c98d83f28cf319e44b84a7b83ba02a4449439187120e4453d4a6f89ea2fda1bcc379071e29ba6a3c3710312258c1b64d45875a224c01081ef02460c8a637c6fd0d8d10162688c6e8787556c1e19085080a427a1a1c33706862d5a350c6a10ba92f462b38bd10ac1350e1d581ee97c32f846a18411081a40ba6a1ce9708163a7a6a0c26b0a02147269ec59d07f534ee012843b849610ea69cc31502c9349e3f788931a4d34d61f580209a67012c0248fbc867b0edc19e4d2f9e22117c8844d2d984615aa694d43f07e6503498d49c592e250fc95e49bb93760cec4e24d278b8a1a9a4dbc9a9136d349634c81649a47050c68fc907283d346e352834a99c703ec6714d17996e0c7a67cccf917b130d665b83228dc71b9c3718c349a2b01d49174cfd82820922671c0f504d61cc266ad5571346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fe31c843e99bf20742f595a31e412ee60a08cde85b732dc16d951d237d2e86458896584c6061a1adcac906b525865d08bb8893b12744b0490d97ca41f47d482f1202512764b2890c816302c4337849d17192ef65de8f7920ee0bd48004f138b3e0fea5d0c9e716ae54545d04973a1ee12bc255897297cb2f9417e82f520052f967b182f31ef5244e2788bf690db35045f247d19e8a3b540758d9a830f0a940c3426f944e0b344894187854e1f447898187277a188452c86010d12156c13747d1854e3d2c7a782151e261ec40c393c10c424de467385fd0fa24bb4436810709822314af4486d85ba156c2a8842f086612ec784886d0ede4cfc363869904e639f400b814d17ed21b678485b712860d2c3788f2529624ea41fd47d19e264de40c387d1020e13046bb95e88fa33c4c7a78f611ebe41f47df8ea520be41e478a85ad004a1f444364f67823a469a7b0ca6b12853d3e7a7818704aa35e27afc4fb01124a627abc76f1a113d3e11082331e2629627a5cd79030d3cf62c58dd29e273c4c0c387191af13ce63b388ca9e27061c2ac81870eda187c7898f4f069538be09a8e2e9e2701c49b08d089d1f0eb4739ccb70ef138ae6ac83509a3f50d468f942e973f2d9455c4187853a061a470c8e109562e7a0c3c2a7030d2eee01c91550b3604641b54a59a77a4f0452c89ba86b72eec1ad8bb89bf74554633d399022e046467f4bad9e7a0d2a5b2c2bd209d2bd66f9868695932eb41bd8a7085972bd46b442b7947e0dec1658ae5056e2d9a165c2cb15912d265a7837716c9296e63382bd169e27545a48fc314b537461bb8a429a473d5c7ba8f7d1ce63a3c7a54cbd98ce2ae2653d46d1799324601f9290977b2ef47b082fd20192ef617882f31f3d125e653849696a732dc0eccdcf234e045c1914187830e0a946e8943503b22d4c15a856a96a700fc0a6811d1e2615820ecc1d9030e0a9415a8dd1286a1884930937912ff08ecaf441d9830e50d46e8803f1a46051c08e8f130acd061e65e8187054a0c941a8834b04aa3c944a18c851c55061e1528dd116a62ef44bf8c910cfa1aec3608ce71bf607640c34e2b905a0b7429185b708661da4248886a9bf74f049de8a58977b2d4c1528dd112fe4de431085fd25da2ef465ec2dd0a4622c42db8433085e1da41a381ff092213241ea858912d20f8c424882d106e48da5dec51d099e223c1a8834b04aa25c4af488c5177a10cc24885b70de24a0c416497f92fe2d4a614c5230b6e21ac416497f85ba10cc21784c907ce25fa5a9c2a51ba230a464886bb0d8237ec137cb5304dd32469f1878f06a20d2c9bc8cb7042a095479c426f846609bc65e8c90986b1e3c61a834a985338ac6e888b1042a14746ce8c2905b938ae6e8803f2422373c0a3811726f23d7c715834a9ebf0c8c39f84ee9e8f077c0eb81c09e1710cc23e842e9a3f050c0a28d1e985310cc2178c2909910dce93583729ba3187c7a3834b0ed637446848f0b103a041c71a8d57085e28ac2614f0b9e160b727aec0a11a553d1e7a383471ea53d56791814d1126046c1914f538c3e3d3e65b83ad0e261c1c09a82489e9322841914f478c3e0eb41a88e35085e2b2a79ec1351995391e188831318960f040f74a5994b21a125a9c3ab047525fe0a2814317f22d4a4bec0df091d125e723897d092e25fa79cce99064530a65078b5281bf037c6144f358f263a6c1244f31861e199a797c30707f53b3e1bb8a808d4312ac55c452b85b647721f7c7390ba906d61f786a0835711f429581b517ee06ac0444661a7e63b3a14bc8e30a6106d63308edf052e14fc3a141ab836a06ac0f74c4998923bbc6878f4c9e4b25c42a391349e47003c9b44217842e10ca790c5c50ef13c6e05487ee9e274f04788d37917e92d4e1f3847d08ea2d4a787c57b0bd5312e0f7836917b53066449832296ef2ddc15e8c4a977b2ef41c6837718313c36ae38c7a9e1710cc21783e50991151e2a38a5c9e032d1c26445479ada223a092c1250a8d3bee27894631cf939867308ef985c6518c3cd4e6186e2351c0ef94631cc13bd633f87010f66306a2cbc5970c41238e39f87470e96238a6a1cd4305c92a7e3d985a88437086c54f49e996ae0d144f44ef195ae0dec5204eef9f5a42747d184fd1f1528261fc8475002e28225facc150a950cc6198833b064e2fd2773c46108ae416a76fc1df03d60a5a678c443196d32f665e80eb19e11ab63b0944f0ec21ab2198cb5706622e8a73bce7705f60bbc7af4e779f020bb480244dd89ba39dc72b46e9891e1ba48b74edd91f61c8276dc00b03de05d406f802092d725ac07780f11cc51ef600b83f8813f027c3de4e5789ba395a514ca29067627aa3a8c75112b13386208910499030fcc1fa859d19c1294689e8f06915709a40e148a999022942453c8ab114e22a26a6c1411a99275e74e89d72059358e0118d62881b1a5c2064ecf88f207ba636c5bb18d93b2637d856081c305840704ec1a0ba41a422d90749cbf39741558e5e9d7339ec2818ed49d2f0aac6db49d7880640da070c0e113ad35de5358d76915740bc4558e969d5f0bd47fc4a7b863a0c6c65b81e50bfe29ea74cc1e514f528de74c8339146d3a8e8da8d6d1a9d3a7e17982fd1eb93a665ab834513e128de19d8a369d271cfc2ea4e8d8076533a740c67f0b5139fe06080b91515) (ReplayFast.packedGroup 6 0x37c6d785e70c4217f49de93c10fc24de45fc832914821a6c6f18ebb193a1f242778e54865336bc9e09379277a1f840c18621225208ec4a185b70c5625a409883291ec9060e34d89d48253142c0c58567149e060c09443ef8e6e0fba5fcc0df016214544dd412997f204a2774ce631e2e3ba413fc5af04fd08ae0bd822a925b0dac66d892c9f1709242ea8c149e3727d47c84f019dbe2d5a724d0151dfe117480c40df8436037c7244bcd97462f3434989ea9d4732842164e4991c222c2719c61f18c137c659586cf0bc226f26e0c0a11b81365638c89ba9aeb14549da4c9d85b23e2a0c1cf470305325674c888491c3179c366408f8c3e1c4c047471184861c420edc1e103b509fe014827e800f091400346eb9f722382199c435066518de8958ea286ab1cd4375428f851e0d520dac63703692e3e05f8b8e98b705746f84c478c0a557a600c6dd1ae923c639b88f0966b196c60040af81fe02ba56bc39718b52b0660a8d948e23190464a47058e221c120edc1d303b509fe2de827e84a70094129484b876e212a539c339188d0bfe01182fe8dd71d043754a1794e60e3c653493d993a09a249bc5e50b51018e20e80628947285c97644a1894224dc49e84a316692afe0ee81e51e3505161c08ac0828705140a1802094830b9472482e293ab3a6418f438594822afc1c28ad68d6f0b941718123236919c633884ab095a24fa338c93d095e2d0210dd4651286086c30785b703565534378432b93aa2d5a10dc0df06561adc2ae92df043638cc82a86710abe3c22471c73711c538ce51b84ad14751ade195855d0d6d30a601f814c8d6f250c1958e330256462429186f117de16dc3b18c290d6e25a478090449c67157c5f78e329ec31074247432b865622c243dccb70b5224ac2f2823107ca1752195c94301be0cac5f78f908657085414e80df06560c1c2cd91a7258a006c08c8259046221ec1b58c1b1f41236650b8370865723644d889430a461bc44b485b70ec60cac42485849d1f2a643f78e8e85e7407482a82f31ff913f627e8f089cef39dcae048d981be3e5c15f88d91ec2408a7d1c42f086612ec1fd4fa184763e7e15886f09f2f250c15f80df0ab202247c8d055203a3e3617e8f6c857f28ec5f782be9ea708c41904bef97de1bc215fcb5728860afc4eac34513a93b7e1a289a49c671bc47848c852b252f966c282e0933f0e344cf4bbd83ae3b7a0c1c183015125f61d683130f25037e15280de88b3121c24b40df854e25f404a80df01622f94310876f1bc60d2430085fd277a339c9bc8f81239a098c2ad933f0b6e250c7b08d4705c62ef4315813108b1037e0588be50c4218042fe93bd19ce4de44be80951f020a9c021919b068e250c06f8f4725da1f0417184971779037e27780df05ca2ef25f2c0b107d2025430f8b2b27e22c262f388b092fb0a9c05883e9016202547c0842328b249ac99f8e3326f21884300919b239a0d1c4a1897d0ede16342ad84bb1ec239845f2462b8c560b34584497d989e3d1c4be40df89de037c24b497d87d2010c277897c989f313c26640df81be24ac3e0409586a2098c04a4be597ca41f22edc2ab0bb502561a880b11f0208fc12a834b054e0a741528261064a010c1f48f530c424ef49bc83ad128606ac37885b711b21d5c04a843107aa04b44168b0512e21a941f582e70f263e2e87f8020825b1a3c0ab93e10a49025620b8ed51fea3f547d490c721c6577c50a85bd025a02524b9cebf12e52ebe9fd8bae92fb105c4be84c89f0b166c7c24c4f882e313a7c2c147074e046443c4f81a41202c21ffc3ff20bd3df64ec82bd142506ce5a782bd179d06a60d981a909a13d3e18392c69e7b0044a74436386260d8c124448d81be123277ac3ab05c1062e0c58bf49d1f1cdc14b4e7392863c242db94b10de1283e507851c86cb0e9c1d583649caf107c2664e35888a0702716cd45069502c670f80b0866725041994d4980ae263a626c70d1de9061ea028c4c816302c40c3959c94b3129c716475f977608ea0c3c75f030e0ff47a782a70ebe296435e80b1030e0ff440e82632a3e1de252cc18707fa1d7c4d4c2630bdd22367489007080640223afc2a5054e02c40c383fd0ebe22343af829d0162061ca1a83fd0c42130c93080dd283e3e0a3afc0b1103a1d7c0c391050c3e38d2446c20b097e040c9e0931922091d7e15282a706a2296409a8187220a061ca7c80b1286a20741fe8325053a4f043af820b097e05d23afc771286a12441fe860f2782130c72b80dd283e223455c89a91fd217643af4a5994b244140c34a598c3e3a6c0a0861f1ce60d2a46cc6f1128619bc0d5436583de0d9412447d192e23522058c2a5016222c236bc1410f2502c61318187081602c445841ab8dae2362058c187220a3a3c0c38f7d01621dbc1fe81411f02156c784820914b2131c79e8699035502c60c38f7d1d1e05043788255053a0a9c7c0894314b21f442ad80b09d1f061c882861f1d363a3c1a581411c653e0e11d94f8816319c40584f819ec253e27bec18707fa13342054f79960a0d2a7b1c50b27013d3e1318ddc974305043bc4965932235122cbc14108d9016e02d80e2830f061c4b28ba106920eb42cb4db39c32029c6d94f4b81ee4be25d0c2a71741337e6a080ae974325945658ba1020e20744b2861f030e12f466f86bd0bc2)) (q (ReplayFast.packedGroup 6 0x51ac10394050afa507c08391cd042a0a641d08907024e49aca2c83bf1eae154446b860c877f081c5ef83bda83e10bc2b08c5b07f616744d7801e824f4734a358255047e0c94072834b160a2fc46cd8127030e512a093c0e51b360efc083849107fa158400f853b077903368e681270162087c008800d019a18a408393f100e21a6434b91bd0e2a0fe41f8cbf7220a3a9a066d1cd024e02c410f8011001e00340668255064a0d2c314946b286a041c97491b51e4a0fc438a820b097e1db40c38e27220a22a21f8c107092250d48da8f250e2a0de41f84715897a10bca6883fa824f03348e6812724d6323438a926b191a041c8e694350552210c10584c1097e3d5c2ce827902ea08ec8828f5f16d5210e9358c8d0ad519aea7c8b6a824f03348e68255024e19ac38ac3891ebe0e1601183848cd7041c8e6866b0416153c08188d705f919ae1a58107239a1244a358325144a1cdc191866b18660bf2335c0231e4a29bc44a4127819a041c8e682a9024e08ae25f8cb2824f09548e6834b042a08ac3b882a9042a0d2c08391cd092251aca1a8255064a159409383f1047604d474843f1a9f23d7c529422b855251ac08383f10b1651ac1548107286a049c11543f18e423b7436d86d90dbe576498d422b9f2e0aa4a359435020e28942b18bdf09861cdc39a81d7064608ac23a88af09ea223c1f88a0084570f7c24785d51b65049e25e842f144a158c8958737115e0c8c33284f5024e0b9c1f58a00819b4734a1a8325019a0d1ca2c822b01620ea41d1821f1aae1dac008860112c621e2115d45906ea041c8e6946b04560ea43b593f100e21a6434b866b0e2a082c25f854f030e3bec5fb8023154a273a38ac107092250d45ef84c303ae282424793b317ee4414529466b87524fc425e842f0cd609ca115d45924d6041c8e682990456082c26084bf0ede3d5c08186c70b3a168c306869926324ecc5fb910516d508ae14c8107239a15aca2c926b06ea12443b593f100e20e7468486990c1a4ecc2b18bf7088607c411540cda39a0334a1a80b106960ea41d1871529a22bda066c107239a03341058103181e210a30bccc5220a30c430b90e49087210c1d44c0f819a082c08191cd04aa085414c89071ef22fc61058103020e1304a3580e5030e44146cd8c311087153c3f0c8d7003d0336066884306963a241d183a9020e2f7c261856303ae2fc43a386a50d461f84619866b25ad210e06682551085300665889ae9087041c8e6842f097a51ac1a583a319160ea474487b310862fc60498cd690871a9433583fa819b0d2c083825505320334a3594351d12130c2b1856b073a210c1918cd7111e11dc23d8e84908733c468046a78a4e173c32e86a6819b08fc12a91cd053210bc08384bd06ea51aca1a83251d12158c2b58c01073a1ecc1a588430646335c44780cd115d210e083856307fa1244680853b10852cb67cb8de2954b2cb4a2b8cbe85fb0bf47c54a259a5a158a115cca728da2e1c6298c0f144a2a945f880d7045523468b588d08ef317bc149951f1bba2cac3bc4f9d958e1a1a764cf331d913e5e39c87410e410bf643b877b05fa333a5c5c66f17153e2e0118bca9e9b315424a8c7a9e771b7c78fc76d0e412ab655686cc9d9f1ecc1fc48a99d4e22a494c4b1d92e24c6c1fd4ac995920e2c767446d8bc22c742364ea780462cb269dc7df0d0d2a8e37d8aa317e9210e0728d9b077e0ef607294a71a76210c2338641077a52e2421ced31fa62d444214d3b9e3e3acc7e28ea11a753126a1b8c489d131c5c3b84a9d80923a5224fc49f25c5292e0728a9d15720e3a468d543149604ec468408f8e32023a616c6df1919295e8fa83f494a751b46164a4bab8e52e251eca4b14ad225644a8a5307162c7a1c2d59716750dfe3878703078105161c2837f028a28f2742c54b0e823e2a433c86715650fc61f892bc88a70e3c2298237107616cc83f44539d0a3a9c7448ea90b7a114a1c7c38f20c53cd67f2907b1d4a3efc38890789d43561c84f438fa0c23a847dd87111fc50e261c4838e9e33102c9a9940a9153274c8df88a89a9f162c3b84a4d96f21baa1c7c38f1499150e2a18d4e9e2f08ec3bd4ef58a4e3cd2777c8bf19193ade00a8d3c9c774c2c697c7370e7e1464390477b9a5e3c622dac5b50ef5061e40e9435030d33b6676851c97bf3adc0834b5996b20af45ef4c9f9c76327a75bd3e502052cde481946a84cf099c59b8b409d5b240c0814e9383764e62748d16506261bea717c4611cdd378e3908e931db9316679d8f9d033241d2624ceb71d5a117c73244e58036139454c452da57a14b25fcc1410f25086e38c821a9673179c2194af79a6218944be8cc0872322844b1438f871e0e4254fc5db28c9290e7a68eef282a31224b1cef512c529069a08dc28f271e4c54f421b8e3e086a1cac5db0c510dfe1ca837f14852256a368b388fc333dc18991648bb70a9406f432995ee0e9a094c129178507c62b785730aea3162094d56907a5037e06f8719025107363408e2f0695060e748900f1f623f5c2ed90088253037c4dd80df0a32037c09488b1042a2252094c0df1376037c6d78bf91162179c9ab93bd27821f849bc86690c1e0a9c10a83290ab63d1c251812917b607c40c181ab039a148a0c1c943071a06aa094c5e7030604a45e18077113d0ca64588215054e) (q (ReplayFast.packedGroup 6 0x2e4204dc4a5094e2d02027c50907a5011658d82bd16890016002936f000a466404d8ef3019a013c002803b04aa08fc05f80b70536083c02283d1027235b41b8873523a6159a17ec0db01ba34f44d740459de60bf411d804485fb35b41b887352392159a022d21b1de613ec0728b9908a601140108a0f04162de4a02834b0a9a45dc6808f48841f095414d80bf1de64c740c3c0e528922ae479a409b800a00ec04d821e81c331dc3f7886c8197008c51e409b81360014027803b017e0a6c06583d10982038409cc23b000a0a6c027825501ca3cd2065c005053602dc05f809b019a013c01d8255019608ec6b680e1097e03fc07b858b1a8233b427193890fde0d2c09a8cff12e21a9462583c081c335b405f85668197001414d80cd009e095411f80ff01ee13ec0728d4129f2240c022845281371244066804f000a00ec12a83250ab2157c070947725ba032c04d91b501ca008c0388bcb06f2008c691813128da2952070c0cd009e154c00280ff01ee00ec12a80b7053603841e884bd082e3bbc8bb834b1a022592070c005016e0334027803b01c204e44c1834a81c3001414d80b7019a013c2ac8f9701fe03dc01d8255236a1b7c8ee8189191a23c4481834b12ca14ac70283eb01c2130a09cc55f0aa603fc07b889319bd0336066804f000a00ec12a8139043e02fc14d8569239a35b411d80e514621c246914139800a00ec10f8255009e03347798005047e02fc14d931d239a4a3c90d8325144a1cdc3b5834b060a0c8c2a38139150a296c55c41399732292c518858f148652d2066c005009e00ec066821f239a02fc14d85690ad635b4260823b253219aa066c0050076087c0278f97000a03fc07b803b04aa02dc06684c1097e1db43908de30e7e49ac36c86df12960d2c5ed8322819b001414d80b7017e095402791cd01fe03dc01d8563144a35b439b876b069635144b28e5317ee03945cf8f34809f4674002c255020e50d406680051a3e013c09c804307a2130420b818726f2083a0c3c139009e0334a3b87130e0e187c6ac8bac8273013c0588629009e02c406681070e0e1c4c2ac855318d6534431295330bfe061c25e8138830f02c4a688c6b020e2f7c26181d7091e147477a87bd09f104e628e842f1dea0e92027c04f008603340028255047e51dc1f482a91a3e50d408384c1097a105c8958139041e51ac083841707be0ff41548d1f01ca3bbc596850906961cdc182832314022ae4ac495032bbe061c8708f4121b21e648714139820e105c2608d1f286a04e4107c5670a122b046d383ef0e7e3a1209cc107082e0ff40728eef06960c1478a8f7b1d4a41e40158186824f0dbc39f926b1c71013e12a8127019a001411f804e80e3008c4e4404f9a3e13eca1a810701ca0bf450c8c33009e12f425f8475143646d488289d300e1049e06680050552007c045ca191a3901c61c784531dd2119c6998ea8809f1d4c2264005800a0a948a74005819a00142ad820717be041c12a80e5009e01c4a3b841705320ef473595df0679013e06680050ab6081c5ef810704aa08fc072807128ee142420b82990046083c1cf804e80e3155408387e1283d001611f8255020e0334038808b28ee0a6428483e907fa105c35480e502720ef41b181271cda39bc72e8e5f0b5600121dece671dee3ca477587111e550d8e072833d9cd63d048ff8f4282730a1c072839f0272083e75e90b51f9242cc3888fec82730394027c04f011a0cf47f9404f86c604e4107833d0bee013a09cd0db1fe63e9c7e9811302710e7e093802b1cf5063e1db804b0f09013e155804f031d0d8e2dd85c11fa10cf674591ff1fe1083e7e891ff1d0d04e61db82ab009e083a045c07101160fa2093c025004e3b8c76b8ee50e223b62045c34b04aa01c4a3b810728d650d4260808b074e1dc46458d8b026a0d8a045c10709823a2438580cd00e214242a99477073a0d2c0838417097a13041fe830504aa0a641ba8491047e0c9409a8ccb19ae17c4306868d0626113404580e5073e049ca3d833d2bbe04e473d433d830e3b5476688b71d7a39ec74385ad0679061e50a806b0f06447c6878fc923fe3f4a038c0cd28d650d4083825500e2082c2ac84c102060ea41d380d901b6085414c8021114228b45ee8d8b030e36fa038c0cd0a3a50d412a83bd068e49ac8af80710307362c1d44071a8b21474083930b0aa601c434c869709f2005c1df8bdf09860fe40eb848f1a3a041c261846b01ca366c882818326a20bd499443bf897a272a1dec0cd04aa0c941a58e8919a214742a98375020e1244a3583bf0f4e335c35286a309f2005c1de83f907e34414ae843bd897a0ef421743bf8e8e024c2738322877b1c2c3d987a719ae1a941d2cba707f50e7ea369542824f2d5c8b58bb1178a2f5c4388bd8819b50d48e680cd285e049c058914e824f50d4066942f28d6081ca02857d020e473412a8127073e157426085510b160e949358dd7198a1a6477d83f0874b0e941a58c8b0c2d0e7e0668207073e2f7a1b9c37306950e7ea1a80cd285e049c12a91cd040e0e7c1d2946b280a15f41df834719661584217946b19ee0ef48af82e513023c4a1dfc42f020e0e94a35834b1a9e2c740498362873f50d4a358207280a15f41cf87170e162f7c21787b307f60efc482834a877f2c147138b1c824f50d4066942f06ea) (ReplayFast.packedGroup 6 0x187c1d080bf132649140398efd285e03644c5808f123e3da4ac6422d89221baca6f8972838f47cc0d3c2a700ea15740d384cd12e604e406f83a1053a49dc0e380b10c3e09a41ab822d057e2f82116d5b7203608b44b6895a86af1dac47f8dd8838f01d42ae81a7099a25cc09c80df0162023c822840b1b3d069e03a855d00f7081c05f8bde80eb0e842ed80bf034e0ad4103807b00ea10e20d3c5db14ea1c4c0d393ab0bb602fc09c80df0162187ca35881d0e0e00fc8c4929104d2345c49141a78bb602fc1d08d1e8273157c8e640df834e04e41d080df038e13f40dd80bf0f3609242af825904c639fc4fa894302fe321497395931e11069e09c83a101be071c27e81bb0172030405f879b0492157c24883572366107445981a704b2098c73f8f1a834f15745ab924317ee133c0d382cd09391e6e3b585e31db913f61d080df038e0aa49fc8f970aba1e6c7a387c10f7a132427e91b28f835024aee47bd81be0e8415493f90a511e6e1d080df05524fe4904801e89fb3d843e041c78272071c2af870f0bce1a1c274c1351b05123e459833789ca34d2179cc851285071e09c855d038e178c36186b911f60bcc05f81b7236625cc12c82651cfe123c34083cd0cf60e1c51588e928160b72179c1c701be0e8409c812b0aba0bcc8d989730d860aa419b83ad091f0d6c6d142f3840e50245ef41c78abe34ea06fc71901bd04ae33d868281bf187c09c83a10aba037c10380bf2812347caee8107103a2f7c15a800501ba12442f3893702561c1c3898b731996192c2bc89f505e6071c5e640df827208542ae83a101be25cc266861f02720f44058848f0bc6157c4a18ffb2afa13a4814904b09fa410a274c3af20ee417427e906e891f0e8406f83d1016215744b984cd0c3e17a43ef85c9053a49dc4a18ffb05ce047c6cb82e284931cdc5f14139827202fc45841398abe50248c483a1043a003c124848f0b8e17b42f588fb083a1dac09c4249874209240f08dc484933e7435c83a10e061c3c38c82490af63d6c009448f874213a43b5848f0e7e1d1c3a586971c661c82247c3a11e8e155c8cd855d0ed61b2c05893411f2e32347008bd3091e130c76544e987423d1c2ab919b0aba13a42f795a308a2123c10b82b509911e6638787030bf2396209cc13901be1c823c8d52512251e161648c368ea7207400247158f22132a385c70b000a31bc1a8470b875a4cfc1a546b19c8e350a34ecf6d1f523e9436693b08cef56b44b8466b82fa46a230bc5931a4909ae0dd826a8a7b14f46b84521a4a62124a36876903fe055c34792830f52148447c886b0d6219da304c69b1131172e47081c28b2301cc8f9458fa47e47cc08345479d4610ca295c1bb1bf513be07b81db19fd139e2ae9486841f083c12444db8a1a4d32229c31d0cb616a21f8ccb11cb509d62fb827487d736341a143c1870a01c409980ca877b27d478143a582820cda1cfcc610bd10e662e3841d09b50d6e1cc8942867b0924189879a84e70bd4a1441f583ea02b40ce41a395c62bbc568881915f502d686f87d0800b001405a8f8124c9049e5b18b5d25722db205ac0050d3a049c0838005016a02fc93240b5824e02d40028273020e02241de8e3b077a00e48aa81190b3602ac2198b7902560c941cf840b0476068c1ad8a310ed2284c0d28a9484e70f040024127800a499413980b5068e001405f95dd286a51ac06c80dd07d6049c19e82a9225600fc681934d1d922a8c14285610db63232093c00504e602fca1a946b07d6577406e80db016a0d1c88594bf256a0fd419e8255055215748958d03024e1dec88288c4867b09cc0de800484e700149328005016a37ec1d282730552373c6e391a7011249ac71d84ee84e702d40028dfb286a0c1c044833d097a49ac1e0842f04e64c2c6e78d8a8783145c044433d86ea0e9405a80051bf650d4044830709220d1c19283e9234e373c14c8acd24d60cf438b8ecf07e10e9605a80051bf650d4044834704163dbc3b794bf0ab21b1c93586970d2a145c2a691170b22469c6c582df1e2d061e10281fd13e102d6002869d016a061c083420f8c120a020c3c18724ca00120c3c0051f0202d4002818704aa0aa401f820f239a4a446e3801e841f347c8d38dcf041e0e9469783c0874b0aa408e8d1f1b8e088ca1a8aa30acd083e1548dcf1b8e51ac260834b22c64c6c5a983a504f23c5a0c3c0b528d650d4002818701123c8c9d58207073650141a5820f17be09548e68da519f5083e002818701120d2c1cd93ab1e4602d426092b504aa0a646d2897117e1061e1ba80b528d650d42488005064a083c1f58223060e095414c8dcf08a60d2c98d8971030e154c28b844d077e11d41f84453800a02d4a1a946b07d60a6412a803f06963e145a943eb8afa577406c8142841f02d40028255041d0f060ec834a841f50d4a35820b03de036406d81431b9e0a642a688d7030e0d2a05ac0b50d3a00120c3cd01064502d69b78005016a00e410f40b5800a02fc05a83c104aa0a6c5dd8186816b001401c80f701fe37ec0ed81ef016a32ea04dc09b041d0f0600281b9077b0a8c5f443a58eda3b721cfd1bf0df6159a1c7c02329e62d02002c26300090de6276856886e7082c06e84bf02150dbe4378db886c7284c2558a10867b0dcc1d3420f966212ac5974139840e354c0e040cd8b96)))) (q (q (ReplayFast.packedGroup 6 0x2b2c1a08325068e4d441c692f30fe61f7420294bf09fa09843a581eb0e9e0eac0f38233103a5774093836505560a6c6af440585ba4d445bb8f7d25e61fc442d838d0ede1d7433486bb2a0e11cc37c85810c2a1b5461e8c070a9a459435788350c710d0636682dd06824dbcaf780232a224f046f382a5102a183c5bb866913760b749a8876f0ab62de43e491a526ae12442a689f71a8e1eb427143418ede0d0434b86ce8683008c16e951115962ddc9a8838d130a082c1a0826900e64e0c23887c92bde0b7456580730046544410a9351130a1dbc10589f70e560a6442782bd22222d744ec8b6d01f2487c0fe93371e062d8ca4b93571c821014660484f930a01cc3b7820b142630e45f381fd266e301c925949726ae266c66080f908091cae1c69021203e19045098c3917ce07f499b8c07292e266c26e447181ca008c151829b01fa1cac4fb8a968683008c16e9511159608544c28b77047e03946b4825707a2213c05f82a308e20c1c117907b13ee185430c9015203e3a5480b834118e1213e105810301b611c2395c90301ea1212238c76f0d9e1f2467741f583fe225a068c0d102fa10dc0fa87a5102e20e4238872b109d0a0604f828090df11446e0844a90cf3d342558e42892b219c255849515411e9e635862921da1e9c2ac8266903300141a44815853a34c20e6c1cd0c3e38aa0e6c2a70bb629d430f81cd0ea5192638c86488f4f45b42e7c92b106514be298852f0b9e0fda3c9d4b321d2310a25bca11122212dc5094749a34a525c30644f7a70a14ec2d188d709ee504c280469d820e25d22f5c23f043915e62ff853b283a1e8c00d877d0e264de2290c45f1f29146e0a0800480a756842f48f21278101464c78cab00a2014c63b44e3952229845468819150111a61d389f50476406a175c2eb05f2404a21fc34b06a209547aa43ad8a364ad2162cc19064602f4a3542b1800a0d4213eca9d1f65068e06a83450589018603081a304fa088411987070e26131412e8f0f1b861af460d80b106921424798427d80c2068c13e871300c2068c30f8df1033309648eb406194ea0184ace871f0e0e1c4c0d184c500c2306c30f87491bd2157c2ac86ed14ea0a9c14e9435236a29d4a3584bd033248248c48b0d1279066625e84910c1e0eb421f8b57235a26c453a842f0d3a0ac41e28ab9150a2ebc0e78847102a11a40cc8edf0a42269221fc41709c647aa1d6c4bd044208cca318579199627d4222406194ea51dc217947718d61c4c0d1870700c2088411984c514ea10cc1df87930d4a08f20d1c1a30abe15641c7807101961da44658f8a83470eb4389870714ea187c2f5843f1be21e9c21884910e0e1c4c2f5843f0e3e187c6f887a70abe15642a98a75097a473c14e946b286a365c8da885f1d06068c15b946c8f4f29d478791cf103910fe2f583ad0e26154c3838a7501621924211861f020e328c46f8f0f0af61af421f46498e261c2a2f5ca750bd60014153881c8bd708fc30f83ad0e2613ec53a80e507fa37c413482a7190e51ac2118d9713ea3a748169055142a19221d6c3ad0bd629d4134841d190d0b1616292e28bd7462438f83ad0bd637a41a1855f14ea21bc20b81c30a3a1e9c1d582331b5a32e46cc937d04960cac77847a78c3e1c4c38387b318363a6c3d345eb8b8e37fc2f581c3269238ca437ca75239e041a1d6c71314ea21bc00283ad0696179c385486f8e2621bc53a80b108321c2a437d3411b861d263898a750e1510166c2874912661012358c5790d6121b629883fa9097046c46e92be908736144218e3d17b5210e6c28317177e008241ec93323690d5e1ab86208fc30a5404f40a397ea48ec05147db8a061f6a3e8c089017e023c4dd82a88f7b096464b46ff8096100ca3e46c98d361b2235ac263043917e621183e883b7008c3238b3083630c1c028800d03b606c426844fd84c20012278ced52146103c871449d9c02006c3be40c184aa0d42047c08f010604e4ac28083011e127427880df20a204e4816905302820e8406080b91106116c81e85570e1e06b40db81bb107a4fe446b90bf089a114423a85f917822f6c7b6904d0dfe3f742f890371ffa194c108884a89e313c409c958489e3037c6b380c10172157c946868711fa196454c449d8742020c2af808f027240b482a849d2b0a06ec7c88f6d0a06490a24ec139017e5612222ce7706573a7cae18f72838f10bc23a8432811f0e8404780830272071c15493f9075e1dea0e3c0bf06b5023e2af808e81e70cac19d833913c1023e06f8b17034e157451b8343075a04e406f81c7093a44d4222808f015602fc05c8a3b11260f1cadb84f100ca03cc0678c7689e309a421791eb1e1631da047c49d226a11140e381a70686020c09c80df011e053494892c50462095c9d584f0811f11142ab83ad010604e404744f189e23074adb44f19112007a24ec343042a0d0c24e855709e213cc00d88d4893b45042ab8a5c888b08541a141c782720e8435a41a7945236441a28b56811f10ac233846108b6069c27f8f991f2a023c99441a7a1963cfc860808f817206b40db88d718c5020e1d0855d00ea069c0e380830986133406e8207017e264ca17855f02821112041c08f00ea071c0d3813901be187c10a913b0162020c02b80551b760b741ad8a88811f157403a81c7045a069c09c80df0162) (q (ReplayFast.packedGroup 6 0x1c12057c141015d0b060a082c0860705041814099828202623bec14119fd1dce0a08cc48ebf050442046278282189a3a7c141107d00ce0a0803283d305040f44175828205d2005c14100151d2e0a087b28e8b05043be474382821d0a39dc1410e7519d60a086748beb05042fa45df8282177a399c14128091cbe0a092b28afb05042be457b828215ea280c1410a0113460a084d084db050413641ef828207ba325c14128c6192a396c13b1ef51cae35b91dc82a307f40a840e382824eac0718e2089cb13948f946ff868a22d237cc14114ea2062379c69925a91a86098838b1ee235fca3681c900ca1244445952a86f3133c1bc85308d3b055c3b48f7085b3004416c8daa8d2305046fb464f868e4c8a31dc1410af61314134463388ea3202122c23f23e6091412882431fa1091676882451d0d18660108277043d0e1e0a087191316339c2fe83871b5d17ce9c6913523d51746500822f068116e642e80078f86447c00345b1a812041a234c4910c8e1a72140c14105010e26a4e82bd2ac90d0613c82771b7506361ce8f3a831305040c4823b06ea0e241a087390e8e374c154418984760e241ba94e7007605043a0834106e206340c481d306da1ce43a380211cc2098c75d40638852018a1a0c27916e506e636195a0800b001401d80f501ee16fc35a81b9051f102c09341b9858e087208dc1b9023504766ef8ae68237466401d89070236077c1e5836b0b7204742e880db01ea037407b80d9017e02241478b792392156439b823b1b5611a44fa8fd9204219142d8834116a90a3e08d83cb193e13ec14745d1a4ca02fc28c80888b734dac002c141007603d4002411d828200ec07a811d26d60016002821c823b0f2c08e9265233a0bfe28c87d0823b0f2c01d89070236036c07a80dd01ee03640f281df03720dac7fd9199017e16c418d85b9043a09a408e85d10492227c11d89f51f663fdc7ec9021055619145b382d316c1047607b80f503720f2c01d89070236077c1b59199017e079406c80dd01b63fec2d8831b0b72047407294e7047e174444f8a9913ea328465e8fb31fb2405c810864505fd174652685e88b7316748c489af04d217942f183e913ea26da2d8d2710b6236ac9c6843122c63aac09345b182821cdc39f85d12392248c375914123bd06e61e5803b120e046c0ef82a303721cba2ccc14109fa09a2107c141188e083a148d105024d053e0a782908aef15ec3674219a33602c410c4503828226221aec6a115090abe3438f05131109cea7382a8842703ac12180e1278a1bfa0e8c72d270e21da023c5b10c9e009c2bb87db113a1bcc37787fb008e1ff209ec4751e39043601d829b2625038602585c104863752069c1b7013a14ec9c284f711ae168c0704091807645dc04e83730189011e3e3813d03e60434139817b0f96193c08882130a0600bc1da80d306ba17dc3db80470b3216e442b4047808e02443b940d38d2205540888213005e0ed43f387e90fca1f7444081d10e664f2ca8280d30b7218ec2f982af0c6516d6078893e805700ac2da428fa1a23fbc80590cf051e41c22dac027005e39922ccc7af110e54122bbc5b51159127629d87a3093915263408eee8a6f009c638443d9e0631240b58cce86c3159c2b188bf0d02018464642e185c20d8477c811f280910de030862887bb1b043b843b98376319c3e2403d807a55821a9c659044f142c34441af86a6223a0a7d121044d00f68618457219a00f490f8ed0809f03f42128050807b430c22f8f41007a013c28b81410376319c0a7404fa1863e9422f8f41225e105c859937f007a013c89783fd21b2012c01383b90226438c29b8775104a06bc21e84370ee616641ee453790ea24d48ce90788a5705aca49427d854651720f0c1e104f913960a08ce280c31c6403044e3828214aa0d8c14103610eae1d58c0483d707ac60044cf80221392119c7450465122e53a8d6088e705042bb42a181fa0a82238c18d174910562bf842086ab1d141aa4405a7c630d21b2c3750ebd0c0e3a388f085bb0eac6a3427d83a61522119c6631895079e1a38b5a824f4d440f38b77024e2dd44678f7c83cf0b7456580232a22079caca81272b323df4465935083cf157411941279efa049c0f393b90ab215745b59595026609f41e6935101120e2c19c87190e3a153c3818f751eca3dfc690898908b628ac8448f7684fb049c0f393b90aba56542ac8b6b1efa4d4404483030a9e30f40be841504fa1e9439188390a6e133c1e68bf686071d9c15e827d02fa153c5b7427d83fa0e2c19c8beb2321079e09382dd00465444565857f0466079caca4233840e02fc047826117bd079e16e8f7d26a21da42bf81fd07160ce409881a50f2651b405587f30fea12443d087ab020e4fbc03292d0824f0b7409393b916ee1d747be80232a224d44a9f833925e61244255822d0fe61fd454a87a10f5606949018ad6824f2ddc093838d26a1049e093866916ee3df49a8833925e61fcc3f887d910b60c0c239813702621854245855b1529049e0f382dd00465444093940906e62b2c1058b771efa08fc072825907d24d4419c82330206036413e82a526f239221a0c2ab1f6509f6781844d0a7615349d78b6a84670a9c15190212046405474a827d0c3250ca0f3c2dd024e502456584050a35049e3b782dd04162ddc7be80232a22) (ReplayFast.packedGroup 6 0x4d3c69b41f18766013400180671c6223ac71f894b0802202427d88130772116c2208e45054235ca0c8c039269d01360d883d5009e097c0268659032223bc028842d14ea2a7a0c8c04f009a19640c881f100a3242c028859d0b8a4f042dd870119f9014648585e900a216a20f8c25f1c89064612f8e45009a013c7038067009e15d42b8856f0bb602fc48884c103e2317c50e84e10321013612f81b1000637ac4768e37009a3334489880910260eb41ec8e0f088220546b743d980ce194c9db43ad800606c46f5804d199a244c4048813101e1e0402788151ade03842208d51075a383a026c04d00cd097ea0481b111d60f646f785b309f6097c001804f07c226241e487fb0eea244c2858ccc87c3146402743d98766116c0018e310773019c27b8e12876706c46f7425f836237bc2018cd28363013c001806721da143c718400380ce013c9bf8def00ce013c00184ff11d60ee469b400380061fec3ba825e800715c42b983d929120ecc26c84d7000616541e483fd0806019c4758d3719a6363c01c91390362247a1ecc827100e097e48983e11296019c4758cd31aaa38fc214825e80cf0f64033896d1a0d194e488916c8b771c3431043d9809e019c6838467131a3912033cdef0ffe019a1d6c5c90bda17a42ff812b0c4101ae23a80571269019e6f788eb00ce01aa037c4bb0aa21132035c04f243e01ac20b8423239a13ec287806f195a3324666949b0c9901be69b8e0300de202c4148e3080d70b440274067809e019c683806b1a0e013c1d683d9009e378428c85bb08be37e22ddcd95009d0f669c3804f24ca203450582a8875b105c1d6406b809e01ac8918dda80cf448c033406b87b2194c0358bb5198501ae012804b00de203c3c680eb00d608fc8c443d98ca637d42dd83d90eea21744548df90fb6356c66148a98ca637d41ec88a9101a3782454c8091026110492b8d64901b17fc4c5804e8fb737d41ec877510ba16ec6fa93d11245194e891804e8c9b0f640378cd88767194c08a83b2880310044b2926c87b71f5c2c58cfc80a317f46a5404f87b6341c02893d500a24734028850900a223ac892804f1c7e01444758e4b0ae215cc718864d101a380c212c417225d013e4758051009e334a037c5750ae65202028cdef084a23ac725805119a600a40378d371152238c8b887db1c621fec29d877522ee244c23a8e0291c70ff4201840f1c06034c71f406f99a600a40378e4511d627241fe8403081e380c71f85c708b6384c45d847501fe238a4e4ce4b22e230947184989805200bc65648e38a8605d2069c4750732150c261858d0015014621288eb01fa034c1fe8050915301bc72284eb88b6384a0ddc0fd00a1034e0378e4511d6109407e80311c9606ec69b802f22e2116c71880d31c2506ee01881bb1152051a069c0d30665109668383db91d610942338def07b60fa21f0c5750ae60f821edc06f07b63912212c06f1c890f6e27584170846109470183db1c7d13ae2338dee87b70ae4669406fa6de341c037916d07b625b46f743db91d613ac03794db0846105c1fe8e03243e15d42b988e307b20f6c0258cd891c7202440984411a6235ca275c3e91bde4dbc275845d1a0d208e389862889d7384c2ff862500df4dbc4c488eb00de17fc39e83e9243e176c25e84c128d607c4471853280df2624725936f11d601bc1f4898880df487c2ba85710ade176c25e8417098251aca1a8c5f03e23f1c5fa8ac100de13ac60d8c53104631a24c7c58f0bb5262615280b112eb36a41d78dc892db11747094965a2a20f624adc76f1881252e20083d8926b130c3eb858b0ee520a64149488924716ac1229142922715d42b9804b08060f6a119c73f04660c7a488c4bd0bb524160a0801e91ff0cb4241834291fb10a426648f99a2617ec0098ce691e312144c889028e8700f4869447f8e8620fc23f84c68a73315429c8c7887eb002c1fa48df8eb23c2246ec6832349231633781311f5122fe0058d3e916f057448148af915e27e419389ea90e3081c4c980fd10e122be19c832f17451d665c4876713b62d3c3ac88cb14c51d6645b8b87115e2e244ed81fd067252cc3f8885b0aba2e343ac8551170922de45789db03fa2e245a7833929661fd442681ce915f0dd41c28b4f16920e2c1c68a6322fe081c05f91f919223cca456c70f19f912765e78e0d18f905060a0849c877305041dc44f7828213da027c141009d20660a08818855f05041574577828215da069c14101a522a60a08c6685c305041704579828215e244ec1412a591f860a087e09087050442142b182820ac2028c14100a1014e0a0805284d7050413541a9828206a204fc141013d1e160a087848a7b050429e44fd828213f23ccc1410f3113be0a084ee87e305041f8439f82820e7a19ec1410679225e0a08ece8d630504358489582822bd23bcc1410ef1221e0a08efa88db050423648818282387243cc14117c921de0a08ef890eb05047194871828238d242bc1411899213e0a08e608cc3050433048418282303241fc1411cf920960a08c76903b050476d4239828208e23fec1411ca11fa60a08e4e8fcf05045ed4059828201623f2c1411c011f760a08d848fb305046f247d18282389a3e5c14119611f1e0a08e1a8f8b05046f947b7828237323d9c1411ae11eb60a08d5c8f27050466b47058282))) (q (ReplayFast.packedGroup 6 0xa9c4bf43c1854a0ad2189c2b500ea2a7c53a83e70162108c189851507ed0c4e324856a856b2a7c53a8e0710460ad428d8a410e150ad654f8075086e022454f8075229e381c15a8a750b960f9c21b8c6b29a20c4c8a788150ac635b46358199043e4664008946b05ce0c6c4fa83c11ed90c4e411881507ce10dc2b18d6d2a66189c53a842f0b9612441f3821f001a00441df82e70d4a149c4fa93af088a285c58f42b5886e473203ac3f300ea2a7c04793c1017e081c25e8a7507ce040ca1a80db01b23d7415a81430ac200fc26d8bf4856b2a7c05f8a75054a0ad203aca9f14ea0fcc058807506260ac203ac0750c4217f453a8ce70162140c1fbc51b23350fce027862887cf0f9c8e98a9e87cf1dbc10d8a750da21304ace86288437086c1ca43e19a020c721ecc0230c8a16d21dcc41113210ede4e3861513850ed695e91350ebe297433c406b883e01aa187c6b90f960132135c26b061e26aa1d9d29513e90eb62d6887286ff1c0c456437986f2240a1b3c5db00a10c4e6ba871927790c4627a90f322bd0c3e099813b13cd0b5673d91c31d9909ae099813714e106261358188855f22bc15e8cd484d7011c13582838c6a130a135c7412b42011c2e18149002616a432c82851a31011ea048283008d06e627d8bb917ed011e02381898e721d1ca04951f2b42146c36540478126082c25f85c30e721d1ca0481b92b4223e41578047264a156c4de81890c06007c09382a30511011ea0480932b4206e43a08739008e170c25f820b055e23e416a80f711e209ac05f863928c6181435781270e3a1cacac5828915720af466a8b4885ab170c31c94630c0a0b541544301a8d6058445b42af8e720fdc1f989e3002e142c3af8aaa85075684a8f82830d86146a142c47709850a0e3da8d12850300545a5420f8f96111c3b784c2827b1f2c09e41d7876a0edc84241d38c660e6423a800d002e058426185430b1a20720e6cef1071637420a2c7ad01f204044cd87e6800b1c0c0028e1f1856041c9bf809988660a3a002c00503ae07540e9865b0efa1eb404c870f185605141a586870626145467e892b0c0a3a6c2179498828b0264615800503a607543d6865b0d021f648e682af04bd026600281d303aa1df404c871d06e20aa438780930679026600281d30e3a196c3868701102a1adc1b8833d028a0862002c71d0cb600143868701102a0a14427831312fa2fe467e8b7301320dc41738011012602c48e681cd07a10266187881503be048c3f38099286a52144818624800b196c38e80051c221f9c18983110dbe07bc1b38099286a539c1bf8145868e04d204cc5dd23e50016002809901b616fc32d871d0552387c0a286df04f216a4107876b0d86140c3a5852d124e0a42107c34b06a2085450041458e3a026415480d929ea498c387833c8133077c01185bf009e1c7432d820f0d6e46d4187935501320a0434086c3068e268412281451ef50a0632d80d90d0e154c14140998cb6077c38e820f236a0b9c008804f03ca0262107c0d903ca0a043ec834b06261c3c10742c382620c02150c64100790a1649580dd0d610a0e189870f0fca007a0dec6870d360d1c0de8aac845343348228fcd1fde433c1148f3683e326d419d89a4837b179c34340478af617b2001c003008d06c600187ae832f000c0cb40e9800603a209cc0030efd04260018854809f013c08440679a963532027c08f01be04e4033804f0aba0c942af870f0e06387c0d881bd0d0e1aec1a381f10e96097e882842f024d07c63438d890a4616dc1798a2b12d2125c34941bd8362019c387867b09d106c602788b081774a348b7406780ce042204ac91f1b55019e04780950272019c12a826304c206c405d804f0aba06f426484cd02120e8410a855f049207c405c81b7085e3c2c1f38e2c83e313242668a4f06962d1c1918a6f1e1106f60de82c700cd06f61f4806704c6098414740958362013c04a94648363013c0d8808328c906c603381b101be178c35e80931b1106c63b580bb009e51649f882490d320e842ab855f107e51dc16140bb8176042401f80df0abe06c49f8843e836306f41244109809e519205dc139009e02c4a32406780ce013c49440678742037c047808313060d42027c04f027202ec2af81bd00ce507c06c92650106023c154803f25223ccc142821d0ea61f649464067817606f42af806723e603e443840bb80ce155c2af80bb14ea507ca1a82b511ae4c0c1d0802300e22f2c1c28137199d02ee2af855700ce081c2ae8bdf23e601e403980f908720e8438b871d01260e143d98bf680cf04e4103804f0212036406e8557089a0a0a027c0bf0176087a026cd830b51000e0f881b11c8a23ac0018067009e013412f850b05420eca12fc8eb0006019c026825f075a0ece001806711d610742e389ed00f90eb60d88e4511d6000c150c47509d5097e0d88e4511d6116c1dc41b180ce0e1c02740038006380a033c1b100ce46744ba422596d24e320d8ce1f19a6019c9b783cb00764f7c0f88e3f1aaa35cc0d88e4483e3000c0338e0311d610946f741b18b5e103c3208e968323107c6a4404d8b8e0892001c0031c6223ac02786590766064402693610772116c722404d83e20ecc4c4804d03620f54882864d0eea1fec27d83c90b5e38fa0c8c04f0322019a0f8c1f100ce00c4001804f1c62) (q (ReplayFast.packedGroup 6 0x3a742229053048601ac0ac8126806f017474e803707fa4ddc816806f098e02040ac8475207a11740c88f068103017474e8265116101be822808d227d00de040805d1d3a01bc816921f006e4d141e99377208a156c121905308ca115c78394ed207901be040806f20a6176c093406f878a017474e860f08b6220cac2903d013a0ccc03781ba8103017474e808111fa487c72b84cd099241448168159048616bc829958508b600c481e8479013a0ccc45d81bf035a06dc41281951eda407426887ef112605945708121021e3ff42b682f11c490206822808d1d7e25cc24b8243110611ac02e8e9d083640dc01b808d0486414c8289045010201dc8f9408180ba3a74040823f0e36217412b87750fd63eda012c08d00ba3a7401b8097004a0f4204bcf07208a03bc04690510c8e008c02e8e9d006e24fc1e89045011a090c0eb408d80ba502474e405d809640b404b905300ba1184822405d811a414402e804b205a031c81e81270806034c81b40c7812e414c02594ca812f4dbc04b405d812e13a430780970076012c816808d20a211843dc845b00ba40f4589809d299e245413e80c5203a037c976806f0356148c30a838d1765014602887df0cf64ef2025c08d20a20fa420c8097224a4114011804b20a60a9c8b683e70f4e024c22c404b811a41441f48419206e466c12c8fb70b82012c04b9125208a03c411f8645051a0f2c7ee40979e0e031c822809701c3118c8164097818e025c8299477131e0fa2063c08d20a217e40469051012e414c783902d018e0a7403a8fdd0f7a3edc10990370b8e40b4783845d03a640f2063c09720a6134c78340979e0e023482880e1229102362eb808d1f96076c2eb80c7004a0234829806504a2025c4978a51050e025c063824b1f6e175c03290df085d025e0ed85d7018e009404b808d20a601940768215082e40b422d9585207a02740e3818f0189076e0469053208a076c2328f0683b7031c2eb808d20a6411431f8025012e0a8c749901d1eda03c448c896702622494027899e818f031c04683e91105031e093840f205a0234829912f1e0e117c0f9903c812f025c04685d7018e103c73a40c79f96008c59840978bae00940638096831f01bc26440c7818e40f42eb8025011a414c076873d205a119c7468f06818f023482980c701da105ca6540ed811a414c2eb8065206e10bc15c82871e0d031e2eb8025012f411404683d920a50236046904501da025c8b68db4812f03b42eb8065011a3ac482280230126076c012843307ce031c04b84a081db03b41538f0681db023482280ed0156175c12180651d6211a2046c24b1f6e175c0328409205a00a420784d704860a741538fdd1e0e29441288211011a117481e88f7206e012c463818f1076147c08784d509f637b482644d7881240b4269936f1e0d134e22e89fb0c4910262eb83e90086090c10f424b8496134c26b90528497102424885bd0092092c11085d700ca09a445580f10c8e331c4ca829b020e24ba204d03d0b7a012412582210bae019482284091156135c8298fcb0b56356c6db8863132a1e2c14d8f0714a251f226bc2210bae0194455826904860fa414e91cf205a26545288cb48813102420790370e7a40b2269c5d708be3c1c22b845b208a40b4143d051225e10941fe8025206e2c4c7ee85f728ee0a1c151901d0c82578c43088690c3a4dfc82a4243804a176a0f9c73d057240da0ebc46520a503862fc8465208901760128075084656140128423205a01d482985b314ea3a7420e90370096075c25e83fd01ca116c81e85431e3a44ac8bb877d0be23f7429d805d042241347db8995048603842e08805046e1eec2698852804b29d474e80e520a207cc26b8075097a009482980ff01ee09a401d84d9085e40b42e9845b207a02742a18c9289af135c78384e109d34dbc82944e1a0a241143238a751de6135c78384e1017e02dc14d82a3203a115c55c903d122a0dc2270c4d723323c1a26bca7511150096783807520a60094222c46720590096012905083e7111453a905103e610cc26b91cf20a5135e822863f14ea070c05f8e9d04a248240bb8f6c83e729d40e180bf20a23a74072849100ea130425e90530c82094452489c315fe2bc40f98583108a205c26b84d9884a482481b8c751ed9135e74e905104a21904248842f07aa45d4569444594ea3c1c2228433205a01d48a544459e0e41442c7802594ea3a7401280e500ea105c82991ff206d1106481810484df09bc15e8a2684df1d64137443f859a289a1edc4bb07b5017612c805d244910dea9a8b10883f2d644f789f310fe27c21fbc3430d920cb21f9c02313990f060278088862702fc68f42b5a90a056e0ad8b36852f29d41fb4075953e01d414b82b500c2022215ac2b5153e29d414b83e700ea15ac286856727820a9ca1a8f10852f0ad403a8a9f14ea0f9c14b871926f2159c9e0856b0a160fcc5fa4297953e29d425e82b5062620541e087130e0e018430f91cd080210dc2bc93b71a562fdca3580150eb20a5c1df841f117a238412c8ccb13ea265221bc3c1056a2a7c53a87130e0e01848e68401183601d41f384bd054e50d43258b26883f306c6ff8875158d10062bd874b085d0f061f38a9f14ea01d415a8567278215ac1e0937915820fce153943487830f9c03a8567102a0f046b682b51436) (ReplayFast.packedGroup 6 0x72c0ce80ab293112664e1804f1606550456e4497a3e60dcc578876f04160c945bc847308f30ed41a444738ab615642398a4915862c0a239c55b0ab215345248b030b422bf215dd0fb16ce0aec4b7446b855e1c22234d445095628da232c4af147510de20c893887ef01d454f43eb87d612cc25a8a3487d72464258891687571b8437288dc83533cf496381a919310ea67a2846721450e8e17b813e863b008c04941b193360eac53e417994ea0ac20bace23147e04c456240d78a9a0dcc226408390364072006c49100ea39341ea831d13862b4c0fe800d097e082c2088af115be035c8ba88210fee06c40bc83f502ea26149e08ad50106317457283ea801b0c744e1849121be2bfc3b4948f109220dc00694d3004900364e180751c9a0f548798af902ae1494993868d15aa003458793c107f10c761ea80751c4607f48f9849121be0af41d1841121e6037425f8acf119a055c944868d0642003418e81d5023e3ab21d1c9b900490bc6196802480eb29d403a8c86855b018412441c5857a03ca0cfc6a505e2063a04dce651c5e39a2049c09308ca2d0404d8b2113a20ab459e86a508d20fdc0cf876d19fa1b7c1d181c4833f2c8404d846907ee032c1568b3d13a2067c5a18b4507522ad421b92a9167d11a64e88b21033e2d0c02788cf16890ab64e881fd1642067c5a1868f0f2a0ab4234419f8386026c4e8834716420ce4012409b88ca2d0404d855d033e274459083f7038b156421b419f86ea11945a0809b0aba032c3b6846b064a024c0fb8b2107461b7c67e85590a9e2cec59f813b033e1e9484588390fe20ec445a8723168619ac34c8b3c81372d142328b410136154459f86d30ab62cec4e88b21034b19cc704409b968a069449f8b2113a211ac2328b4101360d2c8858b30834b032c592846b13a205545a283250eba538c3f987a11642069407581c488d72c944e8832f004911964e88b2106721192234c46901951196590916b08ca5102234c04f168911968b5804f07ed0a061408e7688bf441422ec2b3003d116666a88de88ab3b04773906d08aa418a22bcacd004111163818564888334341a1441b88621baa204cd011831100e98491db0b09100654d802487ef0e2c06543f38e0a03b215ac2b522f103be1c080ee853f0a7c61943338dce2d32040c34701010cae34b857681a3126406842db8e6a0cca140c037065507862d182da83bf077c0f0405580aa47ca0b2ca7502c907ce37381f2808f1304023400d801a0a0216cc01b05b1046e08d8e9287d707f437f43d9a5da0614331836a87a7210c6a143bf89f61e421a7ca75077d0d3630b8cfc86671d0429e430d864a0faa17cc3fd1e3100e601c84ee85eb437c12242f18a360d3a15cc1d503ca1f9a0bec17d0619072642488470f42422c0b881c90339041606e8a7507c6486490a842d2842041215ac2a3069a35b20aeca7501ba48540ae816108810ace23a84c30a861f5c2c6858b00161dca02ac0fb00a90a7e14f8dc6851b29d40934287867226d213ecb690039094602893228497464c2004243868600920b9c343000d04860eb88b081eb05cc159896101ea048210bd38d04bd084e34d8d88808b008c0224211897a17cc21741f384f20db20edc5e30fd1075e15a8884837f1a6c54541bb8cfa24ac6a541a388963adc226410982122112061ceaf2065000e17a80028137233c04d802316322d0a04dc0c30136156c1c28673026e0f1c28392011061026e1fe838f00460ce41c6809b28d9030e06580c3071e0ce446440c38046032c09883970dda1dbc1d48f7b0446022406181a323921534a83862909c6113428b877a83470e5c19c94e30fea1eac61f854d1275030e11183070dda0ea406583fd01ca01a406192c7015a398a0cace1508e61cc408141918a3600920c7c9f50049059e2ad83d282cb33d48f941219406302c3118c0881eb15fc2c388c081df05ec96040ed8fbe1a12070d12b0c161982063c99926864d1406380d38a2a1b32063d34307d2109c53a85151f3d025ea4b88b8811b29d49bb408580c25192040c5e70d91018638380610e261c6404086cd004a021468985930d961a542eb88150e3e1adc4fb89ff009e1c7c38c860f011a15644d889fd09621d94a23862f0046032c0388f8b28e62c1a046c089121a3e2a040c061004a013c3898719011a1b5c04085590a9e541c1e689f50112069c352888717ed020604685ff00c2122438986d70bf6168c2ce8085004a1c7c38c83f30d4a02042d393831ad222aa040c5cf0dd602048688f2d19510236312808580c2009438987190c3e078c0298085174204d41fb4085996e27d2030c7130e32021430f81e3010a187c03a8a7500c200948e68433042e24dc92285b1016e2eaa042c0250e32172c6b14081a0e2068c133406f84d62832035c1c902ce4fba02ec2b10049015639880f50fb900de17c82f71f510096003805d25163a72003c037011a4144822805d1d3a191c02a83fd14ea176c82985ab00d63edc122802509720a6c42e80071fb901ae02e93d11d39015602e8e9d006a01ac02a8257010901ae01b808d20a23edc2de806b004a0a9c14d90531fba16e44914025a08a3c1c01280e080d700dc02e8e9d00de4ddc816403780ba3a74a04805d1d3a01ac01b921f01fa5612035c05d1d3a00d412182a707a23c1c816914d00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee38482bd08b105368f98261025f573401240e389f600fc044814d25223c8c0278117035608b40fe81bb105a055c143812f0a4608240719541024e12ec52f4287864a120c1ad41bb845a13ec01f814d022e06ec4c0422d83fa13ec044804f03561bc43ab81bb026e0cd466e8969226a20b20ddc03f269906b698e8ac8833b18543148b50824321dc06e8878809b30ac090804d004a47cc220921b116104860d68121037606b40ce804d185600942f1822d233a0ab2116cc2b004a08b492581d5140e0d6a116cc2b004a50242f186b918564674120822d06f5090624d85b6837706b40268c2b004a502490d919d140e27fc4fb84a7075e41c20d6cc2b004a179cae6419d985646748cc82ff1d2501368cc8241005e04ac0dd86b90d7e44946158025009a502426689f70ab608240d686570e9e0672120c0bf009b449409586b9005e30ac01281bb065a27dc2f18241281203dc07f80bd016e06248ce8e111a9636240ed804d03e60eac285856704762a6425f807d0511090661581fb86b600920ddcc2b003a2214879865b166a047c0ee81d503ca057c9a98903263a1a2438a81bb12561b9c37441f183e226941978a6c83e30ce419389a6825700bc090c4892b421e6407640eb9e0207c419f8286805f10a420e802f1856179c65781c3004a0484196402f985600940cc838718560ff420e8429084627d41f1830504820e94075812b005e3f4c2338eed075e46747df412ba16a119c79383af233a4192017c02f03f61efc3c58801274e3b4c2d98467079239ac22d84fb05aa13dc76140eb985627d41d283fd083a10a421183e3060a09047a88e7b1f4e3e3c0fd80290b661efc448880101d60f2477084fb0256539a1f1c30504823acc8428fc503f61efc3c593a71f120e961d293e3009e373a1d2d2c50722013c8d3412b93ea06f4946865b02550e662e383e30bd10e4e51a8a39145e1a3c3564391a7c61e3c095437b93ee12c44fe43798bc61afc61583a513790ab635c8c2b13fe08b6503801d08a6077459a83a524c107b624486db1a95079e26086d106e64724105842d24361cdc7b18d1510d9078e01f826c83a7148c37887a9105904ae4f289f481bf013c2b1405189022252015c54f2a490066012876b01be074ca0481e3024e07b42f188fb00a213ec34081e718824c944de8d13003227fc34a82ad0c3e0e442a9919d183e13e414c85b1002e18341cc8abd2b162234309802b0faa1d32028c0df03c607b409394090ed601443658c4100321a6c34a91bd13fe005c206830a80a3074c06f80892812078c0f681270ed6014409581db0c6a180c0c491c928161bac208846b1f0d07b609394090ed60cb414981750d362d6c365808903da171cac541e381be179c0bb832d02ea2d6c04494e72651074e58488b103a6079c1ad41d3824e22c42f180df0c56250c784813b06b60224109869b1a263aec51590b10892562a00cc76b0d961a6c34a85e3045a0b8c5fd84071a26037c8ce82a50532078c306835b04b209942f381270bc608fc2eb89ff0b6212440e9888d157a190c185855913fa26c42c488491022186c3a6846705de3f14209801921350c2e15780892b1508b636f839d080d086e502837b135907b600985e882b31b34168815882bb02c40124105820a3f7c4c34105863a04140f68a75017e3dac0f68105040e02fc10d8a27179e31ec433953f061504165138473144e2a9c0828c7302ba31ec34e8bce82bb07b453a8a270982442c3688c7d18fe1a3ca71839311b61fcc2eb8837166610c2082caa7045a31ec0f6810510ce2ffc5e74105897a0574082422d83da29d410584c123a61b4439b83851a2a486c1bc810683db07b463f8a27179e4bcc3fa83850eba08b44658aa6845b207c426849703da31fc24c8c7b045a559a24cc75916f225e42a884910a71125e5138c7d03da31fc5e7849d11a61ca470441ed944e07b4239c339179d07b6617804f154e2f3c1c580890e123dec2398a271b960e141ce8c1101de2fcc1a38c7d0ec607b2239cbcf076215740478c7b01261294a8b43b181121c247b6430b809e31fa077c17b067207dc1c5815505a60c2c1d887230e4a1acc0774219a202342a058c0b10c521c64058847304324a2c28d4473a8ca02c60bb83e901610f5ea358980872f0e5caea43b58ed61e6c5f64337811224247b64313873a46fa10dca7511e9013602686bf0bd106761ad89d682ef01d42ed4133a2be223c8798db0823b0c9492440cf97ee069a029c21b00a501ee45880cf023a01ec56a411d833a270c4678adc819f270c03d8ad50ec629244658adc80f70474885876f019e01ec0e1411d82ee009457f8177023a0c4c579411d838605dc3b489c303fa047403d8af900ea04cca36858906ea21442a487f716064bcc56e40cf95e6033c57f81770627270c56e88592a9e29240cec04f160505dea6b89c2819f2bcc88580cf16f2082ca838aed15e20f1c1e6802529a60ed4208956b15f101ee56e817715ba270c57f8769067247cc350807b149105de4e1855b0ab215345248b030b4a2bf20b8c699066d04ce2bf849102ba411a08ec9c3019e2bfc0e191f3064a479c8b5884906ea1e843e9831302ed033e8f98325138607f48858373092e2bc457c80cf08e62bca067caed1386055c578811d0932292409981710f3a1e7c1eb908b019e) (ReplayFast.packedGroup 6 0xae3e288e900561a4203ec51b0ede30ac92d83d70a161a42028c20b098212fc1a8805100fa011c2cb834924ea4af405a8369117d01f62608351041601443b794bf2aea142c23c4051898201f402882d11af101e6a1a83f480a312fc10583510ede01442a68079011b1f5c2a1844d0f46235c0f7801500360d3203ec0510a9a130425f82930bf2112c03cc0b10016007a028cdcb0416002c019805101b2040a028c0b10016130425f8051052617e4227801e80a30d443b780b10016130425f803307d2295c6bc91050f8a1edc8c486890aba09ac667400b8016070c05e821c802746942fa400ba332082c26084bf006602fc05b80bd0016146c615912f00260a8c028876f0f8a01e434887030a0623a412f4079898200cc2ac812729f2017e535838880a30d2c02888930ab21012009c4bf098250fc00580330a3644bc615825e801702fc07b820b098212fc01983e9001609a414d82a7054650fc0f1910500261f243b791a5292e27dc16e8ac900bd004e134943f220a004a02fd07b0106023480f4013ab6e0092005c4c10f7a011c260803307d202f405b80bf01ee12fc8ce810d054e01e400b83b9001635b48bb8333002601f41ef81dd06d60dc439a896280273a3c3f7884102661cd41b6400b806612fc26080f707d2467405f810d00f20ee400b82a70416078c05b801304763dec0d4901d0016017c03e89ff13ea0abc3798192802703dc10584c1002e011c1f4854f0ab2004c057859f0bc60b240b081b90363069c0124079817a02dc05f820b120601e465087dd1c5224b40d4823b15922ae42ac830b13ad004e2f4876f1dba07b400941a98512049a04fc09f07610656242890282c7424c28b83c082b329d428d414f80ea0e5208ac3e9212501068498041279a424c8919093008249c428b802521a23da43668c9116ae0bbc8054041a126054c02081150162031c932919d053243347e690cf1d8e3ad43888fee822b424c0a98041018e243a020d19d0b623cdc02084270351010628890cb07763f340208ec7043e09c414c8049219e3fbc1558253029e0454182884b2015054e99e9092828b00441aa4105807e247a080c51b185610ca063d47727a2387c01293450b7e1b3406383e914ea05dc08090cd21a208a49e98e931f3104061f48a75268a387c01285bf0d9a03f62329444818f4d1470f85bf28ee0a64063829d24120094366803716ae3da42008645288903e615f8024814f07c401240a586762882046c641142501e605e837304163ab43f785010a5d00ce8f9803309fa01e401994090d9901e603c80fd011a4f448f98a7507d20984a048025294e511467480f2811b02c40974079806647cca04807909fa1b3203cd21f102a47cc03980fd01f2040403c8195014e007a03cc81501fa01e400f408b836612745c5917e80f300cc8f9807300f203f407c81010922019489580a71a3a022caf78021011a1cbc786826f020a069c0a994fa814714745fb8158813f0af43ac408d804206542808bf6806700cc04691f327a209849458391000d025e4fb8024811b47cc07c8101011a00cc41a80a500e629d4a048097068e1214a4b87c90e62029c04f816307f2169a04bc0f902023844019808d0d5e47cc03c8e17106a029403980fd25161a2414c86591b8e10e40518568811b02940a2808d01fa08ac33e80a52812387ca4b809723a205248f9807300f229d494585a704f6115c9c14097a812387c8d2867d014a47cc0a2807300f203f407c810114ea16740d8928b22ae4f4404b8299036a1f8413b87e704f906d611680208363502470f9497014a47cc53a8acd0e62029c0d885d30b4d06c6a048a750369029614681b10066029435791f300f203e40808e17106a0514046940904c24f443448b2b08a619642b683c71d4227fa0d8c0a502b31d6415e8104814b47cc53a940902b22b3434c87310362029410787ad0292058c143855b27a206d60da84c2850f47cc0a2803301fa502416a867d074e35f413091a4836347cc03c80fd055905660a2808d01fa0a1c0d8801f23e6264c3d68a7528121f340ac814905fe0a542aa845085ff0d1c118809682b347cc4c987ad14ea1f3430386030a06056414a869b041d05668f989930f5a01cc03c80fd01f20404010814311261f74982855506ea0bfc0a2808d01fa29d4a04812702b227fc99494a705da404217fc1450066023433480fd2812061c01294a713fa27fc5ac841f0c821d6a0d8c67d23e600cc039807901fa03e40808a75281206c41a384850d36525c8d2873105fe0e9c9e4899b08e22e043d683d30f9a175410785a885ff051407e82d4836347cc13091f3028a00cc07e80f9020250248d281b1074e0b56154928a850f47cc0a2803301fa03e408094090ab64a2c1548261074e46943e481b0828b00cc04691f300e603e40808a75281220549bc8287028a384431093c10c52339c4dd85fd024e0a941b682d507f2169c1ff855b04750b560198287102a47cc4dd937900f203f434c82ad957e142c2984287806636ba0a2c03326f247cc058881500f203f434d8e9913aa196c0a24033829a19ec019870101621dac945832b183500ce38e80fd01f204048f9807925161c0c03982a90066186413b899b04f208b63ee958e806703f40a6928b055247cc03c8a750d020f3c07c8101009e00cc70c8209999e)) (q (ReplayFast.packedGroup 6 0x1dc409a87cb0b3a33f419986e50466016411e408f808a03dca7380330a36096407f8c21011e0062057c045017a03fc07b80130012002c019878f29ce09649ef808f271a00642178282811f08bc0ca40198b46167402280bf01fe03dc004800b00664e346a1823d085e07cc02c84c308863d2a009c019002630ac004800b0066013c047876b0d0219ec35d825f015e07740ea81e528d6044c09e8bb9164d02be0098019011e30ac004803304be011400680af1d361f64081871d0551040e0098019011e30ac004803304be02bc066867b12563a6c0278681011200141928045001a002c248919d0efa130c0f983610a7e040c4688f7a82072ae45b282a1085502be0098019011e1aec1bf408f8032023c0098351069600140198135020602bca35959a82074a3439b8784815f011405b80190026001401982550589023e00983510696006400280450066023c094959a811f004c1a88019008a04d41a58c2b000a003400480330e7e1a9465b808f04be34a423a860d0536007a047c013069632dc35286a3062a013c25e8019002630ac0028045001a00241a78015002e1c742a981f3089a02bc00f402f80f60734a944013805e004c121402f8026011404780190d02022406b8019005e004c022800d00660cb438e8a2b025209cc2e68440805f004c01780718d360bc2017c045011e0064340876b001633f436e844480270064009802f0ed61a0436781db0bce0622017c013003201c4089802f2af21a1a017c071008a00cc009810d005e085400c8269097a1414247810301b202dc1ce8637170101c6019810d005e12f4038402f805e0062086c0190256004c0228033003200241348215012e0434a1f847b280222b2089c04500660c02086c045006614cc08688b2812f001c6b495d68027002401987370e7e18ec009811313ea1a9404b85e92b6e24041344097803200bc25e8013022627d4352803300e3002449e40138e6e00cc39f863b0032195400486810d361ae434c8269002635a4882809680575644015401980e257340388325008a002400c86cc80e31244038813f06ea51b209fc04f027e0034005803318461dac02e413f8abe04fc0228007001a0114019851b0562024c15b415b8eee372a09fc071092251b2099d0592066116c820412982be056a089c007008901c6038802481270e7461640718066146c00588cc808b011400580231f16024c038804f071e032c19c8c26808b3e2c0058491008a0e3ca9f807082230ff41599104821b02dca35410386be4e32030c00d0012007a01ecc2b0a35003605880610c5201d40068189007a02c4019936f195e51ac50381030c3e0e7c2f1818e82074f049bc803326de0434a1a82a5102a002446c823b26de57a201ec00d00ea02c401985ef1c9a325c0e1803d03ae0cb201ec075001a393400480330162275c03a8126801b4dbc0588009006651ac01e800d020623fc220810d1b9e437c0ba8cbe820701d456c400d820600f40068075016209148c4810d148a3db2081c03d001a01d4058800b09220434081807b137e2bac52287651eda21ac01f83070b362ba48a08234820700f40068033286a040c40a80750162364c6bd81ad1aed003608180b1001200cc45382f5001900f60ae803300ea205408180b1054a09a4a1a946b001600f44fb95b704620d5c24188d90bf617fc44782cb0b4d00f603a800b0986040c019810d286a20540048111007a11d4882403d81620a94134823111b2085401e88d518363e0a088c033016209a4004828a8207040c0ae410d80ea01e2081c07106723e2a006c0b1001200cc00688a681af05d47b640b5806600bc0c84047808e11b203ec20700162f7a03cc207001600cc5ef40519b8e1dea023c6e324c500f645280a880570624610400987d216fc14b8025239a105c25e807507fa17e401980e50056100428b8051001219042d586ab1daa3ea429b90b68013008c8e684fb1da23e94871803d004e14ac0b582fb22561e0c3c48ff10f861e5c09f80090222044c13a900f035e4362015c0330bf20fa42df8297004a01d420b92090056011a028c24d175100ae01286cd00563e9462290e2808f3e9c8708ed321ca42d46528027049e0eb2015c6412889004e0de8128801713041f4802b002601e4023807d00161304019845e808f130402384890bf200ac00584bf00660144a4c40478026070c015801300f2178c2fc800b008e007a03cc0610c51011e00980330bf212fc260800b2932008c04980d904161dbc023808d01ae0c3c29d854f070a0674022401380fa00ac005820b098212fc0199499286a036400980470bf222fc03c876f004a02d404680d70fae15442c9830b13fd02d6105800b005600cc25f84c1002650d445f85f9004a007c15283af035101e60058033098212fc00985f9293200ac2448051935e007c0308620802712fc01984c1002600ac03e826907d22c8a009c051065a130400985ef097e002c2fc876f008e164c3bc87d7003d004e26083e900a201f401584c1097e00cc0098ce110bd004e03e802b098212fc019876f130a004c8824051804a00ae260803300a2146c615800b041612fc01582d100fa01e4882407d8982049a015c02b098200cc028851b097e0d2c4e2800527c500ae01980510a36002c10584c1097e1dbc35d807d19fa00ac28589e302d9) (q (ReplayFast.packedGroup 6 0x1660038045042a00bc01985990e7e1cdc28d863b008e0144009800d0012373c0a38119022e1df40c182df04763bfc810846720290146019851b008a00244fa86a5045e0d3c04b4047806600bc28d86cc805f001c3a38737002600240198655058200ac34d821704d1006602c8019008a011c05f80070cba1d1c39f873700260a8c14d868500a200bc16e82b506da1a946d04051800e1d1c022804705361974151805900a203dc07f8501016e02fc05e873f0e6e0034019863b060609a41b68c930b52049430640598032011c07b80ff0a02011405b80bd000e197401985c529ce09647568d2700c617a2028c019000e1d1c39b801300660b041584019800e1cdc01980190d761af43854019800e1d1c022804701ee03fc02887370d3207a432e8bb90d3602fc0f1873f001a002401982a305362cac306812b003209a2028c007008e03fc07b869b008a02fc0f1834900b100be009823b074e003401982b1068600ba023c07d008e0d0c02e4047808e00cc03e82b100a20114a1a80070cba1cfc39b800904d218ec2d4808f0d4a025c25e893c811f088400980450012002c01984910d4e457c4fa85df047a2484453820723da03d203ec051008e01e601980070d3620643664051800e01f434d86bd05e2001c03e869b22be00340228033286a197400980090bce1a0c4908079074e08ec02882a880fb003402380330562090c0038045286a51ac32e8747001201744fa86a504b20c6c6cb83111b42223c199929d2bca286202ec04700660172023c013000e1974113402b8d761a12003c013011e0d4c00680450056001c01995dd01b2023c023807d286a51ac44e82070026002400580af0aaa04342268685016a179c78187fd088102d6019802b28d650d4003807d0a62227402380090422040c01240af8026002c2b088350d5e3054057854a811f011c03e8033000e00aca1a82070026002c0478771016a2384004803321be1ff421740b58026002c0478771008e01f40198045000e5774103802b28d600340048321113e0cb478180e111ae0aa42aa853b28f2056a047c0470066011400395dd005651ac006800903d6023c05a811d11fe3c0a08ec04700fa00cc015946b113e044e08e8024816b00cc015946b008e023c18f8045000e57740f58207286a003400485df23de0ef2047c07d0066011400395dd03d6011c06c802b286a51ac2be889d040e004c004800b020a07045c782e1111e1f441908011016a023c0c58bd0816b00cc10380090ffa0842023c07d0066011400395dd01b200aca1a946b0afa227400680b502261be428d82b1027a33f409f8047244a0aa41918145043904fe09e803302261c2a09ec03302260ac428d807d0df2011400395dd01b200aca1a946b0afa2274009800900161cd4362842f21be2c740828b8f111e49d428e82fd1a31044e03e8033008a001caee80d9005650d4a35857d113a004c0058c2b07ba0114019801300121a440a185550a1610bc5c7853104960fea05ac07d006600aca1a946b000e15f444e801300121ce405a86911856142c2988926816b1d0439c807d0066011400395dd01b200aca1a946b0afa227410386f90a3608e41918105171e02d203ec033005601f400340b58e72087400887d080c3167c2e48e0a800f004c004800b0066001c05a80610ad60a142b3854119fa1dc408981110257352c50c4113816a049a030c02b00c104363e2867d0ee102d6004800d0056007c00980450056003425e912b0552002c19487d7144615ac003803328d60024328851d0a621a1405a842f0422040c06685031eda24f40ba4103864a24f422040b58d7e0fc2003c02b00260114006800b1b9e02d400384bd22560ca41544007807e136c6e780890a32088c05a89150cce002c0098567060e00ac019946b0986001c2218103064a23fc34186cc8207009401f8223060e02240a384cf0a32001c05a863300160a1448a80090066165c12f40b5807e136c005800d0056004c00480b4800f011401982b1000e02544fa40b58ace05a491d8f16815f12f4227402f9af600ba047c51b1ea5016619680d6805701141518045017e004c005802b011e002c004800d008a02fc01580f701fe078c7bd8059006612440578325185653e405a84bd1e3a56a205ad46d0a8902be015901d00120034ad4804501fe00240198f1d08ea12f43308289025227da02cc02b008a03dc05f80ff03c602dc009800d0012002c2488059015e3dec2b380b511a2226c8e540b5808a02f401985eb01063dec02280ff01ee004c0068f9305020bec14d87dd210235b448183b71d7621e2057c045017e004c005808f8ace011405f80130476265c6b64059808a03dc05f80ff03c602f405b80331032224c3be800b002600246ce402b808a02fc009800b0ad6539c009802b0f1e168c07b8045017e03fc006800900b21b041a387cb1a8607cc11d95a880b3004c015878f00b2011405f800d001600cc134889f06f21afc0c487cb011d00ae02c859d008a02dc05e80330206146c5458269005627d405a85e8805700cc081851b005602ba081c04501ee02fc07f81e3002600341398279047605d47bd40af81ee002c02280bf01fe078c009800d00120a6c50d808f8c1a1b942b34059815e167402280f7017e03fc05b80bd00260034005803329ce146c64981dd011e) (ReplayFast.packedGroup 6 0xc8cc8106800300c4001810700024662019c3fd0019001e003803194ea0032017c03b0d6900ae05680ea805329ec30089e480330fac25b4013872a25ca005c589108e422c42487a100d201ac005816f01ce065a006c013024e00042538003001a463c083816527a2049c2d880c707862e0c4ff80248027000c006928b020d00368cc800d0002049c253807b094a02f405b80bf0156000c009801924360dccaa18a3514b233e419c802900560d1c442869b1eda08bc04a402b871628d419c8c9b0ec60dba014c001002600641b98127094e129451a8a59067202fc67c954301ba003403d800317fa03bc60b802b07d22f8401494ee8057000c01e912f081500a60018ef3017e049c1f48be11eda178c6888dcf1cf2330200cc001024e129c006807b0026037407d80b700aa01cc0008127094e02f405f800302ca0a8c9b793d107d20a6c3988e29125a27fc55c8d868027000409384a7092602dc05f8abb143e006427282a30025006609380011f72082c2538493143e02fc55d800302160a8c9b7811b00270b0c5e3400d824e08fc0e191f30002129424984a7119a0dcc5bf400ba23a072c0d040099d723aca000c00300120194083800900ca000400183e9001a102c05e821d002600043de829b05460a9c026879b0015004e000800900ca000c90d80bd0d6a1ef4503800d07d217a44fa85c729c9002e001800107d21ef414d82a3009a002c05f907116f20d9450d400b80060a9c00083e92b6500260048003212600041f44009801247cc12b83c50016004c05b8055053e0a9c00180bf0b2200048f9803128120a8c1308021125a4b1409383c30032444455c901a80330984a04800313ea27fc5bd8a31161e08ea009c2a7016e015400180bf0b2247cc018940927a20a8c14d826109ca115449683e1136e2ae47cd823b13ea0abc34083b4801b0004093400ba8120f14000800327a250948c78165004a002c06c8127078e0f0c5c189f5115e00347658815015100361e283c30a6a4de42ff88571bb1002e00083c523e61cc40b28003231e4f44a04800b024e0f1c1e18b8313ea22bc5bd8acd161e4de4245400b878a000c29a400194ea0004004c0031d8d0006001800114ea002c219400180120a6c00180010016424c05f80bd00ea0ff435a800d043a09642f381c5000603948248fdb1f6a16cc1558049046e13ec66a8b0a801b002405e85ea8003002405e821d0016002405f807507fa000400680130bce08fc001909301ca0224a2284fb209216cc12c823700923ed2009ca75000610ca000c00b0002003653a800302010006004800b017e000c11f9093005229d403a83fd01ca10cc59c849b0bca28e44d980010f0e1e343e78803059e07dc3b1800d230a2df41e4400d94ea000c21985d7085a0f5433481e7146a0e4c1cc8631143d002e005919b00260034001800914ea0564470849b147227cc19d82a302fd004e00183c5001202fc020816320e20a6c1b2400da336002c0ac800911c2000c03a82a3001a28c47cd8f6922220bdc5ab400d8012473427d919b02b20a8c1fe80e500060f140a98a75093600043c487972436106412c83df1206043c7cc804b20e2009c1d1400ba6fe002653a8007820e000e003800300561ae434c85c500321cfc39b8045001200cc006800b177a0fe4aee830701450036003800300561af434d85e705e1002e003800300561af4012800700561a6c34a802f222e003401980030d721a340098009001612444ff89fd13ee1da44468abd0e9a18f4177818716b2544c3778108805f001c001802b0d7a1ae434d8019001214745fb88af004900ae01980070e8e004c39b800305820ac400c8045001200ac0ea81e502521f040f189f50a3a2fdc04f402b8006001c022802b04b21cdc39f80330e8e004c16082b1008e006400483df005e03dc07f82a30072240c3ee851d17ee0a040d9402f800e1d1c01980130e6e0b0415880250006001c3a3802b04b200cc009873705820ac44fa80f30d3e0c6c00180070b8a17a425e87470056096401780130e6e0b0400c8045001a0024659933505520ea4af291e50a3a022a023c41d0ce900be01980070e8e004c39b82c1033d00ae01980070e8e004c39b82c10562090a001c00300564624017402b80f2000c00387470e6e004c32a82c1005601c2017c02f00060d441a180d6805f000c00387470e7e1cdc0228033040e577406c80db008e00bc0828b8f02420cf434d8172808f001c3a3873700260b0434b8046805f000c0038033005e1bf4158404780660114aee80db017e081c00387470e6e004c004800b05821a641a78bde805f081c00180450066001c39b873f017e50d411c830d0032002410e803f0eee14746e54003800e1cfc39b8045001200cc017851b0b3218ec0018207017e5774a1a80db01ba177c68286a5127a025a001c05d0066001c39f8737005e146c31d859900260034004800b0922011c02880591eda000c81780c3206219041c494b680bb00cc003873f0e6e00bc28d863b0b320c649d18302800700cc003873f0e6e00bc28d863b008a1d1c009800306ea08ec26e81f306da265ca1a4003800e011401780330b321cfc39b851b0c76011c02880591eda002400c8777001a0174151902320423a547fb901f081e000a02ec0070e7e004c0068033286a060c81084671dfd)))) (q (q (ReplayFast.packedGroup 6 0x15c00b804b0f9202140588c1b054a0a74351801105ce1b7c8da863b098a077443e40118d46004400d821d04622a2a00bc07f012a0b941718011002e087c8f8829d10790256058865f0cb64c8c03f915f07ce0fa42ac8025066232445fb407fa77a01fc15282e505c6048c94e862080ff4f0c03f408f914206c2029c0e50049012e05880530d36094201cc089019e0092003c00701a900be112813e800f05dc02380b1005e00e415380251d6a001a01cd409005f03240bb802f042a026c1e8828e805f05dc02b4013808e42b2003c5d7015e05dc3078145002600bc01c80072a4e18bc01840138026036419c81288027032434d817701620e1c2f18ebb1a26084c025827d07f243cc16b8147020a004c023811c809702c41c38d130bc6084c34d8ebb02ee012c04a86eb011e02d4a04849a812b02c4689804726f2121a025c177016200fc025809500360454023848c822b1bac0478115078a01ea0a3c177287e0b2cabe804711e5051635480be827f015c134409b82ee011a03ec3e507dd016604d84631cd1012609f919d0aba156405180970a9e1db40c68f971e3e1d1439d86db22de467402c9247014643ac5fb8049121a27ac03e806908dd01260248a8f176e0e04601413f8aba016409f937f18561c3c381855d017a225c148413fa33a04fc01d83cb009e02f441e413fa9ce095402780a31caa25c406d919d06961a0402ac055018504f602380dd024e424c3a1840f11c904ae05a810301c2030c46280aa800300040fd405580020152009c00100250066000801881fb000407e412980021d42071c00101c5049600082ba824300040e9411d8002090202dc00100b5046e0008f4e80a70004029411980020cda089c0011b79043e0008e72821b00041b3410b800211fa084c00119e5041e00082f282070004315410180023a4a07fc00106b503ee000842081f3000420a40f7800219c207ac001189d03960008bee81c300040d540dd800225ca06dc00127310366000895881af000464240d580025192064c0011161031e0008968818b000478440c38002250a05fc001147502f60008434816f000441640b5800216da057c0010a4502ae00086f08153000475f40a38002250204fc0010189025e00080c881230004877408f8002132a045c0010419021e000894680fb00044af40798002253a03ac001123901c6000893080c700044a2405d8002255a022c00112a1010e000897a808300044a4403d8002257201cc00112ed00ce000894c806300044aa402f8002246a006c0011249001e000899c800b00044a940038992000600680012216000a000c003000215740214003800600c40838001040e02fc0384001806600c4017803d000e0004897806280030114020802f006600c401e851b00ba02c40008003011600e4779807500f20014189835d012101e60178041011601d40198079006200f402e80b1000629dc048407580ea01f403c805d1912326c559879517b101d60208033006200bc01e851b000e000c031912f18ca0f9403a404180ba0004019802f000e125403e80ab064a01041a3849f193e1d8c461404180ba000424a86eb00fa00cc018802f0a36000c020834b193e2ce489182c280fb017403c95b080eb00cc001807480f300c4019802f0a3619a401e805d064a0004001804500fa01e425584a506c626cc21883e5011607e45178769080601d451c4079805e01f4006808b010e01e400084ab011e323a043c087001902460208a30810f01e403e8033006200bc01e800308620f94043808f0d3a2d5a047c02f006200cc28d800700064dfc59c408780fa01140188033005e146c000800309562adc03ac1490d761b0433e807480f301f40188033005e146c334803d064a0004001808709561294093843101160f5403c8aae810f1d840ff807d006200cc017851b0cd2001c05583250b0a100c0e48131010e0034045c033006200f4001932c810f00042558bd480fb017400080d5092a001c0558c83193d01e63b0812c808b00cc018802f007a001c8768062805f00cc003802f010e01e4122805d0006437c03e94550089021e0038079006600c40018c2b048a018c86f8c6480fb00cc018870a80f7502c216812680e30004018800300e101e6000807b09560174003807b01562704523876715b5018e018800301310176001928f00062de40068043806600c40018179185630ec3454033801a00cc021805d004900ce0188063000600cca3b8b3880eb1f2c2e74073867227a2038d21b1de6008c399826680c7070c019c033024e001c05e80b7004a010c00080631bfa27f2031c04300ba018c0df406b993e0ce406a40638062000ca738caf16522ce202ec4690001010e00680310006041c0218031000610b4021803b00ea442c105803100064a3c8e484330e6e171c0f3921b02160dcc68a89070236151c516853109da466405f85688087466c88580310006010c02e81990861017688580310006486c8e487370225010e021910b0062000c0b381070006472439c843700623b14876854d012220cc2f9826880b300c465540578062021c01a913b27a2015c0df81fa80af00c404380f880ab18ac78482bb02763ffa028d21f018d013602b804b80624b1a024c08900de3dea023c0030999011600080310006106a020c0310006467408340398062) (q (ReplayFast.packedGroup 6 0x16348ce809500b60f6c2a1844d1a360282046c5592399015e086919d00d615642a7876d0b1a12ec046855d000206ec044401b8036015a04ac001003d002e035800b00b609241ed4083805a0aa203ec5590aba06ea03bcaa916ad01ae2ac91cd0aba000429a8065805a025a028cd1d0a5100d609d8b008037387c01295b9012a02ac0418e1f251647cc132807727a2196c0168051006a0fdc0348d8100360aa407f88851402047c9a395448037020c70f91f304ca01a46c093d10cb64a2c02880352bca01949b89545003606fa032d28b05320e6c07f808323e64f441328e1f292e4694034928b0cb600b4028803500ca32540df90f30f92164c04e807d00d6030c08180e1015e239c05a4095806a025410e409d8b52111c0018180812b02ac12b8e1f003a03fa041c0831c3e47cc47080aa81071aa40a64043873a00a201dc04f01c1002e082871d0e1e002c2a9808f0159002e68e871d0e320414041928d0abe00ec00582a880770414041928d0abe145428c804300761c7438c80970046032c07b8f372126119c62c4083808600ec381870f01be19fc740874b10dd002e04e800a8087153c2ac81050176153c38e87191a3a010a01dc04f00761c7438c808300870aa406a403b8076010a041c05b0e1e1c7468e85530159002e00582a880b711dc3d1854f0005015628c80c50186014e07180b4805b00b4027829b00760a8c08080bd107a02d40618103024a04c47ff402d80a6032402a84fb00760a8c1538101005a3dec04a84910106016c07e8d8680b7124435a825504c241e487c8ea51732016c052802701e216ac21d408380760a9c029802d0546025424884550086032402a855b010603741308b38812b0a8c080802d1ef6015406180e1016a04c4081855b2a7e02ba041c10100aa0a8c0168f7b00a60a6c01d82a7018602d409880830206031c07f80b92396361c48a809f25da228c092408381920a8c061869b02023dec09881031cfe095c041405b812a09fc7e0402d805a016606180cf01c100b602f80b900a6032402a829b05460a9c6b6802d07b24bb40c29261178216a42ad87410e7e016c06d8e1f00b2015a06dc5e3027a2ce421783e50005016e061803b020200a49f1803702661ad412a8261027a17541f683e500b600840db87dc80a74dfc02940cf87060492029c0c9225e030c067825511c2014a067c0c901b6030c89780550a12014414d82a3020209a40738491084a033c0148325069604ac89a855b01f60482067c32501c249ac1a3816d016a0e5c081855b25da03ec06740e781c203240618055053600ec151810108620f54073926b068e02d40638397020602e42ad92ed02e203ec0929337016d039e070802901561d5c0558325016a0d2c0969135016d036e061912f00761ad42f38052813f027448a804325da15540db88d722de1f7441285a311260ba202ac29b0546040406d8055009e360401680e1024a041c06183831ef5015606d829b00760a8c080809f01d2042c07380548217360466d823a81d30a8c080801681cf04348d040db8546040407380c501b60404151810d021d039e0278101018a041c0708ce50185036e061805f0e5a040a05fc08b04d902b66c18d4d021a1a22053c3a10219028600a801b014234e40f740a588c23eea044cee10a423e9a039c073014a27a2015c02b017d010e04e809e807b010c3698a73007901a608286cc8033179c064400b8076027a004c7ff021a00248ce800b01620ff4023853480170024005855907fa0f340278089021a041400c919d09523cdc5be80ad135900661fe804f011202c4082854f0ed609bc5fb80490b1a042c34c89048013002c1fe804f020a1dac365869b0012019403485590032011c05380ad1e6e036c08e4069820a1dac6898c4107fa013c044800b079a12a413781050ed62fdc5be883f0a9e011a004c1050d9a002c1fe804f00d202241fe9409079a002421f4069820a1b342ac8019008e5024763400b81aa0454005806903fa04341ba8105073a030c09280af026205ec074895b016e055c0b7879d0f3e04e484580e7033503a60648325068e03a40aa80c6822b013c065800b022a04341ce806906ea04142a780c9059a29e45588a87023229fc34d864e8233054496492c2822b013c1668ab28017013c0fe810d06ea12cc3b482cd28da0ce40058a78821b041408680b1049203243cd93f0821b0324082800107690416082871d0d02013c0448f7b009e1a040dd41058186013c1c5810281b30ddc1c58a82819f031c09280af016e4ae43b4825a81370d1c304409581624282047c135019102166158b3480ff12ac8b040598bc24692025ccb708a500be3939093081e0162014c0c301c219bc055401783763dea008c0bf02310006061802f016200449b7804b02ee1ef400b82a5050200fc01480008097005c00880b124ca453c140402f87ee004402580b1005e0322025c3e900ae097a00bc7190c524ef4086814f0162032409f8017029e4e3431493bd021a4f4401cc3e904bd005e0588007277a18a46d7810d0f91004600380b107ce005c02587c900224f8c01c83e900fe223c173934717ee023a03fc0110c520a949e083e7002e012c05887c927c61ec42518dcf025500e69de801181620f9c00b804b0f9215746e780110cb619941f48651007100463b680b107ce) (ReplayFast.packedGroup 6 0xd600280d71eb100c68e693cd064a00c41ba855b22d602ba018c299000a02d401880c2805702d40aa8375009e0e6c2ad80e1024a03ec05782d30daa0c2492c4017886610bc1838023002e02fa007d5cd001d004600880c8801f0094061800f00a6003c02a80c3018200b400d8351069605dc01580830a2e0b1c12f8491006a013c01481d0806b02d400d95bb1ece076418391350d463e8c01d402b801e0d4410a80c100360d2c14c80b50156145c12f83d50056013c1cd802901c219dc3ab812d016d00ae0bb82231b9e0c1c4498409038e2c72007c00f011e043c015868a801f05dc01a808301860d44060802d0696003c081804f0aaa293c01484051a3a0d62007c0b502ee04c41cb8f7b01c20e04092800f03c209e4044887b089d00ee0558763015e02dc090886b005204c40278102806b030c0608299000a0dd405580b5006a013c2ad802901c235ac0574035816a00c65198102802b00543bd402ba4be0dfa013cea520f23dec699802718da01b43c688651ab641ea011ce711131005e7858002802b097c9c380988013011c03d40078d9a012428991351111001600380b5001202bc00580e1018600144678090801300c40324007800a005c10280150962001ca8988510fee00d2003c03b002e15fc0038009004600ac002801509620814a8988510fee015c02e803581864bcc05a4033808e0be2011c00500460b34038402b820a024a004c005002e00542588767024a019c086800906ea01d40bd80c3006a237c2a98079048e484c422946d0fc60bb48b34015802a049a00bc02b00ae011400b8075018602d479c8004802f001400a80410c2a1d9c2ad88df016a005c41780c280570054070800b008a00245b84015800a0b340158045040a0054086805d000a02d490780c280570054086805d0192179c3b7809b00c6030c01586690ce652fc36388df006602d434a855b03fa01d499b839700d6021c88b86fb00f100ae064809b00c6030c1938015021a0174002802b00ea297c2a880b5097601e430a862d007900ae62b8004802b015c03780450192026c031801511be01cc02e802b004601c400280c3064e01dc1cd80750c2a1bda03bc0c3002a237c02b806f00e6017401581250daa382405a407387ee008c064800b020a2c5404080a701262d7c4ee8a65018603bc092406f800a0b3400a88df004601c4039805d014e01ba039c02300e2005446f86ed00ce0e6c037c0750186216405a401580ae0dd400a802300de019c00280c900ba01c41cd84ab00ea51b48ad83250cd22382037c375002a0324057855b0136015c02e807500c601ac2a6807880d7001430a86d315260cbc05a4057859a001200ac0c90bce00143b3800b1bd2157c19280c301f652cc3fa884d039e277402286f514c90016002831d002a2e740058b970ed2030c02b88df00d6029c086855314ce0dd40be8b9480d700545ce800b00622e5a02bc9df002a2e740058b97063a216401880a714cd005618e89df00d6299c00a80570736049406186d50ab6069446f405780d6299c00a855b0dda01bc46f8b9b0cda030c345805720f901be46f801500d6299c376800504020324037834716c2030c30880570ce61fc442d85510b022e52037c8df13be030c09b833900a63db200ac9df172e07d442887f7002901ae4ef800518a2030a033c067173a0b3402e4067824a1b54033800501f20df403f406784060b34256925910a21fdc4ef8015a5e6030a007c00f002a09dc41e40318062013c534806f173500c6027803100ce01ac4ef89a300df030c0798c2680d71da4a488345059a214402787f714ce54040614067895a00c2032c06501c100c601880c3000a0cec0338c2700e9019e032804f00b9019607c80650062030c00281cf10a21fdc3f6406581560b3437684ad0186015c5c9406181860fa406485e701ca02cc012405b8b8a0ae40304057871a2e72017c127000e011c054802e80a7014c06240498e920522015c6730185005e1c680c28023006c134400b89ce1db4005807d002e0044082871d0e0619d40328f7a802300ac03e80171eda0044005806b0bf200042ac876d17ee1b2c0a08ccf0002153c2ac855d012e028c0c683b309e500ae008807d001601ac2fc80010a9e16342ac876d0aba1cfc3a3806717ee1ecc3a288d70146333a00bc01100d6002c2fc854f0ab21db46158bf7002e1d1c35e8d1b107d005e2a7855900d6002c2fc801118562fdc03e80010b1a1db400b85f90e423e5c36c82db03be0efc20e847d117d00460358001001601f42fc8011233a4ca2008c011001601ac000807d0ab200ac1a8825d069630ac2eb855d1e763dec33b821b182603640a58bc8805717e408686bd002f46743c9805b199d004603e85591eda069c457810509bd002e2ac800b079a1564005855d002e01bc000801100920254035801b0221005e0358001001600440248017199e0acca918126802f15641e640118016005c7b680690ab2157400882cd2889005e03485590aba1c2403b806f0bb200940d3802b078e427c9238f40801715642ae800b00d2015c00b80658aba15640328b5700ee3db41c580ea80cb15742ac801100d612ec2a7807d1eda03ac03980d106760d144f740578016156438e8069021d002e046855d0ab2015c000800b00ca00041044057811a015c03584bb0a9e))) (q (ReplayFast.packedGroup 5 0x3e02a800780060fa400d8007001e30ac12f809900060004016845c801f000c093800f0186006c00280111272275cac582f7051100460018001005a006c134809904be23dc00f400f800e000c00d800507e60264047871d1a9e0b02003c00307d2003c00180c3000e0fa4001812700360014008893913ae00dc14440118036000c093800509e253e4ae68f8c800f000c1f48007001f098c016801b0006049c2788005001a00a2003c00307d2001c001812700360014134825f09e235a49c6804325290036005802e800f0014003839d073604aa003c259000600143ef85e90912016c4f2818f000b03240018127000a098c003800307d1001e00380050162006c016809900061172002c025001e001412c8215001a03fc001800101061a6c00e8341010a4c8a007c0050bc6003414c82a304b2085407f876f0d3632543e5804b26450036002801b04b203fc001869b21e63aec0308032800b000c1f4800500060854086801b00220a2c34d822f29f24414367827d193a0162002c011000600144c28d6907d2001e00d9104800b000c1f480050736006c008800305164a54480400580060fa4045821505460a6400d80110516001458b83a6800b000c34d82d9046208bc01089331982086418b83d3103a22941e140038006001400c812e800b000c13180c88007003c00280030d9a01a40038835002200348f6803f252230a408b84830479001e007800500061b34006801123da00fc0bb801b043a10bc2e98149002e2f0c0a1827b000d000e00280c300a60014080800f0192001402a800d02ee006c163825f00061dbc2ad94bf09761fe479740038006071c00f4005805a0014006800f003610cc00891ed019210bc01181770006071c21e80b4800b003400780050192006c00a86c1020a1abc34482c704be3a6c6c14015801e032412a8005018600d414c810d004d00160068005003610ca002c00f001a05dc00d802d085e00c40828005010622041f28083002a042402f4005801e00c408286bb0d82006c064802d068e12441928005018e003421780c302ee00ac00f83a7019a071c8b287c68063003c006801b005a05dc217801f1432071c08993890345003600680c300a6145c006c00f001a1b340618669292e01a41e280c900621a2434a8d8311321d5407d80d7018a20ac0574031801e034c006c00d2399009e06280b519d60382006c51502ee030c00d802d0062003c0868083004e00342aa8050801b017c7bd896b146202d4098800c804f003ca2c8177003600b40188083279a032411f8417004e3d1c2ad85551a3a03d2013c00f021a030c0bb83fd00be3dec01381310205) (q (ReplayFast.packedGroup 2 0x60028003001e006c061801500c224e44d480ed0002049c4eb82eb051100060028003002a17a44d487df001e00040418007007e016c2e89116801f004400380050006006c061800f024e005403087df1352275c3a6804305de4d1c44640158006006c01c8011800a003c0018127003624e41f4802909e1) (ReplayFast.packedGroup 1 0xd50192001c030800100160014001801b12720022003c003024e0004005804f000e000c006811b0025003600080070006013401691630019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37645 : (runProg 6 (evenMask 217) (s37645,get4 s37645 0) p37645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h110 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7581,(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4989 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1821,(R Z5651 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3860,Z7732,(R Z188 u76 76)⟩,⟨(R (R Z1072 u81 81) u87 87),Z5128,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2015,Z5853,Z2015,Z2015⟩,⟨Z3003,Z6747,Z3003,Z3003⟩⟩,⟨⟨Z397,Z4720,Z397,Z397⟩,⟨(R Z1312 u18 18),(R Z5310 u120 120),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨Z3208,Z6972,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),Z4881,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,(R Z5486 u87 87),Z1506,Z1506⟩,⟨(R (R Z2475 u44 44) u46 46),Z6408,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3328,Z7127,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3688,Z7641,(R (R u65 Z34 65) u81 81)⟩,⟨Z917,(R Z5034 u76 76),Z917,Z917⟩,⟨Z1854,Z5763,Z1854,Z1854⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6628,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3993 u90 90),(R (R Z7761 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1112,(R Z5169 u120 120),Z1112,Z1112⟩,⟨Z2039,Z5883,Z2039,Z2039⟩,⟨(R u127 Z3061 127),Z6829,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5337 u90 90) u120 120),Z1392,Z1392⟩,⟨(R Z2211 u44 44),Z6126,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3225,Z6998,Z3225,Z3225⟩⟩,⟨⟨(R Z695 u46 46),(R Z4905 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1546,(R Z5511 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6458,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R (R Z7158 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7666,(R u65 Z70 65)⟩,⟨(R u24 Z975 24),(R Z5059 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1897,Z5782,Z1897,Z1897⟩,⟨(R u24 Z2872 24),(R (R Z6680 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z290,(R Z4256 u87 87),(R (R Z7803 u44 44) u108 108),Z290⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5196,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2074,Z5990,Z2074,Z2074⟩,⟨Z3110,Z6856,Z3110,Z3110⟩⟩,⟨⟨Z484,Z4797,Z484,Z484⟩,⟨(R u32 Z1411 32),(R Z5412 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u110 Z2329 110),Z6163,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3254 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R Z4933 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5560 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,Z7351,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7694,(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),(R Z5092 u87 87),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u38 Z1936 38),(R Z5829 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2955 113),Z6719,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4580 u120 120),(R (R Z7846 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5245,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2110,Z6030,Z2110,Z2110⟩,⟨(R u127 Z3162 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4820 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R (R Z5440 u87 87) u120 120),Z1479,Z1479⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6308,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨(R u63 Z3270 63),Z7100,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4964 u76 76) u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5595 u120 120),Z1791,Z1791⟩,⟨Z2681,Z6539,Z2681,Z2681⟩,⟨Z3579,Z7432,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R (R Z7600 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R Z5001 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6594,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3866,Z7740,(R Z193 u76 76)⟩,⟨(R u24 Z1078 24),Z5136,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2025,(R Z5857 u120 120),Z2025,Z2025⟩,⟨(R (R Z3016 u90 90) u114 114),Z6782,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4733 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1362 u31 31),(R Z5315 u87 87),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u110 Z2167 110),(R (R Z6084 u44 44) u108 108),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3212,Z6979,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z656 79),Z4888,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1511 32),(R (R Z5491 u87 87) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2479 u44 44),Z6420,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3355,(R (R Z7132 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z7645,(R u1 Z39 1)⟩,⟨Z939,(R Z5040 u76 76),Z939,Z939⟩,⟨Z1863,Z5768,Z1863,Z1863⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R Z6636 u44 44) u108 108),(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z244,Z4044,Z7768,Z244⟩,⟨(R Z1126 u88 88),Z5176,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u38 Z2043 38),Z5956,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4768,Z455,Z455⟩,⟨Z1397,Z5353,Z1397,Z1397⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨(R u63 Z3237 63),Z7006,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R Z4909 u76 76),Z703,Z703⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5519 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z6475 u44 44) u108 108),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3454,(R (R Z7166 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,Z7671,(R u1 Z91 1)⟩,⟨Z979,(R Z5070 u120 120),Z979,Z979⟩,⟨Z1917,(R Z5786 u120 120),Z1917,Z1917⟩,⟨Z2880,(R (R Z6686 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4316 u87 87) u90 90),Z7817,(R Z297 u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5210 u87 87),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5995,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3119,Z6866,Z3119,Z3119⟩⟩,⟨⟨(R Z507 u76 76),(R Z4803 u87 87),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5419 u87 87) u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2340,Z6244,Z2340,Z2340⟩,⟨(R u127 Z3258 127),Z7036,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4937 u76 76) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R Z5566 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2624 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7365 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7705,Z159⟩,⟨(R Z1021 u88 88),(R Z5100 u87 87),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5833,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2965,Z6724,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z359 24),Z4652,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1287 u81 81),Z5271,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2116,Z6050,Z2116,Z2116⟩,⟨(R u127 Z3166 127),Z6921,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z573,(R Z4835 u120 120),Z573,Z573⟩,⟨Z1492,(R Z5453 u87 87),Z1492,Z1492⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6314,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7111,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4971 u76 76) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,Z5616,Z1799,Z1799⟩,⟨(R (R Z2694 u114 114) u120 120),Z6546,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7625 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,(R Z5690 u120 120),Z1837,Z1837⟩,⟨(R u38 Z2756 38),(R (R Z6610 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,Z7747,(R u1 Z206 1)⟩,⟨Z1086,Z5152,Z1086,Z1086⟩,⟨Z2030,(R Z5861 u120 120),Z2030,Z2030⟩,⟨(R u63 Z3025 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4741 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R Z5321 u87 87),Z1370,Z1370⟩,⟨Z2171,Z6095,Z2171,Z2171⟩,⟨Z3216,Z6984,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1515 32),(R (R Z5496 u87 87) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2505 u108 108),(R (R Z6432 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7650,(R u65 Z62 65)⟩,⟨Z952,(R (R Z5048 u76 76) u120 120),Z952,Z952⟩,⟨(R Z1869 u108 108),Z5772,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z6655 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4112 u76 76) u120 120),Z7781,(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5184 u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2047,Z5970,Z2047,Z2047⟩,⟨(R Z3094 u44 44),Z6842,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z471,(R Z4784 u87 87),Z471,Z471⟩,⟨(R u32 Z1401 32),(R Z5379 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2238 u108 108),Z6146,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3242 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,(R Z4917 u76 76),Z708,Z708⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5528 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6487,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R (R Z7327 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R (R Z7679 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z989 24),Z5078,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1922 u102 102),Z5818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6703,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4384 u90 90),(R (R Z7826 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1235,(R Z5218 u87 87),Z1235,Z1235⟩,⟨Z2084,(R (R Z6010 u44 44) u108 108),Z2084,Z2084⟩,⟨(R Z3123 u108 108),(R (R Z6875 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4809 u87 87),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5426 u87 87) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2378 110),Z6271,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3262 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4949 u76 76) u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5572 u90 90),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2635 113),Z6527,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7389 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z167,Z3829,(R (R Z7713 u44 44) u108 108),Z167⟩,⟨Z1045,(R Z5105 u90 90),Z1045,Z1045⟩,⟨Z2001,Z5839,Z2001,Z2001⟩,⟨Z2981,Z6736,Z2981,Z2981⟩⟩,⟨⟨(R u24 Z372 24),Z4680,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1294,(R Z5289 u120 120),Z1294,Z1294⟩,⟨Z2130,Z6058,Z2130,Z2130⟩,⟨Z3184,Z6934,Z3184,Z3184⟩⟩,⟨⟨(R Z588 u44 44),Z4863,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1497,(R Z5469 u87 87),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6330 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7116,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z758,(R (R Z4975 u76 76) u90 90),Z758,Z758⟩,⟨Z1809,Z5634,Z1809,Z1809⟩,⟨Z2700,(R (R Z6552 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3615,(R (R Z7480 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7635,(R u65 Z27 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R Z5030 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1847,Z5704,Z1847,Z1847⟩,⟨(R u38 Z2770 38),Z6622,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,Z7753,(R u65 Z225 65)⟩,⟨(R u82 Z1107 82),Z5156,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u38 Z2034 38),(R Z5866 u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3050 127),Z6820,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4748 u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z5325 u87 87),Z1382,Z1382⟩,⟨(R u110 Z2181 110),Z6110,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u110 Z3220 110),Z6990,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z688,(R Z4898 u120 120),Z688,Z688⟩,⟨Z1520,(R Z5504 u87 87),Z1520,Z1520⟩,⟨(R u49 Z2517 49),Z6450,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,(R (R Z7153 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7657,(R u65 Z66 65)⟩,⟨(R (R Z966 u81 81) u87 87),(R (R Z5054 u76 76) u120 120),(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R u38 Z1874 38),(R Z5776 u120 120),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6670,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z281,(R Z4180 u120 120),Z7795,Z281⟩,⟨(R u24 Z1189 24),(R Z5191 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2055,Z5982,Z2055,Z2055⟩,⟨Z3099,Z6847,Z3099,Z3099⟩⟩,⟨⟨Z476,Z4792,Z476,Z476⟩,⟨(R u32 Z1406 32),Z5399,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2319 u46 46),(R (R Z6152 u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3250 127),Z7019,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R (R Z4922 u76 76) u87 87),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5547 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6494,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7340,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7687,(R u65 Z126 65)⟩,⟨(R u82 Z1000 82),Z5087,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z1928 38),Z5824,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),Z6712,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4460 u120 120),(R (R Z7834 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1273,(R Z5225 u90 90),Z1273,Z1273⟩,⟨Z2105,Z6019,Z2105,Z2105⟩,⟨(R u127 Z3151 127),Z6886,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4813 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1469 u31 31),(R (R Z5430 u87 87) u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u110 Z2386 110),Z6292,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u63 Z3266 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4956 u76 76) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,(R (R Z5581 u90 90) u120 120),Z1786,Z1786⟩,⟨Z2664,Z6534,Z2664,Z2664⟩,⟨Z3566,Z7423,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z3848,(R (R Z7724 u44 44) u108 108),Z179⟩,⟨Z1058,(R (R Z5112 u90 90) u120 120),Z1058,Z1058⟩,⟨Z2007,(R Z5844 u120 120),Z2007,Z2007⟩,⟨Z2990,Z6742,Z2990,Z2990⟩⟩,⟨⟨Z386,(R Z4700 u120 120),Z386,Z386⟩,⟨Z1301,(R Z5300 u120 120),Z1301,Z1301⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R Z3200 u46 46),(R (R Z6941 u44 44) u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z618,Z4876,Z618,Z618⟩,⟨(R u32 Z1502 32),(R Z5481 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6342,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7121,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4984 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,(R Z5640 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7568,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R Z7583 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4992 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3861,Z7734,(R Z189 u76 76)⟩,⟨(R Z1074 u81 81),Z5131,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2016,(R Z5854 u120 120),Z2016,Z2016⟩,⟨(R Z3012 u114 114),Z6767,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4724 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1314 u18 18),(R Z5311 u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨(R u110 Z3209 110),Z6974,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4882,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,(R Z5487 u87 87),Z1507,Z1507⟩,⟨(R (R Z2476 u44 44) u46 46),Z6410,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7642,Z35⟩,⟨Z922,(R Z5036 u76 76),Z922,Z922⟩,⟨Z1856,Z5764,Z1856,Z1856⟩,⟨(R (R Z2801 u114 114) u120 120),Z6631,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3997,(R (R Z7762 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u82 Z1119 82),Z5172,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2040,Z5907,Z2040,Z2040⟩,⟨(R u127 Z3062 127),Z6832,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4761,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5339 u90 90),Z1393,Z1393⟩,⟨(R Z2212 u44 44),Z6128,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3232 63),Z6999,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4906 u76 76) u87 87),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5514 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6466,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,Z7160,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3756,Z7667,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z976 24),Z5061,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1911,(R Z5783 u120 120),Z1911,Z1911⟩,⟨(R u24 Z2874 24),(R (R Z6682 u44 44) u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z294,(R Z4301 u120 120),(R (R Z7809 u44 44) u108 108),Z294⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5205 u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2077 u102 102) u120 120),Z5991,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3112,(R (R Z6858 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z492,(R (R Z4799 u87 87) u90 90),Z492,Z492⟩,⟨(R u32 Z1412 32),(R Z5415 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u110 Z2330 110),Z6164,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3255 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4934 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5561 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6510,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7356,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7695,Z139⟩,⟨(R u82 Z1011 82),(R Z5095 u87 87),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z1937 38),Z5830,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2956 113),Z6720,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4636,(R (R Z7847 u44 44) u108 108),(R Z349 u87 87)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5254,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2112,Z6031,Z2112,Z2112⟩,⟨(R u127 Z3163 127),Z6898,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4821 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5444 u87 87),Z1480,Z1480⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6310,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7102 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4965 u76 76) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z5612,Z1796,Z1796⟩,⟨Z2682,Z6540,Z2682,Z2682⟩,⟨Z3589,Z7434,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R (R Z7613 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R Z5013 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R u113 Z2745 113),Z6598,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3868,Z7741,Z194⟩,⟨(R u24 Z1079 24),Z5137,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2027,Z5858,Z2027,Z2027⟩,⟨(R (R Z3017 u90 90) u114 114),(R (R Z6788 u44 44) u108 108),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4736 u76 76) u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1364 u31 31),(R Z5317 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u110 Z2168 110),Z6090,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u110 Z3213 110),Z6980,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4889,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1512 32),(R Z5492 u87 87),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u110 Z2494 110),Z6428,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3357,Z7134,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7646,(R u1 Z40 1)⟩,⟨Z940,(R Z5042 u76 76),Z940,Z940⟩,⟨(R Z1865 u108 108),Z5769,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2806,Z6647,Z2806,Z2806⟩⟩,⟨⟨Z247,Z4048,(R (R Z7771 u44 44) u108 108),Z247⟩,⟨(R u24 Z1130 24),Z5178,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2044 38),Z5958,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3086,Z6839,Z3086,Z3086⟩⟩,⟨⟨Z459,(R Z4769 u87 87),Z459,Z459⟩,⟨Z1398,(R Z5360 u120 120),Z1398,Z1398⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨(R u63 Z3238 63),Z7007,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4911 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5520 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6476 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7170,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7672,(R u1 Z92 1)⟩,⟨Z980,(R Z5073 u87 87),Z980,Z980⟩,⟨(R Z1918 u102 102),(R Z5787 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R (R Z6687 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z298 u102 102),(R Z4332 u87 87),(R (R Z7818 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5212 u87 87),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2081 u120 120),Z6000,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3120 u108 108),Z6867,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4806 u87 87),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5421 u87 87) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z7057,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4938 u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1753,(R Z5567 u90 90),Z1753,Z1753⟩,⟨(R u113 Z2632 113),(R (R Z6516 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7372 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3820,(R (R Z7707 u44 44) u108 108),Z164⟩,⟨Z1023,(R Z5101 u87 87),Z1023,Z1023⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨Z2968,(R (R Z6726 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u24 Z365 24),(R Z4664 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1289,Z5273,Z1289,Z1289⟩,⟨Z2121,Z6052,Z2121,Z2121⟩,⟨Z3175,Z6923,Z3175,Z3175⟩⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨Z1494,(R Z5466 u87 87),Z1494,Z1494⟩,⟨(R u110 (R Z2400 u102 102) 110),Z6318,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4972 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,Z5627,Z1800,Z1800⟩,⟨(R (R Z2695 u114 114) u120 120),Z6547,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3596,(R (R Z7448 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R (R Z7626 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5018 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1839 u44 44),Z5691,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u38 Z2765 38),(R (R Z6611 u44 44) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3878,(R (R Z7749 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u24 Z1090 24),Z5153,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2031 38),Z5862,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3037 63),Z6817,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4744 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,(R Z5322 u87 87),Z1371,Z1371⟩,⟨Z2172,Z6098,Z2172,Z2172⟩,⟨(R u110 Z3217 110),Z6985,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z669,Z4893,Z669,Z669⟩,⟨(R u32 Z1516 32),(R Z5499 u87 87),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2509 49),Z6438,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7651,(R u65 Z63 65)⟩,⟨Z953,(R Z5049 u76 76),Z953,Z953⟩,⟨(R Z1870 u108 108),Z5773,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2829,(R (R Z6656 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z268,(R Z4116 u76 76),(R (R Z7788 u44 44) u108 108),Z268⟩,⟨(R u24 Z1185 24),(R Z5187 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2048,Z5972,Z2048,Z2048⟩,⟨(R Z3095 u44 44),(R (R Z6843 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z472,(R Z4785 u90 90),Z472,Z472⟩,⟨Z1402,Z5381,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6147,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7014,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z709,(R (R Z4918 u76 76) u120 120),Z709,Z709⟩,⟨Z1659,(R (R Z5529 u90 90) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6488,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7332,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R (R Z7680 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z990,Z5081,Z990,Z990⟩,⟨Z1923,Z5819,Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6706,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4400 u90 90),Z7830,(R u15 Z315 15)⟩,⟨Z1236,(R (R Z5219 u87 87) u120 120),Z1236,Z1236⟩,⟨Z2086,(R (R Z6011 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u63 Z3127 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R (R Z4810 u87 87) u120 120),Z512,Z512⟩,⟨Z1447,(R (R Z5427 u87 87) u90 90),Z1447,Z1447⟩,⟨(R u110 Z2380 110),(R (R Z6274 u44 44) u108 108),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3263 127),Z7066,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4950 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5573 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2636 113),Z6528,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R (R Z7390 u44 44) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z173,Z3830,Z7715,Z173⟩,⟨Z1046,(R Z5108 u90 90),Z1046,Z1046⟩,⟨Z2002,(R Z5840 u120 120),Z2002,Z2002⟩,⟨Z2984,Z6737,Z2984,Z2984⟩⟩,⟨⟨Z375,(R Z4684 u120 120),Z375,Z375⟩,⟨Z1295,(R Z5295 u120 120),Z1295,Z1295⟩,⟨Z2131,Z6060,Z2131,Z2131⟩,⟨Z3188,Z6935,Z3188,Z3188⟩⟩,⟨⟨(R Z589 u44 44),Z4864,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1499,(R (R Z5470 u87 87) u120 120),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6331 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z7117,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1812,(R Z5635 u120 120),Z1812,Z1812⟩,⟨(R u49 Z2701 49),Z6558,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3616,(R (R Z7481 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,Z7636,(R u65 Z28 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z5031 u76 76),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1848,(R Z5705 u120 120),Z1848,Z1848⟩,⟨(R u38 Z2773 38),Z6623,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R (R Z7754 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u82 Z1108 82),Z5166,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2035,(R Z5869 u120 120),Z2035,Z2035⟩,⟨(R u127 Z3051 127),Z6822,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4749 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5326 u87 87),Z1388,Z1388⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨Z3221,Z6993,Z3221,Z3221⟩⟩,⟨⟨Z692,Z4899,Z692,Z692⟩,⟨Z1534,(R (R Z5506 u87 87) u120 120),Z1534,Z1534⟩,⟨(R u49 Z2524 49),Z6451,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7155,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3735,Z7660,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z967 u81 81),(R (R Z5055 u76 76) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1875 38),Z5779,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2860,Z6672,Z2860,Z2860⟩⟩,⟨⟨Z284,Z4184,Z7796,Z284⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5192,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2061,Z5984,Z2061,Z2061⟩,⟨Z3101,Z6849,Z3101,Z3101⟩⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨(R u32 Z1407 32),(R Z5400 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 Z2326 110),Z6158,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3251 127),Z7020,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4923 u76 76) u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5548 u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6496,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7343,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7689,(R u65 Z127 65)⟩,⟨Z1004,(R (R Z5088 u87 87) u90 90),Z1004,Z1004⟩,⟨(R u38 Z1930 38),Z5826,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4504 u120 120),(R (R Z7835 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1274,(R Z5231 u90 90),Z1274,Z1274⟩,⟨Z2107,Z6022,Z2107,Z2107⟩,⟨(R u127 Z3152 127),Z6890,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4816 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),(R Z5431 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u110 Z2387 110),Z6302,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u63 Z3267 63),Z7080,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4959 u76 76) u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,(R Z5583 u90 90),Z1787,Z1787⟩,⟨Z2669,Z6535,Z2669,Z2669⟩,⟨Z3572,Z7427,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z180,Z3854,(R (R Z7725 u44 44) u108 108),Z180⟩,⟨Z1059,(R Z5114 u90 90),Z1059,Z1059⟩,⟨Z2009,(R Z5847 u120 120),Z2009,Z2009⟩,⟨Z2992,(R (R Z6743 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z390,Z4704,Z390,Z390⟩,⟨Z1304,Z5303,Z1304,Z1304⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R Z3201 u46 46),Z6943,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z621 15),Z4878,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1503 32),(R Z5483 u87 87),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R Z7123 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R Z4986 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5643,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,Z7571,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7587,(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4995 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1824,Z5668,Z1824,Z1824⟩,⟨(R u113 Z2739 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3863,(R (R Z7736 u44 44) u108 108),(R Z191 u76 76)⟩,⟨(R (R Z1075 u81 81) u87 87),Z5134,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨(R (R Z3013 u90 90) u114 114),Z6768,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z401,(R Z4728 u120 120),Z401,Z401⟩,⟨Z1341,(R (R Z5313 u87 87) u90 90),Z1341,Z1341⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6082 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3210,Z6975,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),Z4883,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,(R Z5489 u87 87),Z1508,Z1508⟩,⟨(R (R Z2477 u44 44) u46 46),Z6412,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,Z7643,(R u1 Z36 1)⟩,⟨Z935,(R Z5038 u76 76),Z935,Z935⟩,⟨Z1857,(R Z5765 u120 120),Z1857,Z1857⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z6634 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z4024,Z7766,(R u65 Z238 65)⟩,⟨(R u82 Z1120 82),Z5174,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u38 Z2041 38),Z5911,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3063 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4765 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z5349 u120 120),Z1394,Z1394⟩,⟨(R Z2214 u44 44),Z6130,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3233 63),Z7000,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4907 u76 76) u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5517 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6472,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R (R Z7164 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7668 u44 44) u108 108),Z88⟩,⟨(R u24 Z977 24),Z5063,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1912,Z5784,Z1912,Z1912⟩,⟨(R u24 Z2875 24),(R (R Z6683 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4303 u120 120),(R (R Z7810 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5208 u87 87) u90 90),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2078 u102 102),Z5992,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3115,Z6861,Z3115,Z3115⟩⟩,⟨⟨Z503,(R Z4800 u87 87),Z503,Z503⟩,⟨(R u32 Z1413 32),(R Z5416 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4935 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R Z5562 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6512,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,(R (R Z7357 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R (R Z7700 u44 44) u108 108),Z141⟩,⟨(R u82 Z1012 82),(R Z5098 u87 87),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u38 Z1940 38),Z5831,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),Z6721,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z4640 u120 120),(R (R Z7848 u44 44) u108 108),Z353⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5255 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2113,Z6032,Z2113,Z2113⟩,⟨(R u127 Z3164 127),Z6899,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4822 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1483,(R Z5447 u87 87),Z1483,Z1483⟩,⟨(R u110 Z2397 110),Z6311,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 Z3272 63),Z7107,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4966 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5613,Z1797,Z1797⟩,⟨Z2683,Z6542,Z2683,Z2683⟩,⟨Z3591,(R (R Z7439 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7617,(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5014 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1831,Z5683,Z1831,Z1831⟩,⟨Z2750,Z6604,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R (R Z7743 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),Z5149,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2028,Z5859,Z2028,Z2028⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4737 u76 76) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1366 u31 31),(R Z5319 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u110 Z2169 110),Z6091,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3214,Z6982,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),Z4890,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1513 32),(R Z5493 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u110 Z2495 110),(R (R Z6430 u44 44) u108 108),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7647 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z941,(R Z5043 u76 76),Z941,Z941⟩,⟨(R Z1866 u108 108),Z5770,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2814 63),Z6648,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4068 u76 76) u90 90),(R (R Z7777 u44 44) u108 108),(R u38 Z262 38)⟩,⟨(R u24 Z1135 24),Z5179,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u38 Z2045 38),Z5959,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3092 u44 44),Z6840,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z462,(R Z4770 u90 90),Z462,Z462⟩,⟨(R u32 Z1399 32),Z5375,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2236 u108 108),Z6139,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3239 63),Z7008,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4914 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5522 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6482,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7171,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R (R Z7673 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u24 Z987 24),(R Z5074 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1919 u102 102),Z5788,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R (R Z6688 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4360 u87 87) u120 120),(R (R Z7824 u44 44) u108 108),(R Z299 u102 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5215 u87 87),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6007,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3121 u108 108),(R (R Z6869 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4807 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5423 u87 87) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 Z2375 110),Z6252,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3260 127),Z7058,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4939 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5568 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2633 113),Z6522,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,(R (R Z7378 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3823,Z7710,Z165⟩,⟨Z1038,(R Z5102 u90 90),Z1038,Z1038⟩,⟨Z1978,(R Z5835 u120 120),Z1978,Z1978⟩,⟨Z2977,Z6728,Z2977,Z2977⟩⟩,⟨⟨Z366,Z4668,Z366,Z366⟩,⟨Z1291,(R Z5274 u120 120),Z1291,Z1291⟩,⟨Z2122,Z6054,Z2122,Z2122⟩,⟨Z3177,(R (R Z6927 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z586,Z4839,Z586,Z586⟩,⟨Z1495,(R Z5467 u87 87),Z1495,Z1495⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4973 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,Z5628,Z1801,Z1801⟩,⟨(R (R Z2696 u114 114) u120 120),Z6548,(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩,⟨Z3613,(R (R Z7456 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7633,(R u65 Z24 65)⟩,⟨(R u82 Z902 82),(R Z5019 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1840 u44 44),Z5694,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u38 Z2767 38),(R (R Z6612 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z7751,(R u1 Z213 1)⟩,⟨(R u24 Z1091 24),(R Z5154 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2032 38),(R Z5863 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3045 127),Z6818,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4745 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,(R Z5323 u87 87),Z1377,Z1377⟩,⟨(R u110 Z2179 110),Z6100,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3218,(R (R Z6987 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z671,Z4894,Z671,Z671⟩,⟨Z1517,(R (R Z5500 u87 87) u120 120),Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z6444,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R (R Z7147 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3718,Z7653,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z5051 u76 76) u120 120),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z4152,(R (R Z7789 u44 44) u108 108),Z275⟩,⟨(R u24 Z1186 24),Z5189,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨(R Z3096 u44 44),Z6845,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z474,Z4787,Z474,Z474⟩,⟨Z1404,Z5393,Z1404,Z1404⟩,⟨Z2241,(R (R Z6150 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z7015,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4919 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6490,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7336,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R (R Z7681 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u82 Z998 82),Z5084,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z1925 38),(R Z5820 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2940 113),Z6710,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4412 u90 90) u120 120),Z7831,(R u15 Z318 15)⟩,⟨Z1259,(R Z5220 u87 87),Z1259,Z1259⟩,⟨Z2087,(R (R Z6012 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u63 Z3128 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4811 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1452,Z1452⟩,⟨(R u110 Z2381 110),(R (R Z6275 u44 44) u108 108),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4952 u76 76) u87 87) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5574 u90 90) u120 120),Z1765,Z1765⟩,⟨Z2645,Z6530,Z2645,Z2645⟩,⟨Z3560,(R (R Z7391 u44 44) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z174,Z3842,Z7716,Z174⟩,⟨Z1048,(R Z5109 u90 90),Z1048,Z1048⟩,⟨Z2004,Z5842,Z2004,Z2004⟩,⟨Z2987,Z6738,Z2987,Z2987⟩⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨Z1298,Z5298,Z1298,Z1298⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩,⟨⟨(R Z590 u44 44),(R Z4865 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1500,(R Z5471 u87 87),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6332 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7118,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4977 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,Z5636,Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6559,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R Z7482 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R (R Z7638 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5032 u76 76),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1850,Z5707,Z1850,Z1850⟩,⟨Z2775,Z6624,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3885,Z7756,(R u65 Z227 65)⟩,⟨(R u82 Z1109 82),Z5167,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2036,(R Z5870 u120 120),Z2036,Z2036⟩,⟨(R u127 Z3056 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R Z5328 u90 90),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6122,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u110 Z3222 110),Z6994,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4901 u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1535,(R (R Z5507 u87 87) u120 120),Z1535,Z1535⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z7156,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R Z7662 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z969 u81 81) u87 87),Z5057,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u38 Z1880 38),(R Z5780 u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u24 Z2863 24),(R (R Z6678 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z285,(R Z4196 u87 87),(R (R Z7798 u44 44) u108 108),Z285⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5193 u87 87),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2063,Z5986,Z2063,Z2063⟩,⟨Z3106,(R (R Z6851 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z480,Z4795,Z480,Z480⟩,⟨Z1408,(R Z5405 u120 120),Z1408,Z1408⟩,⟨(R u110 Z2327 110),Z6159,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3252 127),Z7021,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4924 u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5550 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6498,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,Z7344,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7690,(R u65 Z128 65)⟩,⟨Z1005,(R Z5089 u87 87),Z1005,Z1005⟩,⟨(R u38 Z1931 38),Z5827,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),Z6715,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4508,(R (R Z7836 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1277,(R (R Z5232 u90 90) u120 120),Z1277,Z1277⟩,⟨Z2108,Z6026,Z2108,Z2108⟩,⟨(R u127 Z3153 127),Z6891,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4818 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),(R Z5433 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u110 Z2390 110),Z6304,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7095,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4962 u76 76) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R (R Z5584 u90 90) u120 120),Z1788,Z1788⟩,⟨Z2670,Z6536,Z2670,Z2670⟩,⟨Z3575,(R (R Z7429 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z183,Z3858,(R (R Z7726 u44 44) u108 108),Z183⟩,⟨(R (R Z1070 u81 81) u87 87),Z5117,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2010,(R Z5850 u120 120),Z2010,Z2010⟩,⟨Z2994,Z6745,Z2994,Z2994⟩⟩,⟨⟨Z392,(R Z4712 u120 120),Z392,Z392⟩,⟨Z1307,(R Z5304 u120 120),Z1307,Z1307⟩,⟨Z2144,Z6070,Z2144,Z2144⟩,⟨(R Z3202 u46 46),Z6944,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z622 15),Z4879,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1504 32),(R Z5484 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6348,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7125,Z3325,Z3325⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4987 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1818,(R Z5647 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z6566,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R (R Z7573 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R (R Z7592 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z4999 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,(R Z5669 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2743 113),Z6590,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3864,Z7738,(R Z192 u76 76)⟩,⟨Z1076,(R Z5135 u120 120),Z1076,Z1076⟩,⟨Z2024,Z5856,Z2024,Z2024⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z6774 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R Z402 u88 88),Z4732,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R Z5314 u87 87),Z1343,Z1343⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6083 u44 44) u108 108),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u110 Z3211 110),(R (R Z6977 u44 44) u108 108),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4886 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5490 u87 87),Z1510,Z1510⟩,⟨(R Z2478 u46 46),Z6414,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3353,Z7130,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,Z7644,(R u1 Z37 1)⟩,⟨Z938,(R (R Z5039 u76 76) u120 120),Z938,Z938⟩,⟨Z1860,Z5767,Z1860,Z1860⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z6635 u44 44) u108 108),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u120 120),Z7767,(R u65 Z239 65)⟩,⟨(R u82 Z1121 82),(R Z5175 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u38 Z2042 38),Z5954,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3068,Z6836,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4766,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1395 32),Z5350,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2229,Z6131,Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z4908 u76 76),Z702,Z702⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5518 u90 90) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7165 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7670,(R u1 Z89 1)⟩,⟨Z978,Z5069,Z978,Z978⟩,⟨Z1913,Z5785,Z1913,Z1913⟩,⟨(R u24 Z2878 24),(R (R Z6684 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4304 u120 120),(R (R Z7811 u44 44) u108 108),(R Z296 u102 102)⟩,⟨(R u24 Z1198 24),(R Z5209 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5994,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z3118 u108 108),(R (R Z6864 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4801 u87 87),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1429,(R (R Z5418 u87 87) u90 90),Z1429,Z1429⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7034,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4936 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1723 38),(R (R Z5563 u90 90) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2623 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z7361,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z7703,Z158⟩,⟨Z1016,(R (R Z5099 u87 87) u120 120),Z1016,Z1016⟩,⟨(R u38 Z1943 38),(R Z5832 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z6722,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z356 24),Z4644,Z7852,(R u24 Z356 24)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5269,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2115,Z6042,Z2115,Z2115⟩,⟨(R u127 Z3165 127),Z6917,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z568,(R (R Z4823 u90 90) u120 120),Z568,Z568⟩,⟨Z1490,(R (R Z5451 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6312,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7108,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4969 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R Z5614 u120 120),Z1798,Z1798⟩,⟨Z2693,Z6543,Z2693,Z2693⟩,⟨Z3593,Z7441,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7624 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5016 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z5689,Z1834,Z1834⟩,⟨Z2753,Z6607,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3875,Z7746,(R u1 Z201 1)⟩,⟨Z1085,Z5150,Z1085,Z1085⟩,⟨Z2029,(R Z5860 u120 120),Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6812,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4738 u76 76),Z406,Z406⟩,⟨Z1369,(R Z5320 u87 87),Z1369,Z1369⟩,⟨Z2170,Z6094,Z2170,Z2170⟩,⟨(R u110 Z3215 110),Z6983,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4891 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1514 32),(R Z5495 u87 87),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u110 Z2496 110),(R (R Z6431 u44 44) u108 108),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3372,(R (R Z7140 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7649,(R u1 Z44 1)⟩,⟨Z951,(R (R Z5044 u76 76) u120 120),Z951,Z951⟩,⟨(R Z1868 u108 108),(R Z5771 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z6654 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4100 u76 76),Z7779,(R u38 Z263 38)⟩,⟨Z1148,(R Z5180 u120 120),Z1148,Z1148⟩,⟨(R u38 Z2046 38),Z5960,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3093,Z6841,Z3093,Z3093⟩⟩,⟨⟨Z463,(R Z4781 u120 120),Z463,Z463⟩,⟨(R u32 Z1400 32),Z5378,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2237 u108 108),Z6140,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3241 63),Z7009,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4915 u76 76),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5526 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2544 49),Z6486,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,Z7296,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7677,(R u1 Z104 1)⟩,⟨(R u24 Z988 24),Z5076,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6702,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,(R Z4364 u87 87),(R (R Z7825 u44 44) u108 108),Z300⟩,⟨(R u24 Z1205 24),(R Z5216 u87 87),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R Z3122 u108 108),Z6873,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4808 u87 87),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5424 u87 87) u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u110 Z2377 110),Z6256,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3261 127),Z7062,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4945 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1760 u102 102),(R (R Z5569 u90 90) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2634 113),Z6526,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,Z7387,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z166,Z3828,Z7712,Z166⟩,⟨Z1044,(R Z5103 u90 90),Z1044,Z1044⟩,⟨Z1990,(R Z5836 u120 120),Z1990,Z1990⟩,⟨Z2978,Z6729,Z2978,Z2978⟩⟩,⟨⟨(R u24 Z369 24),Z4676,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1292,Z5288,Z1292,Z1292⟩,⟨Z2125,Z6056,Z2125,Z2125⟩,⟨Z3182,Z6930,Z3182,Z3182⟩⟩,⟨⟨(R Z587 u44 44),(R Z4846 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1496,(R Z5468 u87 87),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6327,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7115,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4974 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5629 u120 120),Z1808,Z1808⟩,⟨(R (R Z2699 u114 114) u120 120),(R (R Z6551 u44 44) u108 108),(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩,⟨Z3614,(R (R Z7469 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7634,(R u65 Z25 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5020 u76 76),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1845,(R Z5702 u120 120),Z1845,Z1845⟩,⟨(R u38 Z2769 38),Z6619,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z7752,(R u65 Z221 65)⟩,⟨(R u24 Z1092 24),Z5155,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2033 38),Z5864,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3049 127),Z6819,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4747 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5324 u87 87) u120 120),Z1381,Z1381⟩,⟨(R u110 Z2180 110),Z6108,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u110 Z3219 110),Z6989,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z676,(R Z4895 u120 120),Z676,Z676⟩,⟨Z1519,(R (R Z5503 u87 87) u120 120),Z1519,Z1519⟩,⟨(R u49 Z2513 49),Z6448,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3417,Z7150,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z7655 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z965 u81 81) u87 87),(R Z5052 u76 76),(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨(R u38 Z1873 38),Z5775,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),Z6667,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z276,Z4168,(R (R Z7790 u44 44) u108 108),Z276⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5190 u120 120),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2050,Z5980,Z2050,Z2050⟩,⟨(R Z3097 u44 44),Z6846,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z475,Z4791,Z475,Z475⟩,⟨(R u32 Z1405 32),(R Z5394 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2318 u46 46),(R (R Z6151 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4920 u76 76),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6492,Z2594,Z2594⟩,⟨Z3467,(R (R Z7338 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7685,(R u65 Z118 65)⟩,⟨(R u82 Z999 82),(R Z5085 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z1927 38),Z5823,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),Z6711,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4419 u90 90),Z7832,(R u15 Z320 15)⟩,⟨Z1260,(R Z5223 u90 90),Z1260,Z1260⟩,⟨Z2104,Z6018,Z2104,Z2104⟩,⟨(R u63 Z3140 63),Z6885,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4812 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R (R Z5429 u87 87) u90 90),Z1465,Z1465⟩,⟨(R u110 Z2384 110),(R (R Z6276 u44 44) u108 108),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3265 63),Z7071,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4953 u76 76) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R Z5577 u90 90),Z1770,Z1770⟩,⟨Z2647,Z6532,Z2647,Z2647⟩,⟨Z3561,(R (R Z7418 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z177,Z3847,Z7717,Z177⟩,⟨Z1057,(R Z5111 u90 90),Z1057,Z1057⟩,⟨Z2006,Z5843,Z2006,Z2006⟩,⟨Z2989,Z6739,Z2989,Z2989⟩⟩,⟨⟨Z383,Z4696,Z383,Z383⟩,⟨Z1300,Z5299,Z1300,Z1300⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R Z3198 u46 46),Z6937,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z591 u44 44),Z4866,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1501 32),(R Z5472 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z7120,Z3319,Z3319⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4981 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1814,Z5639,Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,Z7640,(R u65 Z32 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R Z5033 u76 76) u120 120),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1851,Z5761,Z1851,Z1851⟩,⟨Z2788,Z6626,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),(R Z3992 u87 87),(R (R Z7760 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1110,Z5168,Z1110,Z1110⟩,⟨Z2038,(R Z5872 u120 120),Z2038,Z2038⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4754 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z5333 u90 90),Z1390,Z1390⟩,⟨Z2189,Z6123,Z2189,Z2189⟩,⟨(R u110 Z3223 110),(R (R Z6996 u44 44) u108 108),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4902 u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1536,(R Z5508 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,Z7157,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3739,Z7665,(R u82 (R u65 Z69 65) 82)⟩,⟨Z970,(R Z5058 u87 87),Z970,Z970⟩,⟨Z1886,Z5781,Z1886,Z1886⟩,⟨Z2871,(R (R Z6679 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z287,(R Z4244 u120 120),Z7801,Z287⟩,⟨(R u24 Z1192 24),(R Z5194 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2065,Z5988,Z2065,Z2065⟩,⟨Z3108,Z6853,Z3108,Z3108⟩⟩,⟨⟨Z483,(R Z4796 u120 120),Z483,Z483⟩,⟨Z1410,(R Z5409 u120 120),Z1410,Z1410⟩,⟨(R u110 Z2328 110),Z6162,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3253 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4927 u76 76),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5559 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z6500,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R (R Z7348 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R (R Z7692 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1006,(R Z5090 u87 87),Z1006,Z1006⟩,⟨(R u38 Z1934 38),Z5828,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2953 113),Z6716,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4560,Z7841,(R u79 Z341 79)⟩,⟨Z1280,(R Z5244 u120 120),Z1280,Z1280⟩,⟨Z2109,Z6028,Z2109,Z2109⟩,⟨(R u127 Z3154 127),Z6893,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4819 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z5439 u87 87),Z1478,Z1478⟩,⟨(R u110 Z2393 110),Z6306,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3269 63),Z7096,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5585 u90 90) u120 120),Z1789,Z1789⟩,⟨Z2671,Z6538,Z2671,Z2671⟩,⟨Z3578,Z7431,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z186,Z3859,Z7730,Z186⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z5124 u120 120),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2013,(R Z5851 u120 120),Z2013,Z2013⟩,⟨Z2997,Z6746,Z2997,Z2997⟩⟩,⟨⟨Z394,Z4716,Z394,Z394⟩,⟨(R Z1310 u18 18),(R Z5307 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2145,Z6071,Z2145,Z2145⟩,⟨(R Z3203 u46 46),Z6971,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4880 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1505,(R (R Z5485 u87 87) u120 120),Z1505,Z1505⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3327,Z7126,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4988 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1819,(R Z5650 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,Z7577,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37645 ok37645)
