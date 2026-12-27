import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 13556596796) (lf 57349)) (node (lf 57727112241189) (lf 1135020364117164048) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 1080973869248512072) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824868412175078228012) (lf 666609714691473420) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1155085) (lf 3375473) (lf 101160975892536) (lf 1155085)) (node (lf 1071961176664260750) (lf 7895981175048344272936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 1004413777510744084) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 8117477196528920117260) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 1116999921246863400) (lf 1062960569982206020) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 7822257251347178405932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 13289119814) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266907) (lf 1098959680724205588) (lf 8255266907) (lf 8255266907))) (node (node (lf 221207) (lf 1135020368882270286) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 117661166649416) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 122608834625604) (lf 15638257831) (lf 15638257831)) (node (lf 1056833) (lf 97867675353126) (lf 1056833) (lf 1056833)))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 16375513156) (lf 873778601320824964)) (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 1117009263874179148) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 8117315066942334484492) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907278172292) (lf 3219847) (lf 9002956965054864048184) (lf 774704907278172292)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 122606552842276) (lf 47834326425623) (lf 47834326425623)) (node (lf 138555110105330) (lf 90169885884436) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12416376981) (lf 107214061273134) (lf 1099005860212703300) (lf 12416376981)) (node (lf 516143) (lf 1116987273641558060) (lf 516143) (lf 516143)) (node (lf 121510666338460) (lf 16376389748) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727329235005) (lf 115459727441956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 1135043458626453624) (lf 1564815) (lf 1564815)) (node (lf 14027399367) (lf 119860995244116) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487820872) (lf 1004413780866187334) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244301) (lf 91264028999718) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3440975) (lf 15570960488) (lf 4764917767)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 860268902083624972) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 828739301813977100) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 107214866432016) (lf 134148203774012) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 1080956277062467624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 14966636582) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 120956211920916) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 16107044899) (lf 1098989367538155594) (lf 12550627475)) (node (lf 1597507) (lf 7600896323561772761134) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1044940128856637490) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 990882084149493796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 864785690750451728) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 1116992771199696950) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080992019110232232) (lf 1098989372571549770) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473693) (lf 13960036394) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646761) (lf 3473761) (lf 134155988795496) (lf 1646761)) (node (lf 129753983303844) (lf 1134992876326453276) (lf 129753983303844) (lf 129753983303844)) (node (lf 46734814781461) (lf 122604942458892) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255348851) (lf 909804095509397516) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 120952453791804) (lf 14161207443)) (node (lf 136902151184553) (lf 109962706092076) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139083) (lf 122609506533418) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 990873288056537108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86322065875085) (lf 1116999922454822970) (lf 9003002015344788996178) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 116560715481146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1044940129259290680) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 114360215863332) (lf 2023663) (lf 2023663))) (node (node (lf 88859811120682653817520134) (lf 16912449552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153092) (lf 9150485886046581620800) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250187) (lf 1099000918718709842) (lf 16846250187) (lf 16846250187)) (node (lf 3457321) (lf 120958225186866) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 14764703804) (lf 155659)) (node (lf 101716168335525) (lf 1135024762163740688) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 9298086864632337252424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 6125057699778824273932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957921293) (lf 3539313) (lf 1098979471933341752) (lf 24740957921293)) (node (lf 63225878470707) (lf 783718699239850024) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184283858) (lf 1004423673115541524) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329300565) (lf 114358605250572) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838659591) (lf 11543273516) (lf 129756331606084) (lf 5838659591)) (node (lf 33539064438813) (lf 7822284272944942678060) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369933) (lf 1704127) (lf 8389369933) (lf 8389369933)) (node (lf 16980599003) (lf 936839992964333604) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 1080980471888609364) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 13825065036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 14966980676) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 108862791794726) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 127556637229126) (lf 4630618117)) (node (lf 96218878664843) (lf 100066027552796) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618214931) (lf 1117012562409111628) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194343) (lf 8117333081340843999244) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3506557) (lf 8707854095871248138296) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 864783492532666408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1004413778584485924) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7748371182666264117268) (lf 2023543) (lf 2023543))) (node (node (lf 1515669) (lf 1080971124630487086) (lf 945870284245319750) (lf 1515669)) (node (lf 1564847) (lf 9298113870836938735660) (lf 1564847) (lf 1564847)) (node (lf 138553297895580) (lf 105015306387506) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672121417788) (lf 129753378816036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 864776894657298448) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 990900782491205702) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440913) (lf 990883183661121574) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1368199) (lf 3424597) (lf 120960372670546) (lf 1368199)) (node (lf 33538124898317) (lf 7822284264148849655836) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929188018558074372242) (lf 14966423564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 8560117989505461846028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 149535729000460) (lf 116561319460880) (lf 1044943972181000252) (lf 149535729000460)) (node (lf 66524279136297) (lf 9150539916047970631720) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495457864) (lf 1004418176765280294) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150697582724241866934) (lf 828743701202665492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 16912449603) (lf 115462680281170) (lf 14698373275)) (node (lf 680003) (lf 1135002771931103278) (lf 680003) (lf 680003)) (node (lf 942187) (lf 105015708975160) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 90165859614756) (lf 1007727) (lf 1007727))) (node (node (lf 88255274378863047984037892) (lf 954857684640038928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 7822284280641524072506) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 14966980696) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 127554758180906) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 97862441009202) (lf 5033271307)) (node (lf 129753983254668) (lf 9298113862040845713436) (lf 129753983254668) (lf 129753983254668)) (node (lf 51133264076821) (lf 1098983321835044876) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255332435) (lf 990868890010025996) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 1062970465587003452) (lf 7748434236364146507923)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 990896932791222314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 891794095985967124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682645) (lf 113262784528460) (lf 1098999263142838360) (lf 121506840682645)) (node (lf 56630687899719) (lf 109964048269376) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 14965833788) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 9002956954059747770404) (lf 1958079) (lf 1958079))) (node (node (lf 100616656707719) (lf 1135009369000722448) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 981890277923455040) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 129755190755416) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 12348588088) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 13288128580) (lf 1204357)) (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178595529) (lf 9150548940839411433544) (lf 132505178595529) (lf 132505178595529)) (node (lf 131957302050988) (lf 738667309266403340) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 8117477220718175928376) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 109962437656616) (lf 133603213631667) (lf 133603213631667)) (node (lf 134155184283796) (lf 1099000914557960212) (lf 134155184283796) (lf 134155184283796)) (node (lf 13724918087124272316500) (lf 8707809035685718540300) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1499287) (lf 94563100622883) (lf 1098993765584617540) (lf 1499287)) (node (lf 68723839311917) (lf 7822320301741961707564) (lf 68723839311917) (lf 68723839311917)) (node (lf 51132995575837) (lf 1826904) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 8117333094534983532580) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 48933166964805) (lf 16107044940) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 14965997636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 120957419880486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3342663) (lf 13556711498) (lf 1155205)) (node (lf 129204227498123) (lf 10469605404) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020455122562727954) (lf 9150539936938691559502) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3441023) (lf 108856349327420) (lf 5301723143)) (node (lf 135802102669491) (lf 7822320299542938452008) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 105014367027236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798679) (lf 8560036929110215540756) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959660571) (lf 13087752250) (lf 114362766000202) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 102266258800686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657805401) (lf 114362028539954) (lf 8657805401) (lf 8657805401)) (node (lf 141304224719085) (lf 828752495953510436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270353) (lf 1134992876326060048) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 138553095848026) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 1099000917913403462) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391763) (lf 1044949473900167206) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 14764703832) (lf 11208417415)) (node (lf 59927477723173) (lf 7896107269240841109532) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076883) (lf 105012756185100) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303419314385) (lf 909804095509331980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570256915) (lf 136352529055760) (lf 111056580591676) (lf 5570256915)) (node (lf 1405189058262908968) (lf 9150666016837537234984) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398212635) (lf 1099000915765919782) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 114359141892116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537051025421) (lf 954870335600754742) (lf 1044956073788506204) (lf 33537051025421)) (node (lf 46734412161093) (lf 12214435894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1004413779926663224) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 1098968476817063972) (lf 2105591) (lf 2105591))) (node (node (lf 11544101029) (lf 12482723856) (lf 11544101029) (lf 11544101029)) (node (lf 42336231399437) (lf 1135009369000869946) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255266891) (lf 134154378797172) (lf 8255266891) (lf 8255266891)) (node (lf 3195173) (lf 114360618516522) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3342691) (lf 1062947375842787378) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 9298275991627431346204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 1004396185324437524) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 7453376395475658784780) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243039678521843730) (lf 878301994170105896) (lf 945864778902454340) (lf 1243039678521843730)) (node (lf 102816351084699) (lf 138550008840236) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 12819251250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 990906277163663380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 119859854393420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 122609103093820) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 1098968476817227812) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005338427527) (lf 963875879145439248) (lf 127005338427527) (lf 127005338427527)) (node (lf 1504262753983447054) (lf 8855392024062220468288) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727060930637) (lf 1044956072647655516) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 115461069619256) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 720964) (lf 1597575)) (node (lf 15637749925) (lf 7084324429206577840156) (lf 15637749925) (lf 15637749925)) (node (lf 16107839694) (lf 954876376337989708) (lf 16107839694) (lf 16107839694)) (node (lf 7584211051) (lf 8117306059743079727116) (lf 7584211051) (lf 7584211051))) (node (node (lf 774704907278172292) (lf 3424633) (lf 1044949475108126776) (lf 774704907278172292)) (node (lf 133053390700723) (lf 119858042454056) (lf 133053390700723) (lf 133053390700723)) (node (lf 48934106587159) (lf 14966620196) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641320661) (lf 8560280119092047478796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 954870334929666092) (lf 1044956066809086020) (lf 12282159239)) (node (lf 1564735) (lf 927836086473424940) (lf 1564735) (lf 1564735)) (node (lf 121510733455517) (lf 15571083368) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 11006410788) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 1117012567442522202) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123534404) (lf 117661569302606) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642313) (lf 129757338239044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 828753595465138214) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 134153975529546) (lf 11074117765)) (node (lf 1053944579064430763) (lf 131951865233436) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361361107) (lf 9298276022413756923988) (lf 133605361361107) (lf 133605361361107)) (node (lf 8855513644349823500462) (lf 120955675049996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 107213658325008) (lf 5906137148) (lf 11745222791)) (node (lf 135801968418967) (lf 9298059825442386935848) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 1062972118612672548) (lf 5973401685) (lf 5973401685)) (node (lf 16712130791) (lf 9932603412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 13826023502) (lf 8707809069770579001418) (lf 10537361555)) (node (lf 140750441922744) (lf 116559910174766) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585337443753328672) (lf 105015306551346) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 9445872513900345131228) (lf 8707691955289546227748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581217) (lf 900812289282998288) (lf 1581217) (lf 1581217)) (node (lf 99740291233316286277107722) (lf 7379562420672666271798) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789159081) (lf 122609103208522) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293461) (lf 8707908129171172032550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3318163) (lf 127558113624156) (lf 1646727)) (node (lf 130303739125925) (lf 954848888547278876) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132995625029) (lf 122609506287628) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837136) (lf 990868890009960460) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 13959364668) (lf 10403094675)) (node (lf 12416639145) (lf 9297942734051098345516) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388745191309338) (lf 105014769451050) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643749955258445950943288) (lf 1098959680723976212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 107214866579514) (lf 1044950569250914386) (lf 51131384569877)) (node (lf 46734143692805) (lf 138550679928886) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 1004418177973239864) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 8560181053094384680996) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 14227767312) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 7600959383852160712768) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 1004423677276291154) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 11945934898) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476885643) (lf 3178861) (lf 1098979471933276216) (lf 11476885643)) (node (lf 131403384971407) (lf 7084324435803647606824) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 105013293121556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315731) (lf 8707754992490189996044) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 954870334661230632) (lf 114362765885508) (lf 10537312403)) (node (lf 855786745484361882) (lf 819749695282135084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369947) (lf 1564732) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 9002956945263654748180) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 954876383787122766) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113812943986823) (lf 138551351017536) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 122610311200828) (lf 6912794663) (lf 6912794663)) (node (lf 1056889) (lf 9003056033251550101540) (lf 1056889) (lf 1056889))) (node (node (lf 1035927981128999046) (lf 1135017065582231568) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405666967751) (lf 927851479636213832) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 1099008064269221996) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 129754720993336) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3326265) (lf 1703996) (lf 90117)) (node (lf 57728185999399) (lf 963886874261880848) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 1117002666804346952) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623227781164) (lf 666609715228344332) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42332338626571) (lf 3457393) (lf 990893079265837112) (lf 42332338626571)) (node (lf 1071961176664227982) (lf 8043555127638289121320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 122609506353172) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867123) (lf 8707773006888699510796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 1135014319756378152) (lf 1098989367538040900) (lf 14295408773)) (node (lf 35738222026797) (lf 9297996777246626889772) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 14966898758) (lf 6241820749) (lf 6241820749)) (node (lf 8255135803) (lf 9003001981259928535060) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 963886874261880867) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 119860189937736) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 111063492804676) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 101166210285606) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3195205) (lf 13960265798) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9297933718055750565916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63227757764691) (lf 1135023662652096588) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449927727) (lf 93467883945996) (lf 7449927727) (lf 7449927727))) (node (node (lf 94568470126724) (lf 3375485) (lf 990893079266000952) (lf 94568470126724)) (node (lf 31339772796967) (lf 819747496258879528) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788950) (lf 105014366863396) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136355885498580) (lf 6789140490831622602772) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1515671) (lf 954870335063883822) (lf 1099008059235991620) (lf 1515671)) (node (lf 1581247) (lf 1135001672419475500) (lf 1581247) (lf 1581247)) (node (lf 1135028616763703452) (lf 1004403883919212594) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 11006574628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 756690501989793808) (lf 1826959) (lf 1826959)) (node (lf 15638012103) (lf 131955623329876) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487820840) (lf 122609506762822) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293453) (lf 114360349851686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 15839395948) (lf 4765048839)) (node (lf 33538124898341) (lf 7379562406379015110684) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361344659) (lf 1004392886252634124) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200706664) (lf 7453313345080875483148) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 149534722342924) (lf 109964249595920) (lf 909835981346619452) (lf 149534722342924)) (node (lf 1515577) (lf 1116985074618302504) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1004403883113906214) (lf 8120901717) (lf 8120901717)) (node (lf 16577781975) (lf 127553281785876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 16107044931) (lf 8707854105766852788298) (lf 14698111123)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1062972119552196658) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 1098968476816998436) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351717) (lf 900814488306286608) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 9150566945342316298294) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129196200) (lf 1099000918181838922) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490077) (lf 115460130095146) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109962438164612) (lf 3490145) (lf 134156257230956) (lf 109962438164612)) (node (lf 1062944631225090188) (lf 9150512887853136592924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158293) (lf 990896930777956364) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 114358605086732) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 127550328864828) (lf 12013756563)) (node (lf 16711688377) (lf 11543347244) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 945860936517435434) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 1044916484390289428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 9003056058540317540434) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 131953878499386) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1062972119954849848) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 990906278237405220) (lf 2023647) (lf 2023647))) (node (node (lf 100617059377319) (lf 864791188308672528) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052438445024641036) (lf 9298059838636526469184) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 122610311200856) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 127555295051826) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 15570108476) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1135026961187029008) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 7896161336625625464904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 90169349013516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143965709) (lf 3178869) (lf 891813887195267128) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 100066832859176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120960574963860) (lf 1062954525352886292) (lf 120960574963860) (lf 120960574963860)) (node (lf 112434676557187077582389332) (lf 990906276626792460) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 13087637548) (lf 115454627168324) (lf 5838921751)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241755165) (lf 14094426194) (lf 6241755165) (lf 6241755165)) (node (lf 16980598971) (lf 747687704002871332) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 1117009268907638868) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 14227767372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 115454224400447) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 13960003622) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 129755660517446) (lf 2483200005)) (node (lf 129204361732267) (lf 102265050841116) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 1135026961187029068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 101164465455116) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3539325) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 7822284270745919422504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 114362028425252) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147507) (lf 738671708655091732) (lf 8121147507) (lf 8121147507))) (node (node (lf 1515681) (lf 1116999921649516590) (lf 990906280519106630) (lf 1515681)) (node (lf 1581121) (lf 9150548925446248644652) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 122607492431922) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 134151425392676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346525) (lf 900805692213133328) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 131955757547606) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 891803990382641190) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1630343) (lf 3408215) (lf 127557442535506) (lf 1630343)) (node (lf 59927477723179) (lf 9150449837458353291292) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 860285394758287372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347177) (lf 8707691942095406694412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 117660831105040) (lf 1098987168514752572) (lf 1204243)) (node (lf 66524816023593) (lf 9298113868637915480104) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 122606687289382) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 81368424349716) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 120960238452824) (lf 8043618171440365453450)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 122607895085112) (lf 876579) (lf 876579)) (node (lf 974959) (lf 990882084149559332) (lf 974959) (lf 974959))) (node (node (lf 10773348921001831055364) (lf 11677319184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 120960239263836) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 129753781469226) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033517067) (lf 3195235) (lf 891810588660383794) (lf 5033517067)) (node (lf 1433647) (lf 8043744272225569259548) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1099000914021089292) (lf 64327403610181) (lf 64327403610181)) (node (lf 7718199347) (lf 1044912086343778316) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 11274616867) (lf 1098999263142838332) (lf 1220629)) (node (lf 33539064487979) (lf 119858310889516) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1004423674591936554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 8560181044298291658772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682637) (lf 116553870311459) (lf 1099008059235991640) (lf 121506840682637)) (node (lf 47833655336967) (lf 12885524544) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 108856349286460) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 990882084149723172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005875314855) (lf 900825483422728208) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 1116998268757835840) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 129757338239064) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 108863999754296) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 13556596804) (lf 1597573)) (node (lf 15637749927) (lf 756690504405811228) (lf 15637749927) (lf 15637749927)) (node (lf 131955422773448) (lf 9298122893429356281928) (lf 131955422773448) (lf 131955422773448)) (node (lf 138554371817644) (lf 7305649320498383061004) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 81000834017453136196747268) (lf 3342709) (lf 8560199078488010473528) (lf 81000834017453136196747268)) (node (lf 133602945163411) (lf 11274911784) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1004393987374891044) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 990868890010189836) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1761431) (lf 94563100811308) (lf 120952453791812) (lf 1761431)) (node (lf 68723839311901) (lf 7896107278036934131756) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 14765514844) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 97867541135396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 16643981388) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 122610311200836) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 127554489745446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3424585) (lf 120959835799626) (lf 1220741)) (node (lf 102816082649227) (lf 116558702215196) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 9150548947436481200212) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 111060070252556) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3506559) (lf 111055641018428) (lf 5301985295)) (node (lf 101717107859607) (lf 7896107275837910876200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 122606553071652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 93468420816916) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 13087801408) (lf 990906280787542090) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 105564793733166) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241853473) (lf 122609506598962) (lf 6241853473) (lf 6241853473)) (node (lf 141304224719069) (lf 7453313358275015016484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 532513) (lf 774711497837576208) (lf 532513) (lf 532513)) (node (lf 50033081278475) (lf 136355548954736) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915945) (lf 122609506795594) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178773) (lf 945847187119161382) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 15570108504) (lf 13355901063)) (node (lf 59926403915789) (lf 8043681221830785957916) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369477) (lf 105012756250636) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107210014928) (lf 114358605021196) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570453523) (lf 138551552344080) (lf 990902974870536252) (lf 5570453523)) (node (lf 1405189058732695592) (lf 95669054717996) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 50033349713947) (lf 12819185706) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621024345) (lf 945837291111677972) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537319477269) (lf 1080971125167358006) (lf 1062970472298020956) (lf 33537319477269)) (node (lf 55530505183301) (lf 116560447045686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892547) (lf 114362028589112) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 7453376408669798318116) (lf 2105583) (lf 2105583))) (node (node (lf 94569275629700) (lf 12885426192) (lf 94569275629700) (lf 94569275629700)) (node (lf 59929625469003) (lf 9298239979323086733370) (lf 59929625469003) (lf 59929625469003)) (node (lf 7181262891) (lf 134155385569396) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 8707854088174666743850) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3178857) (lf 101160975827000) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 6420241649148895789096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 12819005460) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 936857583540027404) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678052057092) (lf 878304193193394216) (lf 990900775847247940) (lf 1243039678052057092)) (node (lf 138001260109995) (lf 6863008545114027376684) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 14966734898) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 945837291514511380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990879889489084564) (lf 131954482479180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 119859653066816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 122609640030268) (lf 7449944167) (lf 7449944167)) (node (lf 1056893) (lf 8707854084876131860516) (lf 1056893) (lf 1056893))) (node (node (lf 819750800968704134) (lf 981890277923356688) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858300615) (lf 9150539929242110165056) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 1062972122370768988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 12348751928) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 14764703812) (lf 1204363)) (node (lf 15637881001) (lf 7379472334386467536924) (lf 15637881001) (lf 15637881001)) (node (lf 131955422773448) (lf 1135020364117164108) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211047) (lf 6272640659568023879692) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771370446980) (lf 3449251) (lf 1062963873617641528) (lf 85771370446980)) (node (lf 133053122240658) (lf 131952670539816) (lf 133053122240658) (lf 133053122240658)) (node (lf 65426915254343) (lf 1004400584444756004) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 8707854071681992327180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 1062970465587003460) (lf 14429642887)) (node (lf 532543) (lf 954857684640301100) (lf 532543) (lf 532543)) (node (lf 139103053766813) (lf 15839256684) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084797) (lf 108862657576996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 1477229061188665412) (lf 119860592590926) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 66528037642281) (lf 134153237332036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7453313359374526644262) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 14094565458) (lf 11074183301)) (node (lf 1053937981860438154) (lf 136349911810076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410819158163) (lf 1826879) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 107213926793232) (lf 120952453627964) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 927833887450169384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1098983323445657636) (lf 5973401673) (lf 5973401673)) (node (lf 16712130775) (lf 9932668948) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 14228676692) (lf 990902974870650954) (lf 10537361547)) (node (lf 1153027620231119008) (lf 131953073193006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 193522637176864) (lf 122607492595762) (lf 193522637176864) (lf 193522637176864)) (node (lf 1153060609606975724) (lf 90164517371940) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 303139) (lf 92364077334544) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 864791189114060854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835670185) (lf 1004423676739420234) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326229) (lf 101166478721066) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490266247) (lf 3375457) (lf 129757136912476) (lf 13490266247)) (node (lf 130303739125901) (lf 963856087936237596) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045651) (lf 945860934504169484) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804368) (lf 1062926485121630220) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013707411) (lf 107212853313564) (lf 120960238452796) (lf 12013707411)) (node (lf 136901614297257) (lf 100067101294636) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 105014769516586) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 891794094777991188) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 954870335869190202) (lf 1062964968028831826) (lf 51131384569869)) (node (lf 97926681115943860034904130) (lf 105565599039546) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 133056612319426) (lf 105015709204536) (lf 133056612319426) (lf 133056612319426)) (node (lf 2056431) (lf 9002902910864219226148) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 14362001424) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 7822320312737077985344) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 13960101938) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624369291) (lf 3244397) (lf 909828284765208632) (lf 13624369291)) (node (lf 131403384938639) (lf 774711499985092648) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 122605479165972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 936859782563315724) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 945866977925742660) (lf 14295408787)) (node (lf 1126004372998078634) (lf 7822239236948668891180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869853) (lf 1826876) (lf 6241869853) (lf 6241869853)) (node (lf 8389615723) (lf 990873288056700948) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 963883583041880142) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 13422395464) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 127556167467068) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 9003074047650059616292) (lf 8658034753) (lf 8658034753))) (node (node (lf 1035927981531652230) (lf 116553870311440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858267791) (lf 954873077803089992) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 1099008066416705644) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473719) (lf 134152767569976) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 14093533244) (lf 155653)) (node (lf 57728185999397) (lf 1117009263874179088) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 1135017065582264392) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 936830095748923404) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3482023) (lf 1044936275599589432) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 95668786282536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 122605479329812) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867109) (lf 9002920912068589207564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 954848892909928580) (lf 878297596391964716) (lf 13959364676) (lf 954848892909928580)) (node (lf 35738222026781) (lf 7379562415175108132908) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369941) (lf 13557555274) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 6272640672762163413028) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 963886881576763476) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 131954818023496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 122609103093828) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 11140562982) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 13288276038) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 95667980976156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 981902372551442508) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449731119) (lf 7305676342096147333132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3391869) (lf 1098979471933505592) (lf 1171471)) (node (lf 30239992635415) (lf 7084387486198430908456) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713690646) (lf 122606552907812) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 138554908754132) (lf 738671707312914452) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1319061) (lf 963877534318641198) (lf 936859786455629894) (lf 1319061)) (node (lf 1564859) (lf 7896161321232462676012) (lf 1564859) (lf 1564859)) (node (lf 138553297944732) (lf 105015306321970) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 120957285662756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 10469212176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638077641) (lf 136353669906516) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 1004418178912763974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326221) (lf 945847186716327974) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171591) (lf 3162451) (lf 16376266868) (lf 1171591)) (node (lf 24741897609229) (lf 864776895462899740) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 860280996711710732) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 936849886958518284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 13086851088) (lf 114362497417276) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 1134999473396219944) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426865737) (lf 122606687060006) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 16107724912) (lf 9003056054142271029322) (lf 12550627467)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 891802890871013412) (lf 1056891) (lf 1056891))) (node (node (lf 10773096719422698307588) (lf 94563100622864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982089117834) (lf 864793388137316410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621220008) (lf 115462681124946) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522845) (lf 11409227818) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3514795) (lf 828760191998033970) (lf 1138699)) (node (lf 129753983303820) (lf 7896161312436369653788) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076869) (lf 1062954524816015372) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 945832893065232396) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 129749620555836) (lf 14161240211)) (node (lf 16711622825) (lf 113261241024556) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 1004418177033715754) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 1062930883168206868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230797) (lf 954873085252239432) (lf 1044956066809086040) (lf 121506572230797)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1098983324787834936) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 1044949473765949476) (lf 2023615) (lf 2023615))) (node (node (lf 96218610196615) (lf 1135007169977434128) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285601103884) (lf 954868679756578880) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15772246187) (lf 127550328864831) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 129754318340146) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 15838576700) (lf 1106053)) (node (lf 128104447402149) (lf 92369446043676) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125265038) (lf 9150539933640156676168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573168874) (lf 6789140486433576091660) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42334217707533) (lf 3195253) (lf 936859785516105784) (lf 42334217707533)) (node (lf 11289920815357025861650) (lf 102265856147496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134154714497172) (lf 1062972117538930708) (lf 134154714497172) (lf 134154714497172)) (node (lf 13724936103172250681444) (lf 1062963870664851468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237139) (lf 878301994438541356) (lf 990907372917112900) (lf 1237139)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 14966997074) (lf 8389369885) (lf 8389369885)) (node (lf 16846315739) (lf 8707610890496253411364) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 1135023667417153620) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 14362001484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 115461539381316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 115459861659686) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 13960298570) (lf 4630683653)) (node (lf 102815948431499) (lf 105563585773596) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 1117024657037197388) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 9395732492) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 3359103) (lf 8707908139066776682552) (lf 3154239499)) (node (lf 93696104730988573316399126) (lf 9298023796645367906344) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 122609506484260) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 1135014320159031342) (lf 945864779305205830) (lf 101165808402580)) (node (lf 11806208975238779568160) (lf 9298140892434703007788) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827031) (lf 909832140035276850) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 801730899531415588) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 85767007469584) (lf 270365) (lf 270365)) (node (lf 58829174317131) (lf 136353804124246) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404873) (lf 1044943978019749958) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490065) (lf 1044926379994939430) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 129756465823826) (lf 11208351879)) (node (lf 59926403964941) (lf 900805692481929244) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507057856721) (lf 76970377838604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 119859854393360) (lf 114362765885500) (lf 3422724115)) (node (lf 1405158271937331240) (lf 9150548923247225389096) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 51133398278219) (lf 1004423674323501094) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 891794094777925652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 107214598144054) (lf 127557308317784) (lf 1286173)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1004411580903374904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093889000144529899582) (lf 1044925280483311652) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10773348923200854310916) (lf 864786790262095888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 9298023806540972556346) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 127557309030504) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 134151828045866) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 114361155387442) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 9150566931048665137180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 1004393986301149204) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 1062926485121695756) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243008891726479364) (lf 11274838056) (lf 1099005860212703292) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 131952938975276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 1062972119015325738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 909808494495481876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 116561319460940) (lf 8707908158857985982556) (lf 121506572181645)) (node (lf 47834057990151) (lf 113262583201856) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 108864469516348) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 1044925280483475492) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 105558217064464) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504262753983479878) (lf 1135012667535753280) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 68726792478797) (lf 134153237332056) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408175) (lf 111063023042616) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1704004) (lf 1138823)) (node (lf 12416524453) (lf 7822176177757792567324) (lf 12416524453) (lf 12416524453)) (node (lf 14027440328) (lf 9150566955237920948296) (lf 14027440328) (lf 14027440328)) (node (lf 138554573168812) (lf 7748371178268217606156) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 95118293049483) (lf 3252619) (lf 8707773031077955321912) (lf 95118293049483)) (node (lf 133603213598867) (lf 116559507521576) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 1004396186398179364) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250566740) (lf 1062926485121859596) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159251) (lf 107213927055404) (lf 129749620555844) (lf 12282159251)) (node (lf 68723570745373) (lf 9150485875051465343020) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 14967079004) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 101166076067876) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 57730333745223) (lf 16912449612) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 127556167467076) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260675) (lf 129753513033766) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3162443) (lf 127556905664586) (lf 1351813)) (node (lf 129205167055019) (lf 117658213859356) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 9150566961834990714964) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 13959790604) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3539327) (lf 13959200828) (lf 11745222795)) (node (lf 135802102669479) (lf 8855337967672552390696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1004423674189283364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 97866467393556) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127819) (lf 13423370312) (lf 1062963874825601098) (lf 6107127819)) (node (lf 11806492703664705568800) (lf 109962840309806) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 193522637176920) (lf 945860937054306354) (lf 193522637176920) (lf 193522637176920)) (node (lf 141304224653533) (lf 936849888569131044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319069) (lf 11274616848) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 138554572243056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 1004418179181199434) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195157) (lf 8560235097389424853030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 15838576728) (lf 13356032135)) (node (lf 59927477723149) (lf 9150485866255372320796) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 122604942295052) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 945832893065166860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82814444134824463330082835) (lf 878294296783290396) (lf 1062960569982206012) (lf 82814444134824463330082835)) (node (lf 106115288719529) (lf 783720898263105580) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765561280206010400794) (lf 14966669354) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 66527500640313) (lf 81369766526996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 1099005866386817128) (lf 33537050976269)) (node (lf 42336097181701) (lf 131953610063926) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 122609506648120) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 7748524313849688014884) (lf 2105567) (lf 2105567))) (node (node (lf 11275640964) (lf 13422362640) (lf 11275640964) (lf 11275640964)) (node (lf 51132458688525) (lf 9298276008120105762874) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040960235) (lf 115461539430482) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 101167015591986) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 990893079265771576) (lf 11476787339)) (node (lf 96218744414351) (lf 94569274638376) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 14966489108) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 7748524300655548481548) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 107213658619944) (lf 1062958370958917700) (lf 10182981046450943836164)) (node (lf 138001260109979) (lf 7084369473998944649260) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 12819300408) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315186360) (lf 8117513229723985657876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489084556) (lf 136352529055820) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393167559) (lf 131954281152576) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 14965997628) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 9003001990056021557284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1035927981531660455) (lf 1135012667535654928) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405666967755) (lf 9298122889031309770816) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 1099000919389798492) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227955) (lf 120958627840056) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 15570108484) (lf 1597579)) (node (lf 1044936279962468516) (lf 774704902915325980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107839688) (lf 963886874261880908) (lf 16107839688) (lf 16107839688)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567463469188) (lf 3539321) (lf 1098992670636671032) (lf 94567463469188)) (node (lf 133053390676114) (lf 136350717116456) (lf 133053390676114) (lf 133053390676114)) (node (lf 48934106488855) (lf 860288694903832612) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 8707908114877520871436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 1135014320024813612) (lf 1098999263142838340) (lf 14429905047)) (node (lf 516155) (lf 963864884029259820) (lf 516155) (lf 516155)) (node (lf 139103053717661) (lf 15839518828) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 111061680865316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 1117024662070427760) (lf 1564823) (lf 1564823)) (node (lf 1477237858288345156) (lf 136353267253326) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 62129453998121) (lf 134155384815684) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326211) (lf 936849888703348774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1704024) (lf 1105927)) (node (lf 1053944578930204810) (lf 138548935098396) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133604958691475) (lf 122607492390962) (lf 133604958691475) (lf 133604958691475)) (node (lf 1657386792662171752) (lf 129751768203276) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 1597456) (lf 127550328700988) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 954855485617045544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 1099000915631702052) (lf 8120901719) (lf 8120901719)) (node (lf 16712130743) (lf 13959856148) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 14362894422) (lf 1044946171204403274) (lf 12550643867)) (node (lf 140750441922720) (lf 136351119769646) (lf 140750441922720) (lf 140750441922720)) (node (lf 193522637144096) (lf 990896933328093234) (lf 193522637144096) (lf 193522637144096)) (node (lf 1153060609606975708) (lf 909817289648865316) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 319523) (lf 954855485616750608) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 7896071254737473241142) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465800) (lf 1044946177043005514) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375389) (lf 11408998442) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384581) (lf 3408225) (lf 134155183489116) (lf 1384581)) (node (lf 130303739076749) (lf 981870486714155036) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995624981) (lf 1004418175020449804) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011597586640) (lf 1098955282677465100) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 127557308317756) (lf 14161191059)) (node (lf 16711622839) (lf 102266124582956) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 122606955561002) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 945837291111743508) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 963877535123947578) (lf 1098993765584666706) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 109963645616186) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 122607895248952) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 7748542328248197529636) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 16107044880) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 7896107289032050409536) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1098993765584617535) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 115460666966066) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624500363) (lf 3342701) (lf 114361557876792) (lf 13624500363)) (node (lf 855780147877691534) (lf 7600833269868454576168) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 1004411578487455764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 7748542315054057996300) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 981891932425502760) (lf 111056580591684) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 7084387488397454164012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294605) (lf 1564740) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 1044916484390453268) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 1080977173353726030) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 113263120072776) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 134153237332028) (lf 16577798375) (lf 16577798375)) (node (lf 1056881) (lf 93469628776486) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 136347495530512) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 963880277192048712) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 6051198665889813790732) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506487) (lf 557116) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 720956) (lf 155655)) (node (lf 1333122668064743462) (lf 1117010363385823248) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8781650092566125297862) (lf 9150512912042392404040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 666609716570521612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42332338626565) (lf 3506545) (lf 1062950674377506872) (lf 42332338626565)) (node (lf 1466419) (lf 7379481348182792060968) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 990896931314827284) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867093) (lf 945870280353005580) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 11543085091) (lf 120960238452804) (lf 1237015)) (node (lf 68723839311931) (lf 864785691555921964) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820701) (lf 14966931530) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 91270471270436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551816850932691550222) (lf 981901280086278228) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 138551887888456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 13959200831) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 11140628518) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 120959567364166) (lf 2483134469)) (node (lf 102816082665643) (lf 7600842270470639566876) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026216531) (lf 1117010363385823308) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 7748398199865981878284) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3416479) (lf 8560280143281303289912) (lf 1140973579)) (node (lf 65424633258023) (lf 7379562412976084877352) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1004411579561197604) (lf 135804116164807) (lf 135804116164807)) (node (lf 138555110105300) (lf 7305649324896429572116) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12416458901) (lf 981891932828155950) (lf 8707773038774536716358) (lf 12416458901)) (node (lf 1564855) (lf 9150539918246993887276) (lf 1564855) (lf 1564855)) (node (lf 1135028616763703452) (lf 122607492366386) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 127554355527716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 837755296490422288) (lf 1318945) (lf 1318945)) (node (lf 127557309112518) (lf 138552693194836) (lf 127557309112518) (lf 127557309112518)) (node (lf 108807751456828358694338600) (lf 122608834773062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375377) (lf 91265371176998) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1237127) (lf 3277139) (lf 14093582418) (lf 1237127)) (node (lf 59926403964965) (lf 7600923335263932383260) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 12818939916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107217) (lf 828739303156154380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 149535729000462) (lf 113262784528400) (lf 108857557303356) (lf 149535729000462)) (node (lf 66524816023607) (lf 7896161319033439420456) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 122606687125542) (lf 8120901705) (lf 8120901705)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 16644595832) (lf 9003074068540780544074) (lf 14698111115)) (node (lf 614467) (lf 9298023799943902789678) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 945846087204765732) (lf 1056879) (lf 1056879))) (node (node (lf 10773348923201055662114) (lf 927836086473162768) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053955576127045770) (lf 7600923351756606799930) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 122609641062482) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 120957688315946) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 828760193877082162) (lf 2885787659)) (node (lf 1062944631225090188) (lf 8043735265026314502172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327672078421) (lf 1062972117002059788) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986896979) (lf 76971720081420) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 878296496611885096) (lf 134148203937852) (lf 14161436819)) (node (lf 1116998273120780456) (lf 116559775957036) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407790235) (lf 105014769680426) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 1098959680724041748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521223348365) (lf 1135017070347386952) (lf 1062970465587003480) (lf 88521223348365)) (node (lf 47834058006599) (lf 138550948364346) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 1099000916973879352) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 945846087607533604) (lf 1958111) (lf 1958111))) (node (node (lf 127005338443943) (lf 864793387331960848) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 963875879145537600) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 127556167467096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 12348522552) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 16375513148) (lf 1138821)) (node (lf 12416524455) (lf 7084306414808068325404) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 9298113886230101524552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399415980) (lf 738667308729532428) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42334217805837) (lf 3277173) (lf 909828285704781880) (lf 42334217805837)) (node (lf 102816619585683) (lf 105564391079976) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653364884) (lf 1098983322371915796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250681428) (lf 8117513225325939146764) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1237127) (lf 900827139401121836) (lf 1062964968028782660) (lf 1237127)) (node (lf 35738221912093) (lf 900814488574951468) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556749) (lf 1564760) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 93469494558756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 14630469708) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 122609640030276) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 11140792358) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 115462277578826) (lf 4630814725)) (node (lf 129205167038635) (lf 109961632350236) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 1135043453861691468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 9395798028) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3383707) (lf 9003074058645175894072) (lf 5301723147)) (node (lf 101717107957927) (lf 900812289551695912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 1004418176631062564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 8117315071340380995604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 13087719478) (lf 1044943972181147718) (lf 1269787)) (node (lf 11806492703664705601592) (lf 100067235512366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827023) (lf 1004413779524010034) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 828752495416639524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346513) (lf 954848888546885648) (lf 4362346513) (lf 4362346513)) (node (lf 58829979623499) (lf 136354072559706) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404841) (lf 1062972120894373958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522833) (lf 7748524314949199642662) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 134154512400466) (lf 13355835527)) (node (lf 33538124849165) (lf 7822320292945868685340) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 1004403881369075724) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 891789696731414540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5570207763) (lf 131954482479120) (lf 945866977925742652) (lf 5570207763)) (node (lf 1405189058732695606) (lf 9298140890235679752232) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 67626206978123) (lf 1062972118746890278) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 909808493555843092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 927848737836482614) (lf 134154378182744) (lf 33537051025429)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 909832140437930040) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1062939679261229092) (lf 2105595) (lf 2105595))) (node (node (lf 95119098552453) (lf 12214255632) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710789) (lf 900822185156345914) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 129757339058284) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 93464394498090) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 945853784188928050) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 9298140883638609985564) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610133) (lf 860280997248581652) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332147) (lf 1098955282677530636) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 13087604776) (lf 909835981346619460) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 136350985551916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1098983323848310826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 114359142121492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720662262378037388) (lf 117660831105100) (lf 9003056064037875679324) (lf 720662262378037388)) (node (lf 98531217821735768226848834) (lf 116561118134336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 122608834625596) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 1062939679261392932) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875364007) (lf 927847081589604368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1504262753983479822) (lf 9298086860234290741312) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727060930661) (lf 134155384815704) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 13960151096) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 14093533252) (lf 1204359)) (node (lf 128105521160357) (lf 94568469331996) (lf 128105521160357) (lf 128105521160357)) (node (lf 131955422773448) (lf 9298276015816687157320) (lf 131955422773448) (lf 131955422773448)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3375481) (lf 114361558040632) (lf 95118293049477)) (node (lf 102266796662930) (lf 117659019165736) (lf 102266796662930) (lf 102266796662930)) (node (lf 65426915254355) (lf 12819136548) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028083) (lf 1098955282677694476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 927848737165393964) (lf 134148203937860) (lf 14429642899)) (node (lf 11658900734477227884572) (lf 9298059827641410191404) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 139103053766869) (lf 15570821224) (lf 139103053766869) (lf 139103053766869)) (node (lf 9298289549712696230074) (lf 11006345252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 116562057658446) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 129755190755396) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 134151559610406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 129755928952906) (lf 10000375941)) (node (lf 837765199746654346) (lf 119857237147676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118211795902611) (lf 9298140914424935563348) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040714415) (lf 9395961868) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 107212852920336) (lf 115454224400444) (lf 13892706443)) (node (lf 135801968418983) (lf 9150485872852442087464) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1044940127917113380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 101165002326036) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 1597516) (lf 945866978328461386) (lf 6107389979)) (node (lf 106115624272032) (lf 11677564974) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520221224992) (lf 1004418177570586674) (lf 193520221224992) (lf 193520221224992)) (node (lf 139104664527069) (lf 828752497295687716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329821) (lf 864783491727163408) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 138555109113976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 111063492919370) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277077) (lf 1044926379995103270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3490139) (lf 16375513176) (lf 1384583)) (node (lf 95119232770189) (lf 9298059818845317169180) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 909832137485139980) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587536) (lf 76971720015884) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 13087506460) (lf 1098989367538040892) (lf 10134659219)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191374874) (lf 1004400584847409194) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643749955258445950943320) (lf 990873288056471572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 990907372917162066) (lf 51129237020685)) (node (lf 55531042054213) (lf 136351656640566) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 945860937456959544) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 891802892078989348) (lf 2105535) (lf 2105535))) (node (node (lf 11544076420) (lf 622608) (lf 11544076420) (lf 11544076420)) (node (lf 59928551710733) (lf 900825483691229248) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 122609640079442) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 11945869362) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 1044936275599523896) (lf 13624270987)) (node (lf 131403384971431) (lf 6862963506918730334248) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 860285395295158292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 8117459182130410602508) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243039678521843716) (lf 927848736896958504) (lf 1098987168514752580) (lf 1243039678521843716)) (node (lf 138001260044443) (lf 7379517379178834346028) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 14966784056) (lf 6241869901) (lf 6241869901)) (node (lf 1153058410180968632) (lf 8707809040083765051412) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007486189767) (lf 136352327729216) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 120959097602108) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 8707908128071660404772) (lf 8658034801) (lf 8658034801))) (node (node (lf 1035923583082487942) (lf 109956263641104) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 9298276011418640646208) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792429645) (lf 1099005865245966440) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359031) (lf 127555697705016) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 15838576708) (lf 1597587)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 981901273039798348) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 6789149493632830849036) (lf 7584210991) (lf 7584210991))) (node (node (lf 94568470126730) (lf 3187075) (lf 945857082723811384) (lf 94568470126730)) (node (lf 1089973376620322962) (lf 138549740404776) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426781003847) (lf 105014366797860) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863572) (lf 9003074034455920082956) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237141) (lf 13087653934) (lf 1062977062656868420) (lf 1237141)) (node (lf 516151) (lf 981879282807177260) (lf 516151) (lf 516151)) (node (lf 138553297944788) (lf 16376127604) (lf 138553297944788) (lf 138553297944788)) (node (lf 68727329366077) (lf 13959987236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 1135039060579942512) (lf 1826967) (lf 1826967)) (node (lf 128107132035271) (lf 117661971955796) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 909835989198389318) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 8707691956389057855526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 14765654108) (lf 4764852231)) (node (lf 1053944579064422538) (lf 7822257242551085383708) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 14965833791) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723052) (lf 134149814779916) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 927837190347636870) (lf 107214597963792) (lf 129749620391996) (lf 927837190347636870)) (node (lf 9076653869361651826838) (lf 981877083783921704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 12819152934) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 9932832788) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 14631329882) (lf 1062960569982320714) (lf 14698127515)) (node (lf 1153027620231119008) (lf 138550143057966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 1004423675128807474) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 90165859549220) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 352291) (lf 11543085072) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 9298023804341949300790) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465768) (lf 1062972121162809418) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391773) (lf 11409063978) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646725) (lf 3440993) (lf 129757942218856) (lf 1646725)) (node (lf 95119165653132) (lf 1116978477548535836) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135158341) (lf 105012756414476) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 891789696731480076) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 1098993765584617532) (lf 12013723795)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439131) (lf 1004413778987139114) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 81369766592532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 8560280157574954451026) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 12482871354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1004423675531460664) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 909817290588504100) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 16643981328) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 8043681241621995257920) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 11946098738) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7453250302387237781643) (lf 3285391) (lf 945857082321043512) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 7822194198753371848744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400518164) (lf 909832138022010900) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 909804096448970764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 1080971124227833896) (lf 990902974870536260) (lf 10537312389)) (node (lf 1126004372998013082) (lf 837764093791649836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51133398294557) (lf 1826884) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 1062930883168370708) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 1117005970372755534) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 116561655005256) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 134155384815676) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 765703200144965670) (lf 8657969217) (lf 8657969217))) (node (node (lf 31338833174565) (lf 138546787221520) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 981894675969966152) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630434348) (lf 81373255860236) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3211577) (lf 13288128572) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p37729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de496f842110a6215445788a710b6212c936817d09454b860d6886702ba1f1640f87c4a57b06cc95e52df826e1c0c96ec42109ad4b6e38582faa5b316042e152d78c52189c2ad52d5864e044415d52d390be226644d8898a5a306b42838538a59f16042df4e85879e0f7474252cd9e0644742309160a5971d443ac8738a5930d0c01680f324ea0d82224c67d08914b1e1a7848ca58b04ec04a816ea5871e14305873aa58314b4361837b09694afe296919d25621b0c25a504fa0423b1c230904e8893039c22452bd8f0214e490a83329f530d342f2855a9d5f00e412e81d29c433abc71081551f514aee2a9801903f10bf619282fc8fd31734033854d044621c440887e8a57306d40c98172a56f037422552b5a55a4ac2959d2b308b211447a452b39ece11947a352b1809207e2957c52b0a5a1112956c5890b0a1daa955c22705f50a2e0e0828aa553095470552a7869e037422452a58e160bf2906c78524190cee3c3833aa5470d3c22452a182220afa94fc58103e920d6054831f0c3e1df491386410fd720d43f5529d815209ca17fc32505fd4a6e192870b05fd4a6609e8174a52f179403e823c85070ca41415295864606dc19b52939c4638b41258e3ca52315842d3528f84fe4a3631a86310ab54a2e24a84c886bb0d0c1ae4e83837e019c1124e6d93ee29340448b0e9cc339847368e69079e3a6a736ce611d060f347364e8387a639867418e8107b23982944c7590e9e1bd2943c7710e4d4a1608984b2a2370f541e8911aa50700a493d5281864a19bc33982faa4ff06fc0358224a4fb1a843538671091549ee2b3836290532164414527990b21ee293bc03903ad49d641587bb90221eea939c54f0aa21c5a8cec58b233949c62c09134a4df1d7c3ad875903de0b040cd8284a4db130c29c526b8f0e1cfa934c1b124cf02a4932c8610f5722143d580c6a4c7187c19080a904e149863c3833ca4bf187c2f9863ea4bb1dd4198525b8efa14ea3a1c0950e86013401052598aca1c7c30052578fc61f3a92ac66508de0334079828b0fe21eca929d1350f061daa928c34b0a5e14b41c646eb8dc61bac3b5524f845208ac1e447f1913e1fc2926c03b03a9492e925856d0ad2448a925cf4f0aca3d42924c55b0d2e1832923c0e708990aa618f82a8a4230c6c90852458696013c05e838ca4870abc8ce52418042469414982bca47f00e40e9523d80e60f1291dc13f02760f1291cc813246f22bc3f5522b90ba1efe45387bea26b1c1c382855a814713ec58f409f813e003c051510980e60f1a87cd043079e40b2746ce8d221248ac87c4e8da26a0f441e78e8ca26b44d41ee8e7aa46b17841e1870d0ab50cfe191833ea4671ba42df523183060312917c7090a361cfa916c13309b148ae1eb83cf1cc548a630f8640a44f187c0ed8272881714bc05e840aa44b01cc1e452238e1a10e427652218a361d0290fd21f22120f6c746521f87b20f7c731521d9d16454c1ee9106a437176430852198366484490bc53b242b206c431c86510c5484e18f82c5242306cc19a520f864a1c4c906c6270ed5482e29583250e2a1daa904c69d0e79481e33e80e7053505e6336855b0d721a8a0bbc177031205e2902c477019a03d2901c563039548062bc804306e547fe1d28062a3fb18b432c51fb84a207328fcc031013547de20f84888def1c2c3b546f38dee1d4437951f58f0a1ce28f9c87b0fa547c63c88820a3df06ec0138253039947b62e6824d0bf947ae0da812ca3d302640b081670349479e1af860123cb209443dc89510f5478e38f8692a3c305b48efc03701354776363811d0579476e0fe8062a3b3033c07951d7824a047c0d251d58ad600b423b8362a3a7192c322876aa3a3118c06780f4a39f15b40e651cd8d8e047425951cb8692198c0678430a39303d48e3c7d50f6f21fc3db47978faa1e5c3db80f2a38b1b7c372876aa38718ac32c51c1831a062c1418761057d46fe3168282a37b1c2427651b980e2026232ec34d23710ace2c082110566180e02881f88bff180c2a085fe824f049c09081a48caf195c3a9865ca377172c1e98600a373179403e83c6a36f1c4c17d51b581b2035c0d2440b8c6e102a140c329050145f62978637081d1d0e0b08167012a069406b917c8e831d043a78742a2fb026c010816102ce45f28d9c52f081546c68d181a4906b22bc440482d913e20d23c8c79110591f8e44f87e29007044c0d2479f8f3e200a423c797108d21d62ba83708f271e4c43a48398c9a17023fac835113e21e23eec8a10fb909f6194827c8f371e6c41c47db913e1f6a3f2c7f5112a1f928d7c5770b4d46b606491ab90c246a644287aaa34f045c08d8020a34b046408a8020a347043c0868020867b0c8c19e51a18e1204fc276519f8152031a8cec05503f10cce18d8332a337036c14d51999c46094c7e551979c163ca41268f0e9407281425e8a02a32b4654228846520fd46568408459213d464e06d91918ce60a6a8c7c18b032605d28c6c13b027e0f228c5d18b212a0f7483d518b87ae0f44843518987ba42ca8c3c18d032a05d20e4c1bb039146163ab874f045a0bfa8c1c3cd099a25c28c0c7570eaa45fe026917d80a206928bdc20904d145e601b8104a2ef114c2328ef4a2eb09541258e22a2e7092c1288f0ea2e345c474a83db22cd45c61ee83d91d25) (ReplayFast.packedGroup 6 0x4e663878141052a0c029cbc22705014e5616f833ea7271ca43e2c7c511554e4614782baa71f01240fb4bada5be2eb29c6d3390a7548c6918815ea71716040fb5389a6da0cca9c3c77506654e1609f84eea707060c30e83eea703162c1c5537f8266140437e84d8a6fb2044454537ba3e618029bcc61d17394dde0da810102e11d1e0a4871509dd190e3b084b48c7b190c3a3863ca6eb06b429d537383564dc63bf8332a6df031c9b6c7ad10354dae3c08332a6d348ac0af53678a76218c3f753318f024cc29b2c11102594d8e4418640a6c3142c5c9535f82be48ac29d535d8e1213ba9adc81d11114d667f9846b1fd14d5e9a5853ca6ab4c440315353814a031a96ec1330dfa4b729a8c81f018e2cf405280ab044e0a0431b8b9ca69f1874320534d8a764d2e4318886a69320f43d353478c5a0a0290bc63705010cc690b8330a68b03cc3dd87caa6870e5c78c53418096018a827d2eb209d4cfe8d487c0a67b211c413533b8dfa135a99cc729266f21fc42e5335a4ca4c9a999c8290f8d4cc690b8332a65f03ec096532d827e2eba995c1b7067d4ca60d8808d235b46b429d5311808a011c0d247998f321f1a971d1ad264d4aae0c3886e8f5f031431f87af11114aa62b5930aa54318ac329529d86ea12d2947c0ab018d4a0e0468b92a4f73c642b58f2aa4db02d413e525f8c5a09fa405c80b10cd4976073867d0539495601a81d4a49f003400b8104a4831c9c2b287288e8700dc3a1427b865209ea8f4c03723d11fa60df87e8a46b0c9c92051e78686479a90fc6ad25c5487619392a0a4330ca4947521383824952906c77924d948263b8925ea40b0c6c90c5203a43e48728e7c3252621446e1eb911aa3830f7494148b58e0e4832459c251255122c6190929c915f0ca495548ad86364972453c34324f522963c6865891430d34927489f831e470243ac34510e9226e01591ce912b06ec901488f8f02484a442c34d24692196016920490b300c48ff48578f0648220e2c1bb03890cd618d833484e30c841384225837e0892111c1bf04450eee1a383ba903f06bc8cf436f868a0dba1b9c34506e50aae18f82aa83c306f40f04273864209ca136c32104d90ede1a383b6855b0c7c156426f864209ba0e5c1bb0395071e0dd81c6839b06ec0e6428d83820a32198c31b06610cbe18d832e865b0c6c196435f86860d7a1adc34306b50d8e1a18362885f0d242174371868a0dc2215c349085510b61a4842c8f63207c3d8481d903e2072405c81f10151ebe40f87ae830f21940c347c390ca1f0a408c86510ad1eb643287ac8017204400547d990221f623d2c8110f491e6642c87988f4721643d14883910a220a3f0c8850fc1212644d8848909b226c4264833913620ca06ac8a701a921fe45388a490ab229c42a483b914e20ea403c8a7100d21ae457886a8f3b22bc3ce4853915e214a41ec8af1079201645788048fef22bc3fb487190fe223a428c87f10a1203e43f880e900321fc40047a1912a1e823ffc8a10ffd1f3644f87cc8f1f227c3c74845913e21123a6c8b50e9921be459874c90db22c43a6486b915a1d322a6c86d0a9921a6435854c8f9b21a42a647cb90e215323e3c86f0a99061e3e581868f631f340c3479d8f8e061a06ac7b101a9002e3ce800a8f331e6400547958f2a002a3c7c78f001547ee0dd856523f50bb618e82ec85df0c7417743b5868e0ed21dcc347077110c61a48430a2ef11b48bb52ef83664bba96dc32525b546f629591bc86770c8c19d52858a5a4a12952c32525494ade1a792b6a487162c92153278362496a992c781242149fe2e9927ea4770d3491d523d869a48f2923c67d248d48961a69224a3ab0d0c8ea51ef8ad247ba884c34d221148061a29200a44714ac91151bf865246fa8dbc325236d468628d91a084ff0ca413f428586520a12207c52f081d13a629584e887970d341e543c5869a0f121e1c34d078510262978408880f14bc203440d8a5e103215fc327057d0b0619382c0888b0d3c2224301864a0c0217dc32505f50be619282f8889b0d3c2264447869e111a1c5c34b071512de29684b6896b14b425a44b38a5a12ca15dc32705750af619382bc871b0d2c1c6438986960e221c2c34b07090e1e1a58386878f0d341e343c9869a0f22225c34f089512be29684ae896314b4258433986460ce219bc323066d13c629584f089db14ac27644eb8a5613aa277c52b09dd46361a6918ca5f30d2c97c52f185ba4bc2957c34f255d49860db9260a39b14b48e651dd864e4772991c08b17254c86316865aa63f041c088811316ae2eb435a82aa8f931f240c3531d805a0d8298dc0f5263349d41b047b990b21ee407953178b7e4c562a886a08fbf226c3ef52bf82264afa3fcc89b0ff14c1e9838690a62718b432a5311844e0be2987c13d02dd4c360f9800d03a94c2e348930986c24c1e4148890a60b03349645303836e0cf2980c1b906794bfe93c8890a5fb013497b81f6a5f718142ad427b8ed609ec0d252f980aa162c1c652f7817202d4010436186860d8297ac01303a54bce2a9801903ed4bc619386bd02220af2977c7810a714bb6760900902aa38e28c2c14523094bae975845508de11ac76e52eba5d6118c22f8edea5d73bcc23b910aa5d31c2428d873c88930d3c22452c182264b02973c13102b94b96231910ca5c7)) (q (ReplayFast.packedGroup 6 0x1d6c9cb5405831a0cf29e8ca3b27a22e4a991c05b14764c8c71a5403851e0082a00c22725354f0609893c0a7f704e409d8020a7db044c25a53c1861a4f029f5c855107d4f8609e929aa7bf040409653d3827203f40b953c78c3e02a442d8861246e46a4441926327d603129cec7510eb21cfa9bcc7a510f90ab69e3818d05592d5e71c8e2f079a38ca354c0a5017a4de43d742ad827a473c11393c702de036c12f803b25ed016e4ef81b127a6251c02d8bad16ee1e049f693fb15de0ab45c986a916ae2edc3c2939d06524f7c28184f7174a2ebc29591a1027e1c2491784ef0872181488492fb017a4ab48df53df86521e145d68b770f0206c44a38d15201214ec181886116ca46a409e870b254a031439f873d014a19cc8df92ad25f54e763c28aef167a4e741818b65027a1c2c94d873f00e2181411d4b578a120c4480446a993be2bbc1568bad16ee1e040d884f302ca14ec998886106060c448d48b65176e03149ea83250e164a943c2929b014a02ac59e8071237e2e74316809d0a5e1dac00882b70cee0a6a156cbad16ee1e040d88c49188e38b49ef8303176e2d943c2813d0e164a941438b9327c213cc29d885f10c21fe48d480c527aa02940c28b3d237e18b40ec876b0d520adc1568b56a7f74fb49e9805b175a2ddc3c089df03622e4c8d693f78a1213dc5db8baf0f0a182c91751b196ee1e044a384f302ca05ac29d8861235203149ea80a501562cf45ce83290a5e46c29f6c9df27da02049e9805b175a2ddc4ef81b117264fdc59e862d27f605dc8c39397237e2d94a008bb70f0a182c1348655041a4932a00c509060e40229fdcb9301022eb45bb878109e614ec998885b10a64fec5db851b0c162ebc132822716ca1c0c09b84d907ae4ffe1e8901ea7f72eb45bb8719060e2d9409e8227278e0bfc0c6871502de040428f53f78102016c9e9894727ee05dc9fd8bb70f0a182c39f8269249a1d6c9fed1350b5e19529fdc08127a64fdc5c9805b175a2ddc2849009060e2d940da9298a7f31afc3b553f793be06c405493d300b62eb45bb878109e6499429d53f5875618941f753ef8e1e0bf4971c6770ed52eb60db88a18f1a0cf202dc9df03624f4c5d9805b175a22845c984190c6e02f414093ef00e2027401b92e309e613dc5d7813f27e706d40b953ef97662e4c0d893e109e64b8a450cbad13be06c402d8bb327a6251c9f78bb71726106420e852f0c6e02f414193c705022d9411488a127c2025c12d874127e2140c27b8ba5175e1a6c8d0813f0e1213bc7d4843b03e200829f8c1b125c54f8671c93e102ed4fbe5d989df0362016c9e98b93083218dc05e93c705022d94115931e975b277c5d693eda5062bba9f5c24d0c7d4fa601d81d6a7bf0c449ef9330975b02044ef81b100b62ecc9e98b930832107431b80bd071e0a049cb822b16ca4c7c5db926116ee22840bb93e1010e09043be9327240a21844418bad0c7e18f482d861b04b23c941028563038a4f9e2d393398f261f425d6c3dd2035228605e863709e6147428d9327174a2ebc450885b081e214c1ba8baca63f0c7405e863705060ca428485f10dfe4c9c99c885f060e1fe45bb929505be0b0c0db81d90a5e0b5c98f919d034a4f968c6840ea7c7206c431853ca78f04f49e353dd8052024a02dc05b167940ce81983db07aa404a819d01b07a240ca54ec5e3047d222638982fe80b72ecc30f89df01524f4c4a3877d24122ddc44080c527b64e743d391a90f5a17a491b88611032221c93188b1264e4c94320821f04961c8c1018aef176e2a749ee8261039e02545c98419083a13dc281852f00b62ebc5d2802108764682440d20916ee1df430f808127ba2bbc9f1863f1102222491b881d24c609249b553e384aa09349b5923924c54f763be93dd264e13cc0bb8b9327c3140c0808ba4a7bf06d499652098efa49845db920901024f6c2f88b92a41349845db81b70efa4cb4993886127ba220c9048aeea65b13cc27c932d02e94f7630f885b10c248dc44192630c7e087c2f48264a7b702a430f87aea7af089c9cb819525354e1e1899386a7a72e4c51d850b13be022c0d493d327ae4f4c9ecc78d2601188e1868622a7af2ddc3c0853b10c246a49ea8b3d0c5a06a43c0853b10c246a49ea8b3d266203141878305014a2bbc9cb8b64a7ab02a406253d3972628ec28589df011606a45d98419264e21848d493d116ee4cc4062830f060a02940548aef16ca2cf431b9396a7a34f449e58bb6a7a3142c9938861110646a442e87bf0efa022c2f881a92462031431f8315061a0294054861715de2d949cb8b3ca79f14349e6c7730a754f2e3c39300a793089c3a7875305fe06549cb53c7844e4f169cb93c38eb60bfa9e0c6ff05dd4efe2ed8238900714b440153bd81fe03e401053bb83c60afc0cd91bea773213425253b783664cc29abd3570c7d4ed62199284a6731df499c9326a76709f4141863104794ec60c1939aa75f1f6441553ada35614f29d5c703075613629d4c22b0bcd4e9e8d282bea74b1e349ca53a38e2a13c29cac1b927294e8627884ef086614a2359c6b502161292311c6ff02620c742868773035a216c42e88050f7e21fc17782ed02ba057c39487272482019c2e68665019a022c2fe88790fc61fc43e6822305161acc311886aa73f044415e539d81524e6e199936d0189) (q (ReplayFast.packedGroup 6 0x37de2af8df6905f211c41753e78ac64f9c44a54db8ada072aa56c0cd295937de33294da9bcf19ac3e64d65864e0ca46b0c58b00aa07ea6adcd5b1ac237b43678de69ac31b543688df69ab7356c6b086cd1ac953ae2da86eca9d3153c00a81faa9cf176491254e5802a026aa71c06929c31f5c3d18092a9bf251c0e654dd80960e2aa6dc6cd08de1a42a6cc7d510e21a32a6bc6710d3d5356192832729a7039c33e829ea9a3176430645fb90f617eaa67c003000a08943f2828ca99b0c9419494aea9970c9419493bea9934bfc34854c78ce60a62a62c25d24ed530e1828b66a983019c04954bf80e6026aa5ec7190d491e863d087d2a97719c435154b982da45e2a5bc671296b1cdc35254b3945a28ac1838a3ca9631b3402d54af80e208daa56c0f3238e2252a51c02b294552ae3ab87650de94a461c98575252152a62bf838aa94f19ac069842ea94b1d5c3b286f0a9471e5c0e554a1839a1a44a4fc8710fa952761928327052e00440ea5493a9260b9aa4dc6650d21526654a82c516dd525e33892b6a92b46aca3554938eae1d943765491864e0ca4a47c04903e5523630f863ea9170c7437f886aa9132da41838b5ca90f1dfc9cdc1af273552165178b87061a2d72a41d3af0391520622084b693df06cc0d889eea8ff1e242db8654a5c719ec97147298dfe1ca2a08c02125ee5042a3ec281050608ac0f3855aa8f71ab425f86d68a9b211c2a6547987ba3b7a408c7510ec219520bdc863102214ec0bd84d8a8ef06e419b5475872e4a42a39c7830d3a1bc2a0ec77328394db69b6833485db04c437f82eca8e31dcc27c853aa8df13dc1d59132a8db1e04a3551818ea6460414142ad83620ab2a35c1b10a79519635a810b05550b861709464a8d314340af53938a2a4e4aa33c56f06c151963c5833ea7270c349c954639e52081482f5461a34e12d23e0c8830f814da69b48538965b38ac1298f14944705640ad8e069443288459684fb1445288627c850d14414d3e2cd934ea8bf3c8c82a82531c6d517608e84b6a8b71bf49c654598d5a1b6a8a1c13902dd43fe730911b21fe0f748a140e181ca03840d25457a27e3a541e89114a8ab142428584f714dd514e21984aea8a305d494c813b047945c68b89112a89f0e942e2544d8a12142c2818a68a8970c9409e81a495df02ec3158aeea89304f417f54478e1e1c4c2ad54458c6e02f42065443848a325aa20cf171c5a09147de54178216505aa1fc07124714fbe9f7835ea473176c11d4271a47209c29b5c1b326d550f609e92a4a87719cc3515263835e498c3bf923710260cd2177c70305dd48c60d487ad0f8648c2a1bc08b286d50e6055943783524f3e9e79435a3560312a19c13d28010aa608586b5030e1ff41545431817207b4141542f81f6040c010542d80620262a15c433096550a60398b3c8fdb18dc3f65427820205caa12c1ad279d201e403815ca84714342848a5ea843036c14b541f823a12d2a0ec539266e1c9a9c6c7732719506e97b8282a8330d3c1a684ea8fdb02f414142ef8442498c3f682eea82f1ad415453b988164a5c90b532f80ae01748d1932f004121069dc884090871ec44215349a692031a99fc0c7267e0572a0ac2d5067e50363a887532819201e3e188088fdb201c3f6539382621bfc9c9815ea37300dc8dc5413806e0262a08c2290501503e089929ca817078c13f827d0ec2502aa06c1e30506502e0cd82bea81310cc8e65403844e485e05e9216a7ef1e9441553ef8b4e4f463c98822a6cf04e49b0c0f902e54d463af873ea65b1c4c11782fea5070c949f7522380664c4401051bda1ce3b5423b90b8a3634cdc29c4bb78b0e0e2a5d9c60b0cb12ebe3df815e974b43e480a4b9d8aaa1a8a5bbc22d28052d9601a81d695df0de42064a3ba3564f524efc1b502e91ebe42a885c8d530ccc0af87c310350ab605580c480b7016c1568aef0d522ddc4ef9003061e28ec1818b65027a0c445db929b0f5e2e4e0388b3d806202724a3d3af06c1220682182511e3d1ebe02d8aef250638d2156c6a913be1ebc1568b93012a025c0408b770362016c4a38781236240fc28493f70a0613dc5db8bb3174a2ebc09f91bd244610ec010888120864f6c304825b167a156c0f89218910340fc1ec9014855b016c71a900316ee251c4408b3d055a2d941838bb724122ecc5c98b9d26470f6c80a4b9d80b640fc993851b10b62ebc4298703026e4eac26c8b9d0752102a440cb770f02016c71a81b1015222045d993230f0a182c32c82650c2e1d6c10f873f04e213cc9b3532380b606c45bb878120062edc1838b651726142429d886123524d4298fc1b502dd48263c2860b23f91ebe51d82410d522ddc4ef81b100b6400c1898305176e2d94991808124122cf41138fc1253606540a4814505022ebc30b862d0c6218dc5d983cb173a1dfc81680ab076249fc1d580c50f5e1f8c3d68879110e18042ae8640a413277c51d86a916ee4c8c04081b127aa46a4430878126c214ea354c9df00b64f449308bad176e2ecc3548aef0be6185482146a9836e0cf43a9876d175a2ecc9308bb70362016c9048b3d278a2d9498f8081172617c482186a904b60a0298fcbb700b64cb4993886111062e4c2f890430c7e18745ce840b0bb24c7a9e8d3d127b22eca9e8d3d113bd4f169e48227067a06240c693c4a80f) (ReplayFast.packedGroup 6 0x49e4414887106c2054c3cb8b4b169a05cc28e830716b1054e0a98d25089e07741868695098e34e20eecd0b18ed054e658832506522cc40ed8a8d033a063c0a7c21b025902b62b7802f0686113c658832506320ca41918d83191e35f40668c6f0f9e1f5c3ec927901ea05340ac8153029e1e5c1528ce716b62cc40ee80ad0f62219c3c0853a99cf05343cb82eb19ce33ba6c1cc7319f20334332856f005e360c6374c698ade00bc6258c4118a2336463480cd039a19946c1c7cf0fae1f543f8927910e20a344328d29861a1a4a685c44f01ed33a600d809c98cb1fc43e74c5f88da343a62bc1ab0d51314e2b7802f196208040e587d710520d841cb8d3883bb15bc0178343037a076c0ee94f0988b034c3358430854f33e464b868d031e065c1538c53189631040b7802f0ade33640e687cf0fb2317a0efc2eb18ae31140668343064e0ca41918159061a0c146318ce318ca1cdc5df8b470512077a671c3cf0b9618020efccb1037a0c9419481de98bf03341a1879719c6317c67482eb19ce3112674c343196206f41928329166207743c780652a31339e65881bd064a0ca41918289060a2ccc0efc1df03ba1f2c3c785c700ca08fa62fca3308da317a671c32506462b7456f8305142d3366120824304a23114a658c64854f325c34682a719f9322e15182d098ff00241464c6f839a090412194cd19a50a9e19282a718fe31dc5b082eb18dd31fe2b7802f064a0c8c5b08b6f06060c140e687d724f203da153c2a718ee11b469c42a7854e31bc230847708e611b466c856f005e322c6f48251039a1f4c43d8c7e99b70c1c56f4cd9aa5e33bc67194b719d131fe2e583cf18fd322e67394f91b6d31fe67386010e32360c2aa86a51bd931be2b7802f18de53e4a66952f1b0631fc1208c8b0b8e15541e781cd0fa621ec92c8601297a323a153c56f005e090c0e687d724f231cc1758325064e2d2c65882a70546033467a846d08ee0c941938b4b19620ca459881db151a0c8c5ad82e501da016c0a9877b0db60cd444ec81d11392c0e1898b029947155434f4797864a0c9c1918b4b169a0c14514468d8f2e1a3464b4c7984c202724a4c39f0b791a36a768d1f2a6653b46518327064a0a642aa8329052e006c11f8d0b18e6197c06585e918f253543af87570e761a3466d8ce31a523362346c5cd0d1a1c7c67c468d996206f4193832906462cfc5bc8b591292077c16387cd11161a32685d53318e60c9419382970196527465194ed18f2535467e8d0b0bd21d7c3ab873b1a5208546a44d2988ee00b419283230e3e478c5b38b7911220c14a794ca39946346a65dc2572999328ea628c4698f31e5c63c856b0aca328c62994c51b2d31e63cb8325064e54d42b394c7197631a4a628df88f2f0a1c3cb856f0ada34a23cbccfd2a6631e46238c731a2e377c3658d8d29aa11dc0178cb1037a532412087971135532604f8d0b029a198ca6491d0aa6317342fe4ddfa9aa54c4230847729da377aa98c02f2a7654c40e587d724f254fc0a680f6aa83005404e553f864a0c9c6e08296aa6354c4658553d86c647942fe553b864e0c8c10d82e6aa730d8499e842e9bab11b42308dd49b1b0c941938d8c8f2f1e5c685553781964b223cbc463019e1e5a8f1c4630cc6478aa9ac2871a5154ce1928327284154c60ff8cf49b070c94194950098f30c94193942118e631e40178cb10402535444a87d724f220a46c1847706c20e5c8ec8dd49b070c941938d83298e31a26c1c02f1962080444a87d724f2360ca988325064e0ca4038823f0aaa0a62a98d4d5064a0c9c6718cef019e118433980f5053e05346e0c0110036026a6c1c02f1962080444a94d5064a0c9c6c194c71bbd360e6588577064a0c9c06784610532197c3398d829b1b0a643398d1e9b070d0c65881bd0f9e21143e684310b9a174c2658df929ce370263cd4d51b1a0d246298cb10aee080414381bd064a0c9c194829728420a6469480cb003631e432f85550056118c11f889519b61f3c42287cd086217342e984cb1b2e539c6c1552f864a0ca42ed9500aa5b094c0e4552b899a0ee28f9c1c723e617f2a94c0930a0246eaa93c069076d533e17594ce98af3114a7c8c56aa4b19c49515519864a0ca4a8d4cbf83964ebc1af4cb1997e546465855238ce2156aa90c64d2435547e2aa823eaa3b05b404d551b84d2097c2ed823eaa330c9c1948213253d32de32685bc996332fc65b8cb0a9d3153c3094d95864a0c9c194823929d208da65bc20b292132c66588cb70ac615846514cb79b2a15bc65b4cb1996232faa8bc54f0c19545634f95098aaa18326b2c5d92211356e39b869e99631d5c3b28d5b1962543437a4cb180b632dca868c9d0daa32c26adcd651ab553f623b93049ab754346ad54f5805e54240e54d5b8eae1d943778d5b00b54a46367805a9acb359468b8d0119fa53f41c9802f064e0ca40e587d70fa220a43c983612522113c36586a30aa253d2a89c60d2a231554350550f8ce2037424292a2aa1b083ca48550b864e0c8ca4955098fa21e4c94855078bda1f32a82c9470395366e00b81fa9a530c941938d9b298e34a2a81c23f04c15406038823ea9ff019c04854fd83fa5242a7dc54f03f553e6192832929ef179403e823ea9eb01240fd54f3a4f203d2a78c78f0f9e072aa77c54f078d53b61928327298d)))) (q (q (ReplayFast.packedGroup 6 0x14bcaa3844f2a9e209c438868b0e42331497c8d6e983314b42978cd125f236c2531c3db005215841a1852d0a5630646e18def08ca553c410882d187233341a792472a8e351c0e087cd18520ec629783b109f604045314ccd8a5612246f084cd18693286296852b2a9130e6296852b0a92197c8ec95491bc1306601485610eba1d5429584712a9e209c4388c19091230d427c873d1871306623885610a5a14ac06e844d0cbe1a421dbc42b1a3214b42958df50abe0edc2278c191b2632846ec834f248e34fc6f18665072e1b349854ca1885647dc1dbc3b7183300a46c943b79bea551c6ec86631a32157c6dd8069199a32846c9845f07a214b4295852f183a307c60c836308520ec41db8820999b551c6ec8df307ae37d468c87550ec61bb46f184550d9a3082650c1bb037e32d42a28cea92d714b429785770aea333497c8daa885710ac6978cd712d6364a1dbc82d068e32841db496b87a200a468c8561255e376403483470a5a14ac2978d69183a307c60c896b06c6109c21483b1104232863c787cd007a0db46504d69a55e37642298de299af34bc3ae8d691ae2335c95784651bad335e1ea808119ad35c622c8d829ad30f5495780810eba06440cc852b1b1e13346c1850702ea2972697d2af010236d46dd8d8507b6116466bc191033214ac60f84fb02ea2962622c563004e0732215c42b18e9211e2668c44906f1e4c2d0442b9a32113c242842b19ae019c0df88371bc637646dd8d930692174c2b0802907a20d8c410882b108a211c6728d3f01a619ac217800b0f9a125401e8ca18ae249446d548379a32113c242842b19ae019c0df80810332068c03f875d106e36d46dc8d850ac200a41ed8363104220ac4228d690a9235c46508d2e9ae312146da83491b72113c069842f0016125401e8da1069650ba6b4c8450692019c0df884719ca34bc069866b085e002c3e68495007a15c49288da0908f1d740cc82fe906f1d740cc85d31ad2363c26691d9106e211c6228ca11a5535a62e983d50ac200a41b18821105a47646864ce58ce6337e06d829c99af1d740cc8cdd19be3394675856100521334ab38821108a311466b8ca18ce6036c17f829c8857121422787550a5a1d8c295842b194235a46c88d8f1b0a364c266911b0b9630948ec84bd106e30a442386f505ba31148c98d2a9ad334541a191c1104a21ec41587a5104220b41ee80291a32157468380690b9647641dc8d690482094c9f48cae9ad301a4a944ca19a321d5429687630a5636fc6f98deb1bb636641e884cd0ac200a46128363097a208461488450dea0b7462291931a8510ae242808103220664295842b0a8a32d46578ca9099a05d46b88ca08a8b09649f4442b9a32113c242842b010206440cc852b02ea15146c78d851b2635a42668d7182b628da2a2c0270ac615141b0954f072e378a2a2c5632ac510ae01385630a5a14bc1278d691af235d46b98d71099a553c41087db105a21148ec8c450a8a152469384310856464c0038495054235bc97c91e3198955d610a9254966315bc59855738a5614bc91e486d8dae226443655718a920ee21b8c0430af20dc28e8c66325fe47423cac8470f2955be96986dcaadb082ca64556b946213ec5c755698e6e14ac243851eaacf0f441b1556586c6558e9d78b30aac314b4295852f078a0f0c00d955f8aaa1132aaec26527d1556e09487550ec61bd2aacc52b0a5e01f42f283caaaaf19cc14e553b87d60fa495540b18a5a14bca9d40af815e02c43c7555590e21a2aaa9c52d0a565512aa8c02f29060d8aaa7c3db06c54bfe97f8692a4234d2c29d42718f024844059862504e14d8e9b18334aa9b1df4993934ba69619029b1d3631031552e22784532a8e3172aa4c0dd0899551e296852b2a8d4abe33892aeaa8f03742235545869e491aaa1c21503a154fe295852f2a7b17641e1553b871e4ec602583868d53145404581a90ee20c4c9d886a894d329a427c8a66aa6b1c540a482feaa5f172ca95c5672a792d5e8198b56aa3306e4171833ea70301549c054f388221032906c5050d0e483496986daa9e31e2437a46f78f0a1bdaa64c2d9057d52f69e885a4a93b0e5c2b0945d8daa080c2d353398b0231a28f1c20103c1476603483d52a5537e62a484309bdb15fc1c44d41849e35026f4c7890dda377e3b086529b6f001c1b94d83883e13cc6c14d97849e07326c6c70909d1360e27484cd07aa307a6bec4cd183d35162ed86109a8305548e481cc9a7b17641e34d398482486a69ac6cd0b4134962f283c89a174ce40e44cef80d20f5c0484ce78a3e04fc2944cd98a3e14a4647c13f09e1319603485cb18c931de2e583b698df17341268e8298d30abc0fc4c6587ae0eda631c2af0535316e08984b098a70f741af4c518d8e5172625c015078d3106025838c966300bc0e64797845a051417c431981a60a3463281cc854f00dc08282a5803602820efd33d06c5054e26d92b6815b325c34682a7089e33f4017856f015a054c6258c4118a2336406681cd0f9e1f5c3e987d90fe249e443d80f502b2077c631828d090219ac62d415399f2054c2b7802f089e31bc3eb927918e6077606680f282a715bc0178c771a4a31bc3eb9279089e342c0ac8d3d0902476469a40ad8ade00bc2278325031e065c193832318d202b46928d4518a631bc6a087d70faa) (q (ReplayFast.packedGroup 6 0x113c4b58c19255e3124638496b8aea15dc22a846708de31c44b58c3918e9151e2ba85771996151c6388a631893114c1db4a638aee15d4624858f18fa01ac5318205199614fc1db8bc3805e0e5ca8245478b1e31f40358a6318ea15dc2ba8c4919961b5429f85470f2a551c60c83b7089e00bc5e14c7d833e0644075812c98e314b42978cc925f23692622c6810aea15dc3aa87630b1e3112624c52d0a5e353497c8cc2988b1bb4a588cca986b04a463a4c078aaa184a5cdc02f2a09298e296852f180d0eb61d68a62963f01c411d4a6380d6326243ec7911b6d21e6296852f27610eb61d6955b18e9134e22c83cd1af90eb62698d190ac631d43ca80b10a56016c62494e710f20d0c01781cb0f9e1f5c414835f06c2113cab486a30cbe0eb41e684591b690eb62b181bb12d636ec1d687cc90f314aca7387950a5a36146c795691b2613345d484bd1b211e56242954689a731d43ca8d18875b14ac29783af075a2e6a1e5c52b0a5e01cc1e5406b98ea06f4a62806b037a05b43ae87550a56148429284870e75104e3b387550a5e19542094429872a0e4c6c841bd81623122035c1bd00d6347467d87231a290d1e14d830080d731d40de80b11a324fa4120852b0a5e312468e8d1504ae157467d8cd500d648f4683406b8b9a0f4c8dd806b10f21f8c416927f07720bac2668cf32aa634320dec0b1298a3122058c1bd2a7e06f41a38d1909a610a4aac8c710b9a0934033855d18f600a41ee80b110f916a624092ae88530d1c26981bd2ab231c468c8c8918f602c42d4434789a60d1c0de95591a3210a464a8a63196a3294659802907be173412680670aba0e5c8f3835f10561e94286809294c7556464a85cd049a019c2ae8ca500520f74659839710f910a621481bc90fb479c38c887c8f330e5ca3a93d106bd16a62e6824d07ba00a42ae91e706be20ac3d2850d2981134e0de8c8d068e32e4214d559010255721a3c1bd1a320d1c2d48429191a1e6426995611bb51e66296852f0aee15d464044d394c655642698563037614ac29787990b8e0f0a531d55909a6009c2b187cf039208140948d628f330d243f187cd1d0619ac33182e91a8633946fd40b181620e4c63e44298b52173403381bd2ab20d1c26980271a32158c0e181bb0102098c295852f2ac20f141e18d0d002a153c9288d030aea10a41ee8cfe88530d24296852b0a5e2c7c58c8b1d08520db421387988b5306f4aac8cd489a7094c1228cec868f54fc0dec1bd18ea134c2d480271a32158c0dd8d071a3a094c53183d70b9601a461c8ccd089e121c1a34a63aa5a1e5610287948b53009c68c856319fe16a441587d919f6297e1278c448b5330e4ab48d19186a36d46e1845f0b511e560948cf68b530d841cb879489a7134c0148cfe89a7134c68e8c750b52326412093e88b5306f463a85a919fe30e468c855f1a0e343464c806907a2198c22f836319f6208441588270fc61e94438809327d2096466a8d2924fd21f6295851f0a4a113c0a6836327ee024a2d4c4d318ea06f468e95691a41134e63a81bd1a32134c2d484871a4116a62ae8d0719324fa41208a6319fe297c68844d3837a134c2d48d070b960f5c66287a510fa496467d4cc587ae01a42958093029a1482531c3d70b9601a4295882b104a1e9466245a984aa33ea269c6811a3215740de8c751872113c66784d3048233fc6838d111a1a326453186cd072e198c01d88271046074c438879303fa1a2c2f985a8999f172c6834837906e208a269cd07037a31d468c8c3909e633fc1eb80690d02157453188211056209441687a510f6343463283b919de024c92c84d3015606a499f4347868e1f3c3eb88292ace363c6ce83b70cc61f32666c52b0fae1f4c3d18cc590f6024c300814d0e32148a650c52f0831324e2b181c8990336bc97c8cce98db1abc4354c3f8bb608f261cc4832a8d30d65318d18980f15dc2ba8c9325f2329a5e1c397261521a6339886894c71e5452fc3d1072e0d7a434c4872969210e0d98781066a485497747959b2236e46f78dd708be559a268d3f706bd10ae2978414837b02040c88199085606f46448c8102e21342299c52d0a5e15dc2ba8c6d25f231f2268c3d5192234643aa8763190a1bb436684d10a6313ec52f44d18a5630a21f7c84307dd133e0d883e9a75a031a1dbc52d0a5e15dc2ba8cc725f236021d8c347108e034c3ca41bd876e10ac68c87550a5a1d8c29786ed14c636146ce8d9108ce1b341f48cc7076213340de8d8f071e0e546508d810aa20e121d8ccc7033e14b43b1852b186a266424492471a560b040948bc30546352a0dec577037a1b342af8347099a363caa38ca10762197c43487930b4e07f410084d087d336746c886cd08ce157c1a38c3f0a5a14ac29792f91b0215d41ca83e9099e13346c7834f248e551c6508d2b0762197c0e087cd11161a42268d2551949133e0cf852d0ec614ac61a89990912491c65085510252018415e92b087d314b4295852f180e305460883eb07d214cc29884d1099e127424d92aa94c71d8c21587550dda0edc68c8cc514c61b3c36681291ab9298e61c8a62999714b42978ccb25f2369a662cd19198a15dc2ba8c18998b34646f787630eaa1bb453186d50252359a61cc0290ac214ac2a385770aea306461c84710912553c61a882709f2555261cc0290a5a) (ReplayFast.packedGroup 6 0x4be676f8ee907263bf296ec4c722990cc63c08330a3171df429e4e43805e0d8a594cb290a122c6a720d18b1c9639041e78e42a56b05240a0844aa557047415f526d805e072a456c779115949663ad87530e7d494601792508bf717ec3e948ad8362131ca1a853c85571fdc15541ab83560c4c456481590aa2052928d48308c51e8601394ff0f420722923c071285948d60458a7aa44f11dc622521fa5f2491413e520d82460692902c073013947de3bc9122a3e701540fb4d0d8d5e34328f3c7530ec21bd28f1c2b30349011e02480470581476616f91d8914f479445351d985c617128e8c123096946860d991a0a3931fe4a3251c195e217c45714df587ea19746fa51bba5de485419751a18f024f8c19751818c6e10628b2c0e10899451e3a987610dd9448e263956f0a79434e0f18d62a1671abc36e4e9f8746012c6f64e51a5a614f2726ce51079e393272dc3d11cb50a9e0b682a69d072c8c57f8307160d37ee891914707a23a7a6fcc071013937d631c926d078d37ce02583889bd7038c14d4de7a97a0d7a6e1c5cb1b85074e01d81d2876304e407441c183820ec23ccc5610f31378e2b491f2863319ac18c4ddba51a51f23f4c24d0fd137662ac92349b87159c8f34d298d7e34a2532c4f514c92f0e2b08bc29a83009c6a04d0d8ede34326ddc3cf2a5d36e627c945a9b6f00aca564db58ac253d26d8c1ad28d136be25e921e9b57524495a4ceb8af633aa662c0e3198931c60d88c70988b15bc6224a6b89f629aa6d3c0272a59368601581ca9b2700a4ab343ad8ac20eb237bc3250ded360e2bb949c9afb00a4aa74ce38ace338a6bcc0b9230135d605993f49ae704dc9d54d71835e4f526b7c1b1266113fe27f92dc9ad30c8491344638ade118a111c24d0445359e24094b699a31e3419f411982323342612c44f1849358e08894c89abf18aca794d5d8d7e5202176c30d05d935560d5938686870d0c8e0489b8376226a197c781065d33ee01a8cfa9a97096ca1f4d43890a525a577c41115dd34fe29591a088c700bc1af43cb88c60f2a111c0670b9a088a69bc4db079134be9d982369a5315648d3802106fa12d2691d1b502093476363941e9a2315ec2be876a991707fc6454d0d89864832681c07100da0a0267dc21903a533de89e9165099a4562679c5530b7933be029838699db064c0c5817099d717542ad4cd78b060e2266ac04f034933460f482be992b033464a4ccf84324952666ca911997130454a4cc58332065c660d2e3053932e61a5858b22691b4e25e86d2996b32d41ec83cf21a532d685d83d3216532a62f2807d0a360f22640c62f0ab531c60549435264d31263c0920489c701ec27183c8988b00bcab24c4380e208f261ec7830dd930ee3c59518984b115c237846d1b3a4abc6c74a6b82661e52532c4b925be1ebc29b4a5b835a05724c1c1b128e11e560d6815e8da71de4a2c454d90ce207499243cb805647421d6c39326390dce1b9852d0a56142c27d8c2486e714b42958a5b09ee29aa057c25b013900fe4b58345076e14ac297858f085233fc2b0803f016201ac63a83ad0f2a02bc1b98c61196637ac6eb8d3b037600bc33583cb0f9a20841af83cf247a36e21e5c5c70b960f2c6dc4373815e163c01f8c750f2a01ac0588cff0ac225ac2148373189a3174621954b0cd6034c24a802f2a710dce057858f007e31d43ca896b08520eb40358cff0ac20d141db95730a9a06ec0178373104220ac41188450fb21e4c09486d3130608146ac8d511a46358c2e58de693071e541db94750986332c36a84871ab2354469188471abd1b4e0fe81ca8a9b0d1464d8caf197232a40e084950cd6034c22985cb0a99104e24a94a686e714ac1b0844f14c6114c2328dd886df4f44a3a40af92d60d942c7803f18ea10a41d687951982464c15780af074e1d9c3aa852f0b1e195420c40af8ec6163c3aa86f5085202bc6e4858f082502be2c784130a5a355436a8c11092a371a01fc03f188a33fc2b0896b085202bc9828d3a815f33fc622896b08521584aa98c491bad010616b812c807f33fc622896b085215840168361104e214441587bb104221143c883b7015e13cc2d4836f06e613240038041007e1b4c07781ad0a76216c686842d026630ec3ce436f815e16a44b584951a1902be67f8c4512d610a42b080eb033e064409680af2a6e3312057ccc1188a33fc016896b085215841b0882b0f7632d44138851104221143c880eb068a0edc296848b1a1a1254067928b06de0dcc216842f14ca260c05786cb008219ac27d8c71187a3202665c3b70a5a51d4664c4bd158d32d60a680ef0196033c0668cc5196a34da662c52d0a56330e338844c996b19cc6314c998ce61a8264ac02b2392072a646d49916a532262668df923b132061ca80ef25161b4c09981ad0f3a216c29d454d8a9a10ba638c7550322083c157833d05cd31166228c711b3a11bc6c84c7188ee11b46f74c45988a113c9578d8f08da375a622c46108ae364260cc0db020925ae681852f0a5a4be46604547806201c404d453f819e115c0794533841649521dbc5750aee332c2bb8575076e311460c43b792d615d42bb853f0a5a14ac2a38c710f2a19c429983b7089a0e5ca9b4c7d805603ca61ac1290915151e1db839712d6151c61a853f1893033c9644a6382da14824b5c5750aee))) (q (ReplayFast.packedGroup 6 0x38ec1228fc8abbb407471d83d120690f2e2b683ca9b5f13d46d754978ade57da9fac5e92bb910d635f8434a5571914a794da78ad2369a8f9c70927e93b1e35f94969abb1b1c9554c118b1647ca605c1171ab92f067fb8fe907263faa5ddcc0b1d8e12e46084aa395462f045dd8bea97830b141658bc097770b245dd55d3aba6462aabccf9303fe3c9a55bd579156d335e1fc8cd6ac431914aa7561f84023e0a7dbcfb7040a080c7854fb79eda07fc7db55c59ff23fa41ee8e2aa133160c2ad4f9da1323e741008f349c8b426c72283dd20f90d6e8f2835a9853444c74983d1227514c62988c28a333570436886d520c1465e8cb95c52332091471e561d84023e52763c4c31817303425e8c0a902f57a4235846d1d8d1f7e10387df102d586e2ee83c2ac3309144a351058d9a5842744d10507b63a22b0bce8922620f4488256159e3e251c80a5613a1c63e9c1008f3ea93f3c8c82982011f1d3cf6a4f869487ff160c1ff8df29e0b0124af94cbf8ade00bc65f4e099c1209247824e0f9e7a383aa6fc02f29bd58462b5802d08ee4c2434a560f9c76080470e560dac0e402ab05d60b1d8e11c475d560b88ea11cc81056099e3e41041008f8aac0f3c5c1008f84ac0b16140fa534d8efa4d3431f535ba6b65722b01cc49160958066248aa6abff2c1c1628af895472b0c55482c7154557168cb824723314dc69b8935ba6b65712afecb09143e0c145804e1b849e090c70d4f3d9e760f4479e4947966215bc01789469ef315ac7bc55fb819e118496455f996624ebc23155f78ace15847bb55f58ac615a42b7911eabe716140fb55f184024f9a93dd27b0ada15bc81055ef8cca1a4aaf6cfc5048e4152af5d05708ee3afaaf4d021203211bc75d42a580220a92af3d043048e3f02af2cfc92016090c79355e38efa484255bcab7097a2acaabcc4c72af130b62cf859d1859578601684772551577e129937aab4719f4ad155dd8ace492aaedcf1f04a638d2814d5db2bba40a41c8901cabbb0e541cb9010abb7409480c839320a557568b995d4abb33c9c7e4824720bd3efe7df82471e31575e80a9023072641028b9d1731f96090c7944fbd9f7a09348065175849245d47e555d59f7a40341238f16aba71df49a555d189f6307aae7c0e1088d57368c5859926953bd677a845f1dc1572e09984fb14b557263bf8334ab8f38dc80c90311e460f44928c56f24a157163bf863eab87414480c903109a6411aae0cff320a61b3c82b53578efa4d5aadfc1b32b7b1e0429e921526d51e8612287a0aa5f4b6ca9792a4ab77039c24655b9844e512226bc6fd0266140426b480ba84a202c9e0558da85614925eac1432b1929065ea8307062629025eaca71060a2f52adbc4390a5137ae17f8deb05f552f6a4b94bcab6b142429d49a7ab3a269c4fa55b38326066c03f91a2a6fb17741fa83c2a237145c39c49e78362279a880c68709861414a0e4e619cc243fc88d83df07b644029afc775060e35cc9be872893cf022c285935e9353010c0f049a7934e26a418689e6a87f17c439449a7860e0c4c4d3509da1321b3484e514fa12e50fc8a755b18baa1832ad7d581013556b60d9853cab5721fc39255a9843a015c0fd55a7a352207aad2c3751a39568e073844a965f0b1c5975435a86a14da4e7c9d300b60b1c4e755a1aafa12daacfc1b123ed56764f083131349566e009801d013556663ad87530e75545606e8488a9cb0034a7251b18a1a46c2842c7372a2939268568e4907ba4212a0fd557283d565e15e820f0581565659f95938be22cda868ce5721a20f4485c55918b060e32ac7c5f11b71563627884ef087614a25c1cb8709f22e0aac5c5df047d5186a0a9460aac719ccab15589898e12f45ee55879a1a28a2ac2ca2506262cfaac1c5dd078d56063b487672aff01bc03681a4aafb013c1c4557b8bbe08eaabcc4bb159947466f991d0aaef01e40d2556f8b0637caab4c29d0581559e24584910ce21a82ab2c34f0911558e44f848caac31b3c8b44db18a1213e45c74ad18a1a2b446d8555d8be617d45ca555b98820e9aaaac7530ec253aaaa7c57b0b81552e39b86128c7315442aa8638aa932b941d58aeaaa8f0d3c1a58c51123554e650b830515b954be0a2823aaa5b16e432b55298a3a111a21ac435096554660c4833caa0b175430754ff8a162b8a58fc5df163d53d62bd85be900f0bb41868131100d53ce2bd85bc9def17543084c818c66320272dd0d51cb642fa772cef708a63b92a64c34f0696246c628890ca97b50542ad411b896612bc08d8388a82b0d3c1a584ae913f0d3c33e855a85ab0b54a0a81e3113d52de3a9876102261bb433884b2a95b0b1c859549d8e0604dc26b5499898e12ec5955497886a4a12a3cceff28f2381aa40c2e529e151f605f81a4a8eb140c2828b22a8d306b4a3447958f2a14daa34c53710ba023c3df8a6aa8b70f7c733530b896a4c2c257545980ea08ea9f5cd7327d635d21f8c0b302160fc23e2c6fd02661c9c3e2815ca36346c439443f186ce1ad41f8543f8d9e4532a0fd25d09194fde28783e586a20f929fac51b27094ecea1a853aa75b1de429e53ab8116286a9c3c01b002e02fa99fc11d05814b8608584a2a4574b8429d4ad1a45614e2420c77915a11e56915879487e321041f84e63879a398a998c50d062646ea985c1170895) (q (ReplayFast.packedGroup 6 0x4eb2bacc78526255d5e2f88b6aaeab044430140078cca001a98cd319000945d68ba9292916722cc794824f1c794cfe363933ea8bb08ac90c53ab8aee51724e1d3ab13855d4e2f084e107915d46692921707895d3e2a885bca53f1384b1d47c983f24a7c026828081ab03543e4574d8cc6528285dd0eb08ee42eab3ec6bd2cf95d2e2838c48a71306bc187808927115d2616f9476a6e70c149b9415f82620c340af574780c226d2ba2c15529655d0e26d8d42ae830204b9fccbb01595cf62a885c2a7f314b49fc573ba5c60a7ab66c4911a6e12327eac143087613aa6cbc56d1b2d3dd6a1e82fd0e1e1a920bfcfbb1faa0bac7f340c980665b32061c0c302fe03227b8cf7508ea11a47b84f759eea11bc7b545ef8d0a17bc3924c578eea04cc2808c56a90f02aca43573989ee0eac29d87af09b15cde3c68338a87f1dc4a1f57358aa21a92abbc23700ea55dab99c2cb26495cc63ad87670ea63444919534b8efa4d2cb3553c78efa4f1cb35572f97165a745ca56c981a65b22b96c5d907915cae2d9855a8c7f156447a897512da25cc4bb89710b361a1c34f863e97a32f44591830715fd2f46188830317a13de62b08f78ae53037425957278a9e16fab92c5530b7d5c8e2ab860cae4316dc3c482db0de95c7e35e82bca2b71af490e5123a7f605ba772d2d70ca933161f98e9e95f32be458382c7164116962bb85a4912f00cc691816323ad0fc61f88eff222a11848ad43f19dca11b422b910e85eb0444193876b05820bd466242ab8c4a0fc20bec4c70ef2167c16481db2166448c44b817d05553e0e16281db1f055c762e68600978f2f1c6ff81591c590a2e52c850d1845001e2bb82a30406169c43987db0fe20784003828aae370e9420a57198e6e3962b8bc14301d15c563c68654a42b59ac90a95c89097215442557138d32156ab88c3290c6a1daab87d2d70cb54da60d69368ae1b15fc1c2570b80660412b7ec1472df95b5601896d4ae131554352570780ee0f1ab82c13f036a05c2b7bc4072dee46cab80c14927461124b80570382925c0638a82fca53b1aec94e489d913a1b62b7fc67125095b861a696e0acef1d4c3a89676adfb050c01056fb9d8e156aa79c7530c56553ca79821b0de15be62bf94dcadef065420084f0adeb18acb15876aade7065427856f18e1213c29d1c14927455bbe38687110ab55bb631591b2add701ec1e456e98afa1afc2ad56e78196528ab72c03903a95b8e2eb85d909d15b862ec855aadbf153c308567b8f1259eab6ec03901355b6e0b694beadb311dc00256d789064ada0a9c48302a552fe01894beadab01cc01056d380e20082427c845109d5b46036807323655b3e10d8062ad9b037401056cb8d764a12b64c66b05155b1e3c38338ad8b137c22584470d7e4fb2b61c45918895b062e583b8ad7f14341898d6e866306cc19856bd8d2e3202b5dc3270d7a1daab5cc6070ab55ade2ed86129a4b01f469256af80aa5abab5ac5ab0ab533a60088ce8a2ff45fc0fd56b3ad6226fc04789a4ad63022c0468a16a75702349d556af8b160e22b56c6c309695aae31691bf2d275a4c13f56a98a9e170ab53d2e305315a960fc82b50ed55a8e5c3969d16fd52862b694a0a3c7478c8df56a1817207e2b4fc015016a07e48df569d8d0e016ab4dc65d2d2a0f1ab4cc6790cea1daab4bc6bf0ed619e425b5695816a0a02b49c0b5047955f66f6857f2afa01548df56919a062cf2b47c21703a15a36337866d0ed55a2e0d483150112057ab44c78923f95a1e0d7830306655a1635c86b70ab55a0e304855aad031e2497d86b70d2e1bba9b6c1af26d959fe84f90a508be4202b3ec2dd243959ee35d86ecacf31aecb3bc375253a066c20656758b6a53c29b6d36d018d59ce172821cace316c489a530b8e121c143ac8c3d0d3a4c2c1bd9134acdf4bec32a566d8d3a30f2b35c77d28d535a61df840e8fd7166c3bb80a924521fac6b45669810205bab33c3a1268159963bb946b10be218444c88830dae1d2c32056638d2e30f2b30c1712cbf0204056565d8d7612d2221c44309e14bfe2b588650cca4bfab2dc687170d596682b905d08ca4082b0fd61f2af355e410282031e0d595e2c3876aacab34442de565381fe03e419492f7034a04ec9de565184863f9ab27c02125ee012414151638b322a6a661c4911986122a8a2c1af066518fe8a2916f099a458a139c61f0c7e1fac139564da6da0312b25c02b039603b68e380ec9947328c30755eb8ce21112af4cb6f15ce0c0c5b04817902e57acaf4564996d20c445c35389a7120322487c90f0041591e2a8957cac17582c80d905d08ee3b02b22c54f0c1d590e031804500961032b0fcff72c3e3c52b20c38b009e46ca66dcadd19b62bc2b1fd04b203a1184761563da03641242308ec0ac7717841e156398bae183ab1bc51d0e8158d63ad874f0ca94ff63ad874f27f958ce2d69134ab9b1ddcae656318e9e1d64376562f8eb21cb461e53e38ef606cc99284c727c558b63ad874f0cb158ae2d59134ac53044416056278b5e44d201fc03f1a3103de3c4865a81e315bc23080cf2945001607b800501e158962bf83a30b8148462a785d70dd616fa84cc18d237d2fbe3be81ad24212f1e0ab815b1d712a961a59098948f291c5e3830d17dd283e5078aad061a2a92b11c477128d16762ce863cabef) (ReplayFast.packedGroup 6 0x42ca1288c6830f0c7c3ce81870f7a2024498894b11560c7cbfd826b06821bfc186815f27820bb4144893900b61dbc357872924821d3431087e8820f0c7c0d487b1020e042c461893c918f5fcc4ca48c386960d3c25848b7917a22dc461808b1229230ebfd89172872247245bc8bd2ff6053400e8013013224e40448557069a38cc717943912ee184c1e78e3c90db4f2c49945f5831a22821b3cc3b11a109ee45f8c511195068e49981a327b230ec1b3827b00c25c9213dc8d106ce233c13d859b00c222e213dc8d104f623242ac834f0bea457c88c845f0d4645ba13dc8cf0eee5fec463861d069e1224340827b2fe6232a13dc34d069e12f43568cf71bca21b413d88cc86cf5fec1b388d119e6233c461859908364b722fac50709ea22dcbf488cc86cf5fec46388c306960d341a7941511960d9c2fa88b7083644ac8929129099a14344668d8d11a517d600c8013036e0b8403141a39266068c93085f48c7f1de43be899c8beb17d40db82e111c218fa2facbad2fd25fec1a5834f0bea4c0c9e2876d0ea21e2c4ac88f711fe240c47e88f3120202ac30e89830dfa0c7409b81b110b6218c437879d0d5a041c25b88fa92b35c94bf4834d2e4610644ac8e63132e25f4a3789729cc7398c4ba859b2081398e2f8904292b30d344c0899b28de25da2fad7e90aae183c731891d133e25642fa89769cc70d3473197e116ae25ca731d7e90aae183c4ac85f10be624524acc34d069e40dc826905b2306407a470c559069e1a8424448dd83624d5a46dc1b7067518feba493030f16498449d8bad2fd25fec1a6834f2e4a18fcb9184192fce454c88383cf2265068e499801d0026026c0d1427b8df213a20d1d17b11c25fec1a688db12b239dc0d1841911ba022c73d8e631d15068e3c380190aa6182c74081a32a325cdc4508c692131068e00f8019003a155c2a996ab047a052c0fc9347031a068c0cd833f056a09ea740c60b003a155c385823d2fbe228273bc34d069e36324acc5570c265c8c3c6862d278a0ca42ac80190aae154c4509737031206340c89419237e1c5cb524795811606a41a5834d069e142c4f38e811d1e39a473b87950ef21dcc1d5849508a626844cd8995131a1aeca2948dba2f617a42ab88db2796184c4bb93c512b21bfc18697b4a2f70d34c0548e1aff60d34470977b22f60b542ac801f003a155c30886130536546411e96ab268e06341078cd0afbf06349a3517b91c245ecbef93a52e455f7ebfd834d2ef739844b9862d0f1a229498985b90829188e3119424a2f75fec1a696c70f0e0cf40c4818d283245ec305899712fa5f7c4b9517b869a39848bd91bf12e523861a6980d301e238473089772d8e1e1c935917b067a1d6cbbd48e18c764f2cb9148dd869a237446d946f11c1603e31d85570c22603aa8cc7872a324a92c07c34d1cc225dc3c39394b01b1c6431d834d2e46602e7308936b013143428288deb00f089c1325805844e097ac01c0812765600604593b2ab9b131cae64729861a1ca2bffc69d2ac95ff604593f0aff718dc1a5834d017a103abfcc6bd29e15fde1a79168a82b1aeca0a57f586960d34315840ea2d3455c889845f22d15fce1a5834f18b55fc61a791572226118477d57ef83622992bf6c21924995fae3158406afd304fca0c57e78a1e13f44cd57e5869a39844b657e389ee25b28bec0bd22f95f8600e801301395f7e20c946eafbb15442d58ee4afb719e422257d985ba4d92bebc5f126995f568ce87ecafa7044c161812cafa306d4a2557cf80624d02be6c3132965530ea6194b2af970c1c8804bf3898e13045f957c9a7021fb49d857c78e1259b422557c5ad96497497857c38e6a1cbc3b5558dab1a14a2be0c3f31a795efeb4c844aaf7b161c36394dc82fb1abc0be53698262142c184808f26d15eee0d684fb24555ee61838728af6f4a14a6e4a6789ee142c2818a66af6b14340d6938caf67161c35d94dcaf63343c1cb8cfcaf5f0d441cd57618c5655baa91c34b06f6548cbb057ad8baa175c3b5547daafe51f2a41c56f29055eae33886a4af531d4419f57a7a51a156c2ed828093fb27f426189faaf4b1d3c33f57a3a1b642d41ed8e52af431cac39784909ee31e0c37a4eab9ee23aaabccc7ed2b065e62bcfd3cb05cd5e7699f979b81ce4732846c3cf21195e6632e827eaf2f3d247b384611d555e562368b9a822f045cbb05793806209a2bb5c6f50f061a92afac6710895525e05b976a9e9f57d4a4b8f4f0aba3d32bc8c6970ab5520e017948306c146f60da965302593b660c6812c9d9746f4bc88ecb08d63b62bc8c46d08de4302844c7ed0cb92b3626184b9159941fe83f845521115e3e77384671dc15e3611d82370bc60bf2bc5c24101395e26030924cada7012c1a580312da54c269848692af0f1e24b8757858a521494bc1c4db09195e065ea8524aeff006c05f576d8bb65db2a2ec55528b95bee1a5837b2df55df625e8be6aef7063414157799a060272bbbc34b06f6045c25984410ab55dd601485610aee379abb9cd0301415dc6134807104c15dbe3a887610cb531fe1758c7f04495db661f823900ea0a0abb5c3c123652e6e2b78b9aaed31cdc30657678c565642bb2c6bb0de95d8e822903d08d64052bb0c6bb09655d7e0d684fb0a755d762ed825b18855d6e1648b4cadeb1e0cb7a53ad8362))))) (q (q (q (ReplayFast.packedGroup 6 0x125472a4321815212ec3c0831b035a04cc22783210f3a216cbaf432186960d3c24c849d13390aa60d6814d020e24cc41f8c3b125606e4190836701520aa419d852485530b0c16b82a912a920fe4998c3b132513660458c7087df5fcc27983ee89ab0d2c1a6834f2186125486743ef926e06b409984d91266135461d83ef132513661d581ad02661e0429d885b10a630d441e83ec89ab041c4998c3b12550fb626c84d50e9212541f643ef87560c846ba8625016620fc1f788550932135261ad7f3127926764ce90f09853041c48f499d86960d3c73a8f550112251a41cc8391e45211eaf68f2290733f141228e36899b06643b541df805e15bc0ef43598fe620e41ac84cd1e6e42042b7802f108d1336266834f186a24ea266c129069e1334bf8845d08e6442a1acc99d06b233dc1ac8129258e24ea1acc8390fe60d3c79b9081213e42942b7802f0cd6117c34892a911261f644d481fd06b126763f98f2301e209042ab900704a2552c82a4847869a0d3c840909f211e428c8ca81de899b0d341a78edf09163bb47798efb099a116461441df879a077c4234839933a07f43f980f10032154c791820520a640f442c83a51072517a4d4c56f24d9267680c87f306960d3c7919047204a15bc6da926d20a61f3c3f896c905420a8c7c7821325751f7615187dd2d91230e379805a8fe703c4120801303ad1f763f987dd11851f9606982eb051a1f9493f431f827a0be2078c0f10026075418f857980c224d218fc0f1043207061a59028837b431c1c990e281e30d3c0de81c1203215e44d4835903fa364c1c9831f213e3cdc723899d01e23a0218fc1fd06960d3c10d8129063e45640788efc9b270d2c1a7912d1eae422c09480f11dd126a62bc9019037a0e3c2a9834b069a0d3c4d48f5f1e6e0c7c1e8821b0b8604a43749797258e25b24d4c1bd203226a41c98579071e0064009834d1b2644f4b67908e9b2706f41c780190026476c80c856f005206f41c785590032004c48e87d71052364c22780631d1e04a417286a311553a3e2bc8ff29d033b2410d8efc935340642bc81bd071e156400f801900260d2c1a7912d1eae422c031812903fa0b6410d8ee9053644bc2308db720d515e60de834b205206f480c8559003e0d2c79190250ade00bc1ac81fd042607247c787cf008615e43ed81e105420a8c14d8fde86b30e3c1abc0190026018a18fcf5707263db2166c31f06360b320e0d019002606f41c7801900c607f4828834b069e0704959845908e211cc1ab8359225a457477989a903920e4c3e791590fb6084c7d980430af2078415082a3232641ba0e0c013037a0e3c00c806303fa41441a6834f038244dc7b383cd196d07061a69031002606f41c7801900c607f482883cd038232de2b7955083830e3c00c8013099a30a41a7848b0252018c0fe8559003e154c1a58f5707263d847b682131e16010c7478e17005201a474081c10ace3cb47b7829b22b632da747c4cd18520d3c24581012b353a061a58f570af2010c2ac801f005201a46be81c110423cb43ed829b05420782614c9871cee5fa4c04898c837b24dc61481bd1d1e3a0274bc10109153a06bf48081127e22f427b8e809d1f06f404084f3117a3a066798e7f836250d2679c0ab19e6399e49c97fb123d06f649b81bd1ccd39ee27992bc837b0d3449b898309e639fc4be8c290aae06f4309860d0c9e4c0c12f893312960c1c3ba88bd126214d411388612b4e247a0dece7f069a25f44c1851d0e6e1cd449d88ab037a04a49954901869a240488b41bd92661cdc28e84f31a1e24d449d83a5115606cc29b80eb02c621840de91d723524d4c45e4c29926e0d3c6148e7b091a04a4acd8e7f126a0e9437995c100b539fe1a696169cf730a400f8013020a22ac49d4c29926e15641a68c292b36260ca5a897c985324dc00e8013069e30a4245809b0ab20d344be87370d42399c6f2834d069e0cac73193a30a49399e1a690d09cc75f34a61497da8ae25f487e83d71ccd379661d893298530074009834d090e026c4c1cc29130643f41ea8e669b1b04144554cf7825222aa679c0a9117926a61a7909f02523bca4cec01d002654724bec3cf12f9265e083823a93070f341ed8e7e92fb0f7473f49698b960f3c2fe49598d7a5c82497c2d9053524762b781c892033a5c1e8914091fb187c30e88f392425fec4b448efa0320f3c81848e1a3e20d82465c7590e9e1bc2461c579135122de2ab861091570d3c97591171e0211848ae486d8eb21cea404c58f0ca91ebe04680c28beb255c628899489ff0d341a796f085c306c49d941a386960d34bf5410b8a1a06b43b984b909fe1ebc29c4107aff624cc0d184f3117a041c08585f511ae24e44a2861d05c223bc981878b2a9a166c02d47e990c64c9a170c8bd128a5fec0db84f30aae4984170894b00b61abc3f4890b0c1e17cc20c90428fd31dc4bfd89390c3a4f14498948b10b64c9a3a6c0ab0c4306c499a45f5854217d45d693a511a917d600c855303fa07e42fa91be8217041c0858932851346a4430853a8217235c0859294830f0ad40fc410b85ae24ba083c933034621b445e97fb020e02ac49c4107916e4f1445e84f3020e156400f829d125e06e416b81112f520af2083d3c5069a0d3c083812f026604c44af84f10e9e4c02083d3c50352041c4338c3b030e) (ReplayFast.packedGroup 6 0x3c21d9c3b30f1d0d9e35785f48643034407887f3108d0a1ead5885c81a35fcc49e84bd00b60a1c46b893d097203441f7894b09aa24ea068c93d097603441a7849d0a820c84244848b0d0203ac1b38967093a03441a7832109121a0424580eb06ce13ec0998a5b0f7e21742a08287003a004c1a58549133e16d41d388d30822026c4bb87951301152699388d286cf13ec0d687730f890c8624e8541035a24f425d84b912ca0d9c19089892b1e25b22a0c4d5127a12e449d44d581a25ffa24ec4d5093a1e046f244d5927a12e4068834f091224ea24ec93d0972034424e8e770d3a261a24ec0d10ab20d3c352848b127e1274286894a893b03ac340834d069e5064274812f0df2296c3e188a90e4e252a24cd1771dc2115c8864287927a12e4143893a86431dcc27c80d1069616d41d388c9082206c46dc89790bd202acc0197e4855318749b8428781a20d3c74b415188a23b72068d7f306420a1c4a280d1093a0544030808109e60074009809b093230ec49981b324b6219c40e93f11172223c45f4151afe624f425e80d105520544471449d81a20074009814d01350a1e00e80d10026026c0b588a112661e042798081117a06bc143449b9e2a49447f441518ab205b428e8150893305b40b597d8892f41fc235845321410fae33587e486db06d40b7833b832604b2068c0d100260754bf98061064324d425d893c81a74a2c24a80d30cd6213c21742a9897212f44c540d589e64eda068cc35097624d461a84bd097224dc19084f30aae0d3c068860d01aa0cec46b40d5926e30d415484bb097222f404580d481a330d425e84b9126e13cc1a58497074e104406881ad06da262c4bf88d10156022c9d983eb0ee60eac4d0851713310db645e8de5011606b43c0828799e64eca068c8bd126e30d419084b9097a0d2c24b83a70c9e0db4068828709e6126497880611876236446a8933058a312224ccc35097a12e449b84f3069e126419dc51d1a7e0cea24cc1b1186a24dc190834b092e0e9c3278411097217a4068828709e64c0c49987810a76216c42e886710a621fc40e878125e2018424c8951111e23e224cc1b509e6146408092c7261e1a0424c899b130235cc4b144998e4a1bfc37e895e86db17a44c588d111c606c428e8519020206d44d08999261e4c0c6dc836d12c1125e61a84bd097224dc19085e909e616d4326864b1316068c468897f092e022c471851d0a3204040da930313422664987893326be258224bc34b069e3a1c24a8e7287df0c4c6f243ed8efe19021a0c0ab015223ca190c34b069e0c841f7834107ae125c732432186960d3c1f6832107a23a4424a8e78892f125472f434186960d341a7834087df0f741e783ea87db0d2c1a7910f092a43d21f5c34b069a0d3c73884951cf90ed61e890d681a35fcc49e80d1126d0d9e25c898c81a312e449d80d111ae0d9c2ac83b506ce034415488d7129604040da8c3b02de24cc09e830712610ed6080815086db0c1c4994367897a0d3406888d723e6147427984b906770d2c4c589870976259461d893303661e0419d85b5074e104429d88c912f2218405587aa867724cc3c081b31312496c42d8861107a214c8d4888306760d9c4bc938307d90d9e49981b31312496c43091a92ff6248c8cf88c886770eac4bc97fb12462324a4683d71ae10c861a5834d069e44e424a912681a3034425e8c348553135419d83d10641054635092c681a30534bf9801f00260d3c06882a906ce135419d832107a225b40a88453020a3b4a1b3c14d069a0d3c25c898b187624cc182836712b50aa60a684f3069a0d3c4c28993187624cc154830512ba0d9e9d18520855330ec499878102a20aa44c781332f750aa60d6834d069e4e8c4ae8131245505461a7845708da42da068d7f309e60d341a782a901a2263c0d693a30a2e25744ca86ff05da1dcc1868807100a03ac45192c70d021c9a068c2a9089e12ec068833b01ab00742ab834f01aa125470a8e65128e09041878243020e08ec71340d5803a155c1a58e5f1c26251c1218241061e265c71240d18976113c1a5834d069e034406a815102ba0d0687d849521dd05461a5834d069e3d4c24a8f5c81ab055425d844f0696035424a8151090e3a9c0ae8eda82a31254227834b02a23d1487b824f004e5d320a8c069069600a41e8835d104220b41dc85410a924aa47ad824f29bd035625d844f06960d3c1b3848701aa3d540ae90f081ab01a40aa8151097606b41a7849b093a03543b98315068200a41e8894706ba3da441092a9105a55c21a0c069069e3d1c6c59111004e1c6c6cb94a10f9e1524416953b077503561a780d51e8e4444013856d1e7a365a06ac06906820d3c01483d106ba2084413882d10e20ee41da85410a92152c1b683eb0d161e3c6ee80d486cf05541a78edd1d520576127894681a312ec0d6844f09e60d2c1a784d500d20c8401483d106ba2084413882d108a21c41dc96c10a8215242e785d101a24e3434590df12ea1a744bb40d1835a113c2798495092e10c46b580cf01a2057476687bd090e21ac86587730d150c861a5834f216e125485842a987de04cc26597f309e606b41548321132625ecbfd8925276e0c4c1878305132a246c4ae869d0f061c2c961873b132217a430f934c86435fcc265813307de0aa4733832111790cee1a5834f1c9e)) (q (ReplayFast.packedGroup 6 0x4ca0b87fb0fee1f84409820703b624a444781068a1f03443f9949e8947034405087f30b6a527a24ec1c111e222e400980a10d960344bf988fb01e20d64a0b87fd11ea1eb43d7434f8a0631221a6c78929d50d063c0854c8383028416e801301a23fca00ec6b50f39004e0688541069e004c1a688cf014216dc0e084a28027034400e801301e202741a0808d1c6d0d0624e81af01a20d04932946c869b143c068849d094651b443091a9035e56f431d838f003a155c009834d083a02743088e8d122a23f41a0935704aa0312287c63b0e362312251c579069d12766f280a0869f00640098063069e02842da82c301a2006400e85570aa6004c1a680f10fe659d437982410d7a07e404e8fb711ea25f4aa58982869f0344078849d117223fc0d8877d0a960d3c47497fb11ed127606887f31e46081482983a520790fbe3c485b70ddd0d3e05583e886971ffc3e843218eb61cf218ec66308be528213dd1ab103d068e3b985388143028449b41818946060499d40a181420c740d180a10ab20c84351827a863b0d34809427b869a0d3c817834d08be40e2050c1a30a0602841a6834f04f64e8c498427b863a068c19080d10ab209ec34f851f2fed09ee068871b2ff60c8400e855700260d341a5827b06ce08ec04e93e10a42260a1b3c70b258509ee38d97f5014a028413d434b8ab20c84351427b84f6230218ec31d12710cbe35782c70db50c761d5893e84f7034439380f084431d6439e40a18142068a098d7b9266e4bba097cdfb1d0a440c1eb8e6e814324dc050850f0ab20c84097869f01a25fdc49b80a107de1a1c2ac8321025e1a7c29480d1026224020bec6ff03665f2a050c12f12ee04bc1a5834f02fa31444ca83ef064226340508daf133504c60b688aa814304bc190898d01422394110834f02fa04c41f78367063a03441a68c8f065e1d644c087790a6a216c433886b103a1894496810721a65ccc481422189e65fa4bf3417d825e0fbc190898d02fa08844cd417d87de1de40be812f014223940988367063a0344bf4832f09e6260429a885b10d618944968107060603c20bec12f12ae0284472813107de0d9c18e80d104f65fa42798779065e260429a885b10ce21ac40e862502fa24b2197c12f12ee0fbc06897fb125a234c3de80f084f704bc4cd83ef06422634110cdaf118d05f608382c7065d04c61a6834f0df21c0c647899a8143028418683ef0ede1bfc09880d1035a46c456885e9010205f2050c12f029a0c84050852704421564190869f01a25fdc4c6422184421454288898c844325dc289896c81430534097832101a20074009834d0a521e54a0c86f90e9e062424e822104f6028473044ff996a435485f83cd21d109ee068855704f51276182833d126509ee2a0861284430fbc190897712da06b4880417d864204bc0a6852907de0d34bf28e61035a25dc1869100825f05f41a78d3f025e0c8446f801301a2156400f86a31b1904be49b83ef0ef20884499830502fa13fc09789e7117908860be8e7709e622f419581070116247c63893d91289068e190893a82fb0fbc068817d01e225c43bc80d1119a06c43de853d124e219c083881d2d0d05f61f783210c7e1de424e810712661eac6d7801d05d2155c11f8617026e1c0c009809d274a4bd41108779003e006400e8013122a241445d954711ce06c4486973902fa245c0d1890e84434bcc00e82e90aae08fc1a5834f04f624844b788f5044231443e1894c84f74bcc00e82e90aae08fc13d97f3124909ee06882210f7a22e413d87c383b63dfc70d8e088f7b06c49d6808d14751eae00e82e90aae08fc30b80d112da24649b4926111bd185e00e80130c1622840db809b04c9127619087ab01a24bbc42d886110a646a430b8d73093a5fec3de8923103e23223dec0d107de36bc2a080d110864af416383032991185e19087ab0e061e1418e83ef01a20d2c1a7896d1b5e25bc628894d0d5e0b1c30b91bb0c160c0c48a47ab89ea5f8a24ec7030f0a0c741f7832101a225e46d7849d0d5e185c163860b23760c0c48b46178ef24bbc42f885b113221aca56861710111e7621092e08c7f18fc18e83ef06420d2c1a7871b12da25cc47e8971118a36bc27a8703264e25bc628885b18da25321f7c8d107de25d4190898b0a0603440d8853710c246a404693d512565fec156897e8f2b0d341a784f119ce13a2393c08d1cfd0c86190805a8e4b167c164959e8a9b1534ad6471b81a200742ab834d01e209043088b3d12f917462b083ad0aea4cca190c0d10ef222f4a358867103a21848d483ef04820074009809d0642174446b85f5820205da2e8c1b101124f5448f8107061e4daa190c0d10ef222f4a35886123520fbc19085d109e614740d880d1126e24fc46b808d0bea4f54614468b8c561952247c51d091d17d618794688ba3145c73b41a38822068a1b3c34b069e1ab41b345cf9f763c541238ff886430c844a5454b83624f1a190c0d10a820c822a4cfbb1e2a09147154321864200742ab8549020e08ec4998559003e242c18583151262235c09e944905f21d3c14d82d726551526188890a864315242ac86a1258e24cc0dc801d0aae041c11d83210252334430745498ab21a840688e7b2ac902860508541848203c226ac30d25cd12761a5834f129e31444bd427b86960d3c13d43ef81a2) (q (ReplayFast.packedGroup 6 0x255e00996d492ab004cb77495380265ba24a8c0131dc9253e00996fc929b004c891494b80265c3a4a2c0132c9d24fe00993fc927b004c9fd493b8026589a49cc0132ce124de009930a926b004cb15493380265a02498c0132d0924b600996529257004c9d3492980265af2493c0132c65249600996b49247004cb5c4921802656ca48fc01316ed24760098c809237004c67549198026504248bc0131bb5245600993bc921f004ca17490d80264a32485c013288d241600992229207004c997490180264bf247fc01325f523f600992d691f7004c90c474380261d0a47cc01324e123de009925291eb004c9244179802605e2479c013226923c600991a491d3004c8d148e78026469a010c0130041156e009855a91cb1974ba8961b2d29238e33c84dd0899237e00991c50bc65c4a3e1c7890f8523660148e1891af1aeca7848d58eb6196a266c197099904c63ba81308fc31dd43f0461d859618722a0c4670a81077e22c81de87db187c1f647258d5e1c92469c32b1cc523461898c56919f1da4b9848cd8e12446a464c1b32429231e017891c918b1e04ad648c18ade3de2221c1af2b91050e0a18442917f1adcb3148bd8c5e525a45dc01325ed22e62a89562916f0b0c8cc48ab8d823762454c5b72901228e3bd94ac911f485c90f4855abce3c7a177c13705dd213e71182431c15007e3be801e909713ec9164847903a355241fc0a905c120f609f81b5284d19ae01494c0863319aca678318902749fc92b8b30836f06dc94a813f025205ca404c7532809201e089965c8ff73f6c1758fc08fef02ac9b647f38a1a4eda3f2cf9f215a080479c40d18596166c06842a9835e0aa23f0c30722891f1642592de8f8716d495047af8a164eda3d5c2e30d4d1e7635d93ed022606e4171812d00664d0230ec59b0c3909ee13d946c8f2b160410992b08c3b06cc30e80d08edf01cc8ef47278c8e193cb46471b8986332231fd3810c4b5ef490e46179e46115c79045a78aee158c10085a68af315bc2b08f268ab300b498d4553840236da196c6b90b19042e00980bb016e068429787890c56042c19685510d6e5a64b4692e30cfe44d4b7793bd0a22123428f4511831a06540b9432d821602ec196851108220b940c681950252018c018816e8a2318ac3c4865b002618ac05d81a10a5e1bac2da85ab0716101c2f0855a8a1f40b481f83cd20290cb6009819b2cba0fec20087890a5e068431586bb0ed64a7408582e305ca0b0c05d80b7031a065432d93bd2d6a175cb2180311d1a05c42798c4916d5042e0cd810b2cba0fec297862b0f120684b6596990d760cb224ec78126d90cb600987890a5e0684315876b0cb65ad42eb8658821718ac05d82e50a5e1274287841107ee154c196810b0a221494031803116ad144600987890dee1ae435b966e82170cb42a9850f07f6104424e862b017a0b7405d82e503e6065429780130f124a0c17182e505ba0b0c031801105360bf495287590e2628c42c686ed2e26042c624974b05150cb62a9850f08221274315878901760684052852f0ab21dac09480130dc21adc35c82e305ca0b0c03180110062113424685210a224bec29a832c8ab314bc0d082dd0c56154c28783fb017a02ec17281f30ab1042e5f48bed148a2f940858be68ab3004c3ac858d0f121954bd6855b2d1a1bb22a9c50f093a18ac17182e5058602f405d80b70342066c0c6852f0c9a1b8c3758ccf0aa6155c42c951b2aee465c5718adf28aa31222abc0130e1e1c4cb5a45538026068429796f48a8311ac22a910c8a73119c2328451222114d65e392ec8a1f127431580bb016e068429784eb0dd616d42d5838b080e17841e444eb8c5603da24ec013093a143c29a87590e221c34b5a853905ba1c5405e80b7047e1be4315878901760b940f982e30586029437684eb0a525c4c2c6925506ee0fec32985e9065a13cc62485410a9b2d6c1868b788a8315342a08bb915422ef425d96128a9b5ed45f645419f4615340ed85408a9b2734a1b8b4689d70b0c05b957509d647e413344eb80260654275950f0c5602f405d81f3016e0294b5c97ab0b1a3f541bb83fb004200c4196854d13065e8c2858e631c42283c59981db177212ec5de454d8a96398c5b5454b9ca6436c0ab8ed08a832ab4a1b89b68a7318ac3c486130ca914d6009849d0a1e18ac3c480bd05ba02ec17281f305c60b0c05b81a1032a14bc27784f10dd61dac27992072d321ae4bc085290042113ca17805f2f6600d428896b92052580c91c96492bca3c5c7eb8eb92c1a36da288c7890ca90cb6a5989a50362031c8d48819065a28b2287c0130c561e2417280bb03420654297870909de13c4375876b0a2e5a6435c86bb25f64a8c32980110822018a24ec62b0f12068429783f7093a1bac32d44a3835a142cc00449d87ee0ef438680130c561e24b5a865a86b313c427587090a510d5e009819b016e02ec064812c840f2e9c1898a32838328545559331159503c6719901307ba40da068c77f26c5004e068801301e1041e2b583608027090408380130c7622da083c0d10fe60286791905504a2401a00fc1b127b500663c49312802707042ac801f0536028436580d106b2006400982e520cd006624e80190382154c0fc83570946254c00c81c10aa607e424e835701a20284251850f0b1e5fcc4c886cb06b2) (ReplayFast.packedGroup 6 0x34644b5803d0ac20e5c43c83a1085214bc6568dd900d514be01e820117350ede2978e9f1b460ece297971a837700f40cc8d151922114c6d2419f837600f41c8874d033e0ecc1db87f1074a36cc641953f1bb2159c6e747f1807a0e442968b80876f00f41c8874d033e14b45c08061074a36ccaac9573249a1fc21d9cd19076631d40588129076e1b5402d43b79aa255cc62743b3807a15841db8391184a0eb4964887d104106ee01e83910e9a066429687631702276c0dd8bab076659d242bc04904264e2a3f8c03d085232b462c961919c11d36296852f173110b601e81991a2a32442298c250b52215a214c03d0332345464884530b52371a0cfc19f0a5a2e320cfc52d0a560eac5d4403d9b2200f40cc87550a5a1d8c0cf84bb098e016c37883b385c60b0c6248b70869315442e0419f869214b40cf828d897a2e020cfc03d0eaa1d8c0cf86f100b5067e01e8349033e32446ce8cf30eaa1d8c1618129091a31ec20f8ceb00b61bb41718ccf16d232941d980cd0332222c44887f124f20a34002830506610ece2b68690869300f43aa876306923354376434999aa00f46ce94b11a3106ee0cc874c833f00f46488d9d19e606643aa852d0ec614bc0cf8d190dda157c36684290d2230c4446879314061d3469a419f807a32442968d89074a2dfc25d8b9e832312ec619403d833234540cf81910a56267c62a803d025a121c531403d833234542d48d8f2aea04a46528d9118f6033c612802b18fa1edc3ea8c1f1b2204a463d8c252aea32940cc8d150b52363c0678c7d0f66211401581bb133e3154ab98d85069214b42978e9f0dd2360424a8413085a34aca1d8b99007a0eca4cfc1991a2a16a46c7899f090e31ec0678025089e33741a4819f032204b407995750f661edc65288450faa06ec3c7803d183f346401f8201112900f601e8d91089e066468a85a91b1e14bc74f8d810826010c663499f983e02c46c881991a2a16a46c7852f1d3e360424a852d19aa2e7c260899e983f3644612852d033234542d48d8f0a5e307c74f8d81092a2e7a60fc0eb1b22067c29681911a3200fc2148ddb177604b40309575183e08046524ddb9b22346421483b7007e1d543b186cb0dea1d74aba8ca499bb01a40338cdc977b198c5de4c9b993657826d2c5a91b4937660cc8d152bf6371c2d495531ba636d46994dbf897a2e7a648c1991a2a30946df8d9d1922114c61c8de09b7f30940cc8d1508d6115463d8c391b1d36de25e805a9b6b15aca7e4daf84ae48fa6c5c5510d45331e6958d8b198d10a61c783970851366612983dd24a1238601688e09b17084499c482f872a20ba60fc52d159a307a644c82d108a3222417c4951b1620bca534d978b02170269ac3b71a690c661758318885310a4296852f276236026c9c02d26310d7601680f524ea0d726c5c495240135fe01394a09aab2bac27c8af09a4f15b4af74cdd9b0a556466e4c13898e12f46094c9b8cc6199465795531935319e6bf949b1a4d308e4d4856f275e390a60fc52d0e362b2242bc0b118b91d7601595f086e715ac9838e42833313cc3ae87550a5614bc6118c1f0e7e1cf4a9e860b03324abc20c8db31b12134c6e3419989e6307c3ae81910332215ca138d5518ce14ac1b984bd0a6135566118c1f0eba1d54279873f0c1614bc20c8dc8983f319c2798191033214ac52e9427183d308e633852b1846362c6aa4d8d806255040314d8b89e606649bb81010a5614b46748cc29af72b1427c8abe985700540314c23971e13d45c54c1f98ce14ac60f850509ea30aa60fcc2309f2307a52ecd7314c213e452e4d7389f614346154d6b9b622e526aacc670a5655aa683cd070a0e5742683ca5d09ea296267fc5550c2133561d28d8898cf3354633852f0a560f0c6834c6798ce176466a8d0699ef0034aa04cf38cc61994675cd8f2aa634aa66ac3cd19fd319e6338cd51b7e0f346cc4cd587b20f4c6c24c678a5614bc91e8c671b320f7c62a4c6787b20f6c6334cc989864b4265ac2dd0d7a59f437a8581271d323e22586710e0a1cf2640c509189131fe47e894b0cb216bc4914bb38f0a2eca636ccb11af6080464f4c57921a258235ac6b525c130d603c812b241930a6284833097d3304468e46938cca159438f85cd0d26222c3f187f118fd2f9e05b80bb121d2ef62b7802f08be4c225dcc6e919312dde04493ce968f0f7c80f4ad18a124eda556c6bb0de103160d880c48a031df432041338a0204ca550c1b101524d2226cc50b09b1296e21984b0948b143451dc0a90c4127360d880a926dd26de3df968a9343065c0c79660933f2e0425c8b7e933b014c66a499b8b62156a4ccc77d26e9265e0459230932b1a6c21c8488932702249cd4991927a05c24c7c07d0bca08ea4c6c13d02e5262ea7383c90bc21cfa4c4c0bb0041261e18793b6907b146441e4985812e02544734815a56a4a92099c133267620540d540af80e202ba4c0c217249925fe24294ba8297155c4aa814a92f71c2439d42ab96662da45b68b4d05562dc24bcc6fd09f221ac42d81a292ef1d843a986ee92eb120c95349738ab622d42de49718a125f5a3e2c5832cad00763e2801c8027004cbc3496f802646f24b6c0132f4d259e009979092cb004cb41496380265f724b0c0132835257e009945c8193004c064495d80265caa4adc0132e25)))) (q (q (ReplayFast.packedGroup 6 0x13ba74bc6350c62256c8a34e918f061b845c089669d1f17842154e878dc21b9c2154e85a40e316a740cf6d1e920e4c7ab4e7d806202ba73dd76d04fd39e62ed855a9cef01e461f4e7584822d92739c93b0e7d12b602984ac9ce301d405f4e479c8e39c487686d121c539c636786d521cd39be3ab87690ca9399e73390bd072a42c2733c391072e4322732d17721c211cc76a4e63a16a43741c990c49cbf184c382855a9cab24c437749ab811e02344d54e538112290a727d1e728fd391e83c90770d9a41ca003c6cf0abe001a721cc251752184a719c785124e1cea713c1b5129925de4bb947e830f16240c342b783b232c443c82b7184a156a1acc3590a4137ee6fd90b4841b08340e84e2591d20692711c7830e7538860fc893d11e2069270dc017128938660c681729bb738646ed8a429c330c441878a569c2b05ac0b281a49b4b1e14393872b1b49384e2ba8dd89c130a542ad4dfba1b60f348664df7806206349b088ba9bdf24c42974de78e6225aa6f2c40f083137864b5855a9bbb083c9c74ddb862a2f8a6ecc5611bcd375e095812313bd374e09581230349373e91c8c3580ea30d26d0c6451b41372648582fe9b8f1e248f3865a9b675b7c2de49598b6e1e2494489590e8607ea6d5c9df013936963a1855a9b4724c4a784da18b5e192c3b3855a9b3b24f40d24d9181b600826c7c71d0e46403a0ccc19912b5362647491ea9b0b015c0da893d02e5360656d8adf1ab30b1c02d4d51abb6410a6a6c94f09d9351e9f68cdc9a773c7c71a824f200534d63a887610cb10716a7081c49a671d7c2774d2b8ada3682691c2ff05312cb65968ff89a430a3402d4d1992b606ea68ac07b00ee222a688ce351e3e09147e04cf390f20a6a0a5c017002a16ac0a543eb851a45248368fd121b20fac89847df8fbe0cd2675c95509dd338617b823e8aaf0c942ab842a9913033c0ab802519121ecc07a428d898e0a323c5c2e30f161bc2126cf111c3209347b94cdda9322c5425e8b1299ab03840104cc7828a33060a08020997b1bc435b829a996b12ec5b84bb78c56553a256c4ad176d321601b811f024a277c642809b02c21d8a659d56f2bad32be08a80e8995b0c0cadf4ca7864e04440d24ca585ba1af43c18f710de216c42dd89670a5e18c465a4ca1816e106a64dc95328c11c461de87112de6103a648c233028a4f0c1404c8593be00dc48a809a9907044c096428591760a12028c051009a069263ec19524764634317840c98f7039c33e8c6298eb157c8d74c6b806209046fc4c678ade4c12630c56b2639219623b886524ea041a62ec4872971316662c8c5d1df211c476e4c5d88b2116c7734c599dea3c0a62ac70b0e79313e05e8d5e989b01e40d24c39828a06924ceca8b00b60b1c547403d807a26723e2c03d0f8930d601e8c3492e700f44b94727807a1c9a619c03d2d4d30c601e947c984b00f4bd64c1f807a5efa5d5c03d2fa12ea601e97c292df00f44b74b9f807a55da5ccc03d2e752e0601e971085eb00f417a4897807a225a566c03d2b9d2b2601e969694c700f46604a5f807a5952496c03d1259297601e91e293bf00f4abf499f807a5a624b5c03d2d19241601e917e91ef00f49aa48df807a484245ac03d2d75223601e8d22911700f48eb487d807a344237bc03d0ded21e601e92e28fe300f4a2540e1807a03823b5c03d12091d9e01e92828ec700f49884755807a47a23a6c03d11691d0e01e92ac8dd700f46d54661807a1d0a2d4c03d0dd514be01e88f68a5b00f48e2452b807a474a24ac03d241d049e01e8126885b00f48da442b807a1daa0d2c03d034910a65668ac8876f04fc28d89de876700f4b4c916483bb0b2c2618842837724c4378419f807a26741c44199807a177c46f415da8aa2972058c027004a3a8a035c5510cea0b04acb938e807f1b44954403d807e00f41c7819e807b00fc01e81bb1b920e9468c856103ba375cafd81991a2a3214058806b18c232cc0b6815c83bb00fc0cc8d151872321401e81991a2a16a4aa98def1b6a34ea0ddc03f033f10ac6e4403f807e0ecc0dd819f092a371c0dd803d0722066468a85a91872554c6e98d331b6a320a01fc1bb007a0e440cc8d150ece1d5468c803f03ba30e463a842d076e10a4650860b0ca910b60cc8d1503ba30e463a803d1a3215840dd83911bb110a60cc8d150a5a14ac1db809f19d254a20eec03f03ba00f468c85610376067c24a839103323454657802f02ba05340b68c75184a4c620aec03d033234542958521013e113c1208946807f06ec0cf84950332345401f8c75016230e462e403f807a06ec1c8819f092a0774216803f1a320eb44138871085214bcaa9815d197a1b3464d415d807a06ec1c8815d1a4200f40dd83ad104e21c42b086cd18cd14be01e8d1903760eb441587d9005a0e440cf849503ba00fc2b08de1195e1b34af0961114be19848f797b5263100fe68c81991a2a16a401f852f195d077668c81bb033e125401e81991a2a01ac61283ad1056208c3dd879303ba16a401f95751b0635620eec03d00d630940168d190eaa1d8c37694b11bc2554c0ee8d468853066468a8c5d0b52554c6358df718990ede01e8c25005a15840cc8d150a5614940a69318837700f41db8d19072e15844b58429037614bc653806b005a0d8441187931b0655d46a64429876e) (q (ReplayFast.packedGroup 6 0x445c88a869320d14856a9a9544a4233e1c0ff8f1897d75df45f5520f80ea01e44455057a0323afc791962320ad483624684910a321132900c031013630ae0078c2aa29319cc8a451f192aa14aa8f4c8d323d147be3bc877317ed47ae48a931ea3d352245f1511195263d745b54f0388ba3c0c88851e39c6a40541ee9042878b0f0c1e2854f23bf00540fb51db9e6a520c83e4ceb8a52149426f848c92eb13c44ba8ceaa3af2d446ac8b6aa3a7267c25949778b6e182c4bb5091879e4242704ce0905fd43ee87d81a4a38b038c0d251bd996207fc64b51bb9a360f7462351b58f121bc2508ca1115720c4c5534347803605141a351b18f121bba8d7c50d18093b9608993ed0eca43d2744ce89229525ee3a0897b0a4135b6667826897e70e446b64bdb97e62f842618bda9c1308bc70482fc9aef3b94103c20716dd321e0568d77190e0c94ba251a791ce12ca809c8fd2025420649a86e92585258e3c289630caa189c84051a580f208fa780d2cd1e024b9462c4a61a89a29828d1c2f304bd466619182e683232eec26084c70321238e4718490a32b28bc5b48313170d283e4698a0ea31314a426e848ca307038460f4a61851614142838a60962b1dcc143853a95ef2c5458282c715ed45fe74f8806a2f71aec7b85175927610aa8b7c78511fe23cc9fc49338b6e24cc4bb916f22c925de3c28e6f12ed24ce3c2865b1266195a4bbc81112c625dc3a68966a2df076465887850c0a369472a49338c5224ca864d0c91ab945965b2821ca15b1e140ec8cb121593bd677a842aa2bf24d42d4515b8226296a595caf116562b7a8acc9312cd9454e3c2873ea29319c407451418c5a581289fc7591d521baa7c1c9311ebe1cac2154afb9a3a0b9a56bcafb16123e0c56b513d80a207da89ccea104023ab289bcf17188a3ff289ad0151e3e143c6224b17827e2c5a899c5b52ede59d257ec30d15f944ae4b586a2a25344a426084c316293d76165805a96070c145814dbd917e1a74b3687590d7223fc8524b2b8626285a58bc197099a04f47ae4a1b962e0c4c50d4b278eb236f2592cb25225612e45954b25964a2c9a2fecadf15e24cc450b435b8ace0d6c2fe51319d521632897c1d903ea1d0e6588742a25b36dc574512b89862c9625e8b24a2532c442638b26a24f0d0456f4be98f8a1c6a5e4cbe9267d2ca6a3a8b2886132f241848a489bdf37bc2e1512595721434508512382ea05dc019893c9a67065c6994c8988ba322288dca2d062228f2887c30914594436224904e94570c0c1878a2aa20f0bfc0a08cf305f5440e0a381450e2d44060108d3d028543ee4a796ea9a0f14345274a6794ce341a87bc96b0d3d372e1ed8dca97fb2ff425e8c029b9b0e5c6e650f595925ab42ad4dfd805a37f2878c6c30b1943be3168f04a1db38fc79582451f99439eb078e0aa1bf24c42ab50dd9e3e405481e8ebd21ae5e5286cd023202a0e4481e50d79e3e3e2c0ff8feea16f0c940d24ddf92ce1cea537c4f514dd37663a88dde957700bc2bb82011bb123c647388f1216d2aa64748021085a04b2544c5e3047109c65548abb04e22a2286acfe71e2a09447fc50cd977a3fc2726d0cd1c992ace03c802095632acc25c8ab0a1a300540f950cf988e346c1298c96a19b0f5c8c450cb864e047436381a505ee10aa864d6af1a3926764ce805b05965d6a862c50b1891430e6028a4d0a1a42fe9db8bd69f7b45d47de9292979b2f34a594fbf9f7e407a85eccd31a36091c64b48e391c6123285bc57d0d912fb603c823d04760504316894497a35a7c11c4bc584822f445e2830b17d92f36187831506122f32858c51d092142b60f5908ea14b1e1439d4fc984923f22850cd37209d427e6698243192d426678f82431f81213ea20884f049e0924787507f8482532c83f508f8c0a23cc79e508b91663c5c7168253201942064b39146a0ff334ca218c468abb15842ae901ea0ef016c2638b7e97cb31245f2506f86822f5a08dc11b033646ca836cea9057941ae754939ea0cf066c76c4a5d8652017c09588bb14b940de67d80ac8567066c1598282a05f00c403150138bce156a7eac07904793f4621b84b0981734a4bbb8c0a933756dc29247138e261c3c4cd4fb790fa48ca7bdc7770db915ae2b5856f27ea3dea7d9c90b06013e8e039840e920b16044824f7f92d6267c2464f79984a18427b9c3cd227d3dbe3b087530de13db606480ad01c13da6387871312b93d9ebcd91dc9ec315fcb564ef9864a10ac24ac4951df137c63b2819d096936f62f389529b5337c41e68dbc9b3f36a41e68d9e9ebf24c43764f498f0a3d242154959843a012410e94f10eca25627aecc250e2d3d6e3c286549eb324c41a64f578e4e1a927aad5110c1d3d4e313895b2aa93d263e2838b0d7e23fa46ac74f11a93d1e4b586a08e3700f41c544298e3610a27a2c2b10855366e6cd829a9b2b36540c694590a9e241279ecea908553cde02681f89c37005470d4f2d8fda1062788c0ab09453c2e3a181f89e0711cc62c4f0198b211dc9664efd8bae3be6387855a9c37003470d4ef5a7f21b0c2ad4ee98a1a28c2773cee71e8a0e547a64ee7872e0e447ac4ee596de2e9c6148b8a9dc34e641808edd8e26156a769c3290f8a4912768c0391bf13b3607092a29d9311b4237846922393aa636286c10ab53a9e4aa8ea3929e) (ReplayFast.packedGroup 6 0x2702741d4492a6a58ea5e2cbc51d0541ee843907b07b24242843d08721520f3484a52cd86222a3a841c69b0ab51f2624684a90f9141ee84183d320f5474e4ef809a892f125cb3f4f619ec2156c4a991d2940f267c2224a03940e280a563c62d25992ac65638ab091df23bc82a541b8c5a25829fcd3f915214236b20970c940f130c25c8a069b7f016c2618dbe8bf717ec0e44a41a11a41f2186ca4106195066368805aa82f3ea43b3929685a70b4c1a581ca93f727ec047808d135d27ee52c808913f550562f18716a8231d0c89e44ab89563b32a02c16d013d0e16b578384a7ff044c77a86430ec25bfc55242ad895a103a144c28905592b1e25d84c1158d1d5601b8071299a23a43aa53fd873e37926dbcdb7152d2c4e58884b916254fee2bf871aa7f33d745b453f19eba2b7a6dfcdbf00b54f6e05d938aa7ab21f42ad4cef9d520afa1c2cd5d070a33bc2c382be9347023c04689a2a6af1aec1c5513b879e44ea3e4c48d0922129cac646958b021f22347c5df0bc614b22a1c6950a861a3a99dc4f70a7545de27c94710c42216c0c18853267545ae37286df0a5e25ac3525071a702180e8e6919d095e12c42c4860297ef187c9ab4bcb81c60bfa537c0df0539292e17d82fd04663302432c5070a0a29ba186ca4b17960c345fb4499a0e245ac4328efe82a345dc24c846902a14e9e373896b274d3bce76f8ef308b23bea732ce6521714f3e22e910aa78f155430753c3980a2f5c1898a4ca78352245c352a183de1632329c6532542560a9decc250c192c266248b08a7671b343ae53af96d628c41898b94a74f1c5c7434d7fa662160c7c14ad18c123e0a332c6651afd2b2e5658ad11555292e5208a4aa7331cc43958f3ca4db18dcac851c5832649b226fc49109be1232145c52905164b92781c94f09e13c067598ea1048e3b12770c1411dc13b9e971805a81bf037c8e24c599d723ff480788651fad11d67808c5908ea3c0a740cee71d014e4635e86eca71b4d4c4ad5383984a1cac30743c39d1e0f0a968c341151d458e1a08b68a16f123424896cd09b6557a81cd1910ce6038c06f90b7053130b602d8ac31522166c5c24ac38b3e458a560d2d1185a2b042cc8ac289bf137c2264e39a0721b34aee4b479d1e0f221ebc3d71c5e2d1c80d43d787ae0f641ed8e3c87af416c1ee8e3881e30f5c07853779e2e520c7fe53758b0a3e0a377c7830ddd4dc67f98fe926df11b475b5369af061242747c5dd1d1d4bee12092fa910b560c44252dd90862dba685d2dd005a00a46ff45a78b4e158c6855363ae1218329b0d0151e3e4114b118ebc9f2f08047cb4f0b916a3c2a9afc39720814d6618a830f16f14d5606d95ba888f111c827499b933612329a9c5e30bbe3a1a9a7d7270c214a3619386bd184943d6373928c9ef318543c18f790dd9190e32190f4a6174c2c4c743d59c6a40b41ea903e9c0700bc7014a578a16295a72ad3110c192c163c18e549437286c582534987e653bc6f9533f8f061cf299ccdf11de93cf61938f3ca66f436c74581551de14bce7f48f1525e6251a99ac78303754ccebcc92fc87af0f5c9ff8e3ca66322fc4b24885910a10aa1ebc3cf07ad4cbebea94449d273a4c0aa8efaa6574a8c82743d787ae38ba98ed0191c6e0f7482a531b85e2547c14f52ad84564ab298cd217252e45f296bc02f25ad4c462a785c0a617511432e53098a0e141452b4dfd805237f2701c0270056380a983c13d23494c16b0e8f28a5ff1e548ce83a6a5fb3494b8194f6a5f7263c8cb52f78aa216fa8aec45922b93fc67f48eb708c23fc297ad17d08314bbeb2c92ef203211c482852f3a6b23fea7c1c7831f054bbe235846720354bb630b8ea09d5b3ab422b8f8ca5d7063c0b74f919f2241641008f248f3315dc3cc52e791be1842959d2b320394b9688995f91ed54b8e45b95c11fee1b347fd52e1923a103296fc90d05054b7671780251d75093e71d8f27049e402a96bc0291c1532fe78b8cbf1ff94b465578c030b363002966d43112314b1e78b95f91ff93de63988f78a57740547ed904510ca3af2959cf8704023c62957c8651e25287629a884f14394ab60f7855aa5533aa449552938c1a176c12f4ec9a03a31147934eab9d5657e4764488f9822162c447435b8b960d6a886c44f221948ae1578879245540e6810903907a238fa41bc561106e0d82946c6e1184a256a941cfed1c560f447f45271942e2bc41868adca4db062c0b745578f12155a652c3271949264e1878992a4cb0444ab44357831a0d5a922c705248924b60da892ca38355748e04a2b945654e289fc751227d3d4e3148f529b2b09d46ca4865805a2192035c67d00d535ce2858d72865f1dec19749958a2e26523ced3a50f3924de49c8936a4af11dc97f48b98aaa22e28ded1bd19e93b4612b8ed08e2318bc3884c91816a324208ac115272133263bc8cc8a4a700bca33470d87465be20a1c70d02851d0e0ec8742a493548cb2e52458eb25f1a920c5d92d993dd609e8f74a4671d84a7952318eee4d3a2f7c7770bdd48b607296c491bf175446f4abba0a63c8c80c8abb1f1d1d762bb875ca457248c47e858ca447405481683d11c69487e8ee81ef113d426e59084bd16394236846909aa0d30084704c1411c113b268348ec92f1d48660da92c51b1141a6889911708ea3b7a7e7d0b91f9e))) (q (ReplayFast.packedGroup 6 0x9749b04a039802300c5eb8aaf0c3a2fe2310c62107fe1824120841d207a4054820902302523af42368d29075a30ac560882b0fb2238412e8b311e3d238699192230e6e1cd469b924128a918861ff83a708320f9c09481230256017c02c862121f632c467e8d011a2e343c639856106e211b4470462187fe0e9c20c806100b204ac02f81231ed6103c0528195016e262492a805900be4f2c09581290c1209041618a87010237040b984f30e6e1cbc39a851d102e415c99c8a03018646a440c93250c422fc2543c25f2a361c2c54382fc8b070854107967287ff0ffc30485830ed235fa2c1c3ff20d210742c150698c120e8445f8aa50b07342456843ff8b06012c120841d208241a41ff926d00c62b040189222a4db07f410a92510a1e1cdc6055069883a342480a804b0c120904aa9903d207e11946948063158200c49914d2983fa0854a594c0b82524d822c1c6092ab22a942c187690ec20e8402581230256017c69495810136302c49e953f2ab534a6304955900c2017c9368aa50b061da43ad804b186a34a4834958aa4db495412f4d298ec249b411497771a5155661d08d090742012c1208129024604ac02f955904ba277c04d893d02e61cdc9b0555980c2017c12086092ac60e8402592550c120904aac955d2c124c8c92855638742083c97f93990252557e92a9360a8bb1cc4a2e555d8e5e1cd477a87c52ab5556612f83770fda23ccaa391b3016e2624704951aaaab0e8420e55538e5e1cd477a95518f8a5372aa6c8fb1ac154567508c451d75535e244951508993aae24094d6977b411480a8bbd20752d061828b4092a7254c9f6480984fa202413f404f80ea013c05f428b93063aac1454e0582b2056c7025547a9ee01f48344be596ae2f92aa0c72b0e62297aa8ad5150921386667e9483192d385e70b92e498fb103463e8e18aa7f10140d2553b832a103a95ad08929ed14e695a8538aa7322ec13e453d835a14f2a94c07904bd548e32e825eaa3f3c1c4a38f86aa3b1de436d5519a49e2234bbf8104a9fb3ff4807937708d6401aa79c17525324692931cf3f128e42e255ad2171a4a45f2543c91f05cd26e65538ab51372498c5434c1d984212f460e54efaa12545cb7095b1081d53ae04a94e1812e00825c2d5092a2e2e149b154df96ba2da41828a2ea6eb0764658860926e93b5e95a8ed6a6eb4dd49984a5389ee142c52954cf9d5251b247dd2172d5e23ecb23827ca177081c2a690bb08e953260bb85352c16081c62c52519e3e494480a5323a07e4c8c71a54c392da53060ca818d02dd11462289016851714a45308e17051552ee7eb8eb91ffa36d48074acb9932481c2464abd95962af2a5ac8bb050152cea418f1ea95b4a143b29160a0df2ff483754a7aa6a1e5c1e454a1a5021a825c2d0f50d412df619183250a990aa65be89d516d20aa45c2549b982207ccb02804d081d1536469854d296552668c992070915525e6168d21229952366db88dc931302dc4c4548b923a43c2a44c40d016e5cb2190c7530641385e70b91129733037c5cc42218ea20882732c1511cc95156a2a8bbaa8db58a417350f186fe43c2a0ac74312c9397627194149c1f2cd45c289d528da2da2700d45309650ed61da8e012c46383a1dac3b51cb937460b481630349327e67e9483193d3716a8b94d109e1117e6e8845f1b89520643e85bea8fb27645b78b39174651b60d7946ca8eb542420c929d254d4486261805a8cf750848cd867b2891430638497da9e8723042b68563224115067a19251218113f627e801c88b7116c2a05471974e13e45d0515d974213dc5c545399466142c5c5445b8a724574238845aa2bb14e48ae9116a8df13d42828bb0a8d3140c27a8b8ea8cf06d4a335169ad9647341735161822612cc88ec75128d142eea9a95a3217515068b48541223a114c8b052b58a06141c51850bb85f60be433c92b49daf42ec76b546d8c3e4d6a31ec59b0c7951a63ac87611de9519e0bb929919bd20d65a98b39152a2e8c41a89d891bb2a6c4da8a850c3e2372767c08b0185380670083d11d9d517634d872b0f8a2592a2bca9b136a2a1426c8a0c91bf237c3065455a50a514e3ac87610eca3bd26e6ccfd1b9a343a885c5d92dd53dae194841921f645f222dc45b2215385e4a38e1707b63daa87dc5d907ee43ea3f5cb39152a2e8c5a987eb13b14f0e3e2855aa4930e9c61286ed249235fcb9a955aa1874f0c86153f1a7e229d2a26c1671b55512e0b581651861511e5468a0d060a2a3a345c68b0cad13c64aa84f08d171a2c20a5179a43a26725bbc1b116ed0a1e9db82869ca337048bc46d78ef239443bc86d6a887016c5b782c716a5067e479873a807b00f40d2819f016e0082a09cea92439229e4ce8cf48bff229c2ff4e6d8a0e210a626c07518992d3e02d8b4f058e2da26edc9df282526ae4d58e6c9897153c6254a1b9c560f6c7fa49c39bb6286a4d5c9ab13855106b86838b002a02ecb9691b2a86f24ec8fa54358152264aa17c8fd0cb14d5e35c9356a82b0fdc0d250878492336a729d08714e90a1e72989ea83471dcc14381a294270bcca0a49bbae06147a4d1c9a3142602244dd471da01e403438e9008a84f3a3c9124fa380da3e8a999c07d26654b36ace89d2a153142458a509580ee0692848cde70e561f1447f5087a59a2a7a50cca190116) (q (ReplayFast.packedGroup 6 0x59c01b809d00da329c080915d1b7e007427e515da8d2457296ed06926be33a467f8615071e42c496e926126ed32b60918caca6ef50f40a68c5926ee57a296ec081298a06d40568ce919fe0a6c0888cad80be36aa00ecdbf25ba00741a0805b058e32b45a552dda8864b729bbd60b209e146c225535f836a4d7c07f937702ea016449e5377a0d218549e5806119fe4d7c9bb943d01f203fc9f4816328a6532c9df88bb1115514e42793f102524ece0bf8adca6ef03e407f8cdf26ea4f8445d85db28b14dd666f919b02222eaa9afd0690c2a05dca6091c5263e13cc28e8bab027630fc9e5806103a2213c02d8a7515ce077456f44fd95ba2ba45718ae715d613f456d46cf8d9e31d2998c8bb262f2434140526d917625b28d3c05912991fee3fd90028cc307646588660a30b2e545b5830716bd458e8a1805f22ab0164010514f80c2495285ac75128a517d628e85f4a15706c44e9509d80be4862834c27d28ee018492a9068a0df453c837909ca14f142cbfe506f8da21b548aa506980c209f4834805b25c616fc967857d243941a6030899d04fa0e3c12092f294db142c27b8a6c9ea33bf417f4c03a34e239c6014f4da5823b1c4b24f4385360a646e098049e5b0a6c70482989e0b42ac85186cd214d399e02c8c85111654a40104e6380762232707c0df052d38160d0876923650dde1bb8633080d380619382b1184928de51b956a932f265c40d4b8d897a2e3251bc4f70a1628da6f2d1b3081218cc1c543cb879640ea644c60d2a2e54244af96a112d931b67168eb920024024644900497cb006c074843b07912eee8e9825e970b46748be949a959b262448e91b291bf40f475e90451e3e41049d98f8a919f097c04d8dc1230a0a722a5ce050a9500765ad8b73169a00745b848c184ea07ca2c1c15b1c750ffe0f28918876b24640fd427d84fa086c1da83232796237a1dac27d04360ed437488cf05ce5c9c9cc9316876b09f410d9625076a0e3c20e90d8876b09f41da8ccf0252090420e9360876b09f4667812904820e949b0427d84fa2f941da812b067a1d449f682e30b061074a4b43b5876a160c1ff88c09373533c17348c1970a10746844809864e524a0dece67037a42e22a0cc630aa231a21dac27d0b0630ac92a812b02522f941ff82410586545ca848541076a40a45dd880904be0204018809b015a018c47b8017027a0a72404c21f04b6176c11f89b9261e4654b0643b584820ed23f5d60d26ed15060948049256231a416e90291a010ed63f684172bae4d82154c8170abe415ca8f8acd128e1faa13ec27d07fe0b94a89427d85be2f9481482c30bd209f42c18e0e84fb083c3f6858317ca0ffc2f483b504b6202413f827d0eb6105c0ca82ff05510ed610782150b062f941ff824104be089c46083b518da1d4c981854098db04a46364541841e1fb42f482a9abae4f0415443b5841e0854b398129041e1fb410a81fd05be153473185410cba0ed22a0c5412d46113c9bb48c1841e1fb42c184168abf3d0c4608f510abe3d3266acc351ce233522c1c3ff2b62160a691cb7d19f1327e33c84ae97f352440f9827501c224623f5cd931d41160e0948be5074e1fac1ff95092a2e0e3c1208bf9193e58c42c192550256016402f82dd129a24f40fc825b1a462eea64fd5092a2e5b8435290f503423792636c27f0506096ca604bf982521fac1ff95092a2e0e3c5f282410b06495402c880705c60b740fc8bf90d4a43d42278b7d18da327a5fccbbb240e443424682072c1a53f25ddc81720ae547c56689471d423c4c6da8f2a8b07160c3f54acb931210321dac3b521691faeaba805f00c20164095812302522f941d383ff2a120e3c12086a117760b5c7b5805b102e415c3f58acb17f12eee1ff95090d42017c030805902522f941d39517071e09042f482c305ce34746808c691e5a2eec246925d2a8a247ca9a4d01902e34026fbd01d29063c9a6eecd371b5b3af481d8461202935fe7928cb7203534de80a8cb71e3d34a619282969a032fe482b4c0b80960e8466b4c038ea238025f2c3ff048255540948c0305ca49546058621170a2f94655ccb11a2e080464b4c0b8c423002601c04b07fe300c60586a1262a1a9c763838a981755d4aaa82410c42302a601c3ff2a2601841c781292aaa3006120955e97f32fe402d86cd2042251c7954bf9a03a3b0c8308db51fc52f965c2936319fa113ca418caa9777205ca3e4acda03a408478c93b31d752a1e1cb83911b59280e67e8d0f072e345a1ffc3ff071e107431048e1a9b2071a310d03d26be40521ffc8e10c420ffc120812905ca4dd49988c2b2aea0cb4319841d1a7a5824543925091c318841ff88bf26ea0e9c998832d123a1062310c8e104ba2b34310876107fe10745018be51e0a4fb4b048ab72079280e20e825b00621da43b086371aca04a4091812b27964fb44ef809b17762a1c5014bbb80620b0c107805704fa24f46fb851d1776458a470cacd0c421d841ff860905862f9409493cb27da107461588e120dd2f96120841d207a4054694846d02523af2470c8e120792b3631087690ec20ffc1d3841907fa18dc1fa8633123a04a4091806102564f2c02f805927da06944a7893d2b5e377431087690ec20b0c56688b928d92b362908acd14ce58f45f24bf18e5e2b0679e82e6950f090428792230e6e) (ReplayFast.packedGroup 6 0xb7441e92c1263e4b140b9808104ba025c27980ad11d20e847438e15065a1be405281d9075606cc0bd43ab962a31243d483aa82f706c44f789e313ea27cc4f889ed28ca1dcc0bd47a981822efc5fa91c90f510eae4f289f51402282c50489ff28ca1e040bdc3ab02f61ff241ac6a119320b9c0da805f00b20a2c4a645398dd21a8432586450cde29c47a343c783de14e4352866f0d4e1e2430381792f5614a492a805f02460f1c0ae8c870e4e25ac31592488a73181c0f7957500be0164095812313361e244ad86991ea60b744a58411074220d4196950d291e474c7a1825f0a722fe4245499b824604ac9ec844f0c0e1a8498a8c9913720b9c338866f15de07dca8690ef1e7a4f2448c91d30196006cb8b972d0a4a05744cd89da95df19bc32786470e4e29c679e919893b7283c86d499b98da0c348a88f631de23a2c2cb8d408a73149424097171e0624643ac875f291e14e241ad1092a4507be41a81ef0c1600723cbc1af2c9913b64cd852889d30be43cb8cc0878f13b46a684e900f62bbc1e341efa26a4f640f7488fa846142c53841ef83de20d4030888f00be016492a89db024604ac173832717760b9c193925516fa30d40109567091a490429284dd2f01276e41a913503de0184447805924aa2df43038a59195e495402d8a5913b641bc723961f0c9e191c2a6913f0856559c38a852496fb04a452c8c852202097a52cc32716fa26746a449db80b628345478a9f0626391a447c06103de44d441a89db04b6025c04a8059020220f484e81b511d224f401082e702e60c9c52c888f195f16b432586451efe248a447c607074e4d54b7d888f137129663038ea9064e096c32786470c9a10441d0842b2456512c7bf926f1dfa1c5a4edc1ef00be01640808e26901312f44ed4539885616344aa4475a0de016a21ec0a91cfd0a2e04b8095127a008421e8cae83df44d49ec80610c0e20d4120805f00b2495473381ef0516020412d80ad08ea0b9c091812b1d52277c8e98021029a24f40b9851f0a7216b48f84539871e0e9cbbb888f055111d6145825b1cce44d49ec909d0a710a2e0f78e67226a018402c805f106a0a2c095894d0a524bbc29a932314b10a2e92a825f0c0e09041c7909d1dce14a41d1906712a6357c6df865d051507be733913500c2495402c805f27b2181c41a864f0c8e104423a808104b602b429c909d036a24f41738123186205cc79e925f03de45fa29cc529217511d630386470c9e0e84772864d24aa016402f853905860b9c09588091d52253491584748a7309041c7909d0a5214e46df8dc5221a385a733d13500c2495402c805f27b2181c41a81291eb23b9c2d683a30c8a248c4a98faf122a02547334faf8a52041400d88ab133a36fc7d74e6780be03e45658e669eb304a489a806124aa016402f93d90c0e20d432786470c9a10441d08ee51eb2245404a8e669eb314a47ac4e6784be047c094805900be03e44b78e711cce343c8de8db6a17742ec5309008a41f0adc8354ed781f21982503cdbf026111d62948d771dae11d42a69703140d45fe4aa851ea26b20d400e4f59820a036c29c48359eb220d2880d20f121d20d688085bb24aa44d441a838f0482113cb0a5135874a440613e86f29ecb182c13e4835906a3d663038f5882633714098483584fa20d2728c51f0a5202548804dc59b8a2e2c2828b949b8b140c2848ba6906b20d4600c609266920d61c7883526361bcc1d28c00906b37148bf931b0de6232c2d88835249a0904a8494d11cf2097c7289385256e116c89a48358de616c42c788cb263649346e2917f2a12534473c825f1ca2512497a93fd1eca337c0cd845b2e3e20d26e2d17f1b8946c613a8e70a2ff181c2da8931236137166e2909d0a513716673851f2a2e5424a6886f3123637144ba8f652cf245fa7b2d50927fa066ca3a43b3864a54d417c819507653c161018f648a7341ac02d8539133a3c1297ac39f25e9428e5468a9f060e2a3a7d7ca6121453eae2bb85751f56114c7d7531b8b761bca964c69b0e561cc4a0a521fa8de51c2098cba716c204c45b7508f864e423a6d2c6051b490c661218318a1e342d4a5e46cf84061b3a741c65d1d0525de03c931a92670e849a4469392ee24ca125c24b0d25230602688c0a19f18cc878507fa0fe433a6cac1951b2942562ef9094990f0c8c64351898e1246226f7d6211bdd25d64aa897492b316dc4ac4b278ec22c9a86fc78921bd423e3c2908e9b9f532c6e74cb3871e32ca4c5c46d25911746039898a868b0d142e84ddfa43e3572534c7831bbd21964328a68a8a73bf4a24437986f22b2a124d0031c6a09247e0533181ce19f49984a3f860628fa0e2c02703894cde49e817497972bc42868a168bfb17f4a29911a85330a6c5e582988a97152c99b545582e604e409f844ca8a74d642fe4c39891a4d54a6a94d3131230e40104bbd977a3c7a9fec91b27f9272604589c8a6ef176ca9793bea5c733a404f93e1053d42669b09069a132400a00ed0690c2a4f2c8348061269e016c97182c3003a07446a2935f813e213c56f8ae3218a285a7b5c3a11ed5038e14d829901c64a6a887ca2b16b6443c56f408981122b8a96ec08d13494226844898ea12b09e4a2c44fda2164254b96401da0d233fc30a935f25ba05b401b8221240a02bc8f993e102024adc942926102c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd349ec849109e612341208411089e0e3cb1a88111cde2fb40408bf1029a146404a809702ca05ac91e8bf50c5a4c4cadc8d7912321db492e80cb086e0384052806106b60b84404435b8c7651b48d8835a97eb1244474805928952fc65f693d909222fc43168d0323f12fc6675806129ca2af4737834d08220b9c088812b18612fb65f6835d80be0d725f6cabd069a4f64246849109e6113c16185252f0a10cc5f68beb81e231245f54bed957a090431d8bbf9a1640c482a8dbb20310d362da834c971b2e3402d434d90220d325ddc12b0246126601891d286b70d6c7e78499079e159c2ac8eec86bb06d48d3435b9f9e0d7477f835b1dd92ec69e386a4935b40544d6903c8af315e478c856320392e062878a1f24452df6afb8f2695df34747424abd80c20702538c737003929669bb884e938f1e244e34a1f813e05ac6d54a1d8c0a44c48474a0ba13e33e2504c1e30fd9281e6248b6e93e74d544f749f1a6b2446a4f7cd2919e526c65728ae315a62bac9f58adc91bf027c01b944c8f331e6478c8ebb192a3f623cccb9b13623caa0e0c1c10f3216d40bd83a50c2a24e477b8d090b511e660e086cb02f6237c37386e113e21cac45f873703a204a44f783a713e632c467e8d0f015a345c6398cab1b9600943cc49ef91be27c439581c10dce05ec16e86eb03a21cdc45f83a113de2806323832d11fd27ce61293c293e3070446f817b180e074435289f106460c94a65812919a633e484380ac93e353a487a48df838205ec1c782dd03a227c461e86b92562237c16181c105c60b744f888bf187a1ae447f81290256048c4f9963103820b8c0bd8129102e017c02c812302560744161933f09e62c244f68f6b140127ce02f805902f6074424690b1240e3dac9bb935e93e305ec30a89f30382017c02c812b025205ec17181d12c620b743c486eb13da281c72989f0940f205c0e8894d040e58324f9c1c100be0164094817b05c607448a3963105ba27b4a7492b1091a481c0e882c313e62794500cdcf109d27c640b8abc8877210c56f427fa68e3cdc13f41c1838227c439b817b03a210ec4f741c1887605ec9a789f103821c64094838f208a405481e9041220a3af24ffced3050527c64f1843b838210ec4f887610c5618a432288fd0ce24a14aad49f1887607040bd89f113eb301c35049f3949639ea21dc1c102f60e3c0e8843b0c8a43bc46fc12911bd10ee21d81c113e31e1432d85ad211e5e7a4e3d7670cb510ee0bd93d902560b9c1938cad0252017c02c817b27b20b9c19385e929d2301c21d82af13e2008414e8c35138d27c6bce9355051e4434503443ba9d24f640e882c313ca213c2ed8c3517da10ec61f49e595be2b8c6408af0938f05146e440b3815202cc4e3443b92160bf20e0c43b13ca1cdc0bd81c103a227be0bd8cff00b204a4095817b2dbe27b46a296e116ae448c50e49e58382007221dc17b0c2a07064ed86470382181421d939905cd10ee0e086050c9a191c4ed817b087604a41d081d113da0b9c8478ea9254227c221dc1c10c0a191c32789db17e107060bd8c070d4204a432689db058605ec1c7843b092227bc0e8812b00b2017c1d089ed1a3a2644a6482af221a279421481c093e305dc0e884911b9e4bbc29a884f143d10ee4f7832702f619340e886470c9e0e3c095805900be27b44a685290a4a33ac246843b2312329c45d842b1b9e0ac44278d0093df276c17349ed825602040568cac93cb12445308f9093c705ec30a49dba7b205ec9e5861493632e6c9578ea0935b11b475e499baec65852404c80900b5237685a8c9f2671233e9079412911f488c9284835a0823c7c1028fee905f26747f747eba846223c61747a98a1a142c4ff46f9935a14244d841ef8c5a57ca0bdc06103de05ec3d486090e561cc437c87eb0ffa5b1c194860b105e1a8c4ce8de70c6e10647f7482f82f607bc304872b0e621be43f5860b06525204964945d0fda10641d347eb92ce24c45c046f982f618240f787a90df207bc0bd87a90ffa01843f547fd8e621cac304906b282619cca0a47eb82f6182c3d481ef0e621cac30485e9225e453c3f586a302f219c497b92852c3e10a446e47eba29e07bc0bd87310e5644bc9e5860b0f5217a47a6899d19ea5204b0f948c8f533d940bd46f992ce24c42d88f708a731d0c0fd417b80c205ea1d5cf85105e3ffa0bdc53924aa05ec0f783ab26c6040408186f8875707bc1d5805f0a7249540bd909d0df35424a8b860d2a26322473c928d119e4bc229cc17b03de4d8c0f7817b07564954a898699089e14e4040825b2a2e156c9c785d50bae59f479691b70df204046918c848df351dc120838f213a02b42a6852d0fd514e692a817b25250f1e1d2821c875709f40bdc1ef075605ec2da86a682f70eac0bd860703de368c35343ab80c207bc0bd9737075616b42da864b0c8a248c4b5818f033a4f7c52c43ab83de05ec02c844f2e6e181c120838f1b461a8498a8c9924aa41ac4ce81f91fce587c8ed866d0c9e191c77c90a282f701840bd438d9ad636c427b8bb082f704a430381ef0a720f1c0bd86a70d4a5cd40bc87890756196c1d3862b296e01641c643ab8d4a19bc35387890c8e3d5c20884cd031e017c02c931f1ca205ca0bdc1ef0c0e14e41e38bad05861a042f488350dc21e244ad86991ea62c5c4a58411036a) (ReplayFast.packedGroup 6 0x1b066c585c28d47215c5d6860b0f0a125c840821b05ce189c19381b5022204a49628e6b034a0bd43ac939d0d824b0c28e86a28c4f125c5d687690c5a4964acc862b0c4e18a44b382e7022209a404a8e6b1c29125e24b87690c5a4964315826902d6059404b80951cd6389224bc785092e2ecc32a82691ce624ec0b6965f0a3a3bdc96144979e6a14747ad8785245e2eb4120849711e6251c79e8724928f1e145d6922f1eb63cd428e8497033e15545ce8d290b6a0ca419290fd1856546a392c785033e259c2ad912b0b8626743388cfd071e32746ab894708a60e9484b44978a9e15442d58d8b0b0216b4a098e6f133a112c02d849716fe27645a9872515293cd67ad8785245e2eb41208741190e4e7439f896b0e9a24d4479892725b21a8c2bf844f185606d40809413079205cc4ce819509ce41ec20a8f35188a41f287ec16d21c7025c868c0951b11431e34b8950a17f24d4b1a45fb8ad217ea6f0cd8b1bc142eeb058798a16b00c447b42ef97460bbc5b04e9d804e538c74e4dbd8f1a4c4a4f2d24d04d12496492963081cb107496193d901ca145e192910f19f1039620e873b27b2105431586050c9a36f4961809f1dea554439e85171dea325479e89f30e7603949f48be714b2103c66e8d812216049c7f940e59dea3cf44f9873d0a2e1cec227848d1d0a004407281d713ca296473bcd211ced0ab60cd82ac9393272458d50b1909e427629a8a16944720e4511509b806604b2843c44f2546116a15cc2b9173141ae55e841ca0bb1d84bde840ea003018420e4fff93e2391a7e7c6f31dcd288e0bb8a23142d3ed637992909bcf1e1439586050c8a379c9ea4faf806a08649a04fad8fda55f26fbd63f1bed3e16537938705393dce0ec8cb10a5d3dae3268610898b0d44262839c9eb327c47f34f4d86521e1421586f711e6079cb5548418efa21027a1c39f1bd93cb613e86149dff24e471144d1805213449ee4dfd9c0637f277ecfe9196e3c5274ace9522e11bc62e285c10afa1e0c215872b0de13a5674a945b22293bde3248ef18a5a44aa776d1ab018506ae0d5881b10c65092774c015001e47fa74ac3db07b23a5276ac1131ec13b4e2dc85b703213ac698a85bc9d3b009c0e44e9991d23a62300c7230c013a6611e823b11762eaa749c40b22fa1044be44e85933e3bd42264e7f84b2550a73bd0c72172438c1c992629cdf004400b80629cd7011405f4e079c0e3bb41e88ede9ccf529ca9d82f89cb70dfc25a4e55956a43441e445539f1e154c8294e5186fe43c20c3c051030d3936219815c9c2f1d44bd24a239c2e288c7494e179daa395c0ab90e08acb405481690451d7a410c5d285cb0ac930563a591f687a70f4c87e48d194aa2f8460a88d1182d383e8e28b9f238a1fc26f4d5e909a5363e3908d8f20c5373e82d871f20b9284e43c8a1308552c3657e8b0c83c315dc0f04dcb894e161c33a86c89b9324540964db18b8a4c44b108e5512622ea2145d0a30515369e6e28d6ba76e2daa145cdc5051526eea1e89ba9ab313d4575407980f24d4c11e4d4d8ad2577c6d34ad795ae29fa6a4cfff1ffa0e448034d41aed61bca694c6a50e5a14b2691d08b1cee213a679c7c507152c262798b0899d75d3c3514ce1a5a63dea66ac687153d0fd61fa84cc89cf103c266c07b09ce1332660c079099a178c67044619d623ed42308fac86970d2c44a4a8194f229fc5408a77150606cc53244d3a00a40247fe84d32001293e29a8a4e996b5a74578456b8ad6492a657c055004132b695e8a8e89cf139c1e44cab91e64cfa64fc67301c53256be48ab499130bc47074c878eae4d422b2c5650c0247948ea4bbf9d723c5c7fe8c671fad2e3e5c78509177d2e3e7748b9496ab35645aa4133972a2dac0998b8e96570f647b949f193e22caa15dc2bb057a16249c7412f92fa3904a0c812e98db518c7fc4c31a17e293427d8bfe97f315549324bf59c9a396a5f8cbf11cd63a741ec8e9897e32fc488f83db22d92fc61ef83dd22312fb63ac874f27052fae36a9560977f142c51e4a6d98922dd218cc5cd063127b66248cb516d1279617e910e92ef44b421d48a5834a037c4bb45539e463f7c2a98ebe9013422c66e453194da14c22fed01f17363ca2276c19b01d2262221cc22f04c1038609480e085174edc54740e1957a038421c952d05161e1424686570cb247f42d6862710ae227c2fe89b8887316d46f4428b851613b41738d1d01c22af41d1865685170a2c55e80e103a213b41738111091a18ec32b8d35101216b43a9843928620744161838f13ca2294aa2925d113e08d4a9a49e5836a017c4f6894c914b27944f894ba88731234227885705824d5445c954526d210e4906809e8873422c5df8e8d21350a2e55e80e1091a13b4173811110121d4c69a8491114a4f24a18925d28da2fac1348261255a10e4145852497d7038455e8ccf0cad22960708abd0cae0c9c2468ccf04c20e8c55e86570b5a58b402c805f02563354aa397ea90130b9c32c91fd00d623f2276c0e1157a12445d688a50c4e18a4276855a8bfb566445240e181c22af41d2834d8f0a58d439d40e181c20d3493b89ec869b12441a6835d0a490d3624884f3091a4f6407093690866146455e834d0586027c5f585fd200d10de981809e86b7482c158970281c3038455e83a52c6a4b0a070c3a5157a)) (q (ReplayFast.packedGroup 6 0x46c27183eb105e04c41df870d00ba103456588e909da0ec407d852882630a249d2864d0b5e19142dc811b095a0fac41789550c0e138c3258c8718fe25ac43c899f0c1617a432e8d3d060234548278f7f1da604c21f5c4ad0c0e19143258c870c9a0a2463f899f22c1046e64386450c96193414484ad18fe267c30385b90236193414485af0b721914256860b190e192c63f899f10f209042db84af04b60fac02d44af895e25542788cd90312051c48144af8a4a147c080836c895b0a2410c8813051216bc2db85b9190e19343258645119e1a5429584ad0d9242344cf896b180e1c6486c8bbc895b321c14485af0d2a14ac40985b70b72193488e85db095a4e9483490d915ee3fba256cc87051216bc34a852b223a192c322916f119e204c2db85b90c9a12b46e58e9f009646ccb7b88bd014a063425788f921ee116cae1850f225227f45fd8c21029e24544fd88ac91f30a242db8c870c9619147a38488895f240c66c411ba23a046c25748cf851216bc2dc8c870c9a192c32285d9119e4a5c4c7890b1dea5f2498548cf851216e464386450c9616bc2ec855b133e25ac32686950c263bd441789951a7e027c4678ed31072116c7448b1a919f17643098c870c8a192c14485af0ab6267c32685b90d2a3bd44178d3f013e204c2db84e31b425cdc690910f109e3604839482fa8825224a9e48139026191414485af211e321c32686950c2614ac2ed82190d8e16dc2dc906919ba40f2409c813051216bc32586450c0e233a409c2d905111c5634a873d0c250a26144817b157a017c67d97370b5a16d41c78c870c9a192c32287150bb2176c3028cfb1e8e20bc088881317024442409cf1525e659447dd4715ae6e192c32286130ab6233c38c8de7133e26747fd8f15219a3fa234ac5d71cbd0a26643864d0c96191434a860719c61d64144857f124625544cf928528810a26144864b26010a264478c870d2a181c671860b0482193432288f904ba096c144840729ce1c549e0900285130204884901520063c7c7e0902d2bf20f3414489f918122f8c3c080ab05c10a264098bd913d606c43b9828890270c1c40948f98d2a321c3038ce3111e182c326864b0c8a33ac47c903d200630145eb8307179e437c7728bfc99d7321c326864b0c8a1034203818d033601dc27e8f612ea61c544aa9323230e47a42d58bfd200d23e6911929f2645223e64386950c0e1934325864521b23b54386469599f6193434a8613190e338c39788f90e161914bb68def0afe1c143ac87091bce192c7378c2b1b1a3b945a383d5109e535c8438b1a8d2b321c326864b0c8a17642ed8c252d521af437186bb0d2a1c3467d8d8d1a22435c86c888e99c7192c295887d1262170a64ec323064e229a643c64d1a11046e2bf908d02363d8263ec01b001e08cc1424c6188ee3182600c46902b20012560d6392a0a3a1c7aa4a6587464d02300c3d90c01297e024902e842f085c0ea44db89b63492418c46d1662471c00241cb90621f640e549e5941a0c4c54749679dea33ca4b2c06919c64de49ee495d8e0e4ea2470d13b22cd1596105826888bf2434ac540fd88be03f43a088e102d605b404a80970aca23a40a7419f8f0616cc0cf40fd8aca018407e43b181f20ec2493c8e91c2903f622f856501fa1e0c2d986e911e61cfc87e88e188be35b207ec0fd11c217d467548e181fa238428e8cea91c303f42b288e1012e3612470c10119d5117e2b280fd0c12117c398872b02f610743788d0914bd1bc634b895c88bf159422f81cf012e03f40bd841d03fa090438c803302ee189c397873510fa297c4b286cb0cbe1bc222fc45f0aca182438c80fd03fa05ec20e86cb12ba197c12082190de1117e07e817b1eca10742de857d2e9e4aac47088db0c12249c28e851b0e5e1cd45d48f3d19fa189c6a996d708be510a493c0fd02f63d942de857f0b021074304918f19de3d9446d8fef21b22d3a470c17b1eca03f420e809504b64f8447085bd2e9e15f42c0892b01c61fec7ed8f8b1fde0a8c5a548e19eca3002378cf1f208a49ec470456581fa1bc44938967190a249c04b8565012a27943748d8893cb03f4493856512ce5c9c2e294f50b7e125c2bf83a513ca31f488449e5871e1c641208985a02a2e948218ebd205a00b46e149678102321c0b696e50159159607e8927012e1d040b2816d02d6259c9109727244a090438c944f0ac921b63a8886c92cf388c77f875f11ed251e0bd8268924f03f46b686f19eca05ecaa7841d1a121bc2392cb5b21562dcc5328b708c4f065c97544978e661cb44b593d481fb1e1430580fd124e1cfc28e92c30b7216d43928b9d175a182c3c284970c4e2b02392c0fd0b724952351cba51bb903f607e84152412333c35146c1ac5a429207ec0fd0e4a086436096e529811b0607e862b0d821c944a3860b0f0a48bc2e196a90afe103c654922504c9251e305947f24a91c96305826901fa1b0428e862b0f0a020405687251de24b0a392c0fd0d820204056816b02ca0254315860b0e161c1cba98725034a103c4c293fa8e4b02f4a8146c18c56182c3c2922f0e7e05dc47985d10afe144420740fd8c161e1491789470e4a496439f8e732fda24d4479857f12ce09a404b85d1081e1b0407e898892cf5fb420a92090d45251e3058741214a05b449d89e48e4b05b430597ed04d1) (q (ReplayFast.packedGroup 6 0x1ceca198e87125239aa166c4f71af506160058a9080a304a407c813d064a06d4028876b111601b48c3405180a2061215cc0751cd50a2e09e867b05f1014607f80f9027a0c940da967d194e014445d89891ce2215c9449448830b040407f80f9036a0a2c4c487f111d226ec1929193053619ec7b785510cee01f40c2428b864a3a0c4dd9193053619ec7b785510cee061629781848347464c65e4185a40e0bcc66c4181a0720c0209acb3903b62d4a084d1e71f0503060d282ff057210aa041c2010b4d002e54989b5036a1e741c781b11026002c29b810110be213404180c1153e14748ab914b082a107431587850212320c16186c925a1042628e8101036a2a5c35a8a8b064e267ca2a40c1871e2a4c3ce81b5136a002c08081b1102614dc42f884d0106030402d885b10a6343c0848a970d5a060454c813f0a3242d4b824109871e2a4c3ce81b5136a002c08081b1102614dc42f884d010603043b9889919060b0c08482d725a10426161805b15160b9c8598bad18590306bec8a8b0d6a2a5c64182e31085020e0a6800b089e0d9400287b3152626d43ce81b1102614dc42f884d020206d420f80cf0182020c02d96cb2fb22a5c54584270d660da409a8a9f02121a0424641358d3a123a084c8ed11d61bf414581a306a6541a041c79d152626d4409800b06ca0304067814d089e00143d98845036214dc42f8899020206d43bc8083085e198c19740838f3a2a4c4da881300160d9447688eb010604d2060c83d1531020e0848185019e053422780050f6606c429b886123520b341aa878f01060302166c4a10a6e217c419839a826b1ab43bc800b06ca033c20f814d089e00143db88270f6a1ffc3d98a93136a1e740d888130a6e217c44c884d10ce040447688eb094a0dac1668d3f153204d41a8848e859b2a4c4da879d0362204c29b885f109a1ab42528779029a002c2278365000a1ecc4228899059a472ca3d839306350b3654f8a93136a1e740d888130a6e217c42686ad094a0da41b5877900160d94067814d089e00143db88270f6a1ffc3d9885d1076226443388ed11d6109c09a831b0d0a1f341d785ed07c104d61aa83ad0f1e1b740538135059a1ec21b2c1010f3a0e3c5498eef06ca4be468781b5083a204c4478efb28f2059485a436598564d0449980311c0d0d4600581010f3a3b7c340841f001604042278a93136a1e740d888130a6e217441d885f1132216c0da814d11da23ac00280cf0f661ed442287ff06361a7469f805b15321de4197842f28f61b4c35685930b2a0b343e68701075e21ac2e483e0865f199c21386db2fa62a5a18dc14d0016113c00287b3019e0404549879d136a204c0d881b5071e2a7c1458669034650742f885f9153629d445090a3064a04f4987809711ed0a2e3b988450a6e217c41988ed11d610bc21886fd034617b42f885f715361f3445086b106d22a3c1cc831b0ae625e2005ca93136a1e740d888130a6e217441d885f109220cc0da8a95065e016c145841f2d962a5c2108423153204fc69f8a9f06a2002cbd7435186a21a242fb847f27ee03acb34428b865e016c5498a9506a226d43ce81b1102614dc42f8849109a06d423c847b0d0203ac1458365152e1aec089812d0f160b0c968436589261ad422492f115150a2e5498a9506a226d43ce81b1102614dc42f884908f603ac197805b109a06d4b658a970d6a5f64545408785ba1bca005ca95065e016c20f96cb152e108454c8425071e2a7c3b98a9306a226d43ce81b1102614dc42e883b10be20cc43188ed11d60dac1b4849f0516020c043878f00160e7443987cb0b461bec31d8619083a361c437428b953e2a4c54a835107ca0f8c2f883a915364e8c5d6828a865f2a4c54a89b50f3a06c4409853710be20cc2628a95152626d43ce81b1102614dc42e883b10b6214c561832f0d0233543c2836506ce2a34a4e92e915310d9e1b3870b14ea429404685e907c90d961978a93152a0d443ce8813105e444a197c6cb15262a541a889b50f3a06c4409853710be212423c841f065e2a6469f86a7222d0cbe54989b50f3a06c4409853710be212454a835108f2107c56188991066108454b97af06ca2eb46288a8f065e2a2a417ca93152a0d443ce89b5102606c429b885f1092216c429882f10f22b0c3bc88330d02335428d8a9908422a5c08997af06ca12dc9948759258629d243cca93152a26d43ce81b1102614dc42f8833098920be54a841f08f2335428d8a992b465274a1e8a8c902713dc2818a99107a2a523cec79d098e016a3ceca93071e204c54f882f199612ec54b81b502021e746418843951e0b0c640482f90262a7c1c78a9b199a12ec54b86bb02265b2c4da942b083e06c48bb8a9890270e3c666869d0a3a040424846c985c6016c16b8a8b0d5e0b0c4da81b123ee4f645614695936a2a6c6388a848c971d4415889ee8c8b501c457452b82b2210a278c08104d112be5b58a31060a2d7a1f4c779098e0fa2256d28923ce3c2a1f5c18d0336426a144c19b006236aa0f3c3290c0a191c7a6911d2f92193c90b87ed192a3a4c98c81e70292505a098cdf32bad046e144821b0512321c326864b0c8a12b43038c7f133e4584325864d051212b463f86450236321c4cf896b09123b4c81e411b8c8a321c325864d051212b463f8879133e181c30585af0b72) (ReplayFast.packedGroup 6 0x40247f082eb1f8d0d961b2845120310d9622c8465208d0d8e0b6874086ab18c44ae4311896645a43a8930084970bfc188870f23350676642801f833a347c00f836519f9007e040868d003e325c65d836319e233e4669824b06aa346a1b1c19d1a3d007e0ce8d1f01021a34678801f02da33f401781c3064a0c8c1a98cf929b61f544388d270e32153200fc0810d1a33f40ce8363003e325c0178d1f19e2344c23894db0faa21c4693872119f10d962358d0e803f02043468cfd0342067465d87570ebe1cf419283291a3e33c46898cd319f211c439082eb049627a45e9801f16850d8e0fe924d06a704a48de41a18ed21d5c0d0865506a604a465881d9043a0d5612e93e886a706840ce950b0eae0c9c3b283230dda229a0d0c1290ed21d5c0d0811b0cb2343c0ce8037294a29941d28df1156e07548de41a184320684a6681fd033a00dc64390bd19fa325c2b588c70fa6027443d807306a506860fe8219190e09040ce8cfd192e15ac46387d310f606841a9c63b1a0a25a468d41a1a9f209820cec19d199e280c0ce9575249a0c9c191806129562d3c67a419d833a04a467a419d834206741938323058652ac4ce41a183421ba401b819d14ca37c467e8d0f237a34241928323074a2ac4080869d141e2fcc54841a1833a32741939193196207643b2832328d906760d0819d299a0c9c8c98cb1064a33d46698cf119f20bac151909f15e5068610d8cb103b204a410e419d83fa090467e8c970342113c2438353196e343c1cb819d1b9a2a1c6d48073126506761208cfd192e07f40d0844f196e343c1a98391090a121c0ce87650966040438694bf1b3d06860948cb103b2087402b806119fa07f41208c97118e1f54400832723261da40d0876506c60d9c1aa96d1081a03241b243559a1e32c43b2835486cf343c02b83691a660d9c6a1841b1d3e316c76943698ede03e44ab43678ed206843b28d33081e350c1b2d2850e190d8e0308cfd03fa090464b88c70faa20043e7882d064e464c658816d2db60d8c2a391e104c2019439b8c87082e1834842852707ce171c36584cb0776353c6458d2c86c7343c658876903421d948d983559d3e4fb40c886cb1a62322c6a94353889e38621a8c747153a4e121a3d4fb047d0c6e1928189032a04f4731431185f24cb4148855b03d6504a0ccc03b19ca121c60c8199287503d6066815908e600b407a927506c50c2e6f3954086071764aa542a995de112214bcc431faa05ba0e0d05308ae412a09bc13708e611b482841379d7e1194760410f836a458a05fc051021e0b0c17186e1042e02fc34084f303820a5c279851b140e29b46248b5b21562dac5b987250efa04dc381940f2e722db214bc21709e6043c17182c3052e2de45da89e108861fa440d4297821e0b0c171821709e6014462484f30d022d6c5ba90ab0dfe5d5c58a41c180a259b45368c4916b62dac8558b790dfe17c485441818302070210bc1b502e605dc0378139006245520e0cb7915e20c0c5b341818e32336c185831116b5043e0c083a100c206d4096810f00be23a40868113017e1bcc8f397d9071e1b2c61d81c1048205ec04a891924aa523c1318d0b065a587c03e82312b8e03c44ad849b2a4a32346fb92ed1f564f9a0e0c181074201840da97d900a20704a4793190831070605f86f300c2074461d8181074206d4096805f11d20434089810f0336479c028832d2c3e25840e08d69081e486c4ab83c125f6256c54041c18832060603080bf24aa06d4bec838f0d9620d48208f1f1d7a00ac3ae93e71f1615c495840bf817e06d4bec8795074a017c0c0806103aa0d420c0c05f00b224f40da81231a12069205fc1b5032a06843b1805f029a01441c780612fb2419c1d286e9038202fc01080cb042e15ac1c7814d102e3af42ac9014817f006c14b92ba80a306d4192813d00a25f640c0819906362eac096814f0ec6333c37180bf06a60e3c1d287130b62017c0e085a9055222ec0108989186a18e41a342a9829a382440b80cb0ad64254154936086a706d409e832511ee00c498f40bf8b6a155c315862d185602fa18dc0510332048c465831a86a30e3c86e431b82460c6c1b68b93289106660c08051036a1ba409697d9033640e47ba943d030201440da86e9025a0c6c67d81130e1a04f422781990b5616c42d996451b1a10746a890d92c29066619281991f6506060da8051052a04b418d8180865f07fc1028460863706d498792c5012e23a20c0c1b500a25f6414a86f3251204b40cd818106032e4c1b64181827a060214ac051027a4c7c14a81b502462eac192828885533efc2ac8f00852b0a540da80512fb2048c5d58301027a4c3c96291cf012e05cc17e97031cd658c428f848109d90a560da80512fb2048c5d58301027a0c943b182e305ca0aa42aa82950ce63d7c3c4831b261e4b14a70431b8aaa183caba86730aa2481c8b481b50ec622e4827831b00be00c41c5908b20522c4218dc763058600846eb817121162c22154c1b500a25f6414d812317560b9409e832502de0c6cb189449118236bc0da816f1cde0e3c008814d055209046d5431b836a014409e816f2fb20a6c67481b500a255d417297d9053639bc55e801b02462eac130832505e6089c7438e6b080a0ff41d34301827a0c943c1943d0e164f8445f816f00ea0a6c01880af19d2)))) (q (q (ReplayFast.packedGroup 6 0xa7ebb891f904d108de7b38cae832f02a4062418f83a2465a0b7c62d2301024e05f841c803f11e420e400799620c94193816f19ea001c3468c4719e2063c1518cd319f20bac5a5400782de33d400f858f064e0c8c049800729562d3a003c1972f12024c0038d1f29da33c400f8cfd0ac231cc066898b1a1d001e67e802902de33d400f85611962001c3678cf110ee5354a99882907360d820cbccfd0052020400f8cb102de33d41018c9720fe324c3e887930d8505be0b78129003e55d40cb907f192e33f46588201196e19ec639416f99fa55d40cb907f1a1205bc31d906b2375065e04086b282df32c400f8cfd0ac2163caba8c970402231c3e8879314061692056c6af2a39024ebd8801f9a2e05bc00f809319fa0c941948c4707a23414a7b86c904bd007e04980ad1a2e065c623801f206d065e67e83d11a0a548468440ad832e020400f86c90159065e04991bb19f9063e040801f2e7d05be040801f199e02b2049c16f19fa32c4192818f032e0c9c1948d1719f2334ca7b8d0501264efca668239046e346c62385c70aaa006c2b38255053e33c41a182a319ea19ac12a8325064626041a98c971d3a35341898afc86870954192832706462bcc57a8305060e2592049c329064a53dc6828cfd04820d0c00f8c47005201a4313814d01261e8c3eb8ccf19fa0d4c289462799f20c9419184ae868733e41928323095e5d04313416f864a0d0c33b816f1a2e33e468d8cfb04ba1ac20b7c677043e063c0cb80ad141602040b7825f0cd119de10f8cfd0646007c36483531416325c62388c700ce1f5c3d193dd029a19da1a1c6c90da6007c07583530bd2087c7de8cfd192e0d0c62346d38bd2087c0c781970d92098405695d5010219ae0b78669942e19a4639456f80ae01740104513918e325a1a1c56f005207243eb882906860f743e9887b0f461f3c3f187a10a2619aa364cccf1a2d1b0e6c18d0e8d6b15849f746b3803e02b2289c1a907ba47b41118c6f0cd65c74289877109aa1f0491446b18646189c25746ad8e5a1ccc3a1440993121022344d6e504c91a1632886491e8d19ee62f8cfc8cef0c942578cf88cd3055467c4667a142582a325d4c11c1d0b06bde82c08c870c9c363874c8c7306749b846199c36018a306c55b11e6309439f43198ad20c622fbc16d1b8231722f6d035079e40722eec09b2ee2027a2e4c51d0a36568a2d1c11b1b4516562b38968830f1d940c34593803e237a252c18b094915ce3b0864a8ad710443e143b1821a0ec2156c761055914de3618e5a8a4f02dc6b4404d809a46c228cc3a31f5d07e60fc8551262e07ca28bc01b1ed913b62ee8df489a30c9488344c59be2190a1bcc00d06f112ce00f8dda89571e1484844a5833612aa250c1511de5127e0bd809e88ff182c23f449b8cb6046c32c449981020b8223fc0fd08f71e1434544798c561052239cc4d047511860da933688b304046c4445785ca1bca228d6350f0a1ce434d89508893044c24c4431847208f41598c4c885f268c50b92351365108e78f8c2320290fbe4f28a9e84db48dc1364383896612c42c3838886ff3f9c80582051e2d0dde3bc878117c10d7e1af83770a9e0dfc30895170c66101c2bf8e0515a10dfe1af8633080e0dfc1c1857f138d0dde31991b303360fbc0c6819506ee38142118633080e15fc1f7858b04390fbe1af8633080e0e0c2bf858b06ee0f940948e8d1aa226b4b048d3687cb00c4172806286bf18cc8d9840706fe0ddc702840b07ca0d7c21783ef207910be0c68288884b525406243e58c6646cc0cd818d032a101c2bf858b06ee38141f2821d0847426c47b4421889e4caa1f2c3770c66101c1bf857f0b160f94134827d0c7618849118bfd15750f961bb8633080e04a48d980b7070638142a880310042018c0fe83e50d42362ca2e844f0196410c75e8f1f0ad2528a1f2c3770c66101c1c1803100c6162c2c38d6323660dfc0948241033606342bf83e50c4230e468043e58322188482b435f8c66153c4c79459236503beb688b3c801300941af882b0f76134400480ee87c701cc0188927297d0eee08d85c08733142452b41a1a28e03da072c3990a3a01840d087850c16046c07283e1135638d2072c3990a3a1cbc39b80610f0a03921d7c21d0e8656a21ccc3af0f0a182c08d81fd034201841dd83e30cb610540f386050732154486783e505b20b94a6b949902524ddc21043e58776046c3c281fd034201841f1865b082a0ebc9ca8709107a0f94091812b00ba015c87d8ea28843330c00881d714460fbe4278cdc87cb182c28b43e38c76191c3158cb32646405471a90412eea3e2a1ddc20f075f01840d086050c16046c1dd83af0c8e0f8c1f2875911e61c2c7a693bf07de087442790ad0b1636045e08ae087df182c1f293e92f410f963058b65075e191c3028785023608740ec8743196223fc841899f09110f8e3c29394875f1e1408d83af07c3196c3158cb2877724c434e83ee875f0684030932316f50eb641c8b7d0d9a43b21cec17721610686305839d0342027c28e94c513410e76305809f0a3a18143c2839d0c520e621cec60b013e147467486050f0a0e74bd0848b107a3a121cec60b0202027a1cdcdd518e5028e50b850b01450e668418714872705dc50b42bd83360af479b436b8e3a363c6e743699fea3fb41e68fe886cf) (q (ReplayFast.packedGroup 6 0x47f20dfc11112dd056664a84148283182c4088135800e182c3c291750ca903a62c486f481a7422c29a8392817f181c3c4811b1ebd02be573850709ea285c69f8aea81230f6462240678c56126a027c0071e7a092c2154005800e19a4b0f800900ce417c00292b307ba439c6eb804e800b024400280090cd2019caec8ae2812319a4033800504c1019e004901d0cd2587c0fe8abd1856013e334949f0d66002479380052c1a5794418814d02aa47e48734009800a1acc334961f293e02bc8738025017e4acc2bc839706c2209c428804f157a0024b0480670d961b3409a825f0e6e5444aa54067872e1324249841d0c7620dc2b885770aea53747c440098cd2527c3598005015e439c05f92b30af20e5c7c8884f0011013e1cb802506c2209443d882b0f4a20843f1804f00ce465c982800907ba088ca988a3b012102fe35986690282527a057c6b30cd2527c0a080070cd2587c6eb80312f16001c05f8005006207f40578e6f2a724d0433485792c3e527c95983970d6600b41b0882b0fb220843c887e32c1a013c0df812b16623c1c78d837107ce359478e85d324fe0d1417482eb0cbe3e1478940bf800e07f4334961f025600c405788f70af2527c95983970d6600b41b0882510f658346eb8005009e4c148b982610b9a50b430081651f2102be00386692c3e527c95983970d6615e46eb803100b254dc010404f9efa080478740058cd203a4b038007009e04d4334961f293e03a436680d300621acc2378123025602bc982871f0a86224493c80bf000903a606980310cd2583407480af20bd03a635986691e4e00ac027813504a203a48fd41358cd23cac7cb906081a719a487386b32c1a0554027961f293e04a4959855f102e364c00283970f6e4184793824f0faa226a05fc14d23a5013e35980bf0056013a05fc00701a602fc334960d2c3e30d4359949f025604a47938135038248e49a1815921ce192c0aa88b3142d070600386692c3e034c793813503fa30d4a4f81c104d200c40ac838f072a4d0478d4159806219a4b0686b3293e056402c80210196262c9594159800e00c433481fd2c3e04ac9a088f71e321acc334949f08da364cafd81591e423e44240922c838319a405f80d31e4e04d4b0686b3293e352c8738155256611b41cb8d92826b165c02d404f800e013c05f86692c1a587c61a8201038215e409a41c18482094491c905e826b19a4b0681cd01d31f5c93c88290d6619a4a4f92b308da20c492980f302aa40a406596d321cd013e00380d3017e19a4b06961f186a1acca4f8f071f2600ac2b18135039a1f5c93c8c0101d23e4406580cd019e3e047c68673053a15cc24086a705e60bc415487330856374c202804e826b090412892391f2903a635986691e0e00aca4f80f308da3e1a069c007017e19a4b06961f186a1acca4f8123025659f4171935307a208fc120829501a60654735813501d23c1c7c98f810056158c0e680cd0fae49e4079814188da4aca09ac0070ce60bcc48e8e8681d34a941cd81db040d034e00386692c3e30d405f9353047e0a54b3e86e10dce1b2cb0686b3293e048c09581291ba6229466082f70282052407488bf22b2205455280d3026a185c10081c081a73e4c75680d281d3001c334961f05c659f437386cb293e0e6c074844f0d322a949ff844d040e076c0698f92840f561459940d39f123e047c6839501a503a635986692c3e527c09482072bea185c0e082011d5902fe00386692c1a587ca4f812b025255e43f680e90dc259f41719353067a1d6c31686351d2e09e47488dd319120c9409f80bf23a2487c4f6433d800e07f4334961f01d20b8cb3e86e10dce583461a82831c3625ac0ca833d0d3a4e342c686c31cde0f948f5829b064b153419289f08d8719a41d09608867b19a4b0f82e30d66527cabc833d09e64acc2368a06867b0294334961f05c65834359949f025255e47c8851102b211a4524849d135d03a600386c30cd2587c0fe80e90ce6326448693cb0e661cb47a282e681d31b0c334960d2c3e07f407489b912be08d45ce95110a3a443a074c6690fda07f4b0f8123025604a49ec930127961eac3a984812c120a0c20d819500be03a419e46c38d8619a40fe949f0d663e44234960d02b24acc2bc86c9019639bc1c785588d9315e4b6990291b251b0e334949f0d663e44234960d02b2439c95985791afa20ac3dd8004867b258462b87610ea619cc19e946c8d6719a4b0f812922723b0a358c2cb27c51a360ce92188cf7001c01a81b52432067408f8915189a099233bc0ab0152289c5a08a468cd71074970466983fa4952322c3d7000e03c472e91e2851f0a3c14a82e68c4f001c6d543179876016a125c931044b4f64173400987b6055c004400385d615a439185cd062e203440787e30faa089400181cc83d308240ea4199800e046c39b97692b62175c2969512823349349f4803b0ce6464c0cc824b002a04640f492a90d7a1a84304939c849719cc66f924d27d200ec663824a8687247c0f483428b4b036c62e4513800e4e9c3534479a8ce3062156c0070062287ca1482ad082911ce5708b69061e28ba1e8c00708e50e6e5148b4d06262d621a9c60b06990d0e117822d25510ca64fd89c9142d0c9e85c90e51b323cfa192c22705f206543224323844e324417f825f0282073c01081e52a71) (ReplayFast.packedGroup 6 0x113c5df40e9834219343c480e9271d0f963c4828124be02e425641a18342181c17285a2834353146748cf70c8e00c473e94b512b22af41f240bf817e06843268cf7117e0f9437948bf8342193455e86f28343046c0d048b9a782514c8ca48a789ea156a23cc3a1006223a48fc88390829059e2bf894880a7014c00b803702c2059c01e43438686246c23c4343aa2e0d0a23cc30b0e560d9a1a1c91b0b7a229c2ad431b8ce611e216dcce50ce6464c92693e900761a9418d943b05b60d0c94d48b38ca20d9c22a85c2915f0fcc20a48ad8e6e278a1b0c3970ac20d82453c5d706cd1fd632688968b2b31943fa85948acf159c62948a582d61fc60b2842d0fe10f4e59583d32229223e4709112910b08bc13343458586221416188a5252a223c84583d723c60d140788ee90c924224ba9944927e20d9c7118180914b221444791e3112f0e9420e488f9b1a50a41d28ba4911b422c445cb932ba92216134887d833a438a43dc05f00b224546c445f9a3822bb45c885f9176921e679883dd1e7121be07f80f9287a4f849ba80751d3107365b78b61060e2e9a090c1210fd20992076c02b01da073241bc8bb045220da435c1b500b2017c3138e268a275c24289486580620594264484d9db60e54771484581fe047c1034843836a066c02280b71b9120ee02e8057040d20e61fd804b040d20de47481a490671c4c7af434986921adc8da4831822606d484d8206905f181438748258ffe032240ac11309620d5c20740098b1e0022407c32b2bfa0c3c51f47718ee24e4a406c5f3269918363c2876a839315a49bd81c88b1b4e742c6860c840b27645d18b6f290e2e5a0ffcf9d101a07fc1028fb0901b3c147844449889207fc1028fb888933ddc1018f0c800f001c2244431800e10c2306c0070c191a1600386849007001c6e940c1800e03021f1c00707c5042600381088617001c1854801800e375a3ffc0071a291fc6003944a8fd3001c6264289800e0a223f1c0071bc1125e00384968fa7001c4b347d1800e42d23e7c00715811f360038de68f97001c67144ad800e12b2325c0070c951f160038cf28f87001c6d847c1800e4b9a3ddc00714251ed60038a1e8f67001c89e47b1800e440227ec00709f91eae00394808f4b001c6e847a3800e54623d0c00717311e760038e5c8f23001c7db478f800e3d823c5c007284d1dae003912a8957001c2554769800e385201ec0070079129600384a48ecb001ca084763800e4ef23afc00727fd1d7600393a68eaf001c8b5474d800e29ba347c0070d1d1d1e0038b4681bf001c06f473d800e2fb239cc00726a51c9e0038ecc8e4b001c4424723800e3a3a1e1c00707851c8600391828e3b001c8af471b800e45ba38ac00721e91c4e0038f568e1f001c7c14703800e2fa2380c00715511bfe0038f7e8df7001c38d46dd800e3d1a36dc00712091b4e0038f488d9f001c74346c9800e3692361c0071c851ace0038e208cd3001c3e24617800e25ca300c0070e4d17560038c328ba7001c61245a9800e307a2cbc007175116160038b9e8aeb001c44b4573800e2b222b1c00714c514be00389de8a5b001c4cf44f5800e25aa264c00711ed1256003888c8927001c4014459800e222a22ac00710f91136003876a885b001c3b1442b800e1d32202c0070b510e6e003852e86cf001c2964127800e049a1a5c00708590bbe003842a834b001c0d242d190ca13ec283850d186d0a9659c82ef13b10a460cd95a0820f001c626823e80f330f400380870d2e3dc403c875b121a041c9a982392af6006c0a2919105f9038e07192da820f001c7b882e5010e1e0c03c875b0d2e243489780051ef20b940e895d514e901e60038f7105ca074434e80871d0e1cac384870b2c5e531c03c8a892baa041c0028a7f150629dc27a8366820f021ca474079800e3dc4743962f0e0e1c2c39582e503a21a5c0838079050202d409480d30a2250b203cc007010e365403c8dd2820f5a4c96f4087810e0b7435e8f71000e021c652967d0d7a160408385b7126a1d346f78a68820f59f40438ca50f064bc4106967d0b021e0c97882910e1622d448d8a6904264c42043c007187659f497882dd0d7a021c0c081070ce6555c008801b03ae0b442c086a50dca156c22c8c250d1e3a3c1528bf5232e2b8a168c10725e2021caab801103ae30ec0c08ce51d720b7415086cb1fce402c78b837f05a1041e16e81070de5083600382131cde0a7453190ef0691041eb3e820d1876021c0c092f124ba5f143659007201e3c5c802856d08aa198c348889110521c347fe8d49005e041a043cc3b2cfa01444f8834b0736021c10688571922401c8078ffd285a11ac84583ff868a44da1cdd2f1052259f41cd83ff121a215a1ffc0070b023b74296439b96ca59f402492f105221a941a58c3b00a227c416e900b1e2e0dfc8038ffd000e113c1c983971d72520c88095d486974bc4148967d069616142ea855a86970b741a59289116a1e2430a434ba5e20a44b3e85810ab639e4444819512da215a168c2d100560d2a1c9c3972f290dc65e68a1716062c321a2d00d1c5a0f747fe433da7823162192d6011572142455742f78eb21252179c5db02f6184a178c00717750ba6ae6859918290aa63168140852b296c55a424b800e31345544207800e06d46ce41db87fe25820e0d3210236))) (q (ReplayFast.packedGroup 6 0x47348cd4141811a007400881690072155438286bf0cfe05040b8d3e1023e0f420a0d1cd2841023600e801102d205b428e851b09e600e4b6b80dd0b921554a1e823927d2213c4d88033131215d2008c01d0a3a146c2798039055a01d40a081710e5e1cd467f808d209e1724222844b287a4ddc8ee80110036005c67481d72e5a14e412483c7083902365d18b3917162b9c4ec808d18e105c61568fcf00ea00e400e851d02822d942c7819f00b6223456989bf15ce2bb40d884c30c3e574a0a0c2ad00ea1a4c00e851d0072016c7e788170b722ce45c58ae713b241dc3de401d855a01d400e81c11f9d007600e803924c21d040b8960b0282497469f848f15ce2e84af482a4828300740a0927b00ea07f438c814d21760e3c20e834c82e34f846a58176828300743a08075298a0d8a00ec74102e20ab403a822102820c8401c801d055a01d40e28205038e15fc6558428838f08140e3800f002a5b442304205881a101c8c381e5806e48120e3d3e9043a35849c08055019247320e2c1710839007601c817100ea07f40a681c70e164f8499f85451a9648e44c78065003a106c1ea8f1f1a76071471a41c780724efc0b8807503fa1c6467f8419208a079422793e919be3c7c7ed856d1a4e224c3ec9069038d07960b884190072498481f93bf1f82411480a847127d257a478f8205048a2b9a0b8c32102e1070608d943682e31e1403a849b055a018408f8415108620ea01cc171036a00e403a805d06424d9c0ed4171807207040b88740838306d401c813d27c208cc62a81731af224520b8c1c102e200e41904171836a00e403a8e7b050207940ca819b125a05c402e8626838306d401c85db2eba51420a0c01d0b761bba01cc14100721e140e040398282119c20583e10a3a146c38c814d054e00e412a96df19fe4fa4a6142559d1a40b48019015208638d412a8964807300e467494c51da222ecacc8280854f40b48018f1f09fa34ec12882a719d2410c1a38cff089513f6aa48ae288cf146c654921711c90f8628d8075036a01741f0816d02c603e422681db117620dc31b88e500fd0f8603a82ad00ba48620a0c07502de0f8407e814120010f8603a8061083a10540f3893f21490d8e67681b502e2065441d42ad855a04a4a6091c5107601d2156c2ad0e8213ccb1b82c324c2281c0948816855b0ab4233812900ea07f41b181b502e604fca7383e086c70d8c156827d08ce04a438c814d0a3614746748cff003a112c20e834687c32af4b05841d0a1e108a1a6cfdb208a3af492b9014855b04a4156834d00ea03943058ce90f0a4984110832125d2174464786f7209e37a2156c34d157a182c08d878508ce04a41f0849b055a1b0a1f0c6470c5a2c7c1f09098869b1e1403a834d12761cea233c21500e910a608d8db286c70b9403a41ef81fe081a03ac1ef02521674233819b031a01d41b1842924c2461c28d82c515c613f4941459d8b3a119e0f7812900ea10a493082c524c210a47fd807503de06d407c80ff02023fcc4228575002a012419082211fea24ac4a2846715ad01d61b1842903de074c35985e90336164c0e9884f0bb601d4a2c80b912291ace0b0813d1a4517a622c81ee86c707bc1b1842903a649848459637069f0b1456f8ae3069e2b9a2cec429036a0a22223c2750d650d1685f88b483df10a493081ef068a0b1656f8a7527e20b140438ada868b07bc21483450bd2498456f8a7503661e04992881b1032218c441844715da496c2ce84f3042e2b82223c78525d22b8c99d8aea83df07bc1618429068a074493081b50f9620fc674851b0a3a1cd43da899d191a2ab422347b5822200c43da41ef88520d140e881b503de1f2e8e2884f261e176c3f4823c83df10a41a2926119d220fc279851b0a3a07bc67f8a070896413a0f7c345107e147439a872f09e610a467b92610c0a02fc0f78ffb1d6e3fa423b8a0683df2af417381850f963cf40f78004907f10a4325ccf70a224ae40188206868b06d4acc83450c96530414091c510da10a4930930f0fd208f42a781d10736422c9f888be8c970d14acc84292d210d163a084f3085249841a28081247e222c56f89bf15a61e0441f434588524984436864b1f7a22fc16193f10dde2b8c0e88857068922fe3a084f32c6e498440b8a068c9706d43254429885203f40948fce8853231c16180fd117e21b4b1b8741036a4b141209261187a0b9c467809710ca0e3c02c80212aea10a417382af1a0110a6002979d08524b42467d57504d1231e45f887d24aa09a245fc0fd06a63d941e5c17b0c1210745828474868f3c7c75e83cb2089092612492230ff62bfa0fdc19504ea07ec1a392a52e690a1e0d68287130e2f8c4f5942516ee21740c18bae91730e648d783991499223e9848d07181d0e1e1c183868f430f4c44744eb817e1e2486340bf823602fa074c6050b4502fe05f80e91b8d02fe07480bf0f121ba43e887a102f6096c07b894b250213ac31486991aca04c445c8bad16f614a4a428dfa917318a445c90028fa31e2437085d30dd21a5c47e870e8f4302fc3c486e10343174c30940e98342191c05f86010f1203a455e86e10d9e1cac1788b17036a1f421f2c09508f103a60ce93d9017e39f40d08eaf0c9a191c300878907ca00c4b3380e9000a0cb4b3e8a011246027c0da8051051240a43d087131ca6) (q (ReplayFast.packedGroup 6 0x3f432a939d245e13cc67495f5020e024caea82c518922b7a049d4af18864ee40498b9c800750f40b681710282007400181752baa2b9a0c3c6e10dd213ac03c4175802219c400e9297188647cc2a785df173a111435d839a80070074930943d2bd205b403a80110762000c7f38c8d010e4e7c96a86c5173a1d84018938f188652d2001c171003a004400186e10dd205d2001c3b1003a4984a1e95e902da020405781b502e2050403a801105ce2e740888c43000602940ca81c5030e1d443ac876101fa195400289bd155621049cd41c59b1651b40188900800705343b4800282eb258c03c416d82e2050403a801d24c2422c1a740af836a05c40a08075003a004407c80ff023e02bc28d87330e5a058c3d294b9211622ec4c4876502da1d8407e8005136629cc53e8a8314f62a846ba416d803a05c41e181c4815f007407f81b502e20504008816d063650f40f89259230e05d409f813b1a8602bca288d2f0a9e3dcc5ce40afa11602bc0e341f1a73a05c60f8817100ea007455e8d8c83e306d4008873703e24ae409641f182e2007408f859282e306d40088737028201d400e926102ee463c0ba9299020204fc09d86b319ca30fc16293b31a861cdc1888171164a1b8437487d100f1076e39587310f9a1eaa0ebcea11d8a094475c4003abaa071c0eb8f21200a41347ee80031f85075eaea81f103ae3a8478b8f0f03b63c4a0f8cec5201a3f947e581db88ba0bac58041d78ad2075c75a8eb900063aca0ebc0cf01d9071e792904920b63f1c80483191fc1050603a801d03a101d60a0801100ea1cdc0e0d18f230e20ea0a0c01100ea1cdc0da813101f205840a0419f887635645734171815e4142083c4191b5901d6083807502db058407c8169836a0506226811f0a5d01d603a81318a224ae441d410780ea041c1b14121836a1fa474c410781fe01d402b846080eb06d40088719029a1474399872d00ea041c07c8163024204c417780fd102201842ba844d0ffe328412a41318a3a007400887610262021c9cf8b9d0ce621bc6724131803a058c00880f90a3a06d48c9943d00c215d4226801f212a1ffc12441218252041e03a808da38a530441d4075803a01d467d801d280a02343da801100ea041c3398b9325c5041e008851d036a0074930943d020e2e7414b95d515ba36040bf41078022007428e87330e5a03f4a1e851b09e61a5c494890d060257544d840fd86ce1daa046c075003a501467480110a3a13cc0da926105b20b94b478b9d232250f414b95d5029e0b0c089897680eb00740da807500ba048c31340758062007493b801d013a01cc6fc94050f6a004439687330e32575410e83af0d5a0184bac9217083a04c44c2401d803a004438c814d036a00e403a808d076e17d40bb8265238a4c3c6928733173a1f8c083816f04a902360da8075258a007401c809711d2023413080fd024206d400881730a3614745ce922481fb00440da8075007203f40a081730a3a362a0a0c01d011a09840da8075258a025c4748121832a20ec0ea40fd81fa004400e808d04c2025c0da8075258a156c338867303aa0ec402b802081fb007404681b500ea4b1404b88e90aaa1c1c1aa85e724b224743f8408d812e00e40088257011a179407e81098a3a2e7207ec01d0872155401c8011173a06d403a817302724b144748511040e00749ce80fd007209040089261089e555c024800524ca20eca36899d06d23bf2046c1b500ea4b1404b88e90022023428e869b27a6420c288817300422eac8d281f118ad023612b81b500ea4b1404b88e9011a07f40849307020e05cca1e8ca90b92018403a801d048211fc20e86a2821306d403a92c511d2007407e82410e320aa402b8207017a09e4b4d84190c422612046c0110072362c07e82570af206d403a92c5012e23a400e808d2eb2042400b80b90ed249644a2410991d206d40a682070042111c05e80cb000a106475e964b1e3d023600880391b1603f42bc81b500ea4b144749261260e041c0b987b3287a00142e4808d0042247c065828f133a3c5475b8ff1294502360da842c80eb007401c801102022e740ce80ff01f20404008826904ca493416d943d00ea2454474823f01721e9492c81da80eb09a40da8015024219ea01cc0110d2e007407e878312a248bc0da82410e3200e437080750c4202349628747130902361728051036a03e407f924d04d209840b08739106e540203ac0110252024a01cc0110d2e007407e878312a21a740da803901263dc407c8179273a17dc0b182650462113201cc0110d3a1e0c07e80392eca3dc41d381790d72310445e887a8073004400e80fd0f0648bc34e915d207e00e45d291e32db6438a01cc62116f5007607e8f650c120424305817b01fa10747b28fef00221ff49308621169d0046156801101fa0d4c1e5807500220ab407e83530e3205343a0801d04ca32a48008254803b01743464011803a1474279926100222e2c57389d916de1e04994401180224fa400e801102da146c01c808d033e07042aa8169028208e442741698aaa004400e8169007205c20e0c16d19be4f8465481c1211607160788ae283834f842ed886e833f50f40a08a592115050657589bf15ba5fbc574408d811a0074008816902da147428d84f3007205040cf943d006615d40cd8585109e26c407c8988833f) (ReplayFast.packedGroup 6 0x4a3413f82e50701006600c862d0f124c4c1cd86f329e213d44b686bd031a02d4481832087370064316878926261c549c882e5064103de80383971ff900663c493130c5a0c6ca7487892626153c2d186b90c5a03dc00c84150fda02f42c584e710050e26030841487035c243794369863603dc3c4883286c70c4c3f943558e6e1b9436f876286a70e84457434f844218521a6c73105dd0d1e44f906c8677004445943218f12195413f85db12b63d7a18dc82f12c50c660ca84e686231b7c39188a6860339545c242eb8b26213a16dd00b200a3f5c1d59006855b1e048f7401982f616d400c42a98022039422842a78022195a152cf6925110a5e3c087f6852312f4b35428fa75e4512140c189067509e660e84c30972309a020c1b90222010212bc39f0b8900ee01d86a500060412125c6a10f0a1f34a17424981b624620fcc1f9000908e62278727209d086677693ac82ff4614269417582ea02fc0088e4f05ca05d605f817f0f1219548f382f102ea025c04a80bf0f1205fc32a862b0032086473580590246081a10cc78902fe02fc345417f8b6a19242d5817f0f1210547d1824904320a5c35b8239126109260bf86490b6a10547d196e5017e1e2401888591cde47e402880450ac60924207417599ee2164125817484ab59ec906424b8c92479c4008b3c8473086439185e107ee3ea435e8281225d0866207917d27b5071e244852d29ad067e3bd879683371de421241718c1605c404f4187826e3aec234901882eb1e240ba417f82fe02fc3c48187073e3d4c32a4187817e007ca3f97ce82ff05fc00d847882ff1e24025817f0b560e7c32494a902e60bbc4aa85a9250905fe02580bf0f120e8466b865482eb02fc32a41738eb21aec3e2415397a208f2057c045081d014e4af92a88023054c08d81fd00a60044227821920323c8c0508cb680230864029815303fa3c8c80c8c2302e618ac00885b7015e205a0b9c1530b7210540ba401184320042029c1530b7216dc029814f97fa12ec2638c2680a708640a98011274a046c2db8113029e06d40c3819f0436084c6ae829f15f10046029821302a616e408d85af03fa086ca6e801120aa3e3c7f9902502e6172c81887ff00ae00cc6c880c91fbe1f7482340118b6e16e408d8ed3023e015c09287b1121e14bc131801082e718ec82a8f230142378a029c153023607f431d805320aa3c8c0508de30b8e172c2e690311f8a01f40198c9b1806012c06440538b72014c0cd81c7001e005400d8ded016e044c11c844f0426054c2db811b03fa086c0ce87b102e62c9c0bf423983de04120e3c19b00a616e408d8113038e4a1469a8b27082a0e041fd821b00ba049412541c78336071c0258914838f16bc2dc85b7033608e406e81c7019108e62538113086a10cc241890f0202185c1c0815d082a40fa0cdc113033616e408d82550969071e00681048337014c315840f033602dc05d80c90961014e08d85af038e00dc03980531936155413c920480a7071c039803711ce046c02983f3070234d4b94802080a7071c2d785b90712014c3b741c7842616dc2dc811b0b5e071c7d692fb0472098c89490f104ae00541e08dec84af015c4874255882a34d211cc5af00fa3ea42f294ad087e0f220e3c1c70bca254a0e3c1530b6e16e408d81fd232e098c894844f0202044c62d897f14b6120c6bf94371441054e2dc811b04ae071c1eb91e301e20a3c457865104aa08e40a98c5a84ab046c2dc821904ae03c410982910fda4bec12a85b704d2337214bc2ef12aa1d1a148c2570b72046c20a91e2851f095c08d864923c5071e0e3825704aa08642db85b9023616bc02e8057033e478c07886510c92105445786ff0ab63ea439183c104c623c40108fd119b9071e12b8255043216dc2dc811b0b5e3b4c8f180f10226194432481c7033e08c213ccfa904c1095e2dc82550b6e086c0ce8031033e095c0da8d891906025466e42578432046c14f809e84ab16e408d8255207a23bc80c9055082a0f641fb83e320a1095608d931c849301cc9998c788473155446e423184c644a2110c003013d075e0eb9514840b1ea437c41f793e251240c041f1896e0fec14841c7998a15cc7d441c587ee39aa0cfc2190236422c12082190236222a0c3c21b0432046c0fe90d526e23bf20bfd3a5033a358c8cb826315f105d610c811b03fa3c7c0ba803302fe34dc12095e71bf235420bfc1fd043205d480a85b7207a5d8c229897f207505d680a8f1f135a308a0b9cb2d1df905b6a1492b504c105064df8ad30362131c93393ac820f3f6480b8f870fba4042057c60d0d4d024e02d84bd146901e648e8e6a80eb1d8403c40478e8607da00ed1ab2cd500468cb8cdc800701d493080030202004434e81b50a3a263434d8171273a05dc28892b90062081c3a6812d008e0b9a001c16d003a0044001809327c233a4aab409382da02bc0da801d002201c40498b9d188604f40b98ce90f6a4642049c0110ce600743c1808700a2117c2ea400382da0074008943d0126000c621854f0bbe0e6c5ce4003800650f40b68171028201d400e801124c205d43c295d5245e2b74162819f020e05fa0bac003287a05b40b8814100ea007400892612baa0b1456e89bf15be2bb40bf88c9020f061c8904093800650f40b680af02e2050403a801d002249843a887590ec2))))) (q (q (q (ReplayFast.packedGroup 6 0xd84411879307d607a47c5800518e9000601f903d00d241040948fef012249340fe820b1f1640546c188730fb6019400081e105420a8c8c98fda80cb40f401f81291fde49341058f8b00d2410480a8d8310ee20a431080652086159c0ce8e34812304a47f7903d00d2410482286cd0586230a032c03f199e40f4032904520821b344619575007d019601f93e90a8a05ec03280692aea188401f81190ff62d7402d928905f501a6bf6803e80cb00fc9f4817b0d960194820811b06163ac2032c03f207a1b54aba8fee807f019478f9015007e18845cd81291069019601f8f1f207a4054bb1862108ca114c81f903b00ca5d8c81e901508a640ec2328d67207d00fe81e803f207601a4229901480d300fc81d8f1f207a04a47f78069208a198c2b686d10d222244449803310521f6480a925313520e3c86c81fd268101a678f803f207640f40348fdb202a0f2c811857f0e1a0e8cb65820c80d33c7c034903f0252036c43485a5202a478c1aa4069825200cc80a803f20763c7c04880691102400a034c11b1a7201a2048c4f308265b0a034c069202a13cc01f903b1e3e40b428781df18463f6c86b80db0ce61604936885680d33c7c80a84f3007e40ec81e90450cc604a47f786d1063a0dcc120932303ca143a01fc03f207e40f40348465202901a678f8069208600fc81f90031102024480a40698252046c01f903f1e3e40f480a846500d20e3c1258581173607f497f92cf10ae00cc08f92f1068e021c115933084973c7c86b8b9a80d340f401f903f202a119408d8f1f04962e6c0348430849707f46cb90d680d3046c1a1403fa07a120c034904507725d8c0948fef0da200fc218899b181a10a4120824a886343640258e9f24660d5c41291b2885334ec4cd403fa08a3c7c7f79015005e5d8c81e838f02f62e6c01f899b280a435c32f8d110b0239e21dcc129202a01a48228f1f01ba40f4235835521f25b6c8f14355984631140fe90d70482354442a80330b0224043aa406981ba3c7c338974306aa4054034806486ab19c42418d5b02360d52034d0d900662b3474f4065ae8640b482185cb21f2350c2658463104220b41dc806500d2478471a403b81ba19c401d44259e3e40548f18d512bf109d613a95fc86df40548208ebd208a0dbcaeb8b9a882706749914393906a0e4c75e43eb9fde1a042c78fb486df163c80a836f041e490c3108db51fb50dbe2c780051f1640542bb8621207a3184366836e87c715fc10643939e3e4054820839320790f8637984748497027c05f824a87b3113cb0592b708b50d36395834c863b00bc18e43cb8722104c99e925287870e5c9d593d106c10f063ff890e876f2f9cb7643ab94624b7450b439fa4d259aa1cdc7510eb21d84a24856280f3243403c43878092365c04c938a86870d0cba786972a110e062a7820c86d330b42e2914c868b115410643218f062332184c26901a50b361fd8386857b011c00242b3859a2afc2848ace852717b48b6427f8c2210642ec917c84eb203c184424b80061852124c8ad04922af444b86f283973ffc02d4043883a05ec4f18003013e0e3c20c83e7074a0e84002824b03a210bc2bc8e311c3a382c7178e3b008621d401781ca849710740bd83a522c9092653889e2841b170c00885bc82b312bc80441538fd252d204cc09900224f64050812b0c5a386c09482b3023600640a9861912320e942d691fd2aea0984134822b0102156c1068159229204e4178420d85260b9a0acd5751c2e26e413a851682a700c401a8268813300449ec862d1c36028408d801903a2054c0ac8d35041a017c124809914ba2acca5a40998252017c161801b013213cc4bb4099842e026406942498022006408d862d1c3607440a981591a6a083402f977900220744845420d8e1a40bc8f1820d029e517a106cd472079056605083a502a600649ec82c300b605645708ae9097e449a0acc0110c5a386c42c81d10236422a0a9c0a1002200649ec8153074a5aa457d83a50ca20044095862d1c363d0c66288fb1f5a02f45c290cb0861054e050801103a200649ec81290c5a0acc08d91fd1a6a1e1425a8a651d3e0e8c01893b9017a5cf48f18bab049627c48458ecb226d02860a986511fde18b400880a11c3633ec0a9878d0ea2046c10685812eaa25bc0ac908b248e57520acc0110142054c3c682c48143054c3c6875102360044316827f041a16040509431273e05646679067268e08a4115979304910a0e7958c452041028600881530ca24cbc0508751003218b470d87951d3e0a0c92f93ed20ce1ec46df427f82a619447f742498c5a50c4455855a82b300cc12440a19fe6054c3c6875102360044667820d02b20284162420d803245e20acc62d1c361e540df8ccf02360a7a0a9c11b23fa00443168153074a00cc30c4153823647f400880190c5a0e9496c9067050500663168789003200442d585b502a6056468c83210d7a22d42ab85e3268e497c10682bc82b30064316840502365a242da81590bc6485c20a4159803216ac316840512aa0acc08d96890b6a1e243c7815882a7006408d968902ea16ac008862d068a1b8c202855706d209fc2f18d6d02a50da616e83458032046c3c4862d06421af41a288b5236a19bc3524321803216d4008862d0f2a18641f5828280331e243169313063600641b4854f0bb6) (ReplayFast.packedGroup 6 0x1bc03688031fed0a6e14d91f900da01bc4018ff3072e3fa214dc24503fa027c8fc824100da01bc0ce88031fd2520c9b78ff284cf1204afa4245813e47e4615817b03860a7a115c561078506ee1b2904920a2114c80d414b8c920cea0a1cb5516e9041e5998b2f00b503ee74d82451fa5035e20d803481930f5c8f182a301e102c67ac908b0589023e20e80018022023c171957502360004615801901621ba437185ab0f12101438e8ef9153a465c13181811d960ffa058c6490069023e08d8ccf04d2023c00880010502419c6158e6f010e1e543c480191a5e55ecbc687670535023e6678011000230ac034811b232e099c1848011010e30ec0008c2b0022285c5e3811b0b561e24047975301621b7c188862b0e4902c639d9784811f03c453d8b072bfe3122000c011025200041a4924d01620404227803300c60124b3e8f6f1cde1e244f781bb1196046c3658c3b0e7603245c7808e819327c4442854c811f004471680c9053e0b141d5808f1ad5032683c8f2f20ca2cb433240b18066018c024967d008a4d0408f965d024a10b4737924f0aea04f4001908718762e9c5b78c8d171607346144001802200cc0318125085a046c2d587890dbe00042aa868f0e4610ac809814b02025c22000c5ab0f12229c3248000808703241a3804301ba036400b80b1004603ec22c884307fa0fdc1fd80bd01ae041c9448f0306b2299c0a14107874a0dbc73740d7868e049406b80db2e3e037406c86f3074a1b6c73781fd25ae041c7f440438046262402180c9068e047c61d822b1196388c134908b15e22b7c1b584f30f4a27c49db422b868e008c4c4804303c21164092802304d2422c11581050aea2b9c09f946f028508ae08084871796050e0a18e69004e3d2a0a1c02f11b1010e05880c9068e050c00b80d901b6035cb8f80431cde116405e89590839054e465836f2511010e1d0841102f60e944f192890f0609fc29c80428287008c4c480c901620d1c0a18c0b0096599c1d083552f661ec4092811f02a651cc4ac825f0c29050e4c4814303c253bc315840f0bb2168a0f0c0030d3a04120a1c7f50de50326094834681771e2434540b183c2032405d8347004601640928129023e4a74a87814323ce4a2403d80f9069608ac78180b0845710041d3407b9312008403d91b282870d1c09280bb00b2032401181431312211424a4143819202ec2d88347024a078400d80f906961d5c494840300f2050c16841e181760d1c01181290de63dbc1d19445081a2b2c42b835701b64b5c7f49211020d032605d8347004604a402c83c117ce08ac8d983a323cd02ee011834701762f9c064804b02521ec41e081e0819310343a9862f0c6604a468c40bb868e008c05d80c906aa012c2068057176d0d5622c884501b20412064c12923ce0dcc8d9840d29ba1ffc02597b301924a1205dc347004606540c680b7017626242648d91019204a408b83b106aa0d7c1c986f30b660e1c0dd8e170ab50e4e05d8023031a06542648347016e032409489891b220ec408b835506be100c97880bd06de0dccad44387877a02c6533852101610dce2a886b91a810dbe2d9875686bf008c203875b23ce3dbc3178f030de20b4629182d101610d5605d840106be0e2a058cf63004e3a2a015ceb7016200ac70643479bfa380c70880251d490c7631686290c56477cac1407b80f60692185c54b146108de6ae823728c10b4e04c8856850739d42a441538206243c07d815283af0a0c0eb91370e3e3ca4913901e859f32d457342bf8e4657cc26642a38cba17943ce424ba1d23d041298e5883bf077c803422b80b203ec1e0840883d3391c02d41e580ae0f020f0c03f124246cc6f284351239077e7f386d52015076e0bd870f0c1d046672388c281e70b9473740af84d22022048c04b015d01a61b680311b1100fe5f39066806b01a478f803f00023af480a802d135a40f401a80910f6e03cc29f80cd20763f6c9038119071e4364bde870d09520afc10983868233000475e89ad202a00b40348035007e3c7c04887b701e603347ed903d0a7e40ec9039615173609040fe90d70b02215c04380990b7d00d60348f1f007e00d48228001135a405475e86e90436046463396151fb62ee480181db110104661c783e321b102463ea88271352494c0fe90d7071e0e1a034cccf007f000475e9015005a26b481e90410ac200fcaba8fef078614cc7c5403f8c4200044d690151d7a3c7c01f8c671fb500fe00083931e3e40544d6903d1d7a00b4820836110561f6401a90450ce600fc0028894807f083c1578c6325fe39ba01ac069007e405401a8f1f0ada000475e80910c4200146da95fb1fb631ec81d4091807e405401a8f1f0ada000475e903d08de1a0404893611b2609040a6809f1c6a109455e89aa812301a40fe9015006a3c7c0008ebd071e43642bf97cf00ca489c1dd8d5080d300fc80a80011d7a00d478f903d08de1a042118b9b06de0e3c86c821b2f9e01968f1932302361f0a01fd015006a3c7c2b680011d7a00ac81e846f1fde1b4401f84231a560b4c3eb87d524f221c4b6c854306261eba01fc0011d7a3fbc01a8f1f207a11bc3689015072607f486b879510ae0a8404c803f10561e7c3ec82cf113609040438f5c807f1604929838f0b8100d60008ebd207a11bc80a802d006a333c82086210d9a)) (q (ReplayFast.packedGroup 6 0x46c069858f00ca01f41b586c10a51019608d833b089e035c04f81552d1e034c008858f00fa0194591812903ad055606b809f2d1e046c069858f00fa38cc070852906d503d656f805b27c62b8206bc1232d1e00f408d80d3175a0b0c06b82dd15be016c9f1886b15c1035e0da80d70a5e2cf406bc011175a000417340d38482223203ec07d01ae1ba43c280d30e5a0d1407a83a50cb103d66678269211619248f18ae281a7333c134812901a5035e37486a10cda2ee49ec801105a651b203ec0f5023603d403e9059203a035c1ed8e3b006a05d430081710d41035e80e807d20b203d4805905308ca05540b380d72aea3c9c1278c4482ab3d94001815482cf01f4094927c82ab28c404f858281eb01f455e827d0e7a3cb41a186111a8a486c67f873120b2407481a83cd01ea380414c40f584fa01f480580f527d249dc0bb85351c7639fc7e48a1681eb407403e905904fa03d482987cf08ca000c764824f2372579207ad059203a402c7f18ec30af203d203ec7371e5a01f401a86010d4101f601a87371e5a046c80e80d71c7601f437386e10c02191c38984871d86402c0aa8a31162e4c7a03ec08107b60f7401a807d048e092c0b38f6b033217648194167806a0f741ed808120b603c40b387530eb615ec3248791042213b20b3d68f1e521ba4040824d232e059c34280030111059e374816720560e4412987330e5a1dac3c8844f03fa520a129c6e917723aac7f283792099093637485e52112125c1088685259d01f603e8d6d20bd01f613e817b1eca181c32686010c8e577482c855b0d4222bc367832d2ea613840078015003601f43ae8c6309d1092e123905103324c72123d5dd20b20c0c82f42458576523a114c2a30069014ea05822900a508b60b08a9283f3020410c408987565acc04441ef82ea023a0eac09f07a9074e0d4808b0489073674a878b0f4105fe165859b01a20cd43a5889c82c3204c0b04169807a4fca0b1c615017e27d20b0c50b141904f64d98a17085e04f43c08779062e29e209ec1ad09e646b2093cdff1c7e11dc717412183fa07e2087c8e900b239ac1034069836a4b1403440ff807a0d7207cc03d0c9605da075c0a50932530206bc0bf02ea195a04ad295012a00f40da92c51142085c08781650246069406b80bd0615035e01a8095074a00f40da92c5252a085c08782df05ae523c04084f31142001434a4095a52a06d44508c3b05be0b5c8ec841d06d2061469092bf000900f60da80eb007a228404a827d2529025609e80eb04d203e404a819502d1025604a80eb027a03e407f812702c2035c075813d024e058409d81212a35049e01e812728ed02560b180ea807b03ac01e817b012900f601e809581d602540b1ced703a900f607f8095007a058c0bf82770c3105fe04a80eb1dae04f412f416381d6025476b8163027a06d40e9825e812b05fc184809502fe03fc07c8285027a0484075803d01fe06d42648c2b02c2546a0bfc095027a03ac0bd8260812b04f407580f901fe06d404a883702c2035a080c08f0b89035e4a3941b0fda035a04ac12129ee058c0758101036a074c0f780952a020d440018555256e5c240bf84ff07b207320f7c1b501d6058c0e981d5827a09a20e9c25b0bb653ca0b1c0eb007a03fc0da816303a605ec26441d3827a03ac07c8101297209a209ec03d01fe0752090c129027a03ac01e80f9036a493409080eb01f2097c145866105550486116844c81d700f407c810101fe074c08f80eb0252000c0908051175622ec4c4947703de0ae4aea41ef8d4e0b3c1628ffa81f7093407d824704a638a2090c03d023e06d407c80ff0242069445d8585000604a407581d328ee06047f395d505890486094947702c6000c094803d0202060409082c5165241d2090c13f02c2058c00180eb007a074c080921f049503ae075811f01f203fc2ed812081d704a40da833701d600f4162810100063f9c0c0805129420b3c7fd40eb807a047c0e982ea807b04a4a3b80eb073a04041b991e7073651fc07c80ff036a018402b811f033a24f448a81ef007a1ffc65090d91d1a2dea1cdc39d01d604041b9845700065c242d188f487072dd41838b62855703e496a839b243909ee4c4841481d70184080839d0006015c422811f125a03e407f898901d60e1468e81911fe61a9c45b805a81d7029408f86a701d60aac1c1841f04f65a8c5a78ffa84f709ec7f98bdb09820ab4263936d140909ee4e79443020e1304156827b28d6217c4248b792d3a141423e42ab83223fcc4e7810704f60aaa1cec061006a004420e4327864e395a142c62d05090dae3a0836b07ae2c8a047c3a5011d0de622983ca85ef1d3c17b40018b6a0002190c69d0641005e00b83788077121401d43938cea12921c3d1b71ccd0d96aa3898e86bf097c1ce4355803225621a5c4490fc90a260c6828886671c8c1fa42bb82220aea005ca8f136a2a440058a9f152606bc3ba83ef141a0ccc28a8996811302244eb434996ee50940c189b710b90cee3c286c10cb21a6c47e43158ee656d2188c41500690c3618a81ad0a1a17cc40687492f690c2e20c80348613107401a42d1a0de0c32151d3d9083905ce0b986ec853705dc18542458be21dc20e1d4bf048a07f40e1809f04820a6c10d82a30c723bf2151c21b1fd23fb41e780350fea3fe214dc29b23f2) (q (ReplayFast.packedGroup 6 0x39bc019806300924d040948019249a07842e2841d2bae07fc5484019833610741f04013a7d200f4092811f096600cc09480871876464c03c844f090a1a7434c89f1016218541aa85a30032000400996670a9e07d416d40b1807a30ec03c869d13e204949f4811f096604a484580b103ca2fd45714079807a049461d93e9023e12cc094807904b602c401e8c3b00f200cc08280dd022e036400d924f010e464c9f48125023e12cc094806104ed01e601e8033020a037406c801b024a125404391931876047c2598697254a01e488781530e6e05e4b718a6701125c620a9c03d0252049408f84b327d2021c8c98033092a493c082801b01b2037408b869700f207ec61d92a5221e465c0a981fd058a3f9a0a9c03d0252049408f84b327d2021c8c98033092a493c082801b01b2037408b869700f207ec8cb8c3b254a443c3c18a7500c20dbc0a9824b0e0606f20fdd2a50f061a5c11e81fb2f1a30fc3478707000a27fc10e908b027a163213bc1fd13e25cd4b8486fb04b6352412583d1047a0a94525425bae12168c5d8424ba32e2c4c193424984921072121c68904c10196003826900c908ee43c8e0c80e729040398e4482c30584b0042118496590a107cfa71f42114c7d241418282066a0c5c7eb029e131c1cc41418dd2031a093d08708b60374b0540af8b020044baa40a1926a0d9a013c035004e0e3c00180112401009e1c781ef024e333c05080af07021934008863b0e3230ac13493d90476465c1628ff31ff238acae28fe91e2a3fec013846b0bfd049e0f780c6815f07bc06387850c9207bc1c088a70afe15f400892d90c9a5b1c772921d133a49540578ff281cb142c170404f8332188a007c7450e921902003c0070006003cb5b80e5009e003c55e818b15c2050402d404f800e00f40038003001e301c027820f024e33a4497412781ca016c0038003001e301ca7481272aea013c13b80110759083e003800f2aea013c13b820f0022000c5d6831f2bca060407b420f81ca016c0038003001e301ca7481272aea013c13b80110af22af40a681fd0f32596c7e68f2b048631620c5c00f000e000c13b82992d6e497a007c00f017f05ec188400f800e00f40038035001e0f9401a800f07f6001c02791c51075003e003800f017e062c96288e8801f09dc30380070c5607b4006800f012e47aa05fc2770c0e001c31581ed263e05ec13b8607006a193c26280070c5607b40278011175a000c0fe825d04b602fc36e81690abe0904001814d02d61da43ce8989041e113c9aa8387067a348474096e725f1083e065855f0a3e0644b80820f1d02592c97c420fa78253f2099c5db131e5164b7641278d421c543524007825200d400380e585ca013a003c27701ca182c0939567009e0b6416f82770c9e039430586470dba049c227824100220b0c37f89f3091a248c20f8007042a083c68085532052016c1a986691c7213740998a30800f013c16c82770c9e182c32386dd13e60b7c0bd82410022097412d8dc10256123437f844f000e0ecc47184df0e06153473b412781ca09dc305804f05ca0a3416f82c30a52582c6bb40e5825200d413b82110c0a013c072809f0c8e05e41728011024e0ca471d8e3f296209f2093c2770422181402780e5013e191c0bc8089024d084602782df04ee27c455e804f00220b0c0d082108533083c027417982f20d32146cf650d4d0a2e2bb86b4850f15440f5948a850b2d5c5c5427d813e205c1948e36809f013c13bd06b006908fe3238034809f2af402741a181ee402a027c311009e363409493d90c56068401a864f047e174c36182ef0c2604dc00197a1149d08fe01a864f04ee1d6411f82b5048f0014548423f85860b9c375831b000a0c920d0c62b009e4f6413b80352052193c1f9804b07f6200c11f82e726ae0c6c0d0423fa0ba0bd42e982ef1972184a027c277048205ec3058607006a007c20a864f025209f4002804f24aa39bc52f8347047e091c36e82250542340402d859f1fc64184761921320a509f60bd93d90c16002a13bc11b04fa1f0212fd4471959023601e808c84a70e3c184400983b20022127c1d90fbd093645386e50419092e01990670819091e3a791a30ac508fe315860705ba02fc498801918224c3418085272416546a108c9c31172580c1438c49148507b60ca93e4830f30448ce93811bbe473209bc137030e406a034c03d00d1075e903925d1aba48520cdc8970069040601e970a81730e9408040b583364e5c05c9067016a243a0cdc6311ede18d44ad41998a1a0d220b3c77f27110056006801503da24aa0aac4af258d031e06380d78236035a063c011044a05540088225199e046c1c080652ee2098415880c7013200d411f86510c920d6c3dd4155999e019408d82690022026402d815517920a320aac09900b602040aa8ccf00ca00d4326826125fa23ba0aacb7b13ae2cdc26380a90335035e00893d905ce04441d2962d0b5a333c032826104d2026406b8097007a085c02c83a3114a0d94bf540d7999e01941788268818f333c032860b00fb000c14f406581ae027cb47811b01a601942c7807d06d6055406380f1115e4c74324816702525e120b3c71d10da351a063c0d72d1e046c06980650c92055450b8099161e2b544e281a90152031c8d4886107d25094590871d1645019606b809f2d1e) (ReplayFast.packedGroup 6 0x1c407f81b5007a049c1409067030d01c643e801b03a204740188d8d013a01c40998ff30b9e2c7425e803502ea2c8208ec1b5007a33440b88a7b023a016402f894c823b049c08e417183a205c20e7c01b2cee470a099c03d00b204ca0e5c01b08f5071e9ec899c8383070400d8e75211507061209277003631acaea418d8922582ca21418b898e086201fcbc1007d061e249814f1fe505c600d8b2c82d70c4400d82a700ae05ac0ce80791cc105ae188862b20ce103c02e81710036004440893ed02d505c60e08fa31b1105ae00d83110c563d6cb8a8127297e02c45f88e9500fe0e541cb818b21e50596018862b00360a9cb214127862218ac0938165002205d4018964282cb00040934163891605445c54127803602ea08ecb0f160e1ac4590411b8036099208cc01b0cad041600d82a681d3082492a40c18036185205fc1d904dd01fe5a782c300364fe403f8b3500225034989407f93aa0ddc5a7811100fe4fe405480bf048203040d7899300ba467c8d4886101ce06d4313808c81cf295452884bd118903061bb80c0817f2754054837700fe02fc060cbe117ba12f426740bf93aa02a45a7811127f2004400d82c315c2204490e81d92ada207c13087a7043e09b203fc2c3169e4fe403f805d017e020400d93f9002258d401a8b4f023a1b1c1618d1d239a432411b83f907e601bc7ad93a12b1a054c86188d120a21b5414940bf806a01fc08e86c70022006c68e91cd21920fe41f98f5b2b1a054c87f90c280ff35740f5811d0d8e477402e883b006a07c4073827a80db3b940c84055807a5c1201fce2b1fd200a4125401b806a4f6402a8411007e000c00380e90c161814327862b00363b9403682ef0d861bdc1a687050e12049c0e38a6704ea0644870406d807e181401a864f003601543158ee50822000c0b8864d000e03a4305807f227e001455b806c80ff00fc3028ea90eb200d4327805508221934003860b03ce2d941d7406da05226ac71b403f80aa18ac00d806d081e02dc0ca803508221934003881510860d5c01f91f906b21c4c22d86f3171606444c1406d80aa00d42ec80070b46193c326862b0dba3b9a02ac035017e2d9405f864f0c8e046c00380550d861d6403f81711cfa027c59e816b02ca10dca74806d0182058c0e7811880ff0154323811b000e01fc302870f0e6e3b9a03fc0bf020a191c32786c30eb2184c60394e92d6e176420a801b000e017c02c89210a525e042928a5b0042253c4ba906700fd0416003803d06d9015602a80bf0712105402f8059020a1974a148d3d0ffe0d7a082d3d90c8e046c00381050c0a1c3c0b88b57030e1b247e7418782e2000c323801b000e001450e842f154638aa082c64f27b2191c08d801b0c76184ca7485d71d4e061c00282b32036414482c8f252f2a00bc0828ec1033a2d5a0c3d4e91d4e5adc00386eb271e0adc0df94b52ee63b845ab8bc503c9015602a801b0236575a02ac64d00a904168138e1320350156814801b831a000c0c6818700aa006c082841101de03fa082c01b29d20414620418d820a006c0c694e9188201540c6811b0822001cb9b801b29d2027c1c782f30c261764b7681951ea20dc403081d124460dfc65f418d830e1e1402a811b0742196a0c3c10500965d9a082c05506f6041411f871a820b001c08d88d70036301c082869f030e5cdc0e54187800e01541be803d0267419c4184105820a00f400d80070236235cb9b89f50395041602a837500360414a9e8113074221ac24f852503aa0a6a082c05502364ed41d0976e80ab006c08d800700aa4d04be7973700660db408288d70266072c3538ec70d4104ce0828055268200cc737976100961e1430286d30e125e842d494ac820b001c00d80552f9e4d04019836d2e6e5d84025811b29ba15442c394e90956165c36986f72f42049c13a811880d7027c144883080ab046c003806b070a18ac02a8d5d0d8e0a1c8e68105215a096a02ad38100a90416003806b070a046c00d8a0902660a1c8e691dd1ece19f42ad85d92dda0654444829c80d7006c02a858b27025abcaa685db0c561c6c30940558236001c8b2801b8236001c305817b0c0e5cdc2d1818700362354bb78055043a504c0348259009601ac1c58551262a37ac08281e880d701a4b9b8113295a56340a981d705f6153486d40558236061c00d976f0c0e05ec003858b00aa4e04b5789230c56017403594ad08820ed2035d3bb023a01ac8e6401b8c9e191c303817b0036162c02a938112461f4c33c94ac8037193c323860702f6012c3e987590036154433c97b68037001c0c3811b043a096412e805d02f622bc30386470c9e012c3e988fb2826182c03485a32e6e248c0ef89210096006c88189ef00fe0be40c683fb059a419c38b93b108661e8a0efc0070dba097412c806902f65f0420a90cf03d215349d78d212a6a14944c14187800e181c2d1973702f6182c08d8187000a016c03483ef03bd096e315864f0a5a174c491861284973fac7fb8e131fd1073e0c082f705f9014e0e781e300a508f65f18c17182646820ffc4f3185e4d7429841fb8dc21b9c9be87230eb907960ae900883c31a6c9e341798be228c20a9ce4d14c1047e88795e92c6e060208bca39011a2a6a082c6f305a1036670f8f9f07ba3e62058ca1b1fd101e6092803302521ffc1fb87008033)))) (q (q (ReplayFast.packedGroup 6 0x17840848ce72a22347485b40a385b202740da8864813b05a401e817701f20c4409c862b29d602440518169007a144406080c505ba031c0bb807d01f2025c1888139158e03bc1f9918d0aaa544404e40ef8c5604e40038dd915965bb46088bf92319031601e8177018a05d401a40c5844a030601e8130814700f40da898c80f707544e0404780c2051a00ec01d0189001e077806100f6030403d81030036011c0f0800700065b1c39b81d102ce39e404f884f06be0b142428ff502e2028a0b3c01b2dbd040e00d819b000e3f3a023c0ef00f6006c01a8249008e06ec97781371a861cf40198059104a3a8a023c0ef006a011c00383a51f9d011e03d803501de006c39e816d19461cc408181fd0f5601641d0800504fe011a081c07b003603bc4ed8ba3020601844de8aab14fe059c50a416d80f6006c0778035015e092400383a523ce076c2ec8284820701ec00180c081df006c18440e1828e087203dc01b02f60c22033c01b1b7900de00d80271eb5005e20881cf01de00dc08181190c56019c1c78017006e017c03d814101c209f203dc62b024604ac03d80cb2a86006c0a6865720aa3afc0a093f52032205c2ac40ef806e03bc081d0671abe0e8c08c40ef80ce18ac077801b0ad6195c8f1814101c209e2033c62b176600dc08c83a31abe419c0a080e10c56017c565801b00ce37042949203016f582c5c54067806e04641d1805f0c562b2c66797eb05a603fc1d18d5f016e16b400d85112ea638240b64037803615ac03387850f1a00dc01e862b002e077c08196d10135077e01e852903be1492081c62b002e019c3c2803d0036480c51881e50f1a040c80441e5807a29846b981df921e0efc1db4103807a4eba01bc03d006e040c53085290d4e480cb9793af21d5075e030830883ab081419841cb800e55d414f41c7813e001c14f418d82fa27420c3c7890ca5060e3c4895082e35b8c00d861082b34be44268391072e3baa0a3c0352aea4954667814723ce056420e416b8d6e5ecc3354159803651fa0a3c30924aa55d40108b64813b4f64031804510060b0c73782e71a3a137c2108191013904061d1804b043640bc080808f006904061d1804b043640bc28c80650b89037624280dd0201051607383088267006c4b1407d800601f4a72801110b200d203ec1cb00c204cc00d807d044104d600d9635057904ce00d82211b5e090a097c01b0d15015602a80e727b204d202ac12f175a01545b4412fa7b201545218133235221840978377028904be01a86bd05ba04ba099c133062105165f0853d2ebe2f6cac4940917bd04ce02a8a4313d600d43158bd701160314052818301522d14099837713ce11cc9cb94de826705d416e8e2a825f05d43c4808f0de9015602a8035025e051462484f300aa0cac00d8147000649643c286f705de537c3848132828f05141a086c71a41051619580e7026b00d416193f903de5fe202ac13500aa0b0c0ea4055970e32041a08055029e04d45c38c4909f213cc640803d01ce3474be7970517fd04d65c38363145d015601a8175170e0cac6248c8109e604d402a90c2826b312427c8c8117fd04be00d81ef12c5044668e822481cf004400d88112c6a0444097832b00fe0d0462484f301ce1e1415491f508561d7c0c840e7825e0444195807f00224c9440d88631892006c408813502ba223c9da919501ce06ac11e4135822204bc008801b10220cac03f8c4909e60d0409a8c17098600f4ab38c0e826b31241a08505170634849da8b7e8267294c61841098036454c08490a4825f4e945b4411191520044083c01b102103661209543211502be00d834e80e32a9c8928a11276d017602d82c71695008600d801110220a9c03593a50056007c09a802102d640a486140218036004440882a7003e04d4188963500d6017402b802b0a5214944a7852711d200844878bd5077a2f9464c936880d74e9400d9761024e0c4403580af00e24e0415387ed1a42049c06c91d71fe5036618883f3024e006c4be8ff307a602044e7843d020d02be008807380363d6a038c311003601c41f982a680e3017402b802b00e214a4292894f276a1d649d04071824e017402b93a5005601c4518801100e6006cb1a8ff51d4635ca039c011003601fcb1a8ea302ba406c828839720b101c60358127274a006c83d8e61033a49f40c6406b80365d8400886251eb600ac188811907e618fc10583fb1ece15bc0e093a52f7a5dc4088809f00d6051c0a28a210a4a39840ac406b813e1164ac6909c805700ac030812700564e9403581d50382360402e803d243101ae0158057007a01740358061024e24f40da801b20ce57140c3406b805600f402e90d10056018409381c100ae3fcc0358cdc805701c40158c2b02e200f400d8073001a3622039d02f2b8900ae03990ef0056016402f893d00e206d401e801b20ce21ec0968ca72eaa02bca47919d189e19542a7801b0f0a4c54681969b025d01ce0b88071003621ec03981711fe600ac09983a5000a36da015c059071e05c4038803d00361b2c3c485b50ad659d42568dd924aa05d401580051c82036411d8e490cba0a0c2d34171803605c409385b5102259d20b8c1b5007a4d940e3407180e207540e38171036a00f4899812d02ea47120eac1b5007a4d920b8c071024e04769ec9110813b0d049ec8b6e80e3) (q (ReplayFast.packedGroup 6 0x151c077934705fe13bc0ae8047201100f6010802b00fa47e46e085290a8e067429295350079011e4d380ed055a0b8201ed3d9005601f4008854d283e00f496a899d1fcd00f600890ef1a060912010c0170062004400d880101ae47e459e88e900b204c4087820702021db40108005009a49540754021802200f44da40118022011c015401181720e3c0238105002205d40104047842a018402380108043008404f4047813a071a00fd4f702923492008c04700d6018407393a5003e004404e90292ec201cc4f880f6808f006c0238268814705343c0836301462b64b58850b01660b82051cb23286a2d2200fc061003d00de00c89f0803f0514035801100360464083801f017600dc05140eb84c22cf2051d0530246028c6908b8f2b1a4162035c06b01730184073406d873a01b2047c01b0c76023c79c8dbb1e65023e00d863b196e0d2c6dd80ea80db0e947f4800701fa03fc04780b9165a18ec324865106220f9c7158ff90b2a3fb41f9838100da3fca07fc19b074a30ac01591f881fb03fc07e8f1481ff3c5405c93d9005618ec0038b2d089e3fa401780ff2b8a3fe42ff87191eb103fe003826881fb066c01581c281d73e6c79982012125039659189c51222188c57f40e389c61e74b8381a480f3016c03c89cf058e022c51440db80261bca055c45b01430f5c5c54097813a00aa035c01100d640a2041c097145a274c5b5808b0106038c5ba80ab0efa0392041cb6d00f2038c5ba90ab01062ccc30f8b6b12e200645bc4083814200640718b7513a62de40cc8adf16d6074c06d407980f22da4071825280f301e45b6808316e25694030899c8107016c4e98097145a038c5ba829110c246a47678b6a80f32db4075805b012e28b403c92170fda076407f8b6f0266217c3fc813716e212f4a32808301f904de1ba8113052904ce04b8a2d01c62dd43bb89d305225d7c5b88b73021b0dd48ad40ff83b2025c51690ab000e3324261885f0ff2226407e81e3169a3434a3280ad16f22dc43408375281e316c8be84db259503f685580e316ea274c54780f38b3603ca03cc0e316ea274c03c8b3281e74d2c8c5874b19c103ae5b4805b01c62dd44e98097145a06a417440e3812e28b40718b7916d6509443091a91d9e274a071c78501c62da4013812e81c7038c3bc805b0b6a04ca071c097145a274c00b8b6b1e222db206dd40316b50286516809781422da4098800301b613cc04090ab13a62de477693cc807b13cc01e94eb012e0434075820681b7028407f8b688143028c0158252810728245a6407989b22daa037c70b2802089c191806f2dba098203ac42b2105012e1908b8a808716d408c40198026001c71187050e0e58c449289390611004e34b801911fa004c0cd91e68027004c09d8129026d00663c1801900861b3c3858709000604a4aba86e1000e004c09d804b01e60b8c9228e6502a20734257404b8e12001c009813b0d3a1e0c1c78937218239940a883f125da12840e6825125ca57e49e74019802604ec34e878301420dbc07e8939003204da021c01302761a5c34e917b03764a9c09b40138d2e04e400980350006010c1d291e70396010c01a8013074a01d2021c72d0f060bbc49886bb0d9e004c01a86970d3a000c1d0830b0a421c441de92a707263b642074013806a036c396873702761e0c20b892905de1b3c1b386bb2016012c07181470026419c0b5401380ae07f436580dd002617dc03c82410aca010c5fa820f01060a2c79d40e381b600d4396841712520d9c3c182ef0d7222d495880e2809705a402581bc81c7068412340db8d2e036c47e891d0615036e39686cf01b61e0c19c40db8e5a1e0c17789310b8e1aec35c83670d9e22d439b813b0d2e1a74001871901b605c40b280e30bca08d4b8095eb02da3fc41f882fd02ce491c6cd92ed068e0cbc12885fb0392285c4df84d915a505c60b3800302e1036e001869d0e5a1b3c0b38783116a036c0b682fd02e3443c39b829e82db06240c981950aea04b20b4c38f0f8a06f20b3c04724a905660d7877f027f49a429d413b82761a7461d869700061e0c5198b6f027e0c3c1828ae716c20594003873f09e605620b2c8b505de1344117893082b3276448688fd16722e8c9348998827f1a7461d8b6f000628cc3d78b8a827323f4050813882771a7461d8b6f000628cc3858b61060a1c245d089d909f635ba087c05f021d04e600d818280d7018403540e180c20382098c03d042d01de03b81c4823f006cbac4109807a4c7a081c00724d5040600d931281f3006c32a40ef803658d206dc0db034503b633b89a68197001c4bd40c788ee364a062c3a50069028e1c78309013b00f4051803502ea4c7c000813f298206d48a180510f120b9404e800309e64f6416180c5018e1bfc18882550dc207ec24086cf250a103c93994dc818f0b0c3908513209e281a062d76121de40a400296008147028c0628311024600c441c8164818b028c04e84f3007a4f6400381b5263e450c98791c5027e04ec0a3856f044a031413480cb0202031a065cae106ee27549948b7a818f001c01e805b030a205c2cf811f20150316133955720e20b02051c3110c5600f49ec8007029a028c1738011028a02347d182150ade2cf47a781591d02032c12080ec81470c44315809d007a06d4051931f2286530409d81ed081e) (ReplayFast.packedGroup 6 0x31b45e1401382520012006c005001a04a47fc400d8002004c7ca846b00223ca4017800c802711ac00280330092004c1c7839700c6084c82f40138002004479480050252005c5cd4011800a004482a80011f2a00140ce8e3d203e00a40948ff900260036115800c8027407c002845308d6413401d90628023082c9264005a0aa3b1480f846d000a00441c781670bf90016008805900c23b14009812b0016001400d80e91e51006e80f802d20aa11b482f8361104e21442ae838f18ce3f9492182af18d240ac2b8801b20c6464463d80df209a23049458c9f0d96326200dc02d08da0d8441187930d9a588c0639611061a1682009c0010336059c6364011a0aa000400881470026005e0cd8c6c80270004008901f1d8a066c23681fd1cde051c794905f000a0e5c0248c670a823f92008c1471e52407c762905508da002c5e1905e801b066c82f400b8336000600080c5002655d400f800b0042006c131821f01e2000400b801100b24f6400982c3001a040409a8270801b4f6404180010022016402f80130256005c09482c300421e243c2800d189213cc4c8401f8002004c00b93d90586002c010801b01e2036401e40138016008400d80f10022000401a83a5020e59d402c93d9002e0e8401580210c76020c0068785023e04d4888803e801b28c41b1800d158a0b2c617400d946231240d58205052e306a005c00b0002004c32e80210036098c0138023001a008400d801f2b8a00f604189c5052e2c6200fc00d004e00f40218023008a03140338077000a019c3c68011271e012400f8589057e11640204023801a004401193d905890116010801114f604f40584043818a0462013c027007b48ec0108108804f003400d865d002600841318a1700220b0c9ec80272c76586c47283c5007a01cc00281f700f6028c53c403d80420192013c01300420194008801b0cba004c0108263001a009c3c4808701f245040028a74804f4f64008801b0cba004c010826305860034013862d063a00144da8a73085e29e402d80b3033d009e0778a17004218ec03981f700f638b4a9a96b10089004e00980238cba008408d401f83ea312c0f9401380220742006c00d04820084008801b031d003632e800b802e0006010801b0002002cae293d90016049c0e08097028e01fc00680131616270450c818a8027008400d8268801b004404b81c1024e01fc0a3805b0596131c021801b053d002e0938011001608a4888400b8016025c5188001024e00f40198eb7001a4f64041400d829e14acadf400b812e28c4000803d00660084089800b1d6e04b471581b902ae3124041400b8016049c68e80110025002e0008311024e025c01e8033001600347f99371029e39445c5400d824e004408e400b8016004404b803d006600048338281024e070401181470b8e153ca6e8113092606e40068aa30d8e190cac687c9016d003600d863b1fd23adc9b8952b1e72489c857400b812e00f4019800120ce0a0451881c10046008400d863b0016171c2a794dd092606e4041800d1fd23adcba58c492a56055c725400d8022025c01e80330002419c140800b0a9e537424981b9024e4442005c001024e0c44315800b002200342c590cf2826053c7f98013a7b22a8a006c001024e004404b803d0066419c14094dd092606e4041800d155e016c88893e2801b004404b803d00660004833828129ba124c0dc8c2b024e0c44315800b023224cc006911126e100360088097007a00cc00090670502124c0dc8083034e049c0e08023028e2e2c84190c322223fa47f98397011e1e04127400b8afe0e041264001812e00f40198011185639bc188801f0016000402380111cde30ac04b803d00660c4400f800b00024f6404182c3068204440a740018256008400d8789021600040c3880312660ccc40386b70dc208e485b8b8a80170c4400893d9012e00f40068021004e01343c4800105ba05cc5c28013000a002a026c027008f4f6404182c3189213cc9ec801f0106025c518831102460b0c01e803306825d2c0a78163171614dc253815300ea1242013d3d9003e020c04b8a31062218ac161840f014a06540858c49093a0d8c0ff93e313ed007e010801b01e20c44091812b0042006c00f80010702191200fc01f06220044091812b27b20b0c04b803d001a008400d811907ee01540b080c90241007e01a8011012e00f40198311008e009c69285e5024604ac010801b07ee038c4018e95003e139405d91bf0c06122c0c840278042006c0a080272f0a480c1fb88030132007a023c011012e00f401981471856008400d804700020e040a080272d9a5e145308e9501f608c2023c011185600d44999028808b244c072404380b610bc10c89b2807b00f4008806300924d0400293d9002204bc3c2902900e100f6008806327b24d040a38c2b0042006c000803d041a0504314831101220844036814b22225d4c1eb403d806a19443248011008604a40318045100600840008381268230ac00d831101220c6427192cb0079010e0108001070200440318e6f27b2011461588e92682051c00d83110c56024456583c900da01fc013803d024a116407184e5091202aa01ec02100365e14b668667014100860088031004230ac04d8097004300840ba8042804303149ec80210056005c03e8081007a06748338281297e))) (q (ReplayFast.packedGroup 6 0x17c014805b0056018453a859b0112027c0058e3a801f00a44df802b007a285c007805915a5003e018808300b600f401287870052285c01189bf005600cc99388611106216c429939514ea166c918800f15ca212c1d4840b22fa010c2f68ae2804b00ac0198029142e00b44df932710ba21fc3df885b10a606c448389090002001c57884d7004a49c40028029137e06c401580011212241c019932710ba1efc43f802d10b6214c26b80250efa04fc569841f0dfa17bc9bf8031010606e442f88990e3e00fc32f86ab084e2ba494291cd0ea21d6419f8deb058608cc01b86d8807f17c42f5802d0efa1f1c3cd803f28720b840538c76807f4c9c43091a903624a3ca9340258dfa17bcae58a6b1b724a1c01280cf0bd61a0c9a2403d8062020ca3b800300b600c40418029137e00ac019932710c2220c16f8a75008218f201dc03100d900de0188083037200040148ae70056166c53a82df120500c60188029137e0cac0198d6f189201141618ad3007600dc5158d8121a6078c3b08c7d022a15ba01dc32b00e6030404687b51b0100ce014803315d613dc571403380520004573883d29fe285a018c02906560b14624800115ce00c400c8d55107a2f2a018c029005626fc19582c5264a29d440d87ad103e2b4c1a0800115ce016c07a912d0c3a04dc5724001805600a401e8031137e4c9c433881d000200cc04182c5088500ce0148031000229d44df81b1089e00ac61d805b0986166cb32803300e20b3a000c0012e92020a000c03d005600a401889bf264e219c40e803b15a6000450b832b088600fc039805a807f0b0c3658d8100ae06fa018c03d007600ac01f80830366496c433881d0062011c02d84c30092272cb998a8503f20232024c007005e00c4001804700b600fc0418049031a2782024c0310092000c023805b007a00ac01f80830366496c433881d08860b0c163805316b205f402e4049808e016c261803f010600f400381dd136a059c2788218808f00ec02389cb006200e44f0803d005600fc04181b324b6217443f844f000e007c11389d1060e50fc6d34047807a00ac01f80830366496c43091a9000e059c27880c28063000401f8083007a00ac4d28d6f007628940d9925b10ce20742218047000e00c2023c2c300b63d741638a0d00a628a201fc001012a26940d88c3b2796016c51e947705860b5cac3403d8a0600042278a310006371201dc03b0a0a0004015803d073e130c02d844f0032371201ec06b134900ee015861f000e00ec04181b31892578c92d885b246e011451d803f007a09ba01fc083036600ac30f8203007e016cae6974713a900fe04181b30056187c00c803f13c101160158029147626fa01dc001005200ec4df8095134900fe4b889d6807728ec01540018a0e000402d803b187606b4015925b029a020c9db801924d24b3201dc1ad0056141c92d8867103a00ec01f9325010500fe00083168077000402d8c3b0586000402d8083007600ac59b89cb0d52006459f403b8106000402d8507029a001c01d800100b600fc4f0800b01b500fe04181ad0056141c92d884710cd00f610f801e807735bc01b803180ce00be113801e805b164430d8bee8003130c01880831cda00c4041802f09861b2c283814d00523d74016911104be0b14000803502de4f5a016c031005e00b4261802b007e011401e8007007e06b4015850724b6020c00f821f05862184441885b246e00ec4e5861f07da163c05f80e0808b0b0c041814d000e56fc182805300de2d2a01fc029137e00ec571403d93ae0e7c59b403ba14e00aa019c02b005226fc0798a7480634f2c017c44f029a14a428384c320a100b63658507029a113c01780310d4e14a45f5844f029a00c4294802b035a141c92d885f1132130c0168867103a343454f89e10886020c16f8ff48063130c01880331cda020a019c4c3035a00ac283925b10be226401880ad0d0205342278787019500c616182c72d8e020a017c02b035a141c92d885f1132130c01686af089e1df485986d711460b0c34086870106018cba48a9e805b1abc164859b1ef500ae024805b0ef201140418029008e00cc04a803f005a00ec05484a3005500b604a803f005e00b401993c5279600f40278030809301b4022c04900b61e041958033036200a4023805110c2219c8d4881d2e660cd402682c3008a014c01d8d7101020154045802a80a31e0401981b10a7613cc0108051026200fa028c50b00550126024936b1036218c02880190061014601981b1062a00aa024c32b003200c4189804900a200fa039c01900a2060406a80c080e30b0cb6340539412014c0f18035078e0c42036cc3b010501ae00189e080cf1b2c00c8065862e1532031c78711b6032a014ce750052034a02fc003008100a612080af1cea00a202cc4fb14750006000945680ab000408b404d80022a6a024c0010705011e0008aec808b00040a140438002095a020c0010bf100fe0008a38807b00045b1403b80022cea019c00113b900c60008bb4805f00044a0402d8002250a015c001172100a6003908a804f1e1c4664023800e0012010c0010611007e0b38260802f00c400b401b80021a5200bc00702ce000c2ee40138002075a008c001061500360008418800b415480f8005001a418c008845301ba4132008c0010336004c0088f2920be) (q (ReplayFast.packedGroup 5 0x187c00b95cd003a28c45c48b7b02b656fc0868b8c803b00ac0048083001a005402d80130036005c054861f002206c43be84d907be09cc5fb935b03b2024c1618d5d00f1006e512850b166d005e3be861f0152065c3cb801d0f5a1b54443850080270024041800d002a31247ae801f002e004c00d401f801a00ac51d8a24802f003400480830056022c0ac8b36802b0064007401187ce0042007c00d0012020c015800f2d7e005459f400f800e0034002802b2b2a003c000802b107a0e3451d400f801a002404181b100561df45128a3d0c3e27344b8828e800300340d8800100562ce430f800f174e25c45c5400f805600340008b390c3e06c4007801900b657340308b7e801f00ac00680011672187c004808303622a5400180d1004a28cc00f805a80134f2c015800f001602540048a3d002b13645ca400f801a00249e58b3e801300ac00a800f148a0022007c0950015002601580150c3e5d243be8a0d001e1fbc44388b10012190200ac02b000e0034ac98004801f00ac4318015264d0036007800d09e6005400181b7071900562798b8f146e1c24081400d801e002c00b8035002a00840b7800d071e4f5c05e800b000613cc0008029000e059c3a08155004e142c5194017802e0064007838d001e2e3c0418017107a003c0058001003e28cc01c8dc4803f000400396bf0a1613ec5d3804b1741005e0d8800f0106016c00a802b09e61df400387410d0205fc1164015801e371400b8015001d005e5c7800e802b20f41c6400f801600ac9938867103a008c00b800f010635bc22182c3002a3d7403483ee802b001c005802b001e020c6b7932710ce207400f801708860b0c01786bd002a020c0df88d2802f008c0008017152a4f2c012c0010106281c00c8f5c802f008c015932710ce20740058007002e0094b6380831ade110c00c8f5d0bea601ca23402580564c9c433881d0586110c9e580828047007c00582d5010631241618052803f007c0118b5927960092013c69b122d009600f802b264e219c40e802316b2000c514800b000e020c9b9802f1695008e00f802b000e00142f88b50803f00ac9938867103a003c0418d6f18920b0c16380230fc2002c0158007000a007c2f8822716bd008e02d8019001600045d380b500d20192007c00f279600ac0058095147a429c5ca400f801602540158007001e05e4002400f80164f14015826b0002001c00780050be22d7a007d32710ba21fc3df885b100a06c43be815f0e52135440582ed010a033411187b90fcd002e01d8031010600040148ae7137e00ac003805b001e2bac0058ae10b32131cb328681004e0104011400b8046) (ReplayFast.packedGroup 2 0xa00640008005000626940d6800b0056016c003808300120b0c7ae89cf136a014c4e5861f2b9a01844ea40098002001c04180050006269486289d6800f4f2c002c0010056001c00289e10be2275a000c00f0006005402d801100560024041800d000206c40098a370036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37729 : (runProg 6 (evenMask 217) (s37729,get4 s37729 0) p37729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h40 h48 h68 h72 h76 h81 h88 h90 h94 h98 h102 h108 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z3 1)⟩,⟨Z974,(R Z4882 u72 72),Z974,Z974⟩,⟨Z2016,(R Z5758 u102 102),Z2016,Z2016⟩,⟨Z2778,(R Z6890 u94 94),Z2778,Z2778⟩⟩,⟨⟨Z247,Z3826,(R (R Z7647 u98 98) u108 108),Z247⟩,⟨(R Z1179 u88 88),Z5202,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z6140,Z2168,Z2168⟩,⟨Z2965,Z7012,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),Z4248,(R Z7746 u98 98),(R u76 Z498 76)⟩,⟨Z1499,Z5356,Z1499,Z1499⟩,⟨Z2358,(R (R Z6366 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3138 63),(R Z7166 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4648,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z5545 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R Z6536 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7307 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R (R (R Z7530 u24 24) u88 88) u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨Z2084,(R Z5800 u102 102),Z2084,Z2084⟩,⟨(R u63 Z2823 63),Z6928,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3868,Z7677,(R Z298 u102 102)⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨Z2204,(R Z6192 u94 94),Z2204,Z2204⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7039 u24 24) u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4336 u102 102),(R Z7767 u98 98),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5388 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6400 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3196,(R (R Z7209 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),Z4732,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1851 68),(R (R Z5567 u26 26) u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,⟨Z3375,(R (R Z7343 u94 94) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3683,(R (R (R Z7549 u24 24) u40 40) u88 88),(R u1 Z103 1)⟩,⟨Z1076,Z5136,Z1076,Z1076⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6972 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4004 u72 72),(R (R Z7696 u94 94) u98 98),(R (R Z375 u4 4) u40 40)⟩,⟨Z1393,(R Z5282 u102 102),Z1393,Z1393⟩,⟨(R u48 Z2253 48),(R (R Z6240 u24 24) u88 88),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3057 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4409 u26 26) u90 90),(R Z7811 u108 108),(R u79 Z656 79)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨(R u49 Z2510 49),Z6438,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R Z7244 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5623 u102 102),Z1913,Z1913⟩,⟨(R Z2696 u114 114),Z6626,(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨Z3455,(R (R (R Z7404 u24 24) u40 40) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3761,(R (R Z7565 u24 24) u88 88),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5164 u102 102),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2145,(R Z6084 u108 108),Z2145,Z2145⟩,⟨(R u49 Z2917 49),(R Z6993 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R (R Z7723 u94 94) u108 108),(R u65 Z447 65)⟩,⟨Z1438,(R (R Z5330 u26 26) u90 90),Z1438,Z1438⟩,⟨Z2329,(R Z6324 u40 40),Z2329,Z2329⟩,⟨Z3101,(R Z7133 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z702,Z4508,Z7839,Z702⟩,⟨Z1736,(R (R Z5525 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z6482,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),(R (R Z7273 u40 40) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z941,(R (R (R Z4825 u26 26) u72 72) u90 90),Z941,Z941⟩,⟨(R Z1945 u40 40),Z5715,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2743 113),Z6672,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3512,(R (R Z7497 u24 24) u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u1 Z12 1)⟩,⟨Z998,(R Z4893 u72 72),Z998,Z998⟩,⟨Z2025,Z5767,Z2025,Z2025⟩,⟨Z2788,Z6901,Z2788,Z2788⟩⟩,⟨⟨Z261,Z3832,(R Z7651 u98 98),Z261⟩,⟨Z1248,(R Z5213 u102 102),Z1248,Z1248⟩,⟨(R (R Z2183 u98 98) u108 108),Z6156,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2982,(R (R Z7017 u40 40) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4259 u26 26) u90 90),(R (R Z7752 u40 40) u98 98),(R u15 Z530 15)⟩,⟨Z1508,Z5366,Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3153 127),(R Z7181 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4664,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R (R Z6544 u40 40) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7536 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1052,(R (R Z5102 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2096,(R Z5809 u102 102),Z2096,Z2096⟩,⟨(R u127 Z2837 127),Z6942,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7683,(R u15 Z308 15)⟩,⟨Z1364,(R Z5259 u102 102),Z1364,Z1364⟩,⟨Z2230,Z6204,Z2230,Z2230⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4360,(R Z7776 u40 40),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5402,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6410 u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3201,(R (R Z7213 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R (R Z5572 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2673,Z6586,Z2673,Z2673⟩,⟨Z3394,(R Z7349 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,(R (R Z7553 u24 24) u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,Z5141,Z1084,Z1084⟩,⟨Z2133,(R (R Z6048 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2891,Z6979,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4024 u72 72),(R Z7702 u94 94),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨(R Z2266 u12 12),Z6272,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3068,(R Z7113 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4419 u26 26) u90 90),(R (R Z7818 u40 40) u108 108),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6450 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R (R Z7252 u98 98) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z887,(R Z4792 u72 72),Z887,Z887⟩,⟨(R Z1922 u102 102),Z5656,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z6636 u40 40) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R (R Z7408 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R (R Z7592 u98 98) u108 108),(R u1 Z201 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5177,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2149,Z6098,Z2149,Z2149⟩,⟨(R u49 Z2929 49),(R Z6997 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z4196,(R Z7728 u94 94),Z455⟩,⟨Z1447,(R (R Z5334 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2342,Z6334,Z2342,Z2342⟩,⟨Z3112,(R Z7140 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z710,(R Z4592 u102 102),(R Z7845 u108 108),Z710⟩,⟨Z1773,(R (R Z5532 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2548 49),(R (R Z6496 u94 94) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z7282,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z951,(R Z4848 u72 72),Z951,Z951⟩,⟨Z1989,(R Z5720 u102 102),Z1989,Z1989⟩,⟨Z2753,(R Z6682 u108 108),Z2753,Z2753⟩,⟨Z3525,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u65 Z21 65)⟩,⟨Z1005,Z5063,Z1005,Z1005⟩,⟨Z2062,Z5777,Z2062,Z2062⟩,⟨(R (R Z2802 u102 102) u114 114),(R Z6907 u98 98),(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨Z270,Z3848,Z7663,Z270⟩,⟨Z1274,(R (R Z5225 u26 26) u90 90),Z1274,Z1274⟩,⟨(R (R Z2188 u98 98) u108 108),Z6168,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z2989 u26 26),Z7025,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4277 u102 102),(R Z7758 u98 98),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1515,Z5375,Z1515,Z1515⟩,⟨Z2366,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2366,Z2366⟩,⟨(R u127 Z3164 127),Z7198,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1820,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1820,Z1820⟩,⟨Z2652,(R (R Z6552 u98 98) u108 108),Z2652,Z2652⟩,⟨Z3318,(R (R Z7316 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1059,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1059,Z1059⟩,⟨Z2108,Z5821,Z2108,Z2108⟩,⟨(R u127 Z2847 127),(R (R Z6950 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R (R Z7688 u94 94) u98 98),(R u15 Z318 15)⟩,⟨Z1371,Z5270,Z1371,Z1371⟩,⟨(R Z2237 u108 108),(R Z6214 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3035 63),Z7065,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4376 u26 26) u90 90),(R (R Z7798 u40 40) u108 108),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5419 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u48 Z2466 48),(R Z6422 u40 40),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3214,(R Z7228 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4767 u72 72),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1885,(R (R Z5580 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,⟨Z3403,(R Z7380 u40 40),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z128 65)⟩,⟨Z1094,Z5151,Z1094,Z1094⟩,⟨Z2137,(R Z6058 u94 94),Z2137,Z2137⟩,⟨Z2902,(R Z6984 u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z424 1),(R Z4044 u72 72),(R (R Z7707 u94 94) u108 108),(R u1 Z424 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5310,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨Z3087,(R (R Z7121 u40 40) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z679,Z4444,(R Z7827 u40 40),Z679⟩,⟨Z1723,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2531 113),Z6464,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z7256 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R (R Z912 u81 81) u90 90) u114 114),(R (R (R Z4814 u26 26) u72 72) u90 90),(R (R (R Z912 u81 81) u90 90) u114 114),(R (R (R Z912 u81 81) u90 90) u114 114)⟩,⟨Z1931,(R Z5679 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2717 49),(R Z6650 u40 40),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3489,(R (R Z7469 u40 40) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,(R Z7625 u108 108),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),Z5192,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,Z6112,Z2153,Z2153⟩,⟨(R u113 Z2946 113),Z7001,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4204,(R Z7735 u98 98),(R (R Z482 u12 12) u26 26)⟩,⟨Z1490,(R (R Z5339 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2347,(R (R Z6350 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3120 u108 108),(R Z7154 u40 40),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z719,(R Z4604 u102 102),Z719,Z719⟩,⟨Z1788,(R (R Z5536 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2594,(R Z6504 u94 94),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R Z7286 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z962,(R Z4853 u72 72),Z962,Z962⟩,⟨(R (R Z2002 u40 40) u47 47),Z5735,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2767,Z6690,Z2767,Z2767⟩,⟨Z3553,(R (R Z7506 u24 24) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z5077,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5789 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z2808 63),Z6913,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3860,(R Z7670 u40 40),(R Z294 u72 72)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5230 u26 26) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2193,(R (R Z6180 u24 24) u88 88),Z2193,Z2193⟩,⟨Z2994,Z7031,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),Z4288,(R Z7763 u98 98),(R u79 Z555 79)⟩,⟨Z1553,(R Z5382 u102 102),Z1553,Z1553⟩,⟨Z2381,(R (R Z6392 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3177,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),Z4704,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1839 u40 40),(R (R Z5560 u26 26) u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2664,(R Z6564 u98 98),Z2664,Z2664⟩,⟨Z3325,(R Z7333 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R (R Z7545 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R Z1071 u81 81),(R (R Z5112 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2115,Z5852,Z2115,Z2115⟩,⟨Z2855,(R (R Z6955 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R Z3984 u72 72),(R (R (R Z7692 u94 94) u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1383,Z5276,Z1383,Z1383⟩,⟨(R u48 Z2243 48),Z6228,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3049 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4392 u26 26) u90 90),Z7806,(R u79 Z645 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5424 u26 26) u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6430 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3224,Z7236,Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4774 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1896,Z5598,Z1896,Z1896⟩,⟨Z2692,(R Z6612 u108 108),Z2692,Z2692⟩,⟨Z3418,Z7395,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3756,(R (R Z7561 u24 24) u88 88),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1109,(R Z5158 u102 102),Z1109,Z1109⟩,⟨Z2141,(R Z6076 u40 40),Z2141,Z2141⟩,⟨(R Z2909 u88 88),(R Z6988 u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,(R (R (R Z7713 u40 40) u94 94) u108 108),(R u65 Z437 65)⟩,⟨(R u76 Z1428 76),Z5326,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2319 u47 47),(R Z6306 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3093,(R Z7127 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z690,(R Z4480 u102 102),(R Z7834 u108 108),Z690⟩,⟨Z1727,(R (R Z5520 u26 26) u90 90),Z1727,Z1727⟩,⟨(R u113 Z2537 113),Z6472,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z7262,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R (R (R Z4819 u26 26) u72 72) u90 90),Z917,Z917⟩,⟨Z1941,Z5709,Z1941,Z1941⟩,⟨(R u113 Z2732 113),Z6660,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3810,(R Z7642 u94 94),(R u65 Z237 65)⟩,⟨Z1171,Z5197,Z1171,Z1171⟩,⟨Z2157,(R Z6130 u98 98),Z2157,Z2157⟩,⟨(R u113 Z2955 113),Z7007,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4228,(R (R Z7741 u40 40) u98 98),(R u76 Z486 76)⟩,⟨(R Z1494 u94 94),(R Z5343 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2351 48),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3124,Z7162,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u94 94),Z4624,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1798,(R (R Z5541 u26 26) u90 90),Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R Z6520 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7291,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z967 u81 81),(R Z4867 u72 72),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2009,(R Z5753 u102 102),Z2009,Z2009⟩,⟨Z2773,Z6710,Z2773,Z2773⟩,⟨Z3575,(R (R Z7510 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u1 Z4 1)⟩,⟨Z979,(R Z4883 u72 72),Z979,Z979⟩,⟨Z2019,(R Z5759 u102 102),Z2019,Z2019⟩,⟨Z2779,(R Z6891 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z251,Z3829,(R Z7648 u98 98),Z251⟩,⟨(R Z1180 u88 88),Z5203,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,(R Z6144 u40 40),Z2169,Z2169⟩,⟨Z2966,Z7014,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z500 76),Z4252,(R Z7747 u98 98),(R u76 Z500 76)⟩,⟨Z1502,Z5362,Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R (R Z6368 u24 24) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3140 63),Z7169,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4649,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,(R (R Z5546 u26 26) u90 90),Z1810,Z1810⟩,⟨(R u113 Z2632 113),(R Z6538 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R (R Z7532 u24 24) u40 40) u88 88),Z35⟩,⟨Z1046,Z5087,Z1046,Z1046⟩,⟨Z2086,(R Z5801 u102 102),Z2086,Z2086⟩,⟨(R u63 Z2824 63),(R (R Z6932 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3873,(R Z7678 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1343,(R Z5238 u102 102),Z1343,Z1343⟩,⟨(R Z2212 u47 47),(R Z6194 u98 98),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7041,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4344,(R Z7768 u98 98),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5389 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2397 u112 112),Z6404,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3197,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),(R Z4751 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1854 68),(R (R Z5569 u26 26) u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,(R Z6576 u40 40),Z2669,Z2669⟩,⟨Z3378,(R (R Z7346 u40 40) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R (R (R Z7550 u24 24) u40 40) u88 88),(R u1 Z104 1)⟩,⟨Z1081,Z5138,Z1081,Z1081⟩,⟨Z2128,Z6036,Z2128,Z2128⟩,⟨(R (R Z2885 u24 24) u40 40),Z6974,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4012 u72 72),(R Z7697 u94 94),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1394,(R Z5283 u102 102),Z1394,Z1394⟩,⟨(R u48 Z2254 48),Z6248,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3061 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4411 u26 26) u90 90),Z7813,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6444,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R Z7247 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z864,(R Z4789 u72 72),Z864,Z864⟩,⟨(R Z1918 u102 102),Z5645,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u114 114),Z6628,(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨Z3456,(R (R Z7405 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3762,(R (R Z7566 u24 24) u88 88),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1125 u88 88),Z5170,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2146,Z6086,Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R (R Z6994 u40 40) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R (R Z7724 u94 94) u108 108),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5331 u26 26) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨Z3106,(R Z7134 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z704,Z4512,Z7841,Z704⟩,⟨Z1737,(R (R Z5529 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u49 Z2545 49),Z6488,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),(R Z7274 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z948,(R Z4827 u72 72),Z948,Z948⟩,⟨(R Z1946 u40 40),Z5716,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2744 113),(R Z6676 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R (R Z7498 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4897 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,Z5768,Z2027,Z2027⟩,⟨Z2794,(R (R Z6903 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z262,Z3842,(R Z7655 u108 108),Z262⟩,⟨(R Z1259 u26 26),(R (R Z5222 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6162,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2986,(R Z7018 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4260 u26 26) u90 90),(R (R Z7754 u98 98) u108 108),(R u15 Z531 15)⟩,⟨Z1509,Z5371,Z1509,Z1509⟩,⟨(R u48 Z2363 48),(R (R Z6378 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3154 127),(R Z7183 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4668,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6545 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7537 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1053,(R (R Z5103 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2104,(R Z5810 u102 102),Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,Z7684,(R u15 Z309 15)⟩,⟨Z1366,Z5261,Z1366,Z1366⟩,⟨Z2231,(R Z6206 u40 40),Z2231,Z2231⟩,⟨(R u63 Z3019 63),(R Z7048 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4364,(R Z7778 u40 40),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,(R (R Z7214 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z761 15),(R Z4758 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,(R (R Z5574 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3395,(R Z7353 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R (R Z7554 u24 24) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1085,Z5146,Z1085,Z1085⟩,⟨Z2134,Z6050,Z2134,Z2134⟩,⟨Z2896,Z6980,Z2896,Z2896⟩⟩,⟨⟨Z406,(R Z4028 u72 72),(R Z7704 u94 94),Z406⟩,⟨Z1412,Z5297,Z1412,Z1412⟩,⟨Z2295,(R Z6276 u108 108),Z2295,Z2295⟩,⟨Z3071,(R (R Z7118 u94 94) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z669,(R (R Z4420 u26 26) u90 90),(R (R Z7823 u40 40) u108 108),Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5509 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),(R Z6456 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3241 63),(R Z7253 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6638 u40 40),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z7409 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3767,(R Z7600 u108 108),(R u1 Z213 1)⟩,⟨Z1129,Z5178,Z1129,Z1129⟩,⟨Z2150,Z6100,Z2150,Z2150⟩,⟨(R u49 Z2932 49),(R Z6998 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4197 u26 26) u90 90),(R Z7729 u94 94),Z459⟩,⟨Z1452,(R (R Z5335 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2343,Z6336,Z2343,Z2343⟩,⟨Z3115,Z7142,Z3115,Z3115⟩⟩,⟨⟨Z712,(R Z4593 u102 102),(R Z7848 u108 108),Z712⟩,⟨Z1774,(R (R (R Z5533 u26 26) u90 90) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2549 49),(R Z6497 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),(R Z7283 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z952,(R Z4849 u72 72),Z952,Z952⟩,⟨Z1990,(R Z5723 u102 102),Z1990,Z1990⟩,⟨Z2755,(R Z6684 u108 108),Z2755,Z2755⟩,⟨Z3536,(R (R Z7503 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R Z5064 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2077 u102 102) u112 112),Z5778,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R (R Z2804 u102 102) u114 114),Z6908,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z272,Z3849,Z7664,Z272⟩,⟨Z1277,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1277,Z1277⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨(R Z2990 u26 26),(R Z7027 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4279 u102 102),(R (R Z7759 u98 98) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,Z5376,Z1516,Z1516⟩,⟨Z2367,(R (R Z6386 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,(R (R (R Z5557 u26 26) u90 90) u102 102),Z1821,Z1821⟩,⟨Z2655,(R Z6556 u98 98),Z2655,Z2655⟩,⟨Z3320,(R (R Z7317 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3654,(R (R Z7542 u24 24) u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1063,(R (R Z5108 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2110,Z5841,Z2110,Z2110⟩,⟨(R u127 Z2849 127),(R (R Z6951 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R (R Z7689 u94 94) u98 98),(R u15 Z320 15)⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R Z2238 u108 108),(R Z6216 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4380 u26 26) u90 90),(R Z7799 u40 40),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z5420 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 Z2467 48),(R Z6424 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3215,Z7230,Z3215,Z3215⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4768 u72 72),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1886,(R (R Z5584 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2682,(R Z6604 u40 40),Z2682,Z2682⟩,⟨Z3412,(R Z7383 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z129 65)⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨Z2138,(R Z6062 u98 98),Z2138,Z2138⟩,⟨Z2906,(R (R Z6985 u40 40) u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z426 1),(R Z4048 u72 72),(R Z7708 u94 94),(R u1 Z426 1)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5313 u26 26) u90 90),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2313,(R (R Z6294 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3088,(R Z7122 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z683,Z4460,(R Z7828 u40 40),Z683⟩,⟨Z1724,(R (R Z5514 u26 26) u90 90),Z1724,Z1724⟩,⟨(R u113 Z2532 113),(R Z6466 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7257,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z913 u81 81) u114 114),(R (R (R Z4815 u26 26) u72 72) u90 90),(R (R Z913 u81 81) u114 114),(R (R Z913 u81 81) u114 114)⟩,⟨Z1932,Z5706,Z1932,Z1932⟩,⟨(R u49 Z2719 49),(R Z6652 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z7484,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,(R (R Z7638 u94 94) u108 108),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),Z5193,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R (R Z6114 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R Z7002 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4208,(R Z7737 u98 98),(R (R Z483 u12 12) u26 26)⟩,⟨Z1491,Z5340,Z1491,Z1491⟩,⟨Z2348,(R (R Z6352 u24 24) u88 88),Z2348,Z2348⟩,⟨(R Z3121 u108 108),(R Z7158 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4612 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1789,(R (R Z5537 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u49 Z2595 49),(R Z6512 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7288,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z964 u81 81),(R Z4854 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2004,Z5736,Z2004,Z2004⟩,⟨Z2768,Z6696,Z2768,Z2768⟩,⟨Z3555,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5078,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5795 u102 102),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u63 Z2811 63),Z6917,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3861,(R Z7671 u40 40),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5232 u26 26) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨Z2997,Z7032,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),Z4292,(R Z7764 u98 98),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5383 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2384,(R (R Z6394 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3184,(R (R Z7206 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5561 u26 26) u90 90),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2665,(R Z6566 u98 98),Z2665,Z2665⟩,⟨Z3326,Z7335,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R (R Z7546 u24 24) u40 40) u88 88),(R u65 Z69 65)⟩,⟨(R Z1072 u81 81),(R (R Z5113 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2116,(R (R Z5898 u24 24) u88 88),Z2116,Z2116⟩,⟨Z2859,(R (R Z6956 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),(R Z3988 u72 72),(R (R Z7693 u94 94) u98 98),(R u79 Z344 79)⟩,⟨Z1388,(R Z5277 u102 102),Z1388,Z1388⟩,⟨(R u48 Z2247 48),Z6230,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3050 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4396 u26 26) u90 90),(R Z7808 u108 108),(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),(R (R Z5428 u26 26) u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6432 u108 108),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3225 u94 94),(R (R Z7238 u94 94) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4775 u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5599 u102 102),Z1897,Z1897⟩,⟨Z2693,Z6616,Z2693,Z2693⟩,⟨Z3420,(R (R Z7399 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3758,(R (R Z7562 u24 24) u88 88),(R u68 Z177 68)⟩,⟨Z1112,(R Z5159 u102 102),Z1112,Z1112⟩,⟨Z2142,Z6078,Z2142,Z2142⟩,⟨(R Z2910 u88 88),(R Z6990 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),(R (R Z7714 u40 40) u94 94),(R u65 Z440 65)⟩,⟨Z1429,(R (R Z5327 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2326,(R Z6310 u98 98),Z2326,Z2326⟩,⟨Z3094,(R Z7128 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z691,Z4488,(R Z7835 u108 108),Z691⟩,⟨Z1733,(R (R Z5521 u26 26) u90 90),Z1733,Z1733⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6474 u108 108),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3254 127),Z7264,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,(R (R (R Z4820 u26 26) u72 72) u90 90),Z922,Z922⟩,⟨Z1942,Z5710,Z1942,Z1942⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,(R (R (R Z7494 u24 24) u40 40) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3813,(R Z7644 u98 98),(R u65 Z238 65)⟩,⟨Z1174,(R Z5199 u102 102),Z1174,Z1174⟩,⟨Z2158,(R Z6132 u98 98),Z2158,Z2158⟩,⟨(R u113 Z2956 113),(R Z7009 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4232,(R Z7742 u98 98),(R u76 Z489 76)⟩,⟨(R Z1495 u94 94),Z5345,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2352 48),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3126 63),(R Z7163 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4628,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R (R (R Z5542 u26 26) u90 90) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2621 113),(R Z6522 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z7292,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4869 u72 72) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2010,(R Z5754 u102 102),Z2010,Z2010⟩,⟨Z2775,Z6712,Z2775,Z2775⟩,⟨Z3577,(R (R Z7511 u24 24) u88 88),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z5 1)⟩,⟨Z985,(R Z4887 u72 72),Z985,Z985⟩,⟨Z2022,(R Z5760 u102 102),Z2022,Z2022⟩,⟨Z2781,(R Z6894 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3830,(R Z7649 u98 98),Z258⟩,⟨Z1181,(R (R Z5208 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2172,(R Z6152 u108 108),Z2172,Z2172⟩,⟨Z2976,Z7015,Z2976,Z2976⟩⟩,⟨⟨(R Z510 u90 90),Z4256,(R (R (R Z7749 u40 40) u98 98) u108 108),(R Z510 u90 90)⟩,⟨Z1503,Z5363,Z1503,Z1503⟩,⟨(R u48 Z2360 48),(R (R Z6370 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3151 127),Z7173,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4652,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R (R Z5548 u26 26) u90 90),Z1812,Z1812⟩,⟨(R u113 Z2633 113),(R Z6540 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨Z1048,(R (R Z5088 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2087,(R Z5802 u102 102),Z2087,Z2087⟩,⟨(R u63 Z2826 63),Z6937,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3874,(R Z7681 u108 108),Z300⟩,⟨Z1355,Z5247,Z1355,Z1355⟩,⟨(R Z2214 u47 47),(R Z6196 u98 98),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z7043 u98 98),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4348,(R Z7769 u40 40),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5397,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6406 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3198,(R (R Z7211 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1863 68),(R (R Z5570 u26 26) u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,Z6580,Z2670,Z2670⟩,⟨Z3380,(R Z7347 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3697,(R (R (R Z7551 u24 24) u40 40) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5139 u102 102),Z1082,Z1082⟩,⟨Z2130,Z6042,Z2130,Z2130⟩,⟨Z2886,(R Z6975 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4016 u72 72) u102 102),(R (R Z7698 u40 40) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,(R Z5284 u102 102),Z1399,Z1399⟩,⟨Z2256,(R Z6252 u94 94),Z2256,Z2256⟩,⟨(R u127 Z3062 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4412 u26 26) u90 90),Z7816,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z7248 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4790 u72 72) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5654 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u114 114),(R Z6630 u40 40),(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨Z3458,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3763,(R Z7567 u94 94),Z194⟩,⟨(R (R Z1126 u88 88) u94 94),Z5172,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2147,Z6094,Z2147,Z2147⟩,⟨(R u49 Z2921 49),(R Z6995 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R (R Z7725 u94 94) u108 108),(R u65 Z450 65)⟩,⟨(R u76 Z1440 76),(R (R Z5332 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨Z3108,(R Z7135 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z706,Z4564,(R Z7843 u108 108),Z706⟩,⟨Z1765,(R (R Z5530 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R Z7275 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z949,(R Z4837 u72 72),Z949,Z949⟩,⟨(R Z1950 u40 40),(R Z5718 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2745 113),(R Z6677 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R (R Z7499 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z19 65)⟩,⟨Z1000,(R (R Z5059 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2028,Z5772,Z2028,Z2028⟩,⟨(R (R Z2800 u102 102) u114 114),Z6905,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z263,Z3843,(R Z7660 u40 40),Z263⟩,⟨(R Z1260 u26 26),(R (R Z5223 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6164,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z2987 u26 26),(R Z7020 u40 40),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4264,(R Z7755 u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R u48 Z2364 48),(R (R Z6380 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3162 127),Z7186,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4672,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1817,Z1817⟩,⟨Z2645,(R Z6546 u98 98),Z2645,Z2645⟩,⟨(R u127 Z3299 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u1 Z44 1)⟩,⟨Z1057,(R (R Z5104 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2105,(R Z5814 u102 102),Z2105,Z2105⟩,⟨(R u127 Z2841 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,Z7685,(R u15 Z314 15)⟩,⟨Z1367,Z5267,Z1367,Z1367⟩,⟨Z2235,(R Z6208 u40 40),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4368,(R Z7782 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1627 u24 24),Z5411,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6418,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,(R Z7222 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4759 u72 72) u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1874,(R (R Z5575 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2679,Z6590,Z2679,Z2679⟩,⟨Z3397,(R Z7359 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R Z7555 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1086,(R Z5148 u102 102),Z1086,Z1086⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨Z2897,(R (R Z6982 u94 94) u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u72 72),(R (R Z7705 u40 40) u94 94),(R u1 Z414 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5301,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2300,Z6280,Z2300,Z2300⟩,⟨Z3085,(R Z7119 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4436 u102 102),(R (R Z7824 u40 40) u108 108),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5510 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6460,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7254 u98 98),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4802 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1929,Z5662,Z1929,Z1929⟩,⟨(R u49 Z2707 49),(R Z6642 u40 40),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7410 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R (R Z7613 u40 40) u108 108),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),Z5185,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2151,Z6108,Z2151,Z2151⟩,⟨(R u113 Z2940 113),(R Z6999 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4199 u26 26) u90 90),(R Z7731 u94 94),(R (R Z480 u12 12) u26 26)⟩,⟨Z1470,(R (R Z5337 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2344,Z6344,Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R Z7147 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z715,(R Z4596 u102 102),Z7849,Z715⟩,⟨Z1783,(R (R Z5534 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R Z6498 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,(R Z7284 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z960,(R (R Z4850 u72 72) u102 102),Z960,Z960⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5724 u102 102),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2761,(R Z6686 u108 108),Z2761,Z2761⟩,⟨Z3538,(R (R Z7504 u24 24) u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R (R (R Z7524 u24 24) u40 40) u88 88) u98 98),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5066,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z5781,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6911,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨Z281,Z3854,Z7665,Z281⟩,⟨Z1280,(R (R Z5228 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2191,Z6176,Z2191,Z2191⟩,⟨(R Z2991 u26 26),(R Z7029 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4280 u102 102),(R (R Z7761 u98 98) u108 108),(R u79 Z550 79)⟩,⟨Z1520,Z5380,Z1520,Z1520⟩,⟨Z2368,(R (R Z6388 u24 24) u88 88),Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1826,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1826,Z1826⟩,⟨Z2661,(R Z6558 u98 98),Z2661,Z2661⟩,⟨Z3323,(R (R Z7318 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3661,(R (R Z7543 u24 24) u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1064,(R (R Z5109 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2112,Z5845,Z2112,Z2112⟩,⟨(R u127 Z2850 127),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R (R (R Z7690 u40 40) u94 94) u98 98),(R u79 Z340 79)⟩,⟨Z1376,Z5274,Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6220,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4384 u26 26) u90 90),(R Z7801 u40 40),(R u15 Z633 15)⟩,⟨(R Z1631 u24 24),(R (R Z5421 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6426,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3217,(R Z7231 u40 40),Z3217,Z3217⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1893,(R (R Z5585 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2690,Z6608,Z2690,Z2690⟩,⟨Z3413,Z7385,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z1096,Z5155,Z1096,Z1096⟩,⟨Z2139,(R Z6064 u98 98),Z2139,Z2139⟩,⟨(R Z2907 u88 88),(R Z6986 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z429,Z4124,(R Z7710 u94 94),Z429⟩,⟨Z1425,(R Z5318 u102 102),Z1425,Z1425⟩,⟨(R Z2317 u47 47),(R (R Z6296 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3091,(R (R Z7123 u94 94) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z688,Z4464,(R Z7831 u40 40),Z688⟩,⟨Z1725,(R (R Z5518 u26 26) u90 90),Z1725,Z1725⟩,⟨(R u113 Z2534 113),(R Z6468 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7259,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z914 u81 81) u90 90) u114 114),(R (R (R Z4816 u26 26) u72 72) u90 90),(R (R (R Z914 u81 81) u90 90) u114 114),(R (R (R Z914 u81 81) u90 90) u114 114)⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨(R u113 Z2727 113),(R Z6654 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,(R (R Z7489 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,(R Z7639 u94 94),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5194 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2155,(R (R Z6116 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z7003,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4220 u102 102),(R Z7739 u98 98),(R Z484 u26 26)⟩,⟨Z1492,Z5341,Z1492,Z1492⟩,⟨(R u48 Z2349 48),(R (R Z6354 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3122 u108 108),Z7159,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4616 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1796,(R (R Z5539 u26 26) u90 90),Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R (R Z6516 u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),Z7289,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z965 u81 81),(R Z4858 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2006,Z5742,Z2006,Z2006⟩,⟨Z2769,Z6700,Z2769,Z2769⟩,⟨Z3557,(R (R Z7508 u24 24) u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u65 Z30 65)⟩,⟨(R Z1018 u88 88),(R Z5079 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5796 u102 102),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z2814 63),(R (R Z6918 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3864,(R Z7672 u40 40),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5233 u26 26) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨Z3003,Z7034,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4312,(R Z7765 u98 98),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5384 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2393,(R (R Z6396 u24 24) u88 88),Z2393,Z2393⟩,⟨Z3194,(R (R Z7207 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),Z4724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R (R Z5564 u26 26) u90 90),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨Z2666,(R Z6568 u98 98),Z2666,Z2666⟩,⟨Z3327,(R Z7336 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z88⟩,⟨(R Z1074 u81 81),(R (R Z5114 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2119,Z5902,Z2119,Z2119⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6957 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7694 u94 94) u98 98),(R u79 Z346 79)⟩,⟨Z1390,(R Z5278 u102 102),Z1390,Z1390⟩,⟨(R u48 Z2248 48),Z6232,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3051 127),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4400 u26 26) u90 90),(R Z7809 u108 108),(R u79 Z647 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5429 u26 26) u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6434,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R Z3226 u94 94),(R Z7240 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4777 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5602,Z1911,Z1911⟩,⟨(R Z2694 u114 114),Z6618,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3451,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3759,(R (R Z7563 u24 24) u88 88),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1121,(R Z5160 u102 102),Z1121,Z1121⟩,⟨Z2143,Z6080,Z2143,Z2143⟩,⟨(R Z2911 u88 88),(R Z6991 u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R (R Z7715 u40 40) u94 94),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),(R (R Z5328 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2327,(R Z6312 u98 98),Z2327,Z2327⟩,⟨Z3096,(R Z7131 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z694,Z4492,(R Z7836 u108 108),Z694⟩,⟨Z1734,(R (R Z5522 u26 26) u90 90),Z1734,Z1734⟩,⟨(R u49 Z2542 49),(R Z6476 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),Z7266,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,(R (R (R Z4823 u26 26) u72 72) u90 90),Z934,Z934⟩,⟨Z1943,Z5711,Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6669,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R (R Z7495 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3817,(R (R Z7645 u40 40) u98 98),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5200,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2159,Z6136,Z2159,Z2159⟩,⟨(R u113 Z2958 113),Z7010,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4236,(R (R Z7743 u98 98) u108 108),Z492⟩,⟨(R Z1496 u94 94),Z5352,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2353,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2353,Z2353⟩,⟨(R u63 Z3127 63),(R Z7164 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4640,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,(R (R Z5543 u26 26) u90 90),Z1800,Z1800⟩,⟨(R u113 Z2622 113),(R Z6530 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z970,(R (R Z4874 u72 72) u102 102),Z970,Z970⟩,⟨Z2013,(R Z5755 u102 102),Z2013,Z2013⟩,⟨Z2776,Z6884,Z2776,Z2776⟩,⟨Z3578,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z995 u4 4) u24 24),(R Z4892 u72 72),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2024,Z5766,Z2024,Z2024⟩,⟨Z2783,(R Z6896 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z260,Z3831,(R Z7650 u98 98),Z260⟩,⟨Z1235,Z5212,Z1235,Z1235⟩,⟨Z2181,Z6154,Z2181,Z2181⟩,⟨Z2977,(R Z7016 u40 40),Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R Z4257 u26 26) u90 90),(R (R Z7750 u40 40) u98 98),Z512⟩,⟨Z1504,(R Z5364 u102 102),Z1504,Z1504⟩,⟨(R u48 Z2361 48),(R (R Z6372 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3152 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4656,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,(R (R Z5550 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R (R Z6541 u40 40) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7535 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1051,Z5094,Z1051,Z1051⟩,⟨Z2095,(R Z5805 u102 102),Z2095,Z2095⟩,⟨(R u127 Z2834 127),Z6940,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,Z7682,(R u15 Z302 15)⟩,⟨Z1356,Z5258,Z1356,Z1356⟩,⟨Z2229,Z6200,Z2229,Z2229⟩,⟨(R (R Z3017 u90 90) u114 114),Z7044,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u76 Z603 76),Z4352,Z7774,(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5401,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u102 102),(R Z6408 u94 94),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3200,(R (R Z7212 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z758,(R Z4756 u72 72),Z758,Z758⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5571 u26 26) u90 90),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2671,(R Z6584 u108 108),Z2671,Z2671⟩,⟨Z3392,(R (R Z7348 u94 94) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3703,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1083,Z5140,Z1083,Z1083⟩,⟨Z2131,(R (R Z6046 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2888,(R Z6977 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4020 u72 72),(R (R Z7700 u94 94) u108 108),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1401,Z5292,Z1401,Z1401⟩,⟨(R u48 Z2259 48),(R Z6256 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3063 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4416 u26 26) u90 90),Z7817,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7251 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z886 u26 26),(R Z4791 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1920 u102 102),Z5655,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z6632 u40 40),Z2700,Z2700⟩,⟨Z3460,(R (R Z7407 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,(R Z7573 u108 108),(R u1 Z200 1)⟩,⟨(R Z1127 u94 94),Z5173,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2148,Z6096,Z2148,Z2148⟩,⟨(R u49 Z2926 49),(R (R Z6996 u98 98) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4192,(R (R Z7726 u94 94) u108 108),(R u65 Z452 65)⟩,⟨(R Z1442 u90 90),(R (R Z5333 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2341,(R Z6330 u108 108),Z2341,Z2341⟩,⟨Z3110,(R Z7136 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z708,Z4588,(R Z7844 u108 108),Z708⟩,⟨Z1770,(R (R Z5531 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z6492,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R Z7278 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z950,(R Z4838 u72 72),Z950,Z950⟩,⟨Z1977,(R Z5719 u102 102),Z1977,Z1977⟩,⟨Z2750,(R Z6678 u108 108),Z2750,Z2750⟩,⟨Z3524,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5062,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,Z5773,Z2029,Z2029⟩,⟨(R Z2801 u114 114),(R Z6906 u94 94),(R Z2801 u114 114),(R Z2801 u114 114)⟩⟩,⟨⟨Z267,Z3847,(R Z7662 u108 108),Z267⟩,⟨Z1273,(R (R Z5224 u26 26) u90 90),Z1273,Z1273⟩,⟨(R Z2187 u98 98),Z6166,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2988 u26 26),Z7023,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4276,(R Z7757 u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1514,(R Z5373 u102 102),Z1514,Z1514⟩,⟨Z2365,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2365,Z2365⟩,⟨(R u127 Z3163 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1818,Z1818⟩,⟨Z2647,(R Z6548 u98 98),Z2647,Z2647⟩,⟨Z3317,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7540 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1058,(R (R Z5105 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2107,(R Z5816 u102 102),Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7687,(R u15 Z315 15)⟩,⟨Z1369,(R Z5268 u102 102),Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),Z7064,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,(R (R Z4372 u26 26) u90 90),(R Z7788 u108 108),Z618⟩,⟨(R Z1628 u24 24),(R (R Z5418 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6420,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,(R Z7227 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z766 15),(R Z4761 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1879,(R (R Z5579 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2680,Z6596,Z2680,Z2680⟩,⟨Z3399,Z7364,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R (R Z7556 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1093,Z5150,Z1093,Z1093⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z2899,(R Z6983 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z415 1),(R Z4040 u72 72),(R Z7706 u94 94),(R u1 Z415 1)⟩,⟨(R (R Z1417 u12 12) u26 26),Z5306,(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2303,Z6288,Z2303,Z2303⟩,⟨Z3086,(R Z7120 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z677,Z4440,(R (R Z7826 u40 40) u108 108),Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5511 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6462,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z7255 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z902,(R (R (R Z4813 u26 26) u72 72) u90 90),Z902,Z902⟩,⟨Z1930,(R Z5663 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2712 49),(R Z6648 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R (R Z7448 u98 98) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,(R Z7618 u108 108),(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),Z5186,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2152,Z6110,Z2152,Z2152⟩,⟨(R u113 Z2943 113),(R Z7000 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4200 u26 26) u90 90),(R Z7733 u98 98),(R Z481 u12 12)⟩,⟨Z1471,(R (R Z5338 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2345,Z6346,Z2345,Z2345⟩,⟨Z3119,(R (R Z7153 u40 40) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z718 u94 94),(R Z4600 u102 102),Z7850,(R Z718 u94 94)⟩,⟨Z1786,(R (R Z5535 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6500 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),(R Z7285 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z961,(R Z4851 u72 72),Z961,Z961⟩,⟨(R (R Z2001 u40 40) u47 47),Z5731,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2764,(R Z6688 u108 108),Z2764,Z2764⟩,⟨Z3542,(R (R (R Z7505 u24 24) u40 40) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u65 Z25 65)⟩,⟨Z1011,(R (R Z5074 u26 26) u90 90),Z1011,Z1011⟩,⟨(R (R Z2079 u72 72) u102 102),Z5788,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2806,(R Z6912 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z290,Z3858,(R (R Z7668 u40 40) u108 108),Z290⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5229 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2192,(R (R Z6178 u24 24) u88 88),Z2192,Z2192⟩,⟨Z2992,(R Z7030 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z4284,(R (R Z7762 u98 98) u108 108),(R u79 Z551 79)⟩,⟨(R Z1525 u26 26),Z5381,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2380,(R (R Z6390 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3175,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,(R (R Z5559 u26 26) u90 90),Z1832,Z1832⟩,⟨Z2662,(R Z6562 u98 98),Z2662,Z2662⟩,⟨Z3324,(R (R Z7319 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R (R Z7544 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1070 u81 81),(R (R Z5110 u26 26) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2113,Z5846,Z2113,Z2113⟩,⟨(R u127 Z2852 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3980 u72 72),(R (R Z7691 u94 94) u98 98),(R u79 Z341 79)⟩,⟨Z1382,Z5275,Z1382,Z1382⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R Z7803 u108 108),(R u15 Z634 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z5422 u26 26) u90 90) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6428,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3220,(R Z7233 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z787 79),(R Z4773 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,(R (R Z5586 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2691,(R Z6610 u108 108),Z2691,Z2691⟩,⟨Z3417,(R Z7389 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3739,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1108,Z5156,Z1108,Z1108⟩,⟨Z2140,Z6070,Z2140,Z2140⟩,⟨(R Z2908 u88 88),(R (R Z6987 u94 94) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4136 u26 26) u90 90),(R Z7711 u94 94),(R u65 Z434 65)⟩,⟨(R u76 Z1426 76),Z5320,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2318 u47 47),Z6300,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3092,(R Z7124 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z689,Z4468,(R Z7833 u108 108),Z689⟩,⟨Z1726,(R (R Z5519 u26 26) u90 90),Z1726,Z1726⟩,⟨(R u113 Z2535 113),Z6470,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z7260 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z915 u81 81) u90 90) u114 114),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R (R (R Z915 u81 81) u90 90) u114 114),(R (R (R Z915 u81 81) u90 90) u114 114)⟩,⟨Z1934,(R Z5708 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2731 113),(R Z6656 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,(R Z7640 u94 94),(R u65 Z233 65)⟩,⟨Z1168,Z5196,Z1168,Z1168⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u113 Z2953 113),Z7005,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4224,(R Z7740 u98 98),(R (R Z485 u12 12) u26 26)⟩,⟨Z1493,Z5342,Z1493,Z1493⟩,⟨(R u48 Z2350 48),(R (R Z6356 u24 24) u88 88),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3123 u108 108),Z7161,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4620 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1797,(R (R Z5540 u26 26) u90 90),Z1797,Z1797⟩,⟨(R u49 Z2598 49),(R Z6518 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7290,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z4859 u72 72) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨Z2770,Z6706,Z2770,Z2770⟩,⟨Z3572,(R (R Z7509 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u65 Z32 65)⟩,⟨Z1023,Z5081,Z1023,Z1023⟩,⟨Z2083,(R Z5797 u102 102),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6920,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3866,(R Z7673 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1287 u81 81),(R (R Z5234 u26 26) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2203,(R Z6190 u94 94),Z2203,Z2203⟩,⟨(R Z3012 u114 114),Z7036,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4316 u26 26) u90 90),(R Z7766 u98 98),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5385 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6398 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3195,(R (R (R Z7208 u24 24) u40 40) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),Z4728,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1850,(R (R Z5566 u26 26) u90 90),Z1850,Z1850⟩,⟨Z2667,Z6570,Z2667,Z2667⟩,⟨Z3328,Z7341,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R (R (R Z7548 u24 24) u40 40) u88 88),(R u1 Z101 1)⟩,⟨(R Z1075 u81 81),Z5131,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,(R Z5914 u98 98),Z2121,Z2121⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6958 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4000 u72 72),(R (R Z7695 u94 94) u98 98),(R Z349 u72 72)⟩,⟨Z1392,(R Z5280 u102 102),Z1392,Z1392⟩,⟨Z2250,(R (R Z6238 u24 24) u88 88),Z2250,Z2250⟩,⟨(R u127 Z3056 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4404 u26 26) u90 90),(R Z7810 u108 108),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),(R (R Z5430 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),Z6436,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),(R (R Z7243 u94 94) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5607,Z1912,Z1912⟩,⟨(R Z2695 u114 114),Z6624,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3452,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3760,(R (R Z7564 u24 24) u88 88),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5163 u102 102),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2144,(R Z6082 u108 108),Z2144,Z2144⟩,⟨Z2912,(R Z6992 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R Z7722 u94 94),(R u65 Z446 65)⟩,⟨(R u76 Z1437 76),(R (R Z5329 u26 26) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2328,Z6320,Z2328,Z2328⟩,⟨Z3099,(R (R Z7132 u98 98) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z695,Z4496,Z7837,Z695⟩,⟨Z1735,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z6480,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),(R Z7267 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R (R (R Z4824 u26 26) u72 72) u90 90),Z935,Z935⟩,⟨Z1944,Z5712,Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z244,Z3823,(R Z7646 u98 98),Z244⟩,⟨(R Z1177 u88 88),Z5201,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2162,Z6138,Z2162,Z2162⟩,⟨Z2961,(R Z7011 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z496 76),Z4244,(R Z7744 u98 98),(R u76 Z496 76)⟩,⟨(R Z1497 u94 94),(R Z5354 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2355,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R Z7165 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R (R Z5544 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2623 113),(R Z6532 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),(R Z7296 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z972,(R (R Z4875 u72 72) u102 102),Z972,Z972⟩,⟨Z2015,(R Z5756 u102 102),Z2015,Z2015⟩,⟨Z2777,(R (R Z6887 u24 24) u88 88),Z2777,Z2777⟩,⟨Z3582,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37729 ok37729)
