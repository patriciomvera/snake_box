import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 85766202294300) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 1044909887320743944) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918087124272316468) (lf 14093746258) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 110510650499205) (lf 1335340) (lf 110510650499205) (lf 110510650499205)) (node (lf 1966224) (lf 1135009369000722472) (lf 1966224) (lf 1966224)) (node (lf 1794139) (lf 122609103142986) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1099005860212703312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956877) (lf 117658683899990) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 983084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 9395896332) (lf 876647) (lf 876647)) (lf 3457297)) (node (node (lf 14698127515) (lf 927825091356852248) (lf 14698127515) (lf 14698127515)) (node (lf 178125514752004) (lf 1135039055815114816) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 11409162282) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 837755296893321244) (lf 11745419399) (lf 11745419399)) (node (lf 12470404365078690807826) (lf 14966734898) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 990889781804892210) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 927840490224205876) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 14362001448) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 122610311200856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974943)) (node (node (lf 945853788618670227) (lf 79167790317584) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 1044912086343876620) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 9297969744653746339864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 1135026966287581274) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 103366441533496) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 13221568645) (lf 963859940656201752) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 981894680399265820) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14765670596) (lf 14764728412) (lf 14765670596) (lf 14765670596)) (node (lf 8389615731) (lf 909828285704781880) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321394720907) (lf 113263121031246) (lf 86321394720907) (lf 86321394720907)) (node (lf 134153036562613) (lf 963869282075574316) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832853149) (lf 111059801817096) (lf 14832853149) (lf 14832853149)) (lf 8658067553)) (node (node (lf 1237139) (lf 837748699823554576) (lf 1237139) (lf 1237139)) (node (lf 33538661785629) (lf 109963645550650) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 16375513108) (lf 7047274535) (lf 7047274535)) (lf 3506477)) (node (node (lf 270363) (lf 1008916277895102488) (lf 270363) (lf 270363)) (node (lf 110514207752328) (lf 138552827412566) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856946281) (lf 12617187388) (lf 62129856946281) (lf 62129856946281)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 13086752808) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265865949196) (lf 102258474057768) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 135804116164807) (lf 1099000916034355242) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 103361341489212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 14631329882) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 131948912050220) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 74774039101448) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 84628054252200188107194376) (lf 7896134284241535614992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 131954818023488) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 103365233573926) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 1237135) (lf 8265123213309972791320) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 1008919574282502222) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 120959567364166) (lf 16577896691) (lf 16577896691)) (lf 3309933)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 1008892084880769052) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 122604942393356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 16375513176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 900799099506311300) (lf 117658683621420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 123151745286184) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 122609640030288) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975676) (lf 1098999263142969436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805715085) (lf 1135030262339436640) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 981902372551442476) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 14698111115) (lf 109961363685400) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 15034024032) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 11409391658) (lf 16846250155) (lf 16846250155)) (lf 3244363))) (node (node (node (lf 1597579) (lf 107212584583192) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 8855274910680699322396) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 14966816828) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295513) (lf 846777890384609336) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 983080) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 134155384815724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 10182836931263069331474) (lf 79172890591248) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33539064504365) (lf 13423247412) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 76973062422540) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 103914386186381) (lf 9297996766251510611992) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 131954818089072) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 12348686392) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 107212585238552) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 113260167282716) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 884831) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 1044936275599687736) (lf 8255332443) (lf 8255332443))) (node (node (lf 79174300680324) (lf 119860190797914) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416508055) (lf 102258876825644) (lf 12416508055) (lf 12416508055)) (node (lf 139103322218653) (lf 120955406614536) (lf 139103322218653) (lf 139103322218653)) (lf 8658034753)) (node (node (lf 1761431) (lf 1008885487811166224) (lf 1761431) (lf 1761431)) (node (lf 103916399665309) (lf 1135009369000771642) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638257863) (lf 103359462211604) (lf 15638257863) (lf 15638257863)) (lf 3522863)) (node (node (lf 778273) (lf 113259898847256) (lf 778273) (lf 778273)) (node (lf 127556839309448) (lf 138553095848026) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577312605488510992464) (lf 134153036005436) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 117658683621416) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745452199) (lf 113254932512808) (lf 11745452199) (lf 11745452199)) (node (lf 999917328870719638) (lf 1004418177570586674) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926889492541) (lf 9003056046445689634876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 31339638497305) (lf 113263120072748) (lf 31339638497305) (lf 31339638497305)) (node (lf 70925010280529) (lf 9395404812) (lf 70925010280529) (lf 70925010280529)) (lf 3350935)) (node (node (lf 87971199107208) (lf 702645107706527768) (lf 87971199107208) (lf 87971199107208)) (node (lf 11806492703664705601568) (lf 14362001472) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 11140726822) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522881)) (node (node (lf 1318945) (lf 9298167903037351002136) (lf 1318945) (lf 1318945)) (node (lf 44535523139655) (lf 9298167937122211463254) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 13556645962) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 783712101364776988) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 778260) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549813) (lf 15570141288) (lf 16980549813) (lf 16980549813))) (node (node (lf 1138699) (lf 131954482479148) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 113263120072744) (lf 16308936883) (lf 16308936883)) (node (lf 121510733439179) (lf 134155384815696) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609204125884)) (node (node (lf 3422724115) (lf 684626312492679184) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 123153356161068) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 7231952416195958210572) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 15944730714125) (lf 1008889885857513496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 963883583377424462) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 107764085456946) (lf 68726792478765) (lf 68726792478765)) (lf 3178833))) (node (node (node (lf 1089541) (lf 89620398735384) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440712) (lf 10469507100) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309182611) (lf 14966898758) (lf 16309182611) (lf 16309182611)) (node (lf 70926621024345) (lf 8560136028093227171896) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 24740957888523) (lf 1335360) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 1008923970718318632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 74774038609928) (lf 68725718605853) (lf 68725718605853)) (lf 2056415)) (node (node (lf 1237015) (lf 109960826814480) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1135017069340753972) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 12616957972) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 121506840682637) (lf 1008889885857677336) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 123159127523406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 127555697705016) (lf 16175194287) (lf 16175194287)) (lf 3342681))) (node (node (node (lf 9597689991) (lf 109964250284060) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 131951865233436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426915254343) (lf 1004400584578973734) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 1044936275868319800) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 13423108216) (lf 1171471) (lf 1171471)) (node (lf 16577355943) (lf 1080966172666970156) (lf 16577355943) (lf 16577355943)) (node (lf 794719) (lf 6789149491433807593480) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 31337759285257) (lf 109960827437072) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916332548252) (lf 1135017069743407162) (lf 103916332548252) (lf 103916332548252)) (node (lf 16577781959) (lf 7248412692) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 86441664369572614215221262) (lf 131951596797976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 16107110512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 13154058308) (lf 16175194345) (lf 16175194345)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 13087211560) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 138546786959400) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1004418177973239864) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 120952453791824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1187857) (lf 1597560) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 131954818023468) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589668572) (lf 91268860657676) (lf 140752589668572) (lf 140752589668572)) (lf 3293449)) (node (node (lf 101165808427144) (lf 7895909108658213191704) (lf 101165808427144) (lf 101165808427144)) (node (lf 614467) (lf 983104) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 11140956198) (lf 131957033582820) (lf 131957033582820)) (lf 3227973)) (node (node (lf 6509830173) (lf 85766202261532) (lf 6509830173) (lf 6509830173)) (node (lf 44535523106831) (lf 1135030259722158176) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 134153975529546) (lf 16309182643) (lf 16309182643)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 89619861700624) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756624) (lf 11409023018) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147507) (lf 828753598149492774) (lf 8121147507) (lf 8121147507))) (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 131954818023464) (lf 16308986035) (lf 16308986035)) (node (lf 121510733373595) (lf 1044950569250971730) (lf 121510733373595) (lf 121510733373595)) (lf 1056863)) (node (node (lf 14161207443) (lf 702640711002193936) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 109962840244270) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892515) (lf 846753701665669132) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 51129237020685) (lf 95667712540696) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 1080981571735781462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 11946098738) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293521))) (node (node (node (lf 1409392645) (lf 10200834072) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 1134992876326354972) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443482323) (lf 1826896) (lf 16443482323) (lf 16443482323)) (node (lf 113643491687329514818043960) (lf 882806689282687032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9887580933094851559428) (lf 13087211584) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702859493557) (lf 95661806960684) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101305051) (lf 101164197019656) (lf 15101305051) (lf 15101305051)) (lf 1153058960071049438)) (node (node (lf 10268893331) (lf 1008885487811002384) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 123157382692916) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 655380) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 990879889489084556) (lf 13423018008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 119861129461846) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 108864268189756) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 11208351879) (lf 10939105320) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 1080949680529866780) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151174) (lf 1044926379995160614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315707) (lf 990895278289190972) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 13826023502) (lf 5301723143) (lf 5301723143)) (node (lf 135252279705766) (lf 524332) (lf 135252279705766) (lf 135252279705766)) (node (lf 1843423) (lf 846751502105542664) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 84626873552489231146975240) (lf 123154966773776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1135011022429913244) (lf 9298167921729048674362) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 66528037642343) (lf 120953527566356) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 1826977) (lf 8265069170114444247064) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 8265105228598277226574) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 134153572876356) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 102265520603180) (lf 84122371432583) (lf 84122371432583)) (node (lf 1425552) (lf 109963242799144) (lf 1425552) (lf 1425552)) (node (lf 1549304248956297302) (lf 1004418178912763974) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139105067245789) (lf 1044956066809086032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035389073414974177288) (lf 1008919577168183374) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416614552) (lf 14362001452) (lf 12416614552) (lf 12416614552)) (node (lf 140752589668512) (lf 103363488743436) (lf 140752589668512) (lf 140752589668512)) (lf 3260685)) (node (node (lf 6107389979) (lf 9297861658262689251352) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 117655797940288) (lf 1663171) (lf 1663171)) (node (lf 131957033566408) (lf 103365502009386) (lf 131957033566408) (lf 131957033566408)) (lf 3162439)) (node (node (lf 4362346513) (lf 85769960357916) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644899552838074382) (lf 9127321608) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867109) (lf 15570108496) (lf 68727597867109) (lf 68727597867109)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 109961632120860) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 9396019212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798452) (lf 14764703832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 110511187370117) (lf 1597484) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 13422297128) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1004418179181199434) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 134148204101712) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9731956873) (lf 1008926174237950042) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550600218) (lf 16912449580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9395961868) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 12550627475) (lf 1008889885857480728) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 13826064462) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 11409227818) (lf 16040943819) (lf 16040943819)) (lf 3342663))) (node (node (node (lf 1597575) (lf 963877532305375248) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 900822190524940316) (lf 15503581351) (lf 15503581351)) (node (lf 12470512451469747699730) (lf 14966784056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023655) (lf 7231970454783723536440) (lf 2023655) (lf 2023655))) (node (node (lf 13624270987) (lf 1008905283517022260) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 14630469672) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 127550328922200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138689183988937637950)) (node (node (lf 29139004497941) (lf 79169132494864) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026797) (lf 109963242897460) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 1098955282677628940) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 837753097870065688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 1080987069293920352) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 107764488110136) (lf 7584211047) (lf 7584211047)) (lf 3342675))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1008916278163537948) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376365266) (lf 14967079004) (lf 16376365266) (lf 16376365266)) (node (lf 8389615723) (lf 909828287046959160) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321394720901) (lf 117661166649379) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416606375) (lf 1008905279020367916) (lf 12416606375) (lf 12416606375)) (node (lf 139103053766813) (lf 9127460872) (lf 139103053766813) (lf 139103053766813)) (lf 8658067521)) (node (node (lf 14429642899) (lf 9297996761853464100880) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 12482773050) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 846777889042399252) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 270359) (lf 1080973871933161496) (lf 270359) (lf 270359)) (node (lf 1044945627757707400) (lf 123159932829786) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913489) (lf 120958896275516) (lf 62129856913489) (lf 62129856913489)) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 13423108136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 4295327784) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1004411580500721714) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1098981670956761148) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 15033172003) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542185) (lf 8053588012) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555800657) (lf 1098953083654373384) (lf 53332555800657) (lf 53332555800657)) (lf 3285391)) (node (node (lf 101715094462601) (lf 8265105194513416765456) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568160) (lf 13422755904) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 107763280150566) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440961)) (node (node (lf 1826967) (lf 9298140881439586730008) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 8265123247394833252438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 127556637229126) (lf 16846332147) (lf 16846332147)) (lf 3342701)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 1008894837687255184) (lf 1080949679992438812) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 62128917192783) (lf 1004418175020449804) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662517) (lf 127558113624156) (lf 16443662517) (lf 16443662517))) (node (node (lf 900803497552822404) (lf 119857706909740) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920815357025861650) (lf 8053588008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 14965997648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 10805715081) (lf 5756068777307456864272) (lf 10805715081) (lf 10805715081)) (node (lf 103916399583387) (lf 1008923970718318636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 747674509863337996) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 14698373275) (lf 10200907800) (lf 14698373275) (lf 14698373275)) (node (lf 13490495621) (lf 16107765872) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187)) (lf 3293515))) (node (node (node (lf 1335443) (lf 89620398571544) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 837755300651417628) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 13153894463) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077785) (lf 7748479288848530505784) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7453250302387237781643) (lf 1008908582051905594) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 16912449576) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 10182836929063844724740) (lf 810727101253910544) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 963880283500363828) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 11408850964) (lf 7852597349) (lf 7852597349)) (lf 3375401)) (node (node (lf 121506572230797) (lf 10201071640) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 138551887888504) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194347) (lf 115461069619256) (lf 16175194347) (lf 16175194347)) (lf 3178841))) (node (node (node (lf 4764803079) (lf 89620666974236) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 117658213859356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587207) (lf 1826924) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266907) (lf 101162318168120) (lf 8255266907) (lf 8255266907))) (node (node (lf 85771571798154) (lf 123158725419104) (lf 85771571798154) (lf 85771571798154)) (node (lf 16577405095) (lf 109963645501484) (lf 16577405095) (lf 16577405095)) (node (lf 16980353181) (lf 127552476479496) (lf 16980353181) (lf 16980353181)) (lf 8657969249)) (node (node (lf 1253401) (lf 79172890787856) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 13423296570) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257831) (lf 103359999082516) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 221207) (lf 117657945423896) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 108864805060676) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 117660831105064) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745452175) (lf 117653515894824) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951382) (lf 122607492759602) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 107759387934788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119913) (lf 117661166649388) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537184) (lf 828739301008375820) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178761)) (node (node (lf 101165808427158) (lf 702645109048705048) (lf 101165808427158) (lf 101165808427158)) (node (lf 11806492703664705568800) (lf 14630469696) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028456) (lf 11140792358) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567)) (node (node (lf 2214830105) (lf 1080947481506611224) (lf 2214830105) (lf 2214830105)) (node (lf 61028331806795) (lf 1080981566367072342) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 13556711498) (lf 16577880243) (lf 16577880243)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 900815593455075356) (lf 1368227) (lf 1368227)) (node (lf 1513271053890756686) (lf 1826836) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547829) (lf 134155988795496) (lf 16443547829) (lf 16443547829))) (node (node (lf 2885787659) (lf 10939727916) (lf 2885787659) (lf 2885787659)) (node (lf 102816485367955) (lf 117661166649384) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139091) (lf 115455096979538) (lf 138003542139091) (lf 138003542139091)) (lf 1056891)) (node (node (lf 5570207763) (lf 83572547584016) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 1135030259721961516) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 828739303156154380) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 33537051025429) (lf 1080947480969183256) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834057990151) (lf 113263120416846) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930605) (lf 108863597101106) (lf 68727060930605) (lf 68727060930605)) (lf 3211601))) (node (node (node (lf 872488965) (lf 107212584779800) (lf 872488965) (lf 872488965)) (node (lf 1333122668064743432) (lf 927827290380304412) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605361377491) (lf 13556768842) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 846777892263657528) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944059559941) (lf 1597504) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916265447603) (lf 117655797940264) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057693) (lf 91268592222216) (lf 68725987057693) (lf 68725987057693)) (lf 2023663)) (node (node (lf 1677910035) (lf 9664036880) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 113261777895476) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 13153894420) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 121508719763613) (lf 1080947480969347096) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466154191170060422) (lf 131955220676686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 12348915768) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 10469965852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106488855) (lf 1004413778718703654) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599003) (lf 882808886426894396) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 13423370360) (lf 3154255887) (lf 3154255887)) (node (lf 16577355927) (lf 102262634922028) (lf 16577355927) (lf 16577355927)) (node (lf 778331) (lf 6936804508817045258248) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 48929945329673) (lf 113259361976336) (lf 48929945329673) (lf 48929945329673)) (node (lf 138551150198964) (lf 123157785346106) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577781927) (lf 120952453791764) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 1319067) (lf 10201530392) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 138554572243056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952553) (lf 120959433146436) (lf 17248952553) (lf 17248952553)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 138549404860456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452239) (lf 109962840096808) (lf 16040452239) (lf 16040452239)) (node (lf 53332287348761) (lf 107758515585092) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419772) (lf 127550328864848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 44531361898509) (lf 16912769148) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023577) (lf 13422755884) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709958095008) (lf 93467883945996) (lf 123709958095008) (lf 123709958095008)) (lf 3326217)) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 16912449600) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 134151559610406) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260741)) (node (node (lf 2214797329) (lf 109961632088092) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 1826879) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 14093533264) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 107212047745040) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 810733699129049116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 11409285162) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 846767995316830246) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 13422755880) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 122609640243282) (lf 138003407855819) (lf 138003407855819)) (lf 1007727)) (node (node (lf 12013756563) (lf 900805697044971536) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 13423198254) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990891) (lf 846753703007846412) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 51131384569877) (lf 810731500105793560) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 117661166927958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 127555295051826) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 13423050780) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443400389) (lf 14093639762) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445145505848) (lf 7748524324844804292664) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887652990688889487364) (lf 138549404860480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103366442524850) (lf 837768490630152236) (lf 103366442524850) (lf 103366442524850)) (node (lf 139103322218715) (lf 103363220307976) (lf 139103322218715) (lf 139103322218715)) (lf 2105473)) (node (node (lf 10268893319) (lf 79172890624016) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 12080578612) (lf 35738221912093) (lf 35738221912093)) (node (lf 134155989721284) (lf 720916) (lf 134155989721284) (lf 134155989721284)) (lf 3375405)) (node (node (lf 990895282853224602) (lf 927851484602286104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 111063291478076) (lf 16040714415) (lf 16040714415)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 107214463729704) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 1134992876326813724) (lf 59927477723149) (lf 59927477723149)) (node (lf 103366625961301253300994070) (lf 1004400584847409194) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250203) (lf 1044938474622943292) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 14362632278) (lf 5301985295) (lf 5301985295)) (node (lf 135252279705750) (lf 113254932676652) (lf 135252279705750) (lf 135252279705750)) (node (lf 1827035) (lf 846751503984590856) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 131951059927056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551150149788) (lf 1638464) (lf 138551150149788) (lf 138551150149788)) (node (lf 66527500754985) (lf 93469628776486) (lf 66527500754985) (lf 66527500754985)) (lf 3506491)) (node (node (lf 1269911) (lf 927825094175735832) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 8855401038958056620110) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 111063962566726) (lf 7852679219) (lf 7852679219)) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 10939269164) (lf 110510650499207) (lf 110510650499207)) (node (lf 1966254) (lf 12080021544) (lf 1966254) (lf 1966254)) (node (lf 1549291054346977304) (lf 122608834773062) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139105067245757) (lf 120953527566416) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10035389081661512728588) (lf 1008919579315667022) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 14630469676) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 107761535320076) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 10537361555) (lf 83565836828696) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1080983764853276736) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 107763548586026) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 6509830161) (lf 1134992876326158364) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 14966390792) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 884816) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 10469343260) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998050958) (lf 14966423564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250566708) (lf 15570108504) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 110511187435657) (lf 113260637044780) (lf 110511187435657) (lf 110511187435657)) (node (lf 11289920815357093109794) (lf 524328) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 67626206978131) (lf 122609103208522) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664395965) (lf 1044956066809086040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88520417976457) (lf 1008926176385433690) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648939) (lf 1008919572671741996) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 127552744914956) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 14698111123) (lf 810731499300421656) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 14362935382) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 120957688315946) (lf 16040943787) (lf 16040943787)) (lf 3162443))) (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512453668770955282) (lf 12616982588) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023639) (lf 7305757431078695960632) (lf 2023639) (lf 2023639))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 15033172008) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 14966161496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 83417800140907063963435012) (lf 9664004112) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738222026781) (lf 12080119860) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 990868890010189836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 85837127663780156267462668) (lf 102264782405656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 123158725066848) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 108863999754296) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 107761535877253) (lf 1008895936929988632) (lf 107761535877253) (lf 107761535877253)) (node (lf 129205167055019) (lf 109961632743452) (lf 129205167055019) (lf 129205167055019)) (node (lf 16376283332) (lf 15570108511) (lf 16376283332) (lf 16376283332)) (node (lf 8389615707) (lf 101160975990840) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 117661167280214) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606359) (lf 1080962874132037676) (lf 12416606359) (lf 12416606359)) (node (lf 16980386013) (lf 115457848393736) (lf 16980386013) (lf 16980386013)) (lf 8658034801)) (node (node (lf 1237127) (lf 109960826978320) (lf 1237127) (lf 1237127)) (node (lf 68723570810909) (lf 1008908577555349562) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 990893079265738772) (lf 16040927463) (lf 16040927463)) (lf 3408175)) (node (node (lf 270351) (lf 109961364307992) (lf 270351) (lf 270351)) (node (lf 1044945627757707400) (lf 131956025983066) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722695761) (lf 127555966140476) (lf 62129722695761) (lf 62129722695761)) (lf 3490145))) (node (node (node (lf 1122313) (lf 13423370280) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 13422133288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 1004413779524010034) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 990895279363031100) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542169) (lf 138546787123244) (lf 35737953542169) (lf 35737953542169)) (node (lf 70925010313297) (lf 74774039166984) (lf 70925010313297) (lf 70925010313297)) (lf 3293443)) (node (node (lf 101715631349897) (lf 8855401004873196158992) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806492703664705601592) (lf 138551887888448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040680) (lf 108862791794726) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729)) (node (node (lf 1826959) (lf 8855446045267516456984) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 8855446079352376918102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 13288439878) (lf 16443662547) (lf 16443662547)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 319523) (lf 85769960390684) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 122604942458892) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 14764834908) (lf 16980549861) (lf 16980549861))) (node (node (lf 900803498022609030) (lf 123156241842220) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550840499) (lf 138546787123240) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357895706) (lf 122610311200848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606779068)) (node (node (lf 720655664502898824) (lf 684626310882066448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393259) (lf 1080981565829988396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 801717704855011340) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 8043618171440365453450) (lf 927825091356885016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 1638520) (lf 15369543813) (lf 15369543813)) (node (lf 1126030764498567338) (lf 101167015591986) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342667))) (node (node (node (lf 1597587) (lf 107212584615960) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 9297996768450533867548) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309248211) (lf 13154115652) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 846777890921480248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1155085) (lf 1135009371618508858) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1008919572671741992) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 9126969352) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 10182836931262867980292) (lf 837748699420786704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 1008916279774150708) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 11945787412) (lf 7047258181) (lf 7047258181)) (lf 3424553)) (node (node (lf 121508719730843) (lf 927825091357048856) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 117661569302606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 12348751928) (lf 16175194343) (lf 16175194343)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 89620667007004) (lf 4764917767) (lf 4764917767)) (node (lf 1053944579064422562) (lf 119857237147676) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426915254355) (lf 16375513183) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255135803) (lf 1098979471933440056) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771370446980) (lf 123158725681248) (lf 85771370446980) (lf 85771370446980)) (node (lf 16577405079) (lf 12482723884) (lf 16577405079) (lf 16577405079)) (node (lf 1135030266232520860) (lf 9127690248) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 31337759301641) (lf 1134986279256588304) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021021) (lf 981894682412531770) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 5906235412) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 221199) (lf 119856968712216) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 15033368672) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323209296) (lf 111063828348996) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 119857706909736) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452267) (lf 123151745122344) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 1099000916571226162) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 1098986069003206724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892968591) (lf 16107724912) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119897) (lf 119860189937708) (lf 66524279119897) (lf 66524279119897)) (node (lf 106390194929471084095471648) (lf 76971182817292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211529)) (node (node (lf 101165338640520) (lf 900805697581842456) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 15033172032) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 120957419880486) (lf 132506789404873) (lf 132506789404873)) (lf 3178821)) (node (node (lf 2214830097) (lf 1134990677303558168) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139599) (lf 1135024762164019286) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846315731) (lf 127556905664586) (lf 16846315731) (lf 16846315731)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 1513262256791076880) (lf 127550328922132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135041812513980596) (lf 16375513196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5033271307) (lf 13087211564) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 119860189937704) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439131) (lf 122609640079442) (lf 121510733439131) (lf 121510733439131)) (lf 1056887)) (node (node (lf 5570453523) (lf 8264825971336519286800) (lf 5570453523) (lf 5570453523)) (node (lf 846779546229620890) (lf 131949449314348) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990887) (lf 8117396131735627300876) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 51129237069845) (lf 83570937135128) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736550504854511682) (lf 981902379933450326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792429613) (lf 111062620389426) (lf 68726792429613) (lf 68726792429613)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 109961363611672) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008892084880932892) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 14966931530) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 9002857885863061717048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 24740957921293) (lf 123156241842240) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 123153356161064) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846489067610) (lf 93467615510536) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2023647)) (node (node (lf 1677910023) (lf 963849490866208784) (lf 1677910023) (lf 1677910023)) (node (lf 35738221977645) (lf 117659824472116) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 13288128532) (lf 16443580645) (lf 16443580645)) (lf 3260715)) (node (node (lf 121508719730829) (lf 83570937298968) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 13825409102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 134152767569976) (lf 16040943791) (lf 16040943791)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 138548935098396) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426915254295) (lf 1004418176765280294) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980598971) (lf 891816086218522684) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 138551888470140) (lf 5301739535) (lf 5301739535)) (node (lf 16577257623) (lf 1135009369000722476) (lf 16577257623) (lf 16577257623)) (node (lf 778327) (lf 7231952413996934955016) (lf 778327) (lf 778327)) (lf 17248952545)) (node (node (lf 48932092846101) (lf 117657408552976) (lf 48932092846101) (lf 48932092846101)) (node (lf 1135011022429913244) (lf 138550948364346) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15503777959) (lf 127550328864788) (lf 15503777959) (lf 15503777959)) (lf 3391797)) (node (node (lf 1319063) (lf 138548666662936) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 16912449656) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 127556503011396) (lf 140753663541480) (lf 140753663541480)) (lf 3211625))) (node (node (node (lf 9740061028098951421958) (lf 107214061027372) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071952929991475342) (lf 11677319208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526426882073) (lf 1004413780866187334) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658288700) (lf 7248478288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44531361882121) (lf 16913031292) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279021593) (lf 138551887888428) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 97865930522636) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178765)) (node (node (lf 3959660571) (lf 8264843990133075312664) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 113257751363648) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 97867943788586) (lf 128108541542600) (lf 128108541542600)) (lf 3293509)) (node (node (lf 4362346521) (lf 10469310492) (lf 4362346521) (lf 4362346521)) (node (lf 100948774286038799349235726) (lf 122609640030271) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 720976) (lf 2007157) (lf 2007157)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 109964250185744) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 98966515908636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 50033618214931) (lf 14966669354) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 846767996659007526) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 98966985769012) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 138551887888424) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 1099000918718709842) (lf 120410684874907) (lf 120410684874907)) (lf 1007711)) (node (node (lf 14161240211) (lf 85771570872336) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 119858445107246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 909804096448970764) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 51131384569869) (lf 98966247473176) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 1008926176720978010) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590572) (lf 11946262578) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 927851484870721564) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16443482309) (lf 14966997074) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955257345633878072) (lf 891813887195267128) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9887652997285959254020) (lf 1638563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134152768102578) (lf 98960341893164) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890977949) (lf 107761266884616) (lf 123709890977949) (lf 123709890977949)) (lf 8658067577)) (node (node (lf 1253527) (lf 1134986279256424464) (lf 1253527) (lf 1253527)) (node (lf 68723839311917) (lf 138550545711156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 15570108436) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 990895282651873420) (lf 963880281621315608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595131529) (lf 131955757547606) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855513644349823500462) (lf 12617121852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 102265520603176) (lf 11208417415) (lf 11208417415)) (node (lf 1351112876580225036) (lf 95660598984744) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511432038939215151126) (lf 1004418177033715754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 990895278289256508) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 135252279607446) (lf 117653516058668) (lf 135252279607446) (lf 135252279607446)) (node (lf 1827031) (lf 7748524298456525225992) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 84628054252196339615170568) (lf 9664659472) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 532543) (lf 113263120072768) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 97867675353126) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 1269903) (lf 8855401009271242670104) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 963883578008715342) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 13288210502) (lf 8255332435) (lf 8255332435)) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 13423108140) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107552912) (lf 109963645501480) (lf 16107552912) (lf 16107552912)) (node (lf 1549304248486510616) (lf 1044943972181205062) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139105067049149) (lf 1098999263142838352) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10035389081661512728584) (lf 1008923975214694486) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064487979) (lf 15033172012) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 108861046964236) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 10537361547) (lf 109961363652632) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 123153356161088) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 108863060230186) (lf 7315742795) (lf 7315742795)) (lf 3227975)) (node (node (lf 6510092321) (lf 810733698323677212) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306044981) (lf 16375513168) (lf 66528306044981) (lf 66528306044981)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 963856087935975452) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998018190) (lf 1004400582834143244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 884824) (lf 16980549875) (lf 16980549875))) (node (node (lf 684626317392527492) (lf 113262784528428) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11289920812058490978322) (lf 113254932676648) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 67626072694811) (lf 1099000918181838922) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975708) (lf 120953527566424) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731940489) (lf 123156242038880) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648923) (lf 113257751363628) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 9396125708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 12550627467) (lf 83567179038744) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 14631370842) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 127554758180906) (lf 16846250187) (lf 16846250187)) (lf 3195211))) (node (node (node (lf 1335435) (lf 89620398538776) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 8264979100320919928860) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 12617244732) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393833) (lf 7453331383668640809016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624369291) (lf 109964250529850) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 16107044904) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 134155384815704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 10182728842672787832836) (lf 963849490866176016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311931) (lf 1135006070465888308) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1044912086343942156) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 85837127663781805736230924) (lf 837753101628162072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 1135030264822464608) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 111063023042616) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 1105927) (lf 89620399194136) (lf 1105927) (lf 1105927)) (node (lf 129204361715851) (lf 1135017067730141212) (lf 129204361715851) (lf 129204361715851)) (node (lf 16376365252) (lf 15571083368) (lf 16376365252) (lf 16376365252)) (node (lf 8389615675) (lf 990893079265935416) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 117661167542358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16577405107) (lf 1135006070465789996) (lf 16577405107) (lf 16577405107)) (node (lf 15101304989) (lf 9127526408) (lf 15101304989) (lf 15101304989)) (lf 8658034785)) (node (node (lf 14429642887) (lf 9664200720) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 102262634971194) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 101162317971476) (lf 16577798375) (lf 16577798375)) (lf 3457327)) (node (node (lf 516129) (lf 1135017067461705752) (lf 516129) (lf 516129)) (node (lf 127556839325832) (lf 14630715482) (lf 127556839325832) (lf 127556839325832)) (node (lf 13577380161132323242088) (lf 12617351228) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 1335336) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594819598) (lf 360488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951430) (lf 122607492530226) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926889558125) (lf 1044938474891575356) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892706443) (lf 15033172035) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 1638444) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555735073) (lf 9003001974662858768392) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 828750302635278472) (lf 702645107438092312) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241696) (lf 13825065024) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 111061815083046) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)) (node (node (lf 999887088542466190) (lf 1008889887468552216) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 134153707094086) (lf 16443662515) (lf 16443662515)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 352291) (lf 1134992876326191132) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 1099000914021089292) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461493) (lf 134155183489116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 900803498022609028) (lf 123158389325868) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148170899) (lf 1638440) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 14966161488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548161054572732)) (node (node (lf 1204243) (lf 684626311150501904) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 117655797940268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 6936804511016068513804) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 1286173) (lf 963853888912719896) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 16913072252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 103366038880306) (lf 68727060930667) (lf 68727060930667)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 878300893584719896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064743462) (lf 109961632284700) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14698569875) (lf 14966882372) (lf 14698569875) (lf 14698569875)) (node (lf 66528305946681) (lf 8117414170323392626744) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944059559947) (lf 13423370304) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299797) (lf 113257751363624) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 74772159561736) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 10182836931263069331460) (lf 79169132527632) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064438813) (lf 1080973873812209716) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 12348489748) (lf 7852630117) (lf 7852630117)) (lf 3457321)) (node (node (lf 103914654638221) (lf 963853888912883736) (lf 103914654638221) (lf 103914654638221)) (node (lf 7896134315035445444742) (lf 119860592590926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 120958627840056) (lf 16175194319) (lf 16175194319)) (lf 3293529))) (node (node (node (lf 4765048839) (lf 89620667170844) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 123155772080156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106587159) (lf 16376389748) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 101162318233656) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571798148) (lf 131954818703472) (lf 85771571798148) (lf 85771571798148)) (node (lf 12013854871) (lf 1008908577555300396) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 134149546344456) (lf 1826911) (lf 1826911)) (lf 8657838145)) (node (node (lf 48929945346057) (lf 13422952464) (lf 48929945346057) (lf 48929945346057)) (node (lf 139100905971869) (lf 1008916280176803898) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911015) (lf 120952453726228) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 188431) (lf 123155503644696) (lf 188431) (lf 188431)) (node (lf 12175328519692063694914) (lf 138553498501216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132188991568) (lf 13153992772) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3309923))) (node (node (node (lf 9739988966106397196292) (lf 123156241842216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419407) (lf 8053424168) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 1004413779926663224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 108857557385286) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7600842263877932630150) (lf 1335416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953443865) (lf 123158724870188) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471083827036192) (lf 76971719688204) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3227913)) (node (node (lf 828750302635278472) (lf 85772107743256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 581699) (lf 16107044928) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 127554489745446) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 4362346525) (lf 85764860084252) (lf 4362346525) (lf 4362346525)) (node (lf 61028331806791) (lf 1080987063925211232) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315699) (lf 13556875338) (lf 16846315699) (lf 16846315699)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 783712105122873372) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 14966636582) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023543) (lf 828753596807315494) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 138549404860460) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 123158724870184) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139083) (lf 1004423677276291154) (lf 138003542139083) (lf 138003542139083)) (lf 1056879)) (node (node (lf 12013723795) (lf 684626316250775568) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 138546787581996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892547) (lf 846753701128798220) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 33537050976269) (lf 1134990677302935576) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 1008923977697722454) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 11946033202) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260753))) (node (node (node (lf 4630585349) (lf 109964250251288) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 85769960554524) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832787653) (lf 778320) (lf 14832787653) (lf 14832787653)) (node (lf 113643749955258445950812216) (lf 882806687940509752) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 80999653353768227677749252) (lf 10939727936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702859460787) (lf 1135030259721961512) (lf 134702859460787) (lf 134702859460787)) (node (lf 1567320846489067548) (lf 97865662087176) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 1958111)) (node (node (lf 5838675991) (lf 981863889644126224) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 119858847760436) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 13556596756) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 846764701413228684) (lf 1134990677303099416) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 138552290541646) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911055) (lf 107764756545596) (lf 16040911055) (lf 16040911055)) (lf 3539291))) (node (node (node (lf 13355786375) (lf 1134996726765027356) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 9298167905236374257692) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834326425623) (lf 122606687289382) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 909830484728037436) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 13825761358) (lf 5301723147) (lf 5301723147)) (node (lf 101167016493206) (lf 13422297132) (lf 101167016493206) (lf 101167016493206)) (node (lf 778319) (lf 828737105475076104) (lf 778319) (lf 778319)) (lf 141304157569248)) (node (node (lf 48932092846089) (lf 119856431841296) (lf 48932092846089) (lf 48932092846089)) (node (lf 138551150198940) (lf 981886981401952314) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 7248478228) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1319055) (lf 7896134288639582126104) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 8043744299713359953998) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 13154222148) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 9740061028098951421956) (lf 98966985670700) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174669969) (lf 1008901980485435432) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769369) (lf 122608834707526) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 134148203937872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035172900632860393480) (lf 963883583041880142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416622745) (lf 13825065004) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564941984) (lf 101164465455116) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301)) (node (node (lf 6107144219) (lf 702645112806801432) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1008923970718318656) (lf 1630403) (lf 1630403)) (node (lf 131957033582792) (lf 101166478721066) (lf 131957033582792) (lf 131957033582792)) (lf 3342661)) (node (node (lf 6509830169) (lf 1008892084880736284) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 14965997631) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867123) (lf 14764703824) (lf 68727597867123) (lf 68727597867123)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9297969746852769595420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512453668972421186) (lf 11946156082) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023667) (lf 91265371340838) (lf 2023667) (lf 2023667))) (node (node (lf 13624254603) (lf 109964250480692) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 13825065000) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 120952655151192) (lf 138003407790235) (lf 138003407790235)) (lf 974959)) (node (node (lf 14161436819) (lf 8264843985735028801552) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 837768491032854580) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 990868890010124300) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 85835946946058649289785356) (lf 8855247886883911794712) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 119860190183514) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358828) (lf 134152364916786) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 963880281889751068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134155184259268) (lf 1826904) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056315) (lf 8117459206319666413624) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997286160605188) (lf 1638595) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134153036538034) (lf 12080021548) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980353243) (lf 108860778528776) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 14429659287) (lf 98965710602256) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 8855401024664405458996) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 884756) (lf 7047274567) (lf 7047274567)) (lf 3457325)) (node (node (lf 990895282853224588) (lf 981894680130830360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127556839325892) (lf 14362280022) (lf 127556839325892) (lf 127556839325892)) (node (lf 1974385) (lf 115461338054716) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 10939269160) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 98959536521256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215052822) (lf 122606955724842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 1044938474623008828) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 14631067738) (lf 9731956871) (lf 9731956871)) (node (lf 135251876954262) (lf 123151745286188) (lf 135251876954262) (lf 135251876954262)) (node (lf 1827023) (lf 74772696924168) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 138548129792016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 123158724870208) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 101166210285606) (lf 66527500738601) (lf 66527500738601)) (lf 3375425)) (node (node (lf 1826971) (lf 9298122867041077215256) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 8265123242996786741326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 13288276038) (lf 7718199347) (lf 7718199347)) (lf 3260781))) (node (node (node (lf 84122371432581) (lf 13423370284) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 1008908577555300392) (lf 16107552912) (lf 16107552912)) (node (lf 1549304248956297240) (lf 1099000917913403462) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141304224719069) (lf 127550597431376) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10035389081661512712200) (lf 1008923977362178134) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 94902964506261946789871642) (lf 16107044908) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 111060070252556) (lf 942181) (lf 942181)) (lf 3440913)) (node (node (lf 12550643867) (lf 10200875032) (lf 12550643867) (lf 12550643867)) (node (lf 178127595151426) (lf 1135030259721961536) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742763) (lf 111062083518506) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 10805813401) (lf 837755296490553372) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717199) (lf 122604674023432) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681396) (lf 14093582418) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p34050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92a127c215049d093610a824c871f0dd41c744a189b612821f2c37907c90f7e1bc83de87bb0de41ee440389be100a200c4df0801101e26f840684a30854128443586f610d21d9c377076511be26e846e88db1374236446b89ba11aa14ec2170539094e10a8252876b0ddc1da43b186ee0ec21d6c37707590ebe1bb83ae87c30de41f043e386f20f8a233c4dd08cd11a626e84688953136c25444a589b61292251c4db0945129e26d84a69d270de474944f389b213ca278c4d909e113de26c84f69f230ddc7c84f53842a3d4a764c4dd1d913ec629a86149f5f04441438f2b02593eb60ad8fab8f821c463fd87109f5304f40b442258aaa08927d3c03d070d3e9679b83869f47044c1c24fa18a6a15c47cfc5150c291cb63fd872c8f531f1c3d44eb59d6a0a1a7cec17f036d3e6e30083870eea1fca7ccc11107093e5e13580a1049d3e5638587f29f27015403083c49f2301842aa83b481d303a4072802e9f1f145c0118f0c9f1b134436784ea89eb131427a4f8b827e3dba7c4c18901ba079a38cc76b0e313dae0fe8f6a9f0f195418b4f85848a0c5a277c4d109dd3e0e2a585749f0316b42d585249eff04f416b486182f600ba419c7c10ff31fec3fc4829906620a4179886090670bd417888329efb152c2b84f7b84d209327bcc977134e0cbc4ca4f778a4a15c43278ef29eeb09c42e8827a9ee71d2c3b64f718d4e1ab4343438586da00f40958f3707092b4e1bd8375088928ae5698a3714560c8c5064f6f89ba18841d1846c92a3271403689509edb1b4477985530a4922e643888b905de21227b5c4d10d9e13ac77e8e9a9ec30de42c5852495a73d84571832515a53da610384f48e731d7439c4f678036008c0434f65803e021a7b1c6a90d19154e2a9854f0d710a1e108828682cf07fc0b34f61865e0cec5a34f5f8caa0c62779c6d11de53d762b38f5b80e61f5e3eb86f18f761bc27acc20502dd3d5e16e813d028a022a7aac65506353d4e2c580a904a13d4635e85fb0ce93d3e1068049043d3d362dc85b50a493d2e225847c89f31b5427c4f49929e28ec05a8ae69e8f26e45c2847517193d1623a847317493d0e39886f49e832f145e984ad17953cfe09f846a870700ec1c14f3d83a6076c0b44241841e025c12047758f761dd2385c7bb0e153cee2e985d10d713ce617a86009e6f1ddc386c75d0e193cd6285850d0cc1101626c80e308090da6360835d03fa0cf41b44f338d860d9a798c4d10d9610442764f2f86da0e0e29883829e5b176c088812b050e3cae3a587069e530ddc26f84dd07693c9e0a9812a9e4b025c11f474b90061d2a791cafd0b262f3a790c0e3021939b66d182271ac539ae6eb852f1bb105c60b88e6b0a663a0a0b8c52f0a6239b20b6c16d03aa05c278fc11f08693c7601b838300de3c6e376876e9df70d7477d4f19806e0e0a78bc37700b603b41da42258426018413882249e2b027c1ef4f13830205f41ef4f1189ba051c017817b03cd254e208840b12a53c3e3af8743901e1d0a38ac7bf10121c52327c6510c9e1492067c4af15f5032e0658015019d3c3610982249e17027c1f04f098b0e0f841ee80270cae1492783c5350ae13c160e680fa9d53137c0768ea89e07027c1f14f018cae10b42524eff89a207f477d84ed1dfb1d9c3e2c7c70f893bee0fe836a9df308140b44ef78c9a05e41804ef58cba3bce2d586b89de3136426384f4837f136c32f86b8837b06f40e981be9ddf0a9c088812c9ddb150c027839a9dd7029428c85170a26094c0c1802e8ddb20143764ee984c603c413e4ee78caa1ae2772c1b501991e9636886868e1f1e94407870e8b3b19ac2ce4ee3806603d405d437f86da0dfa770c57d0b313b7e01f810701910e1e1b683869dbb15fc12c85989db707fc0b54ed98616079a76bc3830b3a3b563b887dd8fea1f72082c1af020a0312769c66d0c051b8e37187f10c053b46312814905b51e163c288030ed93b3e299803d070d3b362f7865f05393b2e089812c9d9318940a4846a9d8f07c40e884eb0e36203c3de47098fca1c2238ec1d10f66202438e4ec58f0a200c37a4ec380860e3a05fc199017d3b0609b861b02be18ec75fc7130f8e1ffa75dc6530949023e04e80c4811b023c009808c8b3f136427c459b86f23aea27ec59f09fa166a75ec57d0b393aee2c580a907c13ade32e8316800f001c0028eb69d730274134824e9d6b1d2c40187ee8e4b3ad43924ea98b7610126c2c2571b091a466bf82571b751a3e34786a50d21002602f802e800700240018ea89d6f176c1434eaf89be1012394c2571d5d1ba637487288f031eec3c0477990061e1236dc6db0ef13ad640187d29d6715fc2be8d7e8e63200c3984eb18ef61e1a757c007000615fc11f4ead827e079a3d0c6e30f413aae00480010fab14fc1cc46dd8dba1f523a7c6e30e9d1dee36e877a9d5315f41e846e78dce1cda3c5c5350a6e3762373c6e70f153a9e40187248e9b1d34399c7f50e653a962a085669d471f0c380c7e90e013a8610080c30371051e0a18147005d3a7e0a28141005d04ee09d8139005d3a76329818109493a6e1ae83689d3302d407b4e9793a62f342398bbe9d2b04f40b74e9382fa06041f14e91971210444a74e8f8d56016402e81e687030db41c04e8d9d1a3a3c0198ce89d1f32b4746c035007232aa745c1fd06cd) (ReplayFast.packedGroup 6 0x15dc28485789e0b07b438187171e09414682880faa14b00fc06250a3884e11aa850c0490439427e2178440a13b1624128509b8c8a19da84cc4b314a5425e0a082d6a12b05ec0dc5093829211b2848c13f08d9423e21386ad09491c1605a8704a11b06140f3508b8d4a1aa4844c4a7210f0774757480b9016068a3adc7170eb51efe2c984110f7d42160ee84a6a107109c764508180760e1c05d907f8dfa1dda83ec0110e6d40ce36e876e90c3137c20381e707422182101c20320654096812836aa0f73dec04350798e221d8c1b550778b163aba83ac20909f141ce20d8444a0e31b54278506f8eba05dc32281d1089e122a836c209207d41ae10484f2a0d30e8420350678da21a32832c39d077d3bc610186d51de1418e7f28efaa0c33a6c0d187170ecd417e06a80fa9a9306646a4505d82f606da82dc221052e00ba82cc17f03753c460618f10a0af1d3c370505582f605f4017505383ce0b3c13a50518e021c7a7aac17f1ea9413e35386ad0d19413637e87e2a097187435c50498cb20c642f5c5eb0d71411e2d48264a08b1d9c3e284eea087197418d5041884e1294356846aa07f1b4c27a503d81a6169c382503b82ea0c940d15001867e400281cc6b304e940de36084eca0430cfc810503582ea191c18150338daa13da756c4dd1d5940c6361902f9d3640b633b902b8fe21d827f0c6d31fc13f6e0fe8fdaa05313bc7d5815e9d473a8c277502786ce4096389815ea0473a7c16e502183de12cc80e501f8cbe12a280ec4111fb5406e09e82daa0333a6c7f280fa90171c64405501582f219341814ea183fe02147509014a02f181c3435015827605a2809c1d703c205a2808c13d05b9403e2a5900d80aa3c32782cf050345402e0e083029f871b547e150098b621752803c54b1e1940167f28e9aa00704dc0af50018d863a6a7ffc181094d3ff62aa83b29ff7080c2794ff983ba04327fbc17709621236322848c9feb12ac2794ff38406131c2794ff183fe06e23dfc6bf0f7e3cc27f7c18b0cbe129a7f6c39d0805173e1ce84070d6611b22e4c5cf0d2e17227f4c1ef1fd51efe3df87c30fe21f9c7f44feb8d9a3a6a7f4c6770d36172a7f3c2090b3d3f9638187669fc7137421384c29fc313247e04fdf9d36098439f87649fbb1b3c74d4fdb8d9e3f5474d4fd9810a3f5e09e8ef89fab3bf42764fd38e0203f27e8c5350ae93f3e3f385cc9f7b1b3c7de4fcd813e03327e5c653094d3f263b487ec9f8f1b643b64fc5841213da7e1c20909e93f0610184f68e271c4c3b34fbf9ef602227dec2ef0f693eee2d285cc9f7313b43f5c7c50fd53ede2d482669f6b1914245416f83c205ba7d9cea301f93e6e103859e9f1304f40b547218eea1c827bdc05100a6079a7b6c0110e413cce0e887d08e0b03ec2e587050fd93cb62d784069e4f00fc792c0c51e3b00740434f198a663e6a784c1ff02d13bfe0ff8fa89de716bc2ea4eef873a11b276bc0d501f93b1e25984ea9d83047c2f8829c9d73084c7b64e9989a23b1a745c36d1dad22e61088f2c90530db478e481788ea3b0240ac0351e4d02fe01c80be8b3b14bc2ce481386ba3bfa408c1ed1d3113d626c84f4901f136c7c448098ca23bca403c829117120161098f7a90070d7479947fb86da3c623fac5811e491f561b787d4820b00fc08247e986f23c223e3c03d1ddd1eee10a8eb886d70d741b5426586c2099211ec20f047908fe107823e89db1344276439586de0e521cdc36f07350876106821c8437083410d421f841a087a133c36104cd0f461b883d085170844145428984220a22142c21105091ed61ae8e8a86cf0d741b3436586ba0d921b1c35d06c51dae01e838088470dcc211439786de0e5a1ccc36f0731107e1b9841e88430dcc210448989a61222246c4d309191c6e3b5871a8ed31dac3b447498ed61d22382c76b0e0907463e381d08e2f1f1c38b478f8f8e1e3a3aec7c70f691c0e3e387028e271f1c38946fd8eba1bf2379c75d0de51d4e3ae875280231eec00847af8f761eba3ccc7bb0f311bee3dd86fa8fcf1fa43f347478fd21d1a39fc7e90e7d1cbe3f4872e8f4f1fec3d347f19012201a3d9c8090f651d6640487588eab20243aa473d90121cf23e6c80f0f991b9640786e48eaf203c3ab47e58fca1fc23dcc7e50f711eb63f287ac8f2b1fd43ca47898fea1e2237bc7f50ded1e4e40287928f97200c3e546d990061b623cec8030f391a8e40986a2901b205c35147d1902a1a8a3e7c8110d451f3640686a28a0f1f3428347cb8f96141a391c7d10a0d1c863e7850683a31c840e8471f8e3e074238dc72303a11b9638d81d080231b9400846e18dc2004236fc6df00211b6636c801085ff0d7c17f430186be0c02181c35f0605123e269848e8917134c245445989aa116222ec4d508b9116e26a845a88bf135422f43f589ae0fd21fcc4d707f10fde26b83f687a70dc41e943cf86e20f3a212c373084913ae26884ea9f2f08547cb4f8d83fa3e3275dc4db1d7513e626c84f89ed313647b44f638d5e3d8a79fc4dd1e7d3d8610a8f609e6307ec7984efb8d9e3bea120c58104813c4e1bc8f129e2b0de478a4f1f8be23c7a781c3791e053b3e1b68ece9e17080c7784ecd842e3b3277bc35f1ded3c061bc8f0a9ddb0dbc7764ec386ea3b0a74ec4db1e01130e2618e9c8813137c204424b842a)) (q (ReplayFast.packedGroup 6 0x74437287d10f7a0fbc2764eb58222176c75a9110a3bf137426f91dea1eb044c87a51878e9608443e582890af6461a901c03f020e0222900c435088947fe02091d0a3fb1dc43ee8596a3c3137426f91e0a3f7027412751f9820e021a8fbc4db09be3c528fac6db1dd9448e1078529224547ce17291f182b647be3898366a3db04542ef91588c03176430051eb8eee1bf489251e987d2472a8f3d033070d41fe83f80bca3cb46c461851e38a5a0e1a8f0c5410a7e477e60b8f91186147760fe86cf06d63bf47c651db88e2158a8ecca53095e2f328ebca45095e2e928eac41d07261b62751c40d01aa07ec75180fca3a70e441e151d180aa022a8b0c48322c1473e0c7835a9ecb005c7b247cf8ff21f3a8e6cb9708162e628e5c04f0a860e628e4c5df0845411e2ec90471d952f7623b8bdc8f131e248b651c783ee471636384eb238720cc31d51c1979e132c52751bf8bb60a9c08882869f5b04dc0fb84730d823eb427551bd85ea205a8ddc0571e5146e6298837ea36f1db41bf51b189ba137c8d846e38dc61dca8dac4e307d22ec28d9cb39143a12bc59b51b180ae0ee41d751af89ba136c26f83df07ba00948d6c51b086945a68b48776a357136c26f91a98152162c1f251a78bce0a727cfc5091f3d43368668ba48d2f102c4e840d987ee1a5c27640d781ae036436c502ba05619ca8d2c4dd09b63c7a8d1c30506a1468625789cca33f1844345519d8256411e7ca860293c71a3415c868693c30d3c0dd497392e6411c4f084b313c5411e25784b113d12f6e06d904692cb137426d8bb9095a2f024b1c6110d0d25862fa868683cb137426f896312c22f6c0f2840d12c9466e79b8126a153036c2d490a8a33313744aa84dd09be46642068baca333136426e8bbaa32f102c5d641e589ba07940ec810d010a2e628cac6cd0b4a07e42078fcf9f9e0daa8c9c7eb0b9925860f284dd03b2137c20584111722464c4b0496383ca136426e81d909be2f645f2840f172e258c8c9c0850219464636683649f9f3f3c3b24c0ba05619d2603cc0b180e3c7e1bd8f1ea31f015c1d7518d96062bf42568afaa317021414047758cbe062c18d40078a661fbc3f9874b0eea001c1c3502f8d86191481751418a6245027fec0611ff943161a58f5e92e725cc86289749dcf1b447734f2b8222176c153812b1e560a228c4d0330ac93fe60e98ff8a20f14ac883518785f6094210dc04f043546161348f0ca30715241d851818e121be28bfc51b04a145f61828f52a2f71acc2ea51798c5611e28bbc24f22eb144c78651738b160f8a8b8c095017545be2e28598a2db02542be83d0a2d714fc0258398884b109488a87d48e47150485046e98dd21c8a8b4c70d0255459e3078688a2cb18942335163875a0ed402b83c8a0c307bc8305161822a177c212515fa2261f42039c15300e545761938abca2b71da440047df8fca1f7a8acc2890ea71d4c391515790021da41b551558d920daa8a9c33f15a945462418424a29f1ba43bb514d8c220d5a8a5c1510709452600b80250191451e2bf8598a28b00740645143802e00940635141870e3b542cc513f802e0094066513d80923c6a769c5d91da544ee03891398fae1592758c6db07313aae1f480031d623aaa89bc53f0ac944d675883d0a267044c0954f1b806e0e1c78d8070a2631b6c3b68386a25f1b8c3bf512d809601ca895c62d167544a628d8614a24f144c29e8f0107ce0e62892c0930175094e2c580a904a5448e2bf87ca823b3a5c5dd811d13954486009838ea23f16041e84e9788923a5c2388475139d447608882a72222446e7ca8814a22314ac1539110a2330e6c2818422a22f108c88ac7a10efd444e26b80db03a144462ed9106a21f0074063510d89223c0a885c0570765442604b858107a5441e3158600a20b0ccc5645103869e2802880c3bd101b01041c747498e92203287fc5db02220a1c3a8874b0e161fbc79ccf390255287e50d8a19064e287a87ec62b167543ee04e824aa1f314fc025839aa1ef177c08a8422a1eb0554095503588ea40d2879c339100543c6366901983f24062877c769101917ae2f785eaa1db191c33b50eb8a723b0a874c6d51f89439e303860d1e994396353846ca1c704fc0b450e19e360e02004c1e70232002286fc18b0cbe129286ec0dd01be00ba86dc17d02f6436603f8079005d435e40890d59fca0daa180c1750c8e0c02869c62305bd417e0fd840d20bd434625981a2a06b04dc30d845c8af305d4199857920692fb623b847317d9433e74f802f051e0b6a6a3ccd702a6351a866cba908162e4a791cf231795432e21c84a8a19327047a28b9699df066c0ce8cee8fff186c85e87ff0f8a1ea427781c308b9431e147901a9f7715847dd502983ee40a2862c4ad12f1430e0fb815ea18342fc5cd8477137942fe2388473138942f630d8636823b11dc74b4119823a04640f350bb885e133285cc42708cd42de4ea84b312dd42d636381f708ee40a2859c17f069206da858c17f03cd41a607585af20d142be0bf831aa15b1b2c2c98645095a19da83bc24f0b6641da855c5bb01da101a80ac323046e40527eec1fd046e0c8c32681791fba0c0c39dc7590ec109962d38323046e097c39d873f0e861d9413281c51fd542a678782649eab0d347aa50a783fa3f723adc17f1ebd15e63ad81a28aef) (ReplayFast.packedGroup 6 0xb7a959c33520893f563678fd50f69117e30d845ea5630d3c34552618096498489b4293857a0a4c1ab52af861e079a956c3892557184c29d52a9873a16f28f7c1f502460cdc8f7815ca54f046c0f352a58226108a75fc4770d8e057c75f8636a547052416e52a1869a1a3210dc54304354a7e0ea846ca4eb07542cf5167a4ea2c3a84dc11b2501202e0f7833f10051ece3d9876086b305dc405909a83830d6425341a7860a0af20d2c1a50382069a0e1c6af0d52459a0b0c4391d9105760b081c302b94a7694480610b76484a819d03306fd2fae5f789eb08e62faa94dc9b916b60bcc5c65299860a0d5a94bc1b506b54a56364902783ea409a939c09b24e54a4e76082dea523164c5b9528f8b262e3a946cbd108e22ef2945c18b06394a260308f0ca50f164c55547258e4a1592942c1f525070d9c8ad863aa4bf1abc354925e86b3062c0c08358a5030c1c14e527f8d7a17ec31b527d849e49ee00a801d011549e602a805305bd49de36381f708ee13ba887c013221d263e4c88471131d49d623b847516152c3e4ca8b1108e62c3a939c1a9018949c676a8f2e8f031c9c3c08eeca4df11d4801526d82c611b2822c1fd208949ae04d81a90199449657982f315ad3d0e11f8f43224949a601a8cbca4cf0c2c128419f82b6072c0cf5265836a032a931c4cb01953e367c68efd0f69411636790450f6949863eb8070a4bf1314343525d823210d28e1d1c309dd496e3908ecea4b30eec02b9182a4af20cc27752558bf60b9c71a4ad5a4aa0ce41908ad4a4ab2b241968ae4a4a70274064525196062b341938ad8a49f00fc064524d840206da925c057076149262ed8111051146268c48386951b2a341a389f0825b04b400780bc8c930444324524794e227bc19f8a62a48b00741275243814a093a8f6c37323d9452e296914aa1af07e486b50ff855a43fa3ffc4710ffd416e10b905aa483160c1f14e8b8a623a2a769c2af1da545be294916ea1a307c4868523f85ee3e2245cc2a71171472608d91c8908707c4421523d820e42927d3c52d1f4d3ad61538eb4a47700ec1c3511386c2444a80ec1fb203908fe12c823e9fd30cec7f4472384561c8a180c333060140060f790009f0b19747c2438386da0e0a3fac20f0fe91ed636787b4a473038c79644c389b6130a91bc217042a48d61a9923386b648c60bf831ca45f14b43fd522d80863f32915ca9f081a2a9211fc0930afe08fa914c533070d489e24883e2a127189484952258a8a151c35c51858a964612880c5372201488e29b8ec2a43f130490f5221897a080a90fc427243b0604252521b8d661abc2f98f80a433017c1d7521783b607540dc52158b060f92909c54d0761484602d81e687eb035420683f487f3036c2d483f8a41f34ec1518d98a3ab080406f81e6a393077c8dac5eb0539466626f80e303cd45460fa815aa17f084c1bb85550c9d210e25784ea908321044218524a11b07bc0fc81f51215414674b8bbb08ee272a5fac47117e924064808473120d40ee2d985249e8b1abc75748138d9e204a650c5930d7e172a64bc0d5081e16941fb4c8d814e12641f14c81813a0942630c6a90d5e1a1a5ffc205101e43645fec4db21192fde0f7903a97eb1b1c85e4bf38f921da477d4b9b87d22eca5cbc43719412ba664391ab18c119262ed828687df0a9c610404da3be0dbc0ec81df09b6137c026843b07de19246068c95182600e421e81b9194206644618ae9190a46ac1ef8c5f012232941078259017a293452491d50de92ba62418a4c8c93013421e8c4323be0fbc26c84dd03b2077c2558649089606e44618bbb137f137426d84af1771230e26e8a4a8c93013421d8c3c87df013421d91df09b2137c2ab91f7087a0fbc87588c30c92320c8da8c88937b12b44ea4649887610f487588c3182647dc26e84db089626fc32489bd190126fe0f184dd03b205a44df8bfd02a6272a4dfc4dd09b626f62418bb89187325c2258391078e3234324c10723310fbe026843d194247dc642843b192a120c8ef8c8b09b6137c1f48bae879b044c8a8404d809a304a1c9c44b21ed013661791df0722155c1e68c3f077e0e4c8d2804d022630f2026d1a50a5a00f41c387730f5a1ddc386876d009a477a06bc40b15d101363ce86db06de478426e84cf09b630e45f98c3d08963d2c1ca839b08f62e5446184230c52035c02684e30c920fba1c9d1df0722155c61f83bf079a305c1c98055185e14b401e83870ede1e4c3b987ad0eda1e7426c8c39184204444de8439106a310c00b84e3011211fc54b80f10ac210624decc3d0896472241ac4dd09b6115e2f28434879b30fc8ef839109b2155c1e683bf1e890f368ef839109b213742ab83cd077e2e5a1e6c4dd0aae11dc5cd8391077d0e4e1c98c3f02a62fea1c9c1d903c605a48ef83910aae0f14617852d007a0e1c3bb86f30e1a1db426c84dd09b6137c4de89bf1376270441a920f24220e4c08990bf19290e4e1c9836f099e049c06b86d903e205dc1e68bf517ee2ffc64a806f08ae1034057905097eb133c229844b17ea1c74244521183b2078c0b484d9138213744de8439217e3282907c4dd09b612ac2578441024e17940878434a41b179c30a520b84d20c1480692098a260932372c03f0dc9481e15c82f8a40b30841518c288dcb01548fc43ef824e3d2c318817703e2))) (q (q (ReplayFast.packedGroup 6 0x70c304c6091f012d3e3578b4e94b309ec2dd925f021202b435786a90c221a243439323063e48fc52c52b995362a5c2388a9294b312ac95c86b314b22d6a866cb89268a43329d7cda9275b330c1138d68a7570acc96353a98b663c0c9aa53a7a73e330a9c1d38317194e9654d8a9708ee25f29d1c27104f54e866c3822b1ab54e7e6fc822b1ad14e7668285c51a014e6e69d81511b594a9e10b92a69e3300f478c5399856a1a229cbc2bb0d0a0af29cac5311cd52d165a28a34a68f183c29d4a23944628bc56b832f168125d64ba9346a72726ac09b8b6893c71abc35489e2a7231d0c5ed4b45968a0cbc56f4a2394460cec1928aca9447280c1918a22a6471abc354834b26454e16580847713151d1e3a38bdaa69f07d4179938ca68f4d3c9a3536f864a0cec56653538d924dbc1b54ad18d523f9a514c32f1685282e5688a0b064628a25fbc019004e03325a7c6a9264529664ba8a590ece1f1438b8b4f0d9e3dac9c19352969f290c5fb8b4ea24b07f40fa884494b325d452c86c91d354056892898892db07d40f7896c969b0d8c3b3875f0e2e2d5c3ab86c9202a41845fb817716992d865af938516c14e3e1f488c0a64b1abc3599324a71b1b341b54b7796ee11d44d8538b88162e0a9c4c6cd0b954ae61a786af0d524ae29c2c40b16b9289e0fe86cf09de3bf48534a09a70a289c1918a088b8f1b342e3538782a6350a568c33b064a2b429c2c33b064a2b3a987cf87261e3d7a5f7c1d503c2043252cc97514b20b848628a2b214e3fac5f74a5986c60dac3668a58a02b29045118a13202a280a9c1c4771371116630d8458a7032bbc23b898894b3296419d8b14a6ff0ddc1ba83c092eb4d3c0fa81ef12e94df69be8327067e289a9becb59064a295a9bdc11f08894de632281770962122a5abc71714a62d5c0d15377a14613329a9c4ed25ef4d4c5e852a98a9a4aa231ec63d25ed495e363847124ae2fd29bac1db03c202ac09d5373897e1a1a9b8c40d16b94dbe8ad8638a4ff456c93f421d809e0872763c6bd08ee3b1a9b6c1d509ed0cb6195832d147112f625e8ffe93831b244e0536b8d2a4302994d32916e54da62fd86bd03f20b9c8798e4da2b642f248cc1f503d62462724ce490c56393273bce451cee18b4739536783fa13ba953d2a7005d470e363861b08e2470a9b2c1af041512ee25d8686a66b0a3499a8318a53f4a7c2cf536388222dba0cfc1eb0246067a97dc6b325f640ea6a6cec10881031e00c8027018d337e66f8d4d1c89405e35786a9202d4346359846725de434296ac6af0d664b524e0c6bd16fd26ee4dd89c0a5031adc35982df03ce4a04953c6b7022e4a9a9b0c6cd06cd4d7e94a8f8d10894d763648366a6b728d45a2833316fd4d662578b6a97d72fac52a832714492fae95d832516a927765f58be513ba27925f2c47708ea2f924eec47113b94d5e2a683b4a6ab038c201535388162ed2941c6c925054d4606f8062a27b14c489e52858d924a129a7c1fd03e207dc4b54d4d82a235329a6d09321814d2e2a683aca193037c0a280628b7b14242de47558eaa1d82860d0c121911a569778694a6930c8419b833914594d1e4d881eb14694cc62f39330a68b11c45c2534396de2db42058b668b7b142c2de4b5782ee05d45ab534189622f0a99fc60d18c14cf62988f1aa4ab0ce492a48af8b060f82428c8af10a20cdc44f533b813602640f3522ba456249299cc04301893b6635b932b25ae3b6299bc585049d49b6925926c975302940f34b99975211c45cc50c5851a431499ac1db05b510fe1bd8375087d4cce009801d01994cc62f88444a5631844958532f829217c416f532d83ba0c72264c4c921d143462148f808e2b12cc38a90d0a657161412647a98f521d9a994c4b116d54c9e2c98b3c9377102c4dd52f389824bca992c6090be54c8e3088688a64316d42dc86b306f617c47a6821305bd4c7e8b183bea63b0a44988531b8642298298cc78f0ecd4c5e2a28572a62b07ec20684eea6270b9459d52b98c224ae24ffc9ff13fa0c9455d53078d5e1adc3598f811d72085410b930693ff0cdc19089fea6230b6c16c81451e194c3e0c3824ea61b1abc3598299260f4c1c16f530b885211aa984c1db1d7547b610891ec9f573eac275530783b60c72982c17f06920a3418c525f8c22497a981c213042e0b62980c58523f54bfe35786a9069e1a2297ec5450ae14bee1ce92e4a07716dc81d52f98bea111297bd2ef0a494bd600d8029019947c617291f0868b0d1450052f3885a4872978c18b06ad47c60fa8123066e47c2977c37b06ee119a2f8c21706f617c4292482d905620b4292489591262254292488f911a223c29252ed83560332975c2af1c114ba61538d98a5cf19340bc848a8d2b051c236463d88523cfa31cc63d0d2a18e2972c42908cd4b8e2148ec8a5c3081c27c52df830206e296ec0ef03cd4b6e0f88918a5b304fc85152d78142093a96ac4a903b611ba969c137204d474e03291d2a5a34b4417982e713094b464c382ed15794b3e19f8a08a59b0c1412652cb8d8e13ba964c28d1da14b1e0a482dea457138491547158e2a13aa960cd3d2582384a962cdfd1a720a9c6cb4ab388e62aca961c05708054b061538d9aa57f074c25252bd84024662387c70f02bd4aee259833f1f194ae6265868aa56f0a3486252b583b6) (ReplayFast.packedGroup 6 0x3ddc0e18847010a4c3c03d880722c60eec84980810d664c0c86780250d521abc286860f24021a1a8b1c6b3268e458c9518ed11d9205242a7829126413dde97e8f770b624c728b1c6b326060efc9a3854d22c616ec98e903aa1df43bc5e8530f908e070c3548fe700f6021497a86b31b5a4a8c08e4901a7924c3c4808b70a61f0bc417a89aaa3d74d7c6d9488384f64f749ff91eb110622047a6526d8d8e13aa92fc5971dab3b541bf521b8b2e1e4c3ed51eba7ae36cc2e2939ca3b347ac1c351038d66201c98182d905223d32877cbcb08ee274274cd1d9178d240617789d2908f184442348b7802e007c045484783861abc3548689168a240445b86b320ea16bc42385ad24da16c498793e513c74d145c64901916e16c498789e30956211c0e1929d0b5e0b8403286b327d64eac83a813121823a62423c611116e41d44f184ab0b624c3c0e1807b010a4a742d782e100ca1abc35b86a90d661a241598b451e764fac9d5813126ae0efc74c83750b5a16ac35786b3255a10dc2f9921b10832104480884690832104422847511f9210623b847110813a661a5831f27b2497c8778adf22062b2455c8adb0d8e0d7c74c525f96223e3457150ef9f1a4a544c850cda6be371a45bd3b10c22070c45b921313c61abc35486b30d120c7c87793a32122497c25581c3020e4f7486653e5a7b22b9a9d1c8b703860104045805500a64faa877c27b0d5e1aa4344831f038622dc4f184ab0d6616e408393dd274649b47f390cda1de43349eb93e8a7471abc3548689038622dc9ee93a3020e16e42da89e309561acc7f3857727c94f5e9eb8dfaa7cb0c7c9a393fb21df4f649f293e8969f12540c648b7a76222da483c64d21dd22de30886b303862d3c1de93a30d523f9c04289e305c201943578689063e4eac9f5813104f60dd425592ad086e241c7a6811d116d4fc667d82591af52d3e35786a9169e151478386892746278c35992fd27564fac286814124012d3e9f88b4ea80b2bdc57e840b15fd4fc635993a3038601ec9d593f0a6bf4ff49af54038b060f729b7cad926de28129ced39d280309646c353ff91da23ac7a653fd84b6095c679535fa7b633e285ac5c51b8922de45b935f10624d0c85a88b4a7f74cbc86053f98c220afa997d32f1d914d169a28b88a7ef0064010808aa427015c90953f582c6079a558cab5156211d44c140078a66001a992c39d21252f8623a8be0920f0a4499248b7920e477445b53f1a6ae0efa0afc15f0e260d8a94ec0550a9d47d60ed84a4a18b12740c65015a3ea1db27acc03d1a71087e027821e800f001c3014b45820e070e0e18b4517de4fc47ac90750d6616c42d693f505ba1acc94e9093218a43049958dad202a4f669ec8e06a7eb2d140e185d10b5a16c41e3928917de4fc435982dca7cf4f9c6d953f183862fbc77c81c3168a4fc44f184ab05c241d42d68bef27d64a7484990c127e72d6c8ee8b88a7e3070c5a285d10b6216b45f783c725124faa9f7c2f113cd4fb69cc93c2a7d71abc35486b327c20b7c1598688a71307bc9c453cd84123c826b6cd6d19913ee69e6938c96ef2ddc5be45cb8d963ee42e54e9982ea036c74c4ab388ee2aca9c4d38927192a2e23b8a8aa7d32bbc7ed8ad6a7cf35dc12c8cf681af2bc406b8aeea7cb2d847b58aeea7334f4c9cc93a0a7c72b5c4098aeea7c30ad416f53df94c625ec1798a6ea7bb09b413d53cb9b664f746664b45968a4e8c9e553dd844e35c29e5c6b303864f2a987c6af0d524c3a9edc25904b635e29ccc259277d4c3e2c2932b06964e6498753d3a7a632aa9eccd8304b2340a9ebcd0104b236029eaca8510262a929e8d3d1154d4f4e12c8cb4a7a32a942058a9ea79f04dc22d4b4583864e8c3598b45169d4f0e9e18ccc968b2fbc15982de95332a4454b840b153128265048b44a79b3f242e353cb97de0b729e3ca8314ca0cec4f94feba7123faa4ddc9bb13854e2e9c58b8aa7133f249c4511f812e447a505ca0b15c13db60278f6ca77f34141158cf09adb382c1158d6ca5ff14cc1c24869954211cc4bf4609904e21a4239886e838718240e186af0d6e1acc08081091e764efc30886b700861abc354868924d6079c97f93330c124f1c1e353c992fe2aa41798a84a78f16bc0a49356a78b37b41158d66a78735c41158e10a78301240258d64a77f1abc35986b71e760f229dec2c1276f0b0c15f41c38d5e1aa49db81c327771a249dcc43d0d19070e0e192fd276e0dd41a7933317ee18241e3827b0b763d349719356a76f070c97e83c90c114ed69da8ccb196608a465c53b5a76a08b41138d6ea76b357c1158db0a76714c42968e108a9f153c78653b18b7609ea97ac54f04e23c320e1c6090712183c13d85bb2746070c97f860907824ccc9ab86b327564a8a900c4bf2401434600683849f1f37546b1822b19792d5e2ec8602969b32ec6e2822b1ac129662b093528c1329647c7834f17ee4bd45a6860f0c112d3635486af0d0e12ac52c82770d664ec47c7834f266616bc909834b063e02b45ad8b57097e10dc2338b8903fa3dac5a690c105c205b25abd3b114b216bc35786b30d6e3cec7c7834f266602b418f834b0d521a1c2558b5b24262fdc29d8b8903fa3dac8538767097e43449a28b569f1f22fc45e93229d731abc35b86b31f1e3ae29d8cfc314b14c8e35786a90d12)) (q (ReplayFast.packedGroup 6 0x3dbc5eb846709a642127b7cbd70d4e167c0ea846909a63dbc842c39d170d3dbe26b8f6ea03f502c2924bd797ae3a2e26984d5177131ce369941297af135c649812d18e62f5c745839d1edf134c5d74e8b9d1613cc27c84370ae20efa745c4d709a607540eb846d0d66407a5ebce8b0b3e1aa426b84d317ae3dbc1d181e1203f101c5d74bd78a2a144c26b84d309aa2f5c21a839f004a0f8c2004e8b89ae134c26a81d503ae3dbc5eb8c9f873e16dc2034c9389a62e1a639c4d109a62f0a624c40108061acc622c1e108dd310620084030d5e421261dc4a109461abc8434c338316407a616d2d50801195e32b865b0a492c262d78eae8f2f038c20343fb8d660fec237461d8a8e1874292441584d22d121e7c3cf1892171462684d709a21054649841f0f3e1e4c2094415989a2c243d5879d083e30ea1e7cc4d1892171426b84d10f2e313462483cf18e630b46268415189130b621b8c9e879f14ac1e74c1b81d600ba3cac7950ef9300e26b84d309aa13445f1839d17bd04b60968c1b1805309e0da922c8f0f1e4c3c3479788261e5c3d68b08983f015c1dc808a983714dc62485c50712135c2689436982301041dc931c980704b429b8c44961313542689178825b04b461644b5813e032220ac4d709a2171420987970f7212d21e7d44309ae13442e28412825b313429391b70f3a107c6248779079e5114285852709ae13446198c3b18223b3c01e84150eee1dcc3b7870d0dfa1ee43c98413096a3104248910d1806511c5848c27032e096c157812c96133b3c3bb870d007a2c2405a82590f8e306c8be8c1e96133a2c584857f1835511e2df87310a16164c5848c1b047e098c13e4b0989a61354054824f07ca2bb434f8b08a88b03c4293841589ae134420a9443a82e0dfa20fc5d909a6135420f544180aa461225ac4d309a212d2a1fc09f005d12d633584b488431354268815308f610843ce87aaa87b1eb43bf543b8132027c75743cf89ae134c2be83cea87301c4379879a8843134c26a8113084150de5c58b83171250d636a8ef2a867177c14354318afa0f4aa17c03300e13f560fe8fd4a85b253c5c4840d1705094e99582531d5d46f60f9806d237945ce0549172a8470184a11542b840e13caa14c34f0d1d509e3548406a84b006401380c8a84715541d854218c4211b2a0fc37b085603a284ec30d21395076289850b0ae917a62f685e90d71506e4dc894f00da2a3aa0cc419282f1e543b845e38bc6178435c4e4d83f21b24726836a9f6f07b41a380b503451c4e32a831c8e0b07e419e8e9a8bbb07b438245c383f20c8c74d44ef81b63eda212c6cf03fa0dac3b187f90c3618ec3b387c509de04dc38982f30c361b3c0fe84d106ba102c2e191dd06d61d8c3af87110f4e1f348a8845f206a1774242811300961092389c2f30e25501e177940681fb07e407e54158c3611d431d5413898a13c2a08c39d1dde503e0f084069d8b45c4762916ca81b07e403680fda1aa03f2a03c06d0e27430c3898efa88bf04dc23a845ea7ff1b2c9ff51578d8e0b9c8ab8bf48d3f0e7485545cd8d3e17329ffc1fb082213ba243c2f31df511762d4836109a61d8c3b3875f0f4e444c3e6848708b9218629b8574898716bc36885d501c64ffc91c84c310c216bc75784df0da215248858fd1280d502e01383e2a80f0804a0694070372502c343540da49a1a24a05c6511d25501e33e81ad0d7211940f353ff820e130e43080e30b5e3abc91c84df0402043426184df0b5e501a261c55128163a4c78181e727fe130aa05c6d10a1615d42ea486181c648e41bb85af1d5e137c36884c904020e741cf85d50ade0eec08680c10186501ca05851f1d3e2182a05ce931e06079c26185e900120b3409e8841281324046d654078da2202435c86531e054ffe231805f076501de03b800100e947be17291eea7f72b5c1788af2a7d7154435c53e99e7a06e29f2c21304e94f760fc8feaa07340e416f53c98ac238c222bc44708ae110202dc05b075d4ec60fc8e9aa6334c6474d474989ae0d842d4874904cd4e8e86a80faa73b07e49a9500583f2401407b537da2ba1002598d37d16460cf4598537d866a0d0c5b2487f86f6110243ec87d10fe00ba9adc08900a2015c2035347881e43c29a2c2571b894c861288274a2bb0ecc02d8eae95772aec8ae8ac6a63b015c0444a5985e22962987c4cb0d1d4c2e35786a50ba94bce2b6856f0c9d4a4e0a490931d922d1494952e58c221a3a854c13d05f104be85490a6809b01346234129825e001409452a3a6fa4d6a944c20521b606da900c13f02d5459e01a83869da714bc76949c18d8e270248cc1f31231458e30e930aa2b3187497244f5840e13d2881c037245141be32b92f29eef18949514b458aaa4a223adc34d0eb500261bb80089107134c8374545842245620e1c5450d5e1adc35981c31e7615da423c2051f11070e0e1888300f201fc42385450d664bd47ab4883908e15140e186b31106010404580551ead220e3548fe7038615149fb8b45108e1acc5879213120236b486092ef08ce10a49a38f8111052c3e2dd85af04f5263e70282291ad515160e18545077a0dd4423807b010a1acc987930325ea0b64148898f255a3e024c7c27b255a440a403c11d1b59183e5879167131d15163598847038602149879303100e01ec35b91630a8a) (q (ReplayFast.packedGroup 6 0x517e2dd837706f203b42044e0d83b607540dd4d859b863614706545b8b5e100275dc1ff03753a2639d8ef69c43469c760811b1d7535666ac8e21054e3a2292ad45b1549069e0d382c09b3f495452f4d2d83fe42c2152cd9f1a820a946964d9f85460abc6cf5417a82e105aa2ed45705b9516e4fa92bb1555516614682f8a8af1544312910aa8ab029c1f254538b5e484a96ed33b25b951463d3845e87470e8c997c625265d513e2068df4a55f0b3c957544d8d4a17caa25c97b14da298c4f78a6f14e211dc95d51c99d5247229c2d38515f944a62859128a8934b1c08f8ec8a88f0284051858c87b3039c1ec53b3a766375c2948dd4a88b039405381e6956310ac222486990d22ac2a21caa512fe11dc554543f8b120c62a1bc491099950ce26684910889504e1bb83a325c61492a08cb6d08e22da2a07c0e301ba0f82a05c5db05114ffe296854123114f966d8862b1b690f661ec8eae8e1f11d409b870f08bd4d262d79356a68f038c58452fb83e212bc27640d9881a035406c52cb83f64b2a7d2cfa502514b1e31292c6a5ab0e743cb52278cba0c728e4cec91f21159e3eb8566892f161c24b83e2a36f02a42c5824e82b3035426b87630ece1c4438181d102b2064407b519383c2075c0418168a3033f9407c435989620d62129c24b01ce094a50fc43d03750cb650f9349065a28828bcc5150a1a15d2825c4dd209545d62078feaa2b7111c9138444a1730be4768508f84de3c32232c4650769422e04f8ad10809071610081ba81ff09a48ba87ba81f303e40e280fe8b9b1b143b187650ff21f9c2e6863aa10f273c34bc697139141e60ed8318a0cb1b0c0bb84b120c140ae06a93469edf187c16e82df05220be25d4c24b01422ea2325c2f11df5122624584890c960f427b6c5a70d964ffc2089192907f20fc41d802e846315841184efd9dfa4c4c4e94efd85ce0bcc4ce415d82ba07d483c4e8b822a50ca651c6b3253a0b725aacb5516062b361938acc96ab0cf41918b549933144c28585709927145c287857098fb14642888570989b08549f24c49a1262d147bb4c458daa16c435c4c41851e0b5a61dc5370a920edc2ba4c2da0aa06da601d3f11bad02f601c8197017930062a08564922b07d40fc891497bf04f435c8bdf20212f8e09e86251eee1ae45efc2df05ee0c4c8e44bd7841e024c36c48fb816a20a2350d18102551a761068f6c8d33137426f83b70311134e0a5882889374ffc77e938c884316e435c41c9856e3b420c4c549075904b609684d709a62ebc26a84d7025a07240c484271759062621081d30972129435284f0830b06240c2446f807e50fa1ffc13f1e110f3e21384a2839304b426b84d1176104b609683cf039223f45ef41c989aa13445dd812d87fe0f3c36986d509aa126c3508bbd16d22f0425c812d0bea1a740e4869909aa50ac7fd89cb14960bcc19f846f20564d72350c49b09aa2efa24dc3ff18020f3a1ffc3ff1d1511be09685f50d42072434c85c517ad0ffe1e784d311fa2e1a1fdcc45080d0f3e0968c41189a0fec2f285e1079e31241ce908717c611aa1fdcc4d188204b426883ff0a7214d48328b88879f0fec1e78c4d18821244237890487ff31341fd849b1882133c26883ff084e24141ce88ca89370dec1bc837718590ffe81d88fb1806195c29283d51d5e126c35c43fb879e3134620812d09a6134421c83fb12090f3e2698c4109a20f3c5e143fb873a2e721e7cc4d079e109c61d43cf989a31041fd81dd07fe423c1e743fb989a31041fd86af08de101a1fdcc4d1882134421384a503b60fec203839d1711316632b852507aa129a626cc4109a213545dd4c4189e2310425c8e8a988313c42cf81d503ae173c25c8c929837062c32f8318982b14d42ea4bd786d6240e8ad863489371ab42308bd6879f078426786b9079e11be1ce8bde879f11bc24d8400872b16dc1d38406825b240c1ca83cf025a0e544818c018d4e12e485181d509e523f635486a7282123ee28a8519074e300a21fc209084312e4279412d89ae13545d68421072a240c09684d5097210fc27884f32116074c0eb83d51d3a101c46d8525073e2e12210c39512061aa41e7c4b909e10e561e7839508890f3e1ca88fb120604b426a84d106f60f3c21388fd085a40ec200841f8922111a1e7c8fb17be1354268839d17750e5647d8bdf120604b426a84d106ea0e541e7839d074223f4217842d071600bc81d83d701ce3aba1e7c37509aa134421388fd085e10b41c584372076310420383d718350e5626a84d111f62f7c1e78c4d072a10841db890517750e5626b84d507720ef48558c7d1932107c3cf877b072a3bb429e900d18b123ee85c8f6f09ae134447d88f909aa2f645ef8903079e04b4213838b1e8a0edc210cca3180232642108c14830b061401750b99206134426b84d521722f627b7c4d709a213545ec8bdf120604b47b790b9884e11127b7c4d709a223ec47c84d517b20ee40208f45884e456485c84690d5a18840ed81470a4a0f6c2544c03a076100420383d503c250842924be383b607847a284a897bf13445c44bd783ba0ff4254490588d2119c0f086b3080d240e26884d31ede240c26b8bdf09aa2f8c4828bd7025a45e460192fb281e11a28bccf6f210f134c2688b9ca10b08047904f6f9d16135c2698f6f175d40b681683669edf) (ReplayFast.packedGroup 6 0xd7a799c4ab042608542d882750d9e034426b81d703ba148c288851f0a323ccc4168f67203202b47f84f67863e3aea799c21527ae02b480c831f0375207e44c8c0b04ee085425e881f10f5352625e8899181609dc40c8215103f50949eb44bd9132302c25e8277103d324e0328232897b226425e8c93018e239268bc71306a11c1636187049927103446b4c338da21752605cc33018e22644728c0b284a1772605c8eb097a235c2d282131162302c2ee81fd05c2041c3218557274d30ce0638899097a239446b840b11d5302e10993af020e177207ec0d501f92fce6cb8da9054234e25d3c5c71f9246425cec217042a48c22e5c1fd0b952b4e0fa82ef0c85268610a882e933f07e49c648ff842e084c10a81db03ba40e2452c87b11760cc445248f585e2158432148dfa77e32aa44dc1e104e920fe0fc889a818f226406380e115a231322eec21506bf4f5c44040c7903e2264109821506be031c2ee88eb0b6209d40eb84f88bbb177436688b08bbb214c44c84bd11ae103c2d280d5042a220405a85dd27fa43c4458435f897a131c1af44d785de50321afc35f040623aa25ec0ed0b7631321afc81f004e147c1f088d709ae169406a835f189a1aa47e0435f842e084c96388db005600840138215003207740f082df0c2e1a9c3568f69097a0c74477883f11be22a4362813703e60d7c32681791e6523c610a93d691d308549ec48e18d7e164c33948dd8d7e43b240dc18b103523661048ff48b6b16d413a48d58d9203f2469c5611121233e0f884b324d9231e14b831c9183006c7fc80c320a922fe00d8107251122ce97b8bcc914f00f429990fe913f0c6418a858923f522460fe840b0b4a190a412c4731049220e134827a90ff267c2c989a090fb14048fe4875974e290c2588b9c90e30d340dd485b807a216a435c03d0226216e8cd838690ab010404448498d86302c1b24837899a115a411c4b310251a762a1869c9043345c6a48e58903b07c40f781ed1291206e10b82150cbe0c723eac0ed01c609e23c2c8fd1de5190e3668fce8c8307ec208903c8c6f1c043b283628bf31b3c41b450781aa10347d99314889b190c320850686f717e42fb925a86ef0d8445f43758ac24a0a014c1f52719006e478844d005220743ea801b28c60dd440d887d10464b2c43587c90ed2192c45943758052006ca3188c68037006c22688210c6e0ddc1bd846902624bbc30b8065103a1f541ba81f715a617d430887851d7d20de5f99366904300a446e47218a5a3e9c29f8720903b0dd4262887e8fab00a41bb837b11fd00a61ba802909ea23a43ea881d0faa113431b8065089a208444881fb1f664b2a40ec81d192630cc410840d11b1207640e840d0822230461988ce8fab220c014402d83fa0b9c92b40298036234c44f88b3026e113441b40238a5644bc3ea401b805a008c014801b107d20be9e98ccc904b04dc8a847858f0a21c442d478586f22124175882e86f30ba417a8b3a86eb11341ba837b0f0a0de42208445095612e426385f511ea23c447088550d7a19141a388b3181640023c2c785089a00a41ba801b06f6229c46a863706f21104042882510ea063c05a80c51a05229e45388e891ef0bc495d48cd869241623c2c8cd11d21e1422686370046006c04548ed8ac25052469c44d00ca18da466c8f5114f229c43f48bf8b52457a453c44d09560de4459833d1ed5227e17988b290fb0dd41bb83c119260214619887c913716948ba47858f0a324a226c44d10fd1e169708784910f0cfc8324883903622fa120c5df048121f6411840d11ed1cee0ff81b70b4f076c0b544d589021332226c44d0e7623a423888f0889b221c262873b10fa22fc97088f51036208447685a70d7e12e447086451122135425584c710aa07b40bb88830899224606a80d3113521f643e88f0910f0d74459487d805a008c014801b08ea20fa3c2c37506ee41d43c2473b8e76237243ac855099623d240dc08526fd1d361ae88830e991e167b383c08e9b1d9c800473b86ee0dec8b241a183de05dc0d043018e760c02290c0b520c10e160aa83848a3b077c35c4517a41e3702120c11505fa0a243a682408a1f0fa491d878522d911560bf831486f31484287851d0a2e0ddc1bc887d0aae37ac6ef8df507d2221ca2f84551866100420188751036224435481d71eda167c447487d805200b4011801b10fa0dd41bb83be8e2b1b0438a4865851a0b6416b86ad20f121461158d6a8c6f18dc663483783ea1b248124637a6fe0ddc1bd9165118e21441ba8865113e0bdc459883711a607d4364861b06d61d8c3fc92f90c6d227e9bf8dad10cb2194287851706ee0de41168deb1bbe38142b98df518664e3a428d37f113e214445982e310c921461bd837525f20dec6ff83791bd6227ca3488b30642214424188a690a3227c19c91dd10a223547f088cca8d338241bd85210a1e0dd46e084410d0a18529aac1f526a5169e2d385a51137226ca2f88d88fa307d4177938c843b150c10e471d8d5a1a2222ac37706f24d52226c7d1089a115438e848a98670ddc1bc945a90e30ba417688708b97102c2e548c988e640a2453c37906f6229c61988c8a8cf164c1a3835891ff459447f50ed8b2643b243fc37510fd519636285612379518e1bb837b027e11a2a30c70301f113d636984f499270dd41bb8c93077d))))) (q (q (q (ReplayFast.packedGroup 6 0x436a37cc01b21b9193e00d90ce8bdb006c7a6459d8036416a292c01b1d41148e00d8f808a33006c327449380363a7a09dc01b0275051e00d8146805f006c0174203803614920bac1370d9e2322097c5ed092610d205fc2ad0fca1c2479c4023817e19ac37c86fd0fca1f8c30185050b390066416835f042e00841098019004621dc101875b1efe20ac1748ebf0eb22064043812e80470d7c1098217258e222406382630e26224c75f802304f104be0368cd080470d7c17a851910f211d430d8137053e20b422a831f018e085c109812f11e6213443d866303d605d436488a1113a0d9403487630ece18446ae8d730f4e444c2ed802308bd146623a861b026e115418f80c704c6148c288851f0a320d241a5881b109a225c445827910f607ac80086bd2576221c22e889d111e02b44428065279920b675f888d11620d7c22a831f042e084c3898f3311de21ec45282d7112604c45f7806511391c4e29185110a3e1464389882c91e71154097835691a3158445048cb86da48ec01d8fc6918b23444658471118922361af821704264b1c44482031efe20ac449837908ea36b23acc12f06a21152101c35f08aa0c7c063826305c20be413d827910f604f4449812f0d92080c1a8884d06ca206c0f7876711161f147e1888d0eb212bc93648ef86be084c10b80c7258e2224389882b026e115418f826305c209ec13c887b112622940fa889d0c3608ac9414713842e084c17b8f7e86bf0d7c38982f706be085c1098f7e91b733c44778d708e27085410b8455018e098c13c827b025e0d441ad871303b60d7c10285110a32236c2ba88e9810a05a2472c5311051236e00d8455018e098c13c827b025e0d441ad86d10a46144498385d490832034223435f9e6623a446d82f9018e098c10b85191082042c988835f0d4e167a420cf3311b60be44728213279608544d08841044e33c4477c2591ab523a647488e5818e098c013801904f604bc06648db818e098c13d8279114a23a4458c0c704c609ec13c812f17ed229683a84bc910304442ed85448eb7031c13182170426146410a875a90a338144288cc6908b070c619415f83ea057a420c21527cd1d6e16b931103b61ab418e45dd8f26105a097c881025e17740838ff3042a20ec477884111c91d166828d8704b238422eec12f06cf021445e4203842e084c4228914825f04bc46d874508aa06d410185dd063e084c3ad93b51ada4f0c17084e709ca22c447983670cd61d8c3fc83ff1149236e101883197de3c22101c213117a1d6c9da82e108aa0c7c2ee8201042e4b1c61b8f21247206d43a28391040635b427288b110620d9c3b1883b11de514446d4c378426085c96380210a320ed41e348ab8a1a22aa38ac1f10e29237619888dc91a70bc4469450f8a62143a5cec65326e5126e0fe849a922b48dc22a48c78306231a232c55108c924260fe891491f3027c99c48f189b2311246bc14118810f662d983d8916b04b461b40e98036098c06380e89157145499848a98b623ae2451d3a90f2d16162c28ed891430bcc942489d85e64a523ffc6c70ffd22560f58ec690af144428c8574909f2fbc0b4475b8eb608047d448458d5a0b7a3adc75b0aae115418f88b1214e1d8c3fc86cf042e084c41d88ef1202505496388da908311dc9ec475b9de21d142ab8881040204bc22a80c7042e084c48488b50eb61d8c3af872d0e86210447c8bdb046e22ac5ce83490d5a228c16f82e319262fba420c5110a3248e442b8f208e8b1d1422a475b88aa0c7c36188448bbb220422a85dd11e21d160da90e911c91776440812f0bba115418f802704263b7c9d693af116241143a280c7042e08546cb8d391b02330c6fe8153046e00d4795474588aa148c28882b90c2904be063812f0e8a08dc4404759842e084c9638889111a148c288851f0a3211c444a4745842e1d6c45446938a62165a097c0c704c609e422a82170eb61324261834f025e210422a831f018e22ac45a88f905c62f6c3a287430eb21d7c42283630d26402a420c4c31162115418f80c7214e1d7c3a18bdb11ad04be22a831f018e228c44e812f114111560638455109e210444044559102115410b82151f0e22a419188b09ecf132c0de498f91ca102c46b48bb81c63aba320c6cb0c8122b625592e484cf429c7878266914b236c5fa88ee90af0eec2ba445588aa213e4c788a888ab220422a8841018d115642b8881042e085419e8347114a115442748579102085c10a88bb1ece0c8c19d88ad08aa215a7b3c881018e263c4568841846e2102418d125116a07dc4184f33818e098c13c4e9b830213047f84845842e084c74d8365214e07d41708f7f10893afe063826304f5352627c84cc9817095c9d0498f842e084c10a8317062a1ab495a4899826e1b0417a861b1d7e430c3378faa90bb08dc42e4841842a35e240fc98f1b59135e06a84d6897b148c10b85110a3e084c28c92c706be0bdc420435f842e084c96385230a22147c28c8f7f108103ee1148d7081a31844a1440c790ce031c44c82170426085460585b104ea03440ee81e1097a35241af888d116a07e407d87010eca1c14484871311560c8c1b182e105ad03ee10a80fb015a4f5a1afcd49097a084c10a8899181616c413a80d103f6207c367835f102613b49d687c300ca3f4a1afc277042a009c00c8f33018a) (ReplayFast.packedGroup 6 0x116e26e84db18d63c7c64d43f3a34a30820efc22b17f506566328c6707d2318a0bcc1f51d71056e0fe84710c3611ba035c0db0b52099a015c4ab0d621aac26c802b02b62ce44b1802b09b2056c59c8195063e11748d2841b09b62f0c7a08bcf06922db45a9817900d6273c17b81e303b205aa035c35d09b2136c5e1864509be2ec426e8bbb03c6133c35a813700d607d40ef880305c20b6a0efc7630ece1e9c3ae81d108b60fcc2474195895607640ef819503763d020cac6b10d56467a0adc4db09ba065478f84d902b506567da8195031e117441a843b021e136426e8c4b185e304c61f803d1e5e1ddc38681270296047222ec4d909b6056e0158bc315fa1174602815b2356312c12c8c1c88bb136426d802b1786137c78a815a832b3d0435886ab09561a3414f81df08ba06548d5831d06a1117601584d9149e20d489f8c050332304a0cac4d909b600ac5e1815b986a120c61e406b8296137426c811c8057136c035802b1f563db424288e902b63f1c4b281f7026e11cc26d86cf05ca47c45028a4d25660cd420687b5123a294c13b861b08ba28520adc06b1eda136c24288e9026e11cc7a08fab005612ac35886ab09b218444ba868b063e259446187b5208a1d8c3b3840d0e22056c4de8a4d12ae06548898277163926f60358fab0d623d0435584ab0c221a2c18f84db12ca3db424288e908e600ac4619045081a0d2c2578a05144a24747ee8277142925969ac8a3091d346844b748c389b60bbc55184af13e901ae24284db00d623a40e388c305de1ffa474c06b090a23a4176cefd16e226ac1768b2491d312ac474406b895607640ef806b12ca27847e44965890a26f2035c06b09ba121426c90510d8e00ac25584db09be299c5518a9f154225fc3ff861b026e07dc4748a7b150a0cd495987b52456117413b8a74904b257c256895680d712ac24289bf137a0a7c0fe84dd09b24144363818f03b2077c26d88cd11d206e45aa89651f82071c0568ea11f7a186c03587630ec24a0c38887a70ff21cf42af8825206a2fd4130866b208d26fe24284ab09b6230c47489bd85f2308a474c6b10d564ac2242c4850956077c7f8802b09561adc0f186ab09ba076426d8169020e452422b91010ba9230e5b584ad16e51ffe55584ad15451b2e00e8088890b1b2c529848514621f3e17889f4890b1b2c0158a0514623d0425586b10d56121418f83350d1618447e3448583fa230c529861b08e21adc355848525051b2e26d818f095e26fc7d58b6b178e136c57d833b08e21b2c1788aa28d97078c0ec84db208a2e1c20688e912ad12162ab85d4838f26f44e6402b89561ac435581d903be136c01581b91f563d047e78fb3181229442d286cb0d0e136c5268f6d1e82133c2fa86111f8e294c238861b1fa61ffc92b90bd090a071c3e74fd385d627d2604c4ab03be076401581b91f9e136c7d58fb3182606646044fcf982612ac0ef81d9005606e426c8a4f033230127a0c4d909b62cde0168bcf178612c4527402d920e29542568a4c805712ac26c802d00562cdc7918c4a966f30fc26d84ab005a00ac4838fc112ca13647a084e308e62cdc0f18a55171e27548c58f089f933f242568bd49f93136c5e34907895e12cc5e4402b8d621aac343868d106a0c7c3088025005644fc8a4834d120e30fc26c84dd03be3f2408e852517093f2626c81df1d2e11c42928b8c920f136426e84cf09b6137c5dd8bb117862f2c5e68b3916da2d4c36285a50c360d74173890706c900b626d84df1e2a00b461a4c8f9dee2d4a016cc3d09b2136c26f8483178a2f0c5d78afb081600b45e48b378b26323a016c4d909b62f0c26e8bb909561ac435586870bea184459b8bc7005a2daa7e3c4d909b646ca7e0cafb095a2c0a7dacc1307df0fbc6274fb3881629442578bc49f57136426d84df175e2ec42578a489f4f012402591de9f0f004c8a24f2b80963caa7c0c52b189d3db64df88c29e9b0b7416f82f705392e9e1788561174d072615c81c89e8b005400e80a5010e05949fa4be1807e41ea5eed32f17b32d1484949d993b2275e5ec89db08e2275a5ecc47317b927665ec8be113b13ce60d7808e9e57112c0a9811308f61eac36d879d22313c46299866b0dc63cba76cc53524193b1e85482de9d7f096470a4eb9826e47ca424c64509622122464cb9d0d4e2322750c47525a53a7e0ff85a71fe135760c084568f6712c43d94cd183ae167a649c01910cd31662138468843b04dc10e485980322162622c13b02d1310602f9210986f02d480c4c2d90ee06e2438c17f10e12ffe3e48769090d2fde6e482a71b1d2f8e075802e93430cec7ed491581864932479c1ff03b606dc477c0c1018604ea464c427214612fc98447b382ee3ed43d9880a914b2d147549422912f14dc02183b7071d224e78a809f008648b40648f1309820712000c001001a04aa447c01910bd1e060ef8be28ad712e427b81d5214508763c0821c8ad315ac27d856880e700d4039488d8a9a4faa218c4310bce0482237c2e724fe43ca00dc01b08dd222e00d901e9113006c62c46578036195a442c01b1e89187600d861c830b006c0c2487b803630b243cc01b1e2121de00d9054909b006c811482d80364bca415c01b254d206e00d93229033006c9ba47e3803640ea3adc01b17fd1d6600d90e68e27006c86c47098036)) (q (ReplayFast.packedGroup 6 0x79601581e683b300ac2f4925c832b00fc8fc40bf9d5241da05dc3e9009650e420b404d805631041d8402b98260794015803d009a0e043b6873123ee46ac20d84df03b20dec92c837d183a1ac46258c05047e098c807404d83ca00ac26f81d906f6496401e804d07021db43bb86db0f3a1c3405d8c8518ea43d4401839318de314c1618c648177137c0ec837b24b202ec61881e5005600f41c0876d0f3a1de436d8c3908960fa40f192a48177079401e83810eda1de436d837b09be076492c8c3918f60fa48f4911f18ae510462f402b817e137c0ec837b24b2079401e8c39009a00ac62182890a623cbc3b686db0ef202ec143843918f2320c1f491e90afa078c1e88c55032a003c63482c3165a0e1463842878176079401e82891e5e1db405f8c87193a0a1c58e40bb83ca00f41448f2f0ee21f743bb86fd0eda1cc429880bf079647dc1f78ae9181e024c76e8259047e16fc77480ba87df00ac621843918790a2605f802b188632a421c8c9a850f044461c80bf09be07641bd925918fe0fa402686db0e961de414381e38a0a140c3334195822201343a58286817f02fc2fa8aa2817f02fc26c845a817f0794299803d070e1db43bc84df03b20dec92c84dd09b6078c05f828909b206548fb8c06832b30e426e84db08ba447c0ca83e911d10a260f181e50a6600f41c387730fca1ddc386876d0e96013401583f30bb60fbc08887c70512180c0f585788ccf0f44005839887e70fcc05fc1e50a6600f41c387730fca1ddc386876d0f3a0dec2ab876b03b2019402681130bb23b2c5ab8fa3017e4a9478c81eb0cce205a26cc1e50a6600f41c3876d0e96013432441e389b20794299803d070e1db43a585f509be07641bd9259187201345518b2b0a1e192422e91ab03c6317226cc1e50a6600f41c387710fba1ddc37e876d0e961b6c39885f509be07641bd925918720df402680931dba096411f80bb04c6103c8078b2b088a19248e591a518a10dee0f2803d188e478c3b887dd06f646ac8fb81e50a5a30e460e8c05189612162e28edc86f730d435b86ab0baa079401e8c4723c61dc43ee876f0dba1ddc386852d23c20db4026802b1886136426e8b970ac62de48ef820d189612142cb837b187e313c5f2843914292de65bc8b979872311c2e28c4a96f31adc3558c390baa137c5cd47a185720d6a3b5c7a10ed60792596c02b1886329c21c8c94884b0bcc21247a18f421ddc38681e5007a01340158c43189e10e450a814b178e30fa3d0c1e50bea136426e8aa3187e30f443491a502961e82595c5f50eda1d2c5518c79234a46fc6314aa383ca0df4839478988ee2de2267cbb512ba10345e641e5985e07648d8878909ba44046238aa303ca324463b84cf191218ac2258bbe899f133c61741e5954630bc0ec91010d561e2435b85d5188e136426f81e50b8a32a431588b283cb2a8c61781d922021aac3c486b70baa311c8d884d909ba137c4ee8bd10c5631fc5cd8c8723ee46bc0f2844b19392a8e61781d92202311c8f086b70d5617548d887890056136c26f8b97194e31ec64a8ca519160dbc2ec85c5173632148d591f707ba317c606857b04b2448c3ec916e94eb1d8c4f0c72d04651e266048c2e8efb47a41f487890ef91e861f78c208eff07dc30d91c48d6b0f042a485708d3314342b8468b96562cb42b3c4711675133e015843718850fbe2998a7485d33df416f41e3a34a316a0efc091049d0136345804d07de30fc0f181df008e313c6188bfb23be304c01a815305d2311c8f08f81045618ac7ae42e98d3211120efc1e3187e0fbc0268c4f18622fec8ef8c131e52278429e8c471f0208ac315856703bd078e61f868b009a313c2678c3d0896078c3bf87a11545078e61f868b187a1ad461082e91006078a551d2a518250fbe609868b009a0fbc880844487df01341f782e903c6013462382e9053e313c61f862b05f2052c026868b187a30fc2228aa323c901365fa829f0056310c21c86851826302460b8ed9188e013461e8c3f185e00f429683870eda1ddc36d86f3100630c40ef91bb0a1248320efc1df17f63e9c0394c178d6a3082604c02b087a310a5facc4b17ea3024623802b188610f4617852d182600f41c38c390ee21f7461484850b8a165c1a18598981330fc6048bf50056310c609843d09be076492c868b187a30c46258c2f100614c401e913098130ba4609920503c70b0c60b41d983c6136426e81d9187e05a408e4bf5989e30a41578c128d1700ac621841b08721a2a58ed1a518d90ba61748c228d6b304c1418fb5187e00ac621843d185e00f421c8c3d0bbe0a0c0f186b5189614c41c3876d0f3a4a94604821905bd0ba661f802b18862c7421c82e917ea302426f8229044e311c61e8bfb0896496461842e997ea0b8c17482e103c613740ec816b135d302661e844b23bd2fd617081e3187e07640b58bc789b213744344b1d989e0ab46094aa3900650f47a5478d8e1a1e3253ac2a71f31285661e91331825278626e84df12c926fe0aa89bd807a45a43b549658a920ed24b1c44b1006445487b48e99e3e31e2461d1d7173d20d601e8fa49007112c77646b1982e312c6188c2f180a30f461f838308964052345c4db09ba3ed478f8c3c899f17642ed83f387e630f2242c57d0afe30d48d58c1c88df106c221445d89ba136c6328f1f1905) (q (ReplayFast.packedGroup 6 0x3dbc101858903ce0b1c17c811d1c0e0a7c6638deb1a0636646b58371012a096c0198211009237049038e091a76044482b8648a2d715bc2b682150ba617448c282cb003a405412551698c4a2f742c481e6a2cb41d413b9164a2cf0fa48b68787082d4596624811d2811457e9f789b0a2733fe45f7941d049a093c96b801d021a46148c18209269a155ca0482f9051a0b7c30b86ad06320c7c5c68b5b114226e2124c2770216040c124808517fe5074921424984ee403c081810b0ba6174448091390ada15bc03d8081049245467bb91459b5a44ee83a811c849308547e782f91f920a3480a86ad1dce0c641248c0ea273507493e513399ee096c6d051319b5244be67b8da51b4e368c2878db2a24b11dc59c5119814a00ba88bc22d0e894456a008d04a227022c93d83810616092a610c351184143fe9ec8c4921813f3e7e48fc106163f3a87bd2c72846424a7e4c24d0bd616247e450f59c0a08b466350f3969a4f0c12d88dea1e32e247ed8b5aa1db25fc5528aa917ee2a12874d30d25010cb65b2832ca1cf0524312828d05bd04be0978444a1cb08840174a2d86460cf451650dd96aa2d0c1988b7296cb0cec1a3832f16912d469268a2296832d445b283311681436e368868896a30cf41918b50a1b30cd41a08343147101de89c8076a19f1184222415b970a2e3c5948b5b171a056c5c450b184020d242f550a983c2075c0b5507b814a499a839c245060a3b9c16f50658b1a080a805c35b20160d5a82dc20106ad41660528250a0ab10ac2345053840206a406184db193510b621684cc9f673ecc463504b83d60d62824cf8321a540f6362863aa07714cc9ca8e1499cb0c7432c8ce4a06b14d426f8614a047137c2a98444a03f0a341ab50198a92508280ac1e71e6f0a1c79b4fdd8d5a3f72731ce630bd5402e159831c9feb030443c4fc18b123f027eec58d1dcd197e32f928a9fa715e40664fcf83ca3f2616681e69f8f00ac1da4fc1861a09327dfc2970df13ef601583b29f6b08040dc4fb38d5a0c2416f4ef58cfa3bd27d6cee703cd2fee1a9829917f53eae1ab81c306a1334e0f3862519a53e9e0618c9a9f4b0b7416f82b305f1397e13180c70352030c72f4f9985921b5c10481e49f0312cc7d64f7b8bf636d27b6c2f720353d7616581e69e8b082c16481e49e8336a46d283e91b4d3cee0e48f909e6f19641014f29a09618841014f199a764ba47044f13881a2d9a77ec1f71221339632e820299a71ae478b4cb199a632c40aa8ce49deb1a0c0f34ee9a15646a2773c6230c3e080a76ec263018e090c185813b03c93b3e32b8ecb830a129a75cc04301913a962c381e69cd309141014e63861607922f7c5ef0cc1397e09d8bf49c5b0d1c4db462d9c5a18b4734862f1cbd18b631686331cc538d60ff81b69c6300dc29692609c5b38d4718862b1c5925064a0833112993a4e04891868e43176c3904e8388aa1b44696c82d0d11334e0ab81511aad32a666993871c59329ea1d8f90992b027c0668f131929329604d92ec993b18940a485790c9d326e43b8c9589260792648c8770389322e2988c89a82e1fea643c1dd03ae06ea63bcc8718ee28ba643c33d0676291a642c1b103560792281c5030ac9216e0a9916710b61ddc00686f300e5311e6238d38951b4edc17c49d998f227624fdca8d06760cf44fd4c8387d231fe8b587958f2a105a63dc1ff1d5917763b783e90bb931e66dd83e91b7131de1a38b6498eb14b48c44c7182ca058c2bc4c6f82ca058c0f24c6d85923c341f7933298d701242a0913a98d30ab46e44c678af20322632c87703c9318e084810103c9317e02892c298bb341c2948d0498b7146434343e58cae0f9262bc579005d315609d8eda98a70a5c124802e98a30d6c94c82bc989f0d2c18686d709b1312e0c284a4988f0ab46fe4c438ce219bc7414c418aea0be42a393e0987f30e422e4c3d8ba24c5a1f2c58707c917a65ff85750a8e17a261cc49f07c930d66fd8df70ce236f24a2d371128930c632b84a68d4300e43509170985f112c08985d9222e200a4fecac713fa2af456188f714bd30a66fb81991a01308e67e8de504b235f2610ca23219930765798aeb08e22bba60bc4b3095a2902609c187181f060c0174c0d814e0f8a604c4f309e207548724c0782820482602c6f9021905be0eb816e97ff04f40f24bfba4660c5a5fbcbff24ed2fd610280e103c92f965fb8d3082cf0bdc0b34be1860a3b025efc0e904e92f1e13491b69753017402c81e4973707747898e930b66101a5cbcecf054f0a9c3b6874b0c912de62958ea496af042c0f247c78f8e3cdc9144b2d805a4772595c0ed1e592c7605281e495d32b9c551d28f171528561f083df0b0e1292474c62502924a4ca24802f0df2061c0f24817902e2236446815702a634ba446ccb902aa32b240bd39b198d00ae0158c40901300ac83d476b80562f8235cc02b11191ade0158f448d6300aca2246ab80564b72333c02b1a59180e01592ae8bd700ac5d44421805610822f4c02b17bd178e01591b48af300ac99d4553805617a226fc02b0bc513760158fbe89b700ac8ea44d98056489222ec02b1e75116e0158ee687e700ac2f54009805600221f7c02b216104660158118872700ac8294385805641221c0c02b1ef50dee0158808851300ac2a9428780563bd20f3c02b0d71) (ReplayFast.packedGroup 6 0x18d45ed8a1687d70fac544833b13ed0fae02490a10e4e1bc4038867100e904b66b18049236e37346e882150e3e089c09683eb1af20cf41a38a32825b185c615812d0aae1cac20c87930fb6165c33486648e57185c6158dd1025a155c27486650b2e1cac0a98d328ccb19b4332833d068e1f3451b87f70c691cae3f086f100de00d4699471f93f6198c2cb87e10de21e640388075083219c60188ab307db0e94017414f849209dc87d91b7268e47ec2c4857b046a02b42ab85bf01e214c464587fb0ede1dc43c987dd0832165c360845d0c2e05340b9830b02fe1c7c024933d1052089c0fb814f0ce20cf41a38a3708ee471a0a7c12d04ba36ec6128dc10e820fb40a781d08e3f359c6b083ed0cca0cf41a3874914211c5613b91b70b7e03c408085d302121c546e58d630dde373238ad3c104ee47ec2c4857b236e4c0487d85bf01e214c464587fb267a20a43b8814b0fba165c38a82271e820be47e7930518f20cf41a38a308e2b35941f48d668d4709dc8db934723f616242bd90fb046a04b42df80f1197a32cc5fc8cc10a62117430b86ef197e0534185817f19760dfc3b787710f261f7420b84190b2e0fac3608665067a0d1c351874714211bbe8f483e90f290536084814c8bbb17747974581849203c40838cc316a2373a269c10707810fc6084845d029b318c0158464809b0924911804c80d732fc6618cb5196644d4660404d84ee507412485bf01e243fc026900f1f062d1480385272472011c00e805d00d6375c6668de518c6322404b83e91b6637bc1658c3e812f3c6c0a6882880d728b413b804d200e0174009824900d635ec631825724d636da035d0ff145a09dc0269007008e3e0c29382190aae16fc078806b05c2025c645933d0ff608bc3b7872b0e5e1e4c3a18765083213bc77d8b18812f09dc803805d0026403c1248cb518c6095c9358cba80d743fc0268a2d04ee401c02c805d003a011c5a292391f06149c807824910ae50742df80f1012e322c99e88e50ff61dbc3b887930fba1064631817300d6467c0a6c2f505de2d8a035cb45029613849a681f70a4e0864056831f20a605342bf85970e2a284c0358a2e829b052c0968c191afa461c12e83f1029a1cfc38f4097997e32e47808cc107d22d7454882f11725013612490ff01e2025c6eb8d71020e042466680490b0215242ba85270a6a1bbc53e83ad009a1e2c6e384d305f24b1c1468a23168206aca144a7d820e33342df80f107ce32223c5c5490aea149c07884d322e91bbe6b88ccd00924f2c78d45818492025c6b88a2d1b1243fca0e92391bca08dc7808dee846f160489a4097849243fc5168277283a16fc07881070ba2042404b8d7b197a15fc12b8db7187215242ba85270f1608dc37783e728764d1c53e8d79a436105a53ec6630cd6374c0da866107c51bbe2a485750f16149c6db8d6300920424078804d035245d40a58d33006a1bbc03742379b4639b454d8a7315063ddc17982371f7a25f453e83071efd30e61248a2d21fe025c6bd857f1ac648e46e58c39226a373261cd41d1e0119861ad83570566197a04bc109283a45e42df80f10a6246442a491a1191600dc3fd83e70eda1ddc3b89183075a01343bc86f30fba011c00e806f02963ddc17c92c70c4a0acc146845d18723acc2cb8663168219846bc8dbb0902025ca1851a18a9215d429a85d30ba2041ca0e85bf196a333c2bf8257231632ec66481b523423ddc8d2943b22b64d1a8d2c549021201343c09174a3434ccc1d951918a62041ca0e85bf01e248e48c88c8b0ff64f04414876d0ede052c3a587930832138440b82f9269a360c12b91a1240e46928d0d34d234246967808c78a3430a7c1598e091a7619246cc519f9aee095c6d0519b9ab6095c6b05191a83a32fc65a8cb30afe44d47808cc0a31714c4335925ea26b025c1f4913523d1462693d84931f49461e9a68daca2eb0eb417c82b321ed43fe516827710ae09242df8107020204246618d811bf6373c2bf82570a6236f487f8f83200e14d400e8145175237f482987fb0eda1dc43a587dd0b2e198c1ab835b05f60c1c14f8d970bb60a1287fc107198603c45a8cd69009223946fa81531a711bbe37586ef0e961f742cb866306b60d5c14f82b305f649246c84a39820e0922516d41d049209dc8fd4863897a43323e3c35f10c517a609d816a816304443e380b1119512f65b28a2d14420cc451c4313806e4384037424986262fbc77c824906264f6483a8ff917de174c13b85e90ada15bc5a884bd187645ba06ec0dd0df20f7c2178c06897b4f6417c84bd07822d147b7820321fe189408e50ff850e3e941bd90dd21992d4613b824920ea4f64624811c8bd34f6486090ff269a189417c8b451f4a0b7c1468b5121990c4e8808313010a215c13b900f0206042c2e985d1027a17a45ff875b182a1e040ec84448627092413b81030216174c2e8907527b20c4c1dd916fa126047279ac2031dce0fcc9884313a7b2403ca0e927b116e430487f934d0c4a052476492c721060be461d854903ce079415a83130be2111c0c684cb1e69415e59c91dd1649000e6e680031b950926124905722d70814427400387d2105c3c8879b0ef21bcc001806ea2cb35a46cb8ddd12c637ca89cc5db1bf9415e13b91b7268e092489c856f0ada2fbc10a85d30ba241d48b2916922d6)))) (q (q (ReplayFast.packedGroup 6 0x3c41f58cfb19fe3aac2ee43eb81e20fac8b38dcc87d7096c12c80f100760134797850f18f21db43b7874b0f2610641e98085120244bc17c82b905660a7c6f88d370c9236521e9cb1b16b62e3c1b4cbdb1e1e0da21d1cd051bda143c6ea428b9bf20a2c8db93d6851714a407882499a02373c6f4803b070e15f404a876d0eee1dc43bc86fd0fba0f4c05c85970902063c25884cd1bed08de9d582f8829f03c46618cbf19821bbc1f5404da82e3cba002c249015a001483a804d08aa223c1af886f063e1b3c0fe8fde809b092411b8005009a053c1dd8ccd04ee2d146b880491876375c14583bb199a381c83a80f107450a2e04f856f0ada0e741f2862508b908de002804d029e0eec6668277168a35c40248c3b1bae03c4145835f009a053c1dd800504ee2d1407890751876375c6668d710092381c11b83a3823a052c18943999fba3e9211bc237009a053c0028277168a17442e9856f0ada0e646e38fdd074640541bd90dc8733001412480ad063e098439f8765029e09dc5a28d71009a0eec66680f120ea30ec6eb810900920a2c11393471c0e05340618d3f21c6054c4ba8363135508de9a382368517333401b83f8829b04242b6926b1f8e174c2e8856f0ada49ac0a68c63202a11940a342378492174c2e88277009a053c2b7856d042a43ec80a814d02fe4ccc8b483b4829f001412485bf01e248e4083810104ee04246fd8ccd1bca012c0a78213200e004c0f18c951bdd078e1f484170f221b6c3a587790732078c88f85011b120f4487d8603001e0bec1458d9c829f00141248d711bca37ec91c85bf01e21bbc6f7809f029e010c1ef8595046d0fe68708070846f0334249818118c501ae1f484170f0e447a002c00500d609dc5a2406b800a084c0268249247201ac13b900f200e004c00e801f00ba01642e885d30212318c142823687e3360412b8dbc850b084c64a4237a12641d491c856f0ada09247ee851d202a20b432b818d0352437479e8dc113b236f2096c2f505de28da001c8e5000504567b98e8a80d70014124809d029e010c08082770212461487d805d00130fbc0664005809a001461d9239077a092402180091126027c6138f0107be49ac50a851f085e43240174009822a0924026800500860ef461d80090b7e03c40358285046e165409642379ad6377c11b8dea850b095c8cd8dbb046e36e2096c249009a001402183bd187600242e8812d0212040483a8c3b008649ac8ac8bff023901ae0358d5a822b0924026800500860ef461d80091bea36042e885d304ae36f408a8595025a027c93584fa825b41d42b7856d04061634356882d0cba0d5c06081a9036a1a54292811c822b0fcc2a9916480eb010c066400984ee085404e90fb0926318c9a88c0e800b00240328249025a160402685bf01e20fc483a84e91af6358c6e8857f04ae01246db8595050a00141f3839d082e1e6c3c986f30fb601d473683f9272a37642cb866b1ba606d408a43f99fae481a08acfcd023a00c40a5806e80eb21a40a58074800b0924096800901e216fc026858107e213a46e88d7b04ae36dc83a8595050a027c1e58d63009215fc1c885d30ba209dc2b7856d022a0f9428e81a90932374c27184190f221e6c3c9874b0de61f6c1fc8e6d0cca165c27f8e6b0bc20ae490383512136052c17d8d9100de001414546658cc619ac1ad82b91bb10fe654489f7155a2ad453b86c903de4c641fc4499813e12641ef459586be219a142d347009a41d412481090ba61744032856f0ada0a1422e9015105a11941ab80c3035231146318147023913a602683f101e216fc1248581025a00242988c8b0ff60f9c3b787710f261f7420c859509d215fc12b85970cca198c08a866903520d5c0c58f1489d303c427445958b0203c42df853100121fec3b787930832322c09684e904ae19942ca8669a3363704024882902a634c2332c0c7111e0d7c06d85a9227a099a2cac0f1049201342b6856f0b0204b400485bf0ba2174c1f885310ff61dc43ee8eb30b2e198c64583e71fba40542328357018606a427dc49318c513a62988d5b1b06012441481531a55134e4408d9087e301340048065078101ae6bf86ef1af900261248009020e32f2004c249025a160402685bf01e200240838cb50afe095c65d84d320ea331c03591b90ede1e4c20b83e7022a147c7804115813e15bc2b683e507e101ae29881a923721dbc3b887930fba10642cb84e30cc6332424c84cc801314c4124812d009a15bc2b68eb3020e17442e98cb500d6095c65d8009022a22c4433411585f6041c9a390150d5a05342c68307040632dc2eb8553198a04541bf876d0e960a2a004c249020e32d400480c711622172004d34708ca04242e881010ade15b4274845d105a0d5c06181a9036a002422044e98d5a05342c681a90c3a4ccc1da44658212007401380c10af20d5c232882d08b90fae0838cb2850b1ab42c690230405053e12484d3009904b62c082150492027413b90fb236e28e49a382fb23f616242bd8235009a155c2df80f10d461c5483a814f1ba2358c22e8617029a0c2c0c1830f02fe36dc6c8812d09fe13ec73585950a5e0fac113866509d2105c3c88d330e960a8c142466588321e443a58285066a0d0451a44e99ba213a43328d331e7a0a8c0a9899b0c2226da332c33b1df61d8c3af87f90e86) (ReplayFast.packedGroup 6 0x36da02ec0f10ea6012c0048da31b62322c71887fb1e824ed43b6805d1e1a1b6c89347539bf236a41e98dce882f105c12b8cb48c0701ac6604417997632e41b8c00901ff318c16d804783520c1c1ab4009827a2402001c109020203c410a809d23f643ec28983710006378c65f85290012398c1f78db913f608ac6368d6480130b242498d65006219c2001d0fb236e027410a81090202011c02580ff00120b8487d91b7046a02b407883c30006052c17c930518ee25d412e873f0eca0d8c5ad40ffa1f6027410a8109020203fc1e180098086124c00440ffa3f6144c87d823506d231b49cf404781e2332c6608cc3029e14fc1f480ff082e011c758879086e347ec28990fb013a08d413393b503bf0da41e1804303bd0da65488a7315062a5c1b48a9c84cf180c98841df842a4c44301884c81771b44352800504ee16fc078826717de3fe405d81df0ea6384461193d7105e341c6c485a9006601ac6e38def2016080426d810d0f3649849e183711e191e6e293852b1c2a0ae490692348ea737948db80f11c2237ec6668c831bdd077e05d82671ff22fbc00282770d4a1b442df80f103be308c9eb882f26be402c1b7820109b604343cd8c5d19e63414107857f0a7e215c9cc82c3063a33d41a9829f057233a468486490bb61d4a42bce8d24c11e6e07882590f364e648b38f0d1afe0dc6289940e83bf3fe45f780f1236e077c67e8de3197e376c3c5852900660dc42be80950e2a364c10886711aca215c17c9207053e42c46f38d3506ae176c324811105f61d442a280110a7a011c7864671845631aa0efd1b71ff22fbc07881df19fe32ac6808c831a09077e1b791b70d4e03c4338885d10ce1c5402580330a5214fc16f885705f2481c14f90b106ae0bec4c091671b2a34dc6f882110c92044444087510af6077c0084981a36e37a42be87151b2e0be4903829f216237f469c835711630bec440486f90ba219c019866890cf37e48b38dec90bb33048b38cc290af08145ff8e8f014245da145d3c5198102ee1338bef000a09dc35386d10b7e03c41458db301763844611882f222e0b6c68385a90066371c93085270a5638543fbc2b7241902ee0788db3236e37ec6f28def1c22341c6668033045a02ea145c267000a09dc35386d10b7e03c41458c23105e4f9c88b879b18ba341429f807702ae4f623cdc2590066361c334c52924c10a2e5f780f1236e19a4145871505b50a2e3cd8c5d1a0233f467f8cab1a0a3aac145479b8ce21e2a38ac30520b617aa334cda919ee19a46d245e9a19a341c2d4c2551b11099e2f485a904ce09dc36a872b0bd2099c02086d50e2a1e5636886a50e8e43345a090af18ed1cae020810302161cac390c21500f2058c0f285eb014a303a2f4c5a90206042c13386a70d4a1b4436a87210f2a17a48668b31266a2d022f4c4550082381c3cd85e9014a2ffa3cdd27b26d51c862d4826700821a9c36a93030e421e56042872ba1261d22390c10302161a9c3908bff0e551d2608e8e068e83260455782f3150d16a6081810b04ce1b5491c82770b7e16a43a491b70e821e1c67e878b84b636e23c3ce6302c6052408e8dde8e9316fc13b92390daa099c2d4804126be1c543a3c10302161c841c081e502c6022a3a0c5bf04ee48e436886d504ce16a4081810b01e2199c3a08747010a45bc68147479a064d3417b8b3119f11d0607885bf000a09dc36a92390da2099c08581030b52199c020866505660ae435181e51cc61c54390c6d10d4e1f1c390872ba3a24622390c0790e121c7e60983568d47058c16481490d46047468e86ef1a151a8e6908ced1a1a348c75a8df48ccf096433886671cc64f5c8b38d7e8ccf058c0a486668b53040c08586a70d460f446118da519fa0104085825b1b7216a404289008d4701048db86a30e2b02148b793d88d471a9c9818f5723a2403409e8bff0eb6144ca2a4669a2ce369a1e8c0f10cd24d7c3388d0119fe15f41f486ef082e33c43c8805522ee1de404883d08ce3096c6de91671b7519a602086691eae40348e8851520362ffc91f909a8cd303c404290930cce047468146678cce459c08e8dea8ccf04746fa45a98d4e3d5c889920b2035099e00282770da216fc13383f88b0312f45a0807b10f513a67258e430dde38621fcc0f12766375c7088d071bf6379401d923b0a7e1ddc3b786fd0dba1e4c2b1841707d237bc8db8d8904aa024c6e380b9031e0d6c2748db305720acc69f8e15172e36721e9c22d1c610a2e116926084cf001413b92390da21b5414583c316362d6c5c48b8f151e2e0c06d85a907a60cf411a826704324fb2145c5bf000a09dc36886d501e20a2c1fc448185c21196808890087f34ecc6118ddd19fa372c8db803b2476376c3b687770ede1dc42be80950ef21bf43c987dd286202e420c8597090212b40c784cd1bc10a2e00285bf04ee1b4436a828b07f211940028277236e040c3688d0526be300c679820f0afe160467b8665057217762ee8d088ccb0d4c1ad82f902c6199a2eec36f056633a43908cf48b0311940028277236e341429f8c03276616fc2748525a066158a232c5bf000a09dc36886d5051609648db80f1276635ec9af803b247601343b6876f0e961e4c232841889d318cc9ec44658da209dc1e98085120235dc17c82b905660a7c6c58d2b0c9235d21fcc3a307d7)) (q (ReplayFast.packedGroup 6 0x37940028009009e3fe45f780030baa1abc13b85bf01e201742a7801d09b64cdc4178e111a0e00cc2d490cd1f560c74161828d053236cc1ad88a9222e149c930405d86de4f0c02e8e11012e20bc0258d071ae23624019942f0ce21bac2958bd71c2a10ec70081131a7d025e8db81df1bf501767088ccd1c62375a027c009000a000c2ea82770b7e03c402e8c23266e00742a78de319fa14a465f804f1ac901762df800504ee000c2ea80091ff22fbc35780f100ba153c00e84db266e20bc9af91151f560c7416193e71d1a445c334405d8b7e001413b800901e201748db882f222a4e64746866880bb01746788d010dde33fa02ec86f10ce21749d38c830515013e0198670801300246f280091a0e16fc00282770006175494e800900ba02c49eb80f103be16a48668e1106de0104081810b0d5e1acc6b88d89041a013c049809703c60a7c0e182b905661e6c70a8d3f1b3a176c01c81110dc21a743a7823b2815078e35982f900f2058c5ff82df014e20aa0efcd710dde37ba058c00504ee000c2ea8009236e02c413b800900ba41d439540b1a53a1acc2df80f1090213a202ec0091bca02c4002800904ee000c2ea85bf00ba0fe205dd4192475017694e810302161acc0e1805d05f201e403f808502c62ffc3e382df10ee20ac0c38c20816303c42df800504ee000c2ea81030012042c99b8015236e4a74359848109d21c8417c81c307f100260028103000617540858009184609dc99b80a503ca4cac2d585ad0d5e1acc05882c5063241d43c340b199fa1e2c9669310801341d40ef836f000a09dc00185d5253a040c08585ad0b561abc35992390b7e03c400480b126be078c05d829f05720acc88a853f047233cc6848cf50bb6448c3f7910727b108e69af836f253a09643338d5b1aea34ac106804f022200e445783dd0122198436c818f0dea02e20f1c04126064c447ab838904060a445fd40b18206042c35786b301e246dc99b932b07a2029405d866703ca0b1418c82b90d4500262df800504ee000c2ea81df253a4ecc00481e3017608e48db935f27e20ae415980b1041e09642bf85dc816333cc6ad8d8b1a5635d401d820d009e02c211cc0f107d609220f1c00504ee000c2ea929d0d6601720efcfc3000a09dc00185d50b7e070c94e810302161acc05d805d07a246dc8088f77023a4f6205dd29d0206042c35982f900fe02140b18bff0e421f1c16f935f0e120c1c7d5405d80ba46dc04bc48127cd01762409130801337e468283a304b246dc6c34003a472001413b85bf0d761a9c36886d50176041c0018de50012333402e81e31c2237ec6c483c70a7e010c1b78109020202b40ef93c3050a0b246f78c6307d2025c2af8b9283c702b47088db3045a0f1c0efca83152e2a740fe833d1fbd017607883c300ba0dbc07893b31c2214fc6eb8d891c624f0c1648c63012f025c3c88dc6812f0b84056831f0352011c1308d3f06b60d5c6ce873f053e0ae417d87651c2a22041b28239163101767088db307a6375a004c109020203c410a809d236e43ec666804b00120174021849318c6060c01793511bf6078c6f7405da1f608d41e1836927860b2473183ef18ee371a004d1fb0a2643ec04e823504ce4f0c0ef4003800a02ec08386d50da21a94353923904ee16fc02e800301e232fc04b80431afa378c12b85291b72002469a80350ce2359407fc2c924d6318a004c00901fd025e65f83c327661f1c6be8dcb04ae1fec6dc876d0e96025c4c08d3518c606a4023835b06ae364c14f82b905f60444a058de6812f0dc46d2405d8b7e001413b92390d4e1a9436886d50176041c00180f106de017404b84d311262764759841710ae37b469b85290a7e00d4930835f1302318c0d4804706b60d5c6ca829f05720bec4408df0882f03c46fc8d390a5200d4930835f1302318c0d4804706b60d5c14f82b905f6105a4ecccc30c07180c65a4893808649ac7808c630a3e2602269c89309321a4442b83f0893332d412b8cba882f0dbc6fc85290a7e3acc69c8dfd1102365a04bc5bf000a09dc91c86a50da21b5405d81070d4e000c02e8097078603c49d9841710ae1264348809f09a61e440258db711ca052c9a68dc093374d146c344d38f8e03c4631831b0592124c5a08d61006219c46e2449981e216fc00282770d4e1b4436a80bb020e48e4352800300ba0f0c04b93b3082e215c3e3836f1302318c0d480470cc20d6c1ab829f05720bec0c1899b0a7e276424c8f010af627dc9178dd909a634ca4fbc76d0db643e4224845693b33acc6f88d95110234da4cdcd871baa37b4709857f0932462c705498183b6402c06080c30925105e1b780f11bf236041f88dcf0a7e38c42bf939f1a720b2463181a9008e0d6c1ab8d97053e0ae417d88811bf9025e1b780f1198632f49d98cb5199615fc12b806b0a7e32ec6608cad007a3cbc3b6876f0ee2448c36e87dd0ac6165c2fb8ccf057244a4780405d800603c420b805d0086025c0048c6310ae49ac449869090af01ac1f48c7f1b0d00261e38043021204040048a8f276a0a147a08b82812f37e46d485290a7e08b403b81571be9017600184170786012c07893b30ea6017463180970f2331dc0bf8b40812f025c6d18d771b42322c3fd857f03523d043b7877106ae12643c987dd031636bc20c8c170b2d025e16d8097008e) (q (ReplayFast.packedGroup 6 0xcbc50d43eb86460cec51243d38182030c1b643d1851a0c521d8cb8916b62e3c95d8a3a875f50ec1da43a3953a0cf4541437186460cec50c436d892600bc0f2811b05bd09566e08d0304aa360a1b4c18518190d7e29691e70ac50bee7fc8f211f8d0a162238445035a1254266426786b609861ab824f851a3db2126c4af171109261e3934c84733c340098239175108ee00e83b4847349ac7fc414f8a5a14920a1c03d19d102e60208c1e80ef050c82a4071826e057a018cb85171a26e45ad81371139002692a8a84800b0a3c6034003806200140048109020e09dc0018b45017211540a7804303be01c49e18dc713f603046224071817200c40a580050012041c13b8003168a16fc0788071233612644cd852900ed077e36885d50d5e4eea0a7c0b908aa00c40a5800500120424080810704ee000c5a285bf01e24ecc0a780c1018604ec1f790fb0472077a03bc22b00ed053e00293b3017200c40a58009020e09dc0018b450b7e03c40a7823b278627ec66d8e6700ee387211dc005276602e4018814b0012041c13b8003168a16fc07880710473466c24c823918162d3211cc99b00ef150403b414f800a4ecc05c80310296002408380b104ee000c5a285bf01e20dec8fd814f03bf4f0c7088d710a8201dc666414fa3361264024814e80bb02748fd8e6320ee144c02e40b9806200240848107017205a20a7c8e51a6600d46b186711ba902e605c80710062001400481070006017c9a485d50d4a1b440ef816c817300c40048109020e438a038c03100120424080810704ee000c04e91fb20ee144c0b4805d80be04fc1da4031800a0024083827700062d140788031278633347088d7100921c8c39386f100e200d469f4031806209dc0018b450b7e02e40a7852900ba466c0f1c22b0a821c94391405d800a017417c8031001202c413b8003168a4eac7d2805f2692175435286d103bf16544c0414f8172001402e82f9053e00c400480b104ee000c5a280f11ade01244cd93ab1f4a481c159805f1c26366c69e93490c9200d42ea87510d4a1b44378898106be01c205cc00500ba0be417080310012041c058827700062d1424c831f27563e94098805f2692175435d86a50da21b544c0888f06be1824813882680bb00140048107016209dc0018b45276a01747bb82dd00be4d242ea86d510d2381a02ec00504ee000c5a280b108ca0014004810704ee000c5a285bf01e232e46d885291abe19c401a8d2e806300140048109016209dc0018b45006202e4004800504ee47ec2898101013a41dc10a8109020e02c40018b45076a01740a38043079102e6004800504ee47ec05885130202027483b810900062d141d8803180be0172004c03122d6001401880b104ee000c5a2807f010a3d5c0028003010a514c2ea807f0f2a08144278085001100c605c803120ea1d2205cc00501720be401880b104ee000c5a28149275617a4002827700062d14058804f00ba0934100837b097a371a05cc031120236ca058c6a722f5025e08c8444806300c404b80b126be2fbc35980b88163025c13b80310b564b5c086820500064cac5f786b3168a013a04bc0310b5e1acc13b80030216040ca298057010a4d5c04b935f029202c204bd337014a05240f24031800a1754353803117de025c9af80b99df202c613b8003168a3e9204bc03117de00142ea86d50da21a9c13b8003168a0b7c38a90f31df22d1416f871500ba013c10084bd2886370204ad4431b5901ae28983b4806300142ea86a704ee000c5a2806b26be00c41dc8041012d00c6035935f000a175436a86a704ee000c5a28c03006202149ec8fa502920472026c35706b60a3418e403180d64d7c9eb80050baa1a9c13b8003168a16fc0788095231e0f9c0268031012f1d1c7ab409584ee000c5a28f7702061b44353827700062d149d5866480d7000c02b80050216175436a86d10d4a1a9c13b8b450b7e03c48db8009268e02141dc93b3090201ac04a805d03b6052416283b50632482204ac2f9053e46dc02b8b45240e4eac15983b5023a3664289853d1ba2382469d8deb049a0db42be88b080d74ecc6d48dad19ee369c6d1803b017648ec271876d0ee21bdc04a8daf0ef202e4a18818f09a901762f5804f85ba516416f40098006015c081810b04ee46dc9a3924b075e144c12780a51d5a49ea001c04f1bca0014004804f0006175413b93010b5648e42df80f11e0236246fd806b1bdd013e00280030baa09dc00493010212013c02e854f00262ea46be825724d636e202ec0050012013c6f18529020e32fc2df80f11aca19c401a8d34809f001400481070006175413b9301021216ac91c85bf01e2013c2a780131752017493584d280bb03c42df80050012041c00185d504ee4c0402e9239020216ac027854f028a00740848ba9012e007c00980b11e02320c9358690816303c429f852904260dbc1f88dcf1b021d4c829803705863eac1c38d970cbe1db436d912321f2175c2ef8449086a37ca04bc21301e2126466190531f56062c90a860280bb16fc00282772472000c2ea85ab0012041c02781090a9e2ea400e8145260204046658df9042603c44cd805d20a648540c58faa809f03c402785291e02053c04b8671006a34e46418d36812f35a46418d6680bb215c6f6404fa60237e40788d8700d63c046f64009809e) (ReplayFast.packedGroup 6 0x53e0018ae705c20be40a783c705c20be40a7913b02bb09dc5a28850829f44ec02e831f00060194083815d23ba12ac0de814f108a09220aecb1113222c2c36481f5026e40920a7cefb0ec61c448ee86cf02ba053c8614669a0ea2b7a124c997067e25a211cc339066e283a0a7c1370336281a02ec249000608e40a7805d20ea29b46e08a6f040a11c48718a6a84730924001897b14de0874334414f8006092434e8003049225ec537814f00ca000c1248a6305e61b242ce8ea10ebe29ac3a182391eed1a760428a648493092437b869d0d451bde00186a3010a4fec124805d1b411a8e12486a28deb32ec1138d608dc336846e2822d1975197e6d08d6104523712124c65f0492053c02e8205000641d46e090e31839197e124865f0cd301746e0465f800641d42c2459d8d920d92124c05d029e092400190751b823f5c1e9d0930c1d09261248c3b0ada15bc0a7805d1b823f5c83a8277168a000c42c82f90c1e420c1d28bdd0c4a4b1c1bd82b5088e1674084810107a635222cecff9249a1332124c14f00ba09dc12444d593fa2cea1e1c0431949053e0a7814d00ba02141dd83c2829f053c02e800320ea13548498c1d1b8113560a7805d010a0f0e849913b1b81053e02b8277168a042c02e800310b241d40a782f9010a01fc6e088e91839053e0a7907500ba000c6e082f70b09053e04283b904ee2d1402e85bf1b8236dc89d80dd056a37246b08dc50a82053a17dcafd144e2b6214cc1830e2509261e38b451699017602e800314cd08e600182770dee297210ec00308ee41d4536405d8dc201740b68003043a0214573421d843a09dc807806500ba000c3048ad91602262c3648ea11eee2be210ec05d043a1a7410e80850299087632f800300ba216413b93b5168a087436885d5261602c42d68669262208e4124820107863eac14c85230a720bec343421d84ee017410e865f276a0d6c1a9820102fe4c2c11c86690a2613548fd85ab059e0c7226ac277276a2d1405882010006182442c8bef05b613541e1838b0b390f0e1e18ae68ccf345c1ad465f80ca000c304805d04ee199c36885d50cbe328a333c21d0206042c03280030c120d6c1a983ef0cbf052489d8594843b017432f8667043a000c2ab85d10dea05b44bd46f5800629bc53186c905e60d943b1875f0ff21d0c37a8a648def08645a284ef247229a237ac00314de298c17986c9282a29ac13b8a5d25aa29a427782191eed08760018a6504ee403c032800314de298c3649075010a0eec536897b05e611dc8138e17043a38f2378cbff014e1c4a333c66702991bbe30d8af88ccf197c333910100ba05b4370c05d0d47000c13b860918924512333c65f00ba199c0b6856d000617442e9856f0c1209dc00188591e6a15ec2df8db31b4616662988ed50b311a761028e948d2339b466a46678cbe01740018277201e021430491508cbf05340018a670cbe017433393b48cd309dc10486d5051208e2333c2770ccb2d141e3465f80ba000c42c80650216040c042807b010221142d481e50262052489d865f0c1236b232fca6314de22744bd46098c122b8c17789948c130bc417a89868b5321dc38f459d9b5a16169c08af28a7b4cfc29e45679586159c560453da02e148a02ec59d000601742d4860906a2195483a86d105c2161422e84d90c4a3f642ba8c1d0a6a14f434345858b3a01742d48609027a0d4410286d104ee17542c2816902064a74874464995fa3f5456c460985ee1672301c47115f116762d4907512ea017436882e10006216413b82f9240e070c15980dd0baa44ec2ab859d0bbb20b4573459d8d0e079c25586170b3a4a0c8ee8b108b5301741a782f90402000c42c85a9020e1c2426581b88a7b12ac29e45ab8352318a2d4cf0911de2fba29ecad723ba2bba292caf515ae280c4438aec87330ae422342fb8956149202ec05d029b000c573405d829a3f5c17c82b304ee017406ecbd9258d01760a6805d0006216489d83990aae17442e9856f0ada30ec06e8357202a185c4c58ad911422c0206ec2f9029a0174001885904ee08041a482fb1f9208e486488c101ba040430184db859a318a06ec2f905660e2c06e43998006216413b80b1261616a41e342fb8402000c42c827720d2038c91c9085112e2d1405883d2829b01740018065010a02e484990750c1e0b842ca405d80ba3f6417c40dd97de3e943568ff90732402c10080dd021901762d5856d0ade174c2e8853d0006216413b83c1029a081487182fb02d2040402e88ef13020d5c3569014829b09dc29e83c1168a41d42d5856d0ade174c2e882b90566000c42c92c70c1e177400983a100be05347fc84db1606149457e84b31409177683a8277168a0ed40719347236e17740848603059a0a148cc46038212000c42c901507a60d5a2eecff917de42147d286ad201516ae29e83c88b532d147d281e117de05144c091fb013a144c83b83b48a7b0b840018065010a14f41dd90752126183c2ca459d8c1e2b7c56e8ae30efe261a2cac98b15f204dc2b1c98b02be2b6229ec08500060acc03282e104ee0efc1c88b45258e14ae4c58ad915f22c040fa870e8a4b2bf47b58ad889d30c64121859c89ab3efc08644d390ea305c52384af1741120654e8a97096627ca232c2090219105e0ed80ab0925053e315814e87f3115446081ba865f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f422c1c5831d49254e4f7895312b610345d945b7a31e442c2db88ba940f244c4e88411139d2626575898908ea2bca501c46908da10dc3538fc493e727cc8db49ff898e06f24fece591a3e065c6a749f79a4a065c6a949939416264a4a5c94b13b927ce855859a93e30b0480f82bc828700ec0a149ef92b22ec42078bca82eb262456b8aef02ea2baa4edcb0113162b645fb8afc93b3398472a8d1922ce395a44fcb01131611d457c46bd8d7a227a4cdd38b1711264e5708b151326233458646998a2a1a624c1c32714fd26066d4896989c636ba4a5c40b13ad23de3f1840691e72a9c4928411154923be5478b8d0ac22e2a474ca511492102c52748e594a2158452948cf851a0c64356804e919b1b2444f48c1955225fc23a8aa0917f244c4ae847512a922c62238445097210d2456c3b922dd1b9e3fa86e7221122ae0ea81b69153085462944858a521212450c33b186d227e1798ea0913304f47a6487b88aa21ea44bd327157d0dc61b889fe8473436411c4371866a0dc244ac0c11cbd224e22a88f2911f130484f46598a3622aa14ac6590529220615a8ed882b307cc0ac474d89621d322e5c5a50b9521e63628fba8a430cec29040d983f60362212c475084921d6312929290df07f48ab486783fe4fa2327d3030c9d206e22a881a90bb4bc402648579d522d12427c84f081a2ed423b89c8909f244c23b895c8c8f191c5a9484d928e3c4c5b64749a4562a92360cafd12662b6457b840d0bf1141e28389c117aa1b045e6450792ea1d3c3a48b670a0e251a422c2f5129520ae76882230be1209e00a8f1c8f8f2c0457e893315f22bdc0fd840d23851f0609e8edb04cd182630493de89af2bf44998af714ce262c56c840d09ad13260018f3309911ef6a088b708d6f028435b47b5888a111c26084348f37311c6d446cb802a1b2a3a9d27906d91d463a98750895312a421b84a68f2b4a8c3a74791a09215d23c5c78b0f220b9c1718aa88f232a141758b708f1729ec1718b248f0f0bcc4f8477f85e20bbc4ed4753a2be0bbc17a8b7c8ea32a2455a82f313051d267c68749216d1d3e5e68bbb16da3a844e747498f6a409c3b381370f8a2f045df88cf14951d1e266849508891c9e82287268e874c0c426473f895210dc618472b8aa611aa393d02913551c9655290451509046e08d81e48e4709dc2c6448189022a5c7ea8a828e430ccc9514295852a0c5a38fc50f1c811c6e8b8904d1dc11c564f98a9d067e2a0a387c4b3171d0cce5f583328d8f07bc35146478c8e1a8e361902c8be7195c2f946698c1a148a277c14708d513262919064898707dc4d54333968628c41998b7287f3110408c8456825f04bc2234377a5a226549898ae286c33ca40f343458df23ab219ccad5157505361a5814c864b0c944c8423984720d145724325930e265c95d896886431c5456f42e585d60b8c5714277814e0f7a124c56f040508763368ce2838b0304061802e82cf2c0457e8ad9160623dc50240db8492261a02ecafd15b22c0c95d8a048007000c02e831f01b6298c10e81c514e20c9418f885902ce0fe452f817f2635087600180db14c6017418f897b067229c419280db00060ce45388a6304ee297402e84c9098629b4534821d14be0c841728a611df63d541b0875e843b000c06d8a63067229c42648a6d043a121c537421d81b6000c19c8a71099229b453181f500ba0c7c3b387c514de08741bb43398006036c531827700ba0c7c19c833f064e297c4f78a61040205fc146889f036d053632a814c838b081418f885906720cfc1938a5f13de29840bf88f303890c964f7832514c2195419b814d14bd13460f7836a87f304f46318e3486ef22b49364167827a22fc0b3414d8c22436a06dc0db02990d8611a939081b73f6406d42e385c60bc459d41c598c642ca0c9ca0d067e2c5a0a7c32522a5036e83a819300062b9c06d85d30aae017418f800310b218240e2882d0d1a436c25585f506c2053c30882f886c347744c893551621071600180db0c12155c02e81c506c20ddc06d856d0ade174c2e8805d0006216458983270c4a405456743778d3a07d41b587670f8a2c0423b935324da19bc58143618006036c34e8609038a07d41b587630ff2155c580941515f10716001898a81b741d406d419380062b6206dc0db029e000c30480db1b59053e00182771892183a06dc003029e2b5c001814f0cd2000c0a7898715c60be417081c51402036c56e862502920ddc13b80031572261c571805d112a0ccc3de8ac90e86013c10c8b4509de0fe206dc00306ee04dc0fb84d104ee000c55c836100ba22547c087c10f92064c3d3871b08be036c1c883f9a4722b6a0e2c003029e261c17c870f15ba07141bbc84515c907160018ae30c3604dc10081f708ee1b1c26882771572017418f88591132019435183f9119a07148348ac902e62b6c32383768e2b4b3c589414f829e05320aec327159d053e83a82f9108a053c38782f900ba09dc00182490e2a1c7c0ae83c68e3f09dc02e82f90006092438a88590216040c03d8081212605240f281850c4a0b845a2804f165a282238ac0dd051a282423b8a2a8e1f052402e831f0006216410086f70d4606f408080c110f20e941e346f78402040c03d808118c9053e83a814e8d4713ec7fc81b689f7030406181ab09f51a7636486c3162d) (ReplayFast.packedGroup 6 0x424c836811c8b2b29fc5b4415f82ce0acc081808100f6042c001827b02be12fa24ad343210e2274459415f8386059c1598103017e100c18f808100f6000c170806521261254441906d023a16542558f712686421c16f813102bd16560018103017e424c836811d00f602040b381c3092a0acc085859503ca0b3477a8e028b2b100c849811d063e019453b86172686421c9e88a1311a222ca24ac00304f6098c063831f0216040c08382e100ca105c13a81e505961254835811d27b2165225fc263018e29741ab85a9097d08c611885610e5e1ff481e4a7f935611d45b8494b89c2252a323c4ab2686421c0af8a7d03ea4704791864694fb11cc8cb8bbc82cf059c17c4a7783b60b7c1348eeb201929ce5818ad9159a1652530c25b1b81218e6fd8d0104b636f212ad1391b2d059e085810302ce020403d845504aa0afa2f4d36f1b81045644f90dd0229059e040807b0216041c43d8166854b4d7c2f4416785f2000c13d810302ce070c43141678206042c15280bf010201ec22a802f0006041c13d810b0206059c2cf86a910c74ef413a416784f6059c35882c5057d059e17080ab030e218c1e981672895158e9b7860f0ac5297613180c706ae16a418e81e50d5e0b2413a4a39976a2eb423a89c8936b26d41404a3784722c9450e833f1679222e2c1888b073e282a517c08110f5276e001827a8e470b1418381e48a0f15ec10142a5822e0afa142c2a517c904566e38d8f19f236fc6db8115070502fe02b80bf04f60a04081810b01020a147f9906b1fce1a9c35286a90da6141c1dd8263018e0e4417080650e460db413a825504864b1c29584bd142636f43cad0b51b8d1c8e02b80bf04f60a04081810b01020a147f9906b1fce1a9c35286a90da6141c1dd8263018e041c17c839105c2019416188831f320c5c0c292ad0e46218c2954723873a1c8ca09450784c6031c24a8357201612fe0f282430925125677a85a8850b0a1424a80bf04f60a04040810b0206041c17c83bb0172015c25f8263018e070c13a825527f112fe43d827b04c6031c17c82e10a0e1e5413a825513b6124c12184be93b7098c06381e521a6061498f88aba2e63aa2283c1490c4a4ddc96382b5088d0a1624a80bf04f6098c06382810216040c17c80b905920b0c0f286f704d24ef4308808100ae098c06381850216040c08384cd07f20a14040839d0c26504ca028eb70b02433224ac0bf05020204081827b05f202e402b82e100ca0c7c1598495258e1e5413a850706963d4c45d83b5023a434c6fa813109ad141e140810304f60be415992c7240e098c063810b0dae16a40f28141059a141a3cacb0f26ad141e09781e689af4d0c0af9086892b481c05f827b04c6031c14080810216040c05c805704e20b2c16481e50b520cce77a844684ab0b1408b911903c908de1469079009d02fe517823700ae000c043803f1eca209c17c83bb017209e405f849506660ad414288ab04f2015c043803f07220b84032826904a90cce17c80bf092a0b849de82bf058a0cca24ac0bf046e015c0018087007e3d9417c83bb017206f4058930b260a135c24a8507056a1e52283c2bf05221ed226bc00304f216c42ea86d10d760e7400184d721ba36f224ac2f90a0e4ef205fc00304f216c411b8057010e00fc7b2882705f20eec05c82e100ca0c7c90382b30baa1b4405f828514123aa424a4285a58e09a49eb89da817f0eec05882f90566481c00182790b6208dc02b8087007e209c05c82e1069228dc05f82c9050928de13c839d258e09a49eb93850d8128ce00189b4846f08dc517c6d500060eec4dad00904f126be4d784711369217620689d68e43103456d44bf823a12fa11bc05700063d9441382f9077602e413c8237056a0ae4390885d11574b1c2d88611106e306c05880bf85be078405f485d8e4208dc001827904de3d142aa827904d20be415c82b51eca209c79980b90c26182c283820308823adc0c690c521063aa47c8472185f208dc15c82b50006015c043803f07761c84058879585be1dd60ed88aa8e43015c0018087007e0be411b82b9037a141e13c826905f20ae402b8087007e0e44170806508723b2412ac11d04aa14aa25fc7211b8102fe13a8f53017e01ac12842ff836606b40f24237800609e42d88057010e00fc7b2882705f202e41708065088e08dc17f833303c20b14166814904ea0afc50480bf063e3bd424ac11d0a0d0cce001820b0172111422382790b623d9441383bb00ca3dbc5178a09025e10d424a8ea9097e07941358cd310ba1dd435d811d0f2a0ccc2834a2f88c230cc9bb42ff85f209bc7a293bd05963bd43a3423784f20be411b81d503c20b240a490b304ea45fc3da4237888e1304265844504f20be414282371ede1ed211bc2e1073a11849638237009e0a0c17f81b703d221345aa83631b821d7c4278757191e2f0a17fc17303ba09d411a884d12122d541b18dc10ebe213c3ab82ff16a50a1622384cb04de4ef414281b303c912562238495088928b601f8827019128ae10b8876943706bc0d481e4943347245a24a178d663f7208dc02f022f045c08d4a1397a22dbc4e888cd1779283e0c08a0e94230c1c0d68354941f13047da4a0d94ca2bcc2b08af09417160c1ee4a09888a111c8ad8491235927be59d8a790ac22cba24ac4950869256e4e88bbd08ea)) (q (ReplayFast.packedGroup 6 0x33c2006c00d13791b1e027828101c209d235ecd091d7e362a13ed0ab04f90f1601b806e808f1814a21888d008e1b1c45b874f12d20f1435e8db092d34ed43708db3082a095c6bb494b8a5a14c472848fb8d6a15da363c8b70a6a1814a2185771efa15c42a483c1087a1b1a45bc047112f0b0404a47c79a22388c12d8e388ea714cc41a46bd938615844e24047808e223430280950d7a1d3c6d983c91386164c30889c68e9f10f44c046bd808e223444b86bd008e025415e9443276a220c021926b009e0a04138826f02120e4a35ec04728861af49da469193a2164c4ea4047812a1a440238c9919021d4c0d340478d2222dc023853525fa22b2023d443116e15dc3a786910c0a025415e804f050222b42dd81c307824ebc023894b0f8e111245bcf75012a3df429a82bd0e9e1a4445b809511a3111c0da89f0916f0b4419948ad809e0a0408082748e9f1a444468605288614dc2bb92fd1efa1d3c9d7943b0d2d1a464469443012a0a7c9f38883279633dc65c8d2f1abe012445686910a6223ec41a48ada886006444686050a6e326434c8c3b1f2e4ebc47b8696912f0f249f289c490af44cc6d947fda5222dba3e3c46318c51d4e29a8c4f0ae11d3e1c58ee50d8d1bde04e80cc8d8f25a49d74605902e273a2ffcbf108ea2fa21cac33d072913fe30284ff0bfd12fe42b8f9086f332c46a3436d82ae0554657409586da0bb41bc8817012a12fc4e78da90d8e10344e4807720a11b1e001891286f3205c4e9407780063ccc83485af073a101c03b83c101ce0e2c0174377930a26541bb8fa11ef6265a04ac6c7133a02541bc8dad0d8e449459d46c7812a1b1c37b837905d627aa37bc6c71b5a277440b89e5097e013c6d4869f0d2d1b1e17680951b5a223425f86c7009e273c82889ab11a61a7c4e446c79b5a22344e946bd91064f9a04ac2ed0129187e21d83c08b6f09b499b45819b06095c6e04563a22e20ba26bc0e1009d12fe1b6888d1371107e7648ffc872b3ee434d86a286db0bb46d64279847236820bac1170539057e9438aa6822b225c56240d7883e111202ec6c92379013e4ed82788063017404693f724f622dc0018103021609ec2bb82f9006218940a4909308d607948b180b902be013c754839525563d8410182750b0e160c16180d7240e111c341808d00062ba42bb88ef1c21035e9de83170c2210e48628ffb0dad00c602e806501ae0c7c08a8c73218200c208ac31f00ca00c48608ff30229035e02e808d020e035c63990c107a62b9a06bc2f900ba0234001827b020649ec17080d702be442c2db8ffd04ea144c7a9828d18360f8a06bc08d000609ec08380650006035c4ff811481af42ac1b680d702e90db6855899b10c5013e0af9457011a000c13d810324f6492ca118513009e4c820afcb0f242504565c78b8d13722d6c5c286bd017f2e3c5ad833f147501c619f86c680bb01c402e800305f20ad40af80bf00e201740018279240e0be415a9093053e16c485588271e660efc2b6856f0ba6137c1018f8502ce0db48388611097210e41ef8115097d0f4e7038a611a050db617c82b5000609e490382e1077e15b42b78f3304063e1484990ab0c22019408e86c10e9e37d20b3c0031459057e8808041016249e4043405d80e202fc14081070206042c03d808105f2481c15a8a2f00ba09ec44192c706da14e40af8167087a41aa0b3d101020e0194456816682bf11547c2824302bd059e0788f531c0a059c6fa8e071a06171412d89d882cf38140b3899286db0be415a8883258e09ec855920708aa0a7c040807b0216040c08382e100ca0efc64c85351e0e3b9c869836d0262090c1e9906b20da10e408a8a730b0237021e9c11d0ac637d47038d0304b6135a0b3ce070b8a37d20afcee70ea50176140810300ba09ec0af8ad104e9057e05f8071050209ec02e82231e0e41ac21e83be80bb02fc140810700e2481c152810b00f60be451783d305c2184402e407185f202fc849815f145a057c13c81670dee17442e9856f0ada057c79980710b3e13c478581d503ae1ff47b7889d04ea080c2c4845d058e31cc1ab82be80e3059c05f90ab0dee17442e9856f0ada155c0af88271e660b8403280710f8e04749ec8df504d2227412885890d0e1d3a038c167017e42ac37b85d10ba615bc2b683bd02be3d9479980650ffa2274255855705c204bc22e86170c3e0b1c15f831f11a204741a7897500e221346fa4071a50647745f3807113cd23463da8356913b0a3480a86ad1dce091499685b48ffb3ccc165826f05924ef480a8ef50e5f0bfc1ab46f782be1bdc13c47278baa3bcc45746f782be28b40b390090da21aec98580b111e202fc855815f05c2047403286c10ffa0c7c37b872f144e4e4c39347fd857e218c146874fa1ba1bda397cbcd13821d3a37bc84d099e27043a786f71d4627240388bac8def244c0388954897f37d46e88deb1c0e377c2878d0282cf0a040afc2f902ce057c00180bf04f642ac001827b04c6031c040807b0216040c083859b097e079416482750d5e070ca018a0f2015191e53e8bca897f061413b415f85f202fc0b3800305c2057c13d8349069e098c84980c7097e37d437b8131010201ec083810b185a040c201818f063e000c0328ff30c8d12fe7f9916e82bf059c159808100f6042c0818003017e057c13d84bf1bea) (q (ReplayFast.packedGroup 6 0x216408a805d008e25cc0278281078e21fc836906b01c208247f38043087a0f0c35481e500560ddc36393b5013a298c5378a71019a06d41608d9e86ef088c0a483af092509e636a89b4822b045413c8281009e05bc0238209207e21fc83580ad0972131c292427980ba0f2208ac04712e6017602e816f15cd01760238115009e14dc02e828125fa21fc7f9888c80bb011c36a8f0b06ee017463989f106b501761bb80470daa05bc42c8d2d022a011c83883770582000c36a8f0b09f207540b7816d076e155c304843704f211a44c28b3b14be2af4495805d15810dde0238115087a41c208ac16f10b2011c1e0816d009e0e442a48609022a21fc14085bf0ade13e40ea89331316299c0368cd519ae14ac2cc91630a0d0456023816f10b205b430483c10a92013c4b485e1050215c41048fe720da038429a86a9022a09d4030837701823e9a1bbc2c1131628dc654411582de21640b68969050215242b88535009e038402382090c1236b464c809d19020454061823989260fba08ac16f0c120b041bb8379195208e408a45e180061b5478580ca834f2744489840f139105be0238981034e05bc97084650501069e4c08047009e069c4b885e0834f011c0278981034e178643f8280834f240402381a70daa3c2c0018981098b3d2467b41a7808e31cc2b6856f008e1b542cf81d31e1617440278263018e13141ab90150d5a01342b780470daa17440278263018e15b478584c506ae40541ad8245040617840d3498182da13144b48981008e013c4b8828120da4a6c5518db29303011c0278981132725c41404981808e41b483583c9252e06d421e89f092d3011c4b485770deb000c37a4969808e25a40018fe720da41ac3549297036a22341e085490ae214d44f84969808e1bd693286f4898b05b426248ad809e21fe0708464875b508c1d644c5898a011c10484f3098e011c262906d10fe000c48088ad12d231dc5518e3292d325a41e348ad93f6057c719487f808e3fcc2628047009e038410480030aee04347f386a9111a0f0443f854905da15c429a82c0911b010c40b80cd013a22b243fc047098a000c2bb8fe70da60f042a485711b5a14d400182c11b6622346d090d910fd131602384c50c0b3bc414044c58c0a011c26286f48c0b1814023828112e7013c4b8c6d520111bd683882808c0b25c402386f513f60a0436a85d1206a13c414f843d0872032c302497181960b04494c2ed10ad1bd606586f48c0b240430246f58dea162415248d18442013a023c16d008d1bd637a885685d715247de42e385c62d8c1758b2285cb0b8c1728abc90f3091c13a47eb95ee49dc3f588788dcf120c3734897a156013a023c897008e18246d648b7880e03ac80348a59fb62b6244bc047270920ae26c8202902f14dc7be43ad9eee0eb490c855105b91f1e2dd87c6900b43d46d645818b02381a3e3c0ed04e9158e486892905e6248a023c04728110256821820280ef1114223846126ed011e03b809510d24ed402385890391011e0238077012a430443493b50792000c75c801d078e4d24653409580ee02542b187c70392510a3e3c2691891158e03b88b68393158c9f34095808e07247bb8ec90086000c79980951892088464e93650dc310ec16041c9812a1f1c7648077008e3124312814904de0724160853b143620ac1bd89f0839302540e492c900ee18441e493a516821b823e3c077276a0f249d2474fa7062e22302c7c71c6638ac6548d430a623e8a2c4c269009d01de03b811c89333aa40274077920201dc04a86111d9210e4213888d139e071c6d7430d80da2562113c85d0ea101de4808077044e0c3486092231eee424c76488a5221a111a186c227008e17442e980031e66126404a422780ee011c2e885d30006025411381e706f6162418688d105810c3675c80cb02fa026416082bd009e4d941c94227a83a146c28585130006025435682270992027475c83c1219e0472113c003013e3ae4160800324ca111a03bc04710ae4f9c2e885d30b7e025403b8605274a1d3c0f3830d1f8242744028f531d5200748c182268e9f189486046058ba2174c0018f33093315bc2b6820307e60af203bc0471b52000ca0e811d00ee213c4ac8cf701ea32e2113ccf7275e4f2c65c8da71b4a03d48b34157867a0c8c4d44047812a089c3088157288600640238605276a205c24c86e105760a3414788970e9e424c7648061087206f40e282808e9f025486083c9051e10f41c5874f0379225e7bc863308e2225c7649083087225cc705489792e20d1c4ef4499812a089c0e4811c844f089c44b427b89323332113c22704f522de9da94428f7f007400f8b4f0055089e10980950502013c1388227057a0b44167828f051a16ac3a7835700860cca113c04702ae510c441856282af0254a21804702ae1efc29a8f7d19324f2c37a822710ca32023dfc5350ae2151c7be87bb856e0b62113d19b044e12620abc15704f73ddc08e4157812a1814023815704f60b023a7c281009e0884167810918ad09ee04a8f7519321eec15e874f035e06a413d826f07251d3e04a8f7d0a6e0af4168833313e1055e7be85371932055c15283c5a30a09a49224157853e0c7c4418c03105e055c35e862f220627ac3bb87730e1a1bcc3f2844709fe12ac2c987bf1a7e00041e246f5a7961bd412d8cab044e) (ReplayFast.packedGroup 6 0xd4c0d684c105fe3c7c135826f244e153a0abc14d05f204f422284470c461cac9bd8f1f1d9a0b1c22e81568c473c2403e86228e57053414282f925c20b8422384ab0d55188e78481ff0106188c43d46ab848e415a32cc56f0a751546416930a885b09ac76e42538aa20ed2123ca291675053617b814c84174b8405883c9009e05940b180830b623bd43a34157a5c24c2c1e4804f21b621620a6cf33130215bc01883c1029a3fcc22384450996082c0a492e328262ac4291815705664994566415780620f041d293250292063c14f82bf05860a341238c850d5609ac129827b0b02055c6988dc91b6e054c3a941578e56055c036898315022a2a129c565270a3702123cf33008a00bc43c804e8417111c26084451e663c7c15f8349035a06cc01589652692082c1fe85d303b1082e25f89fd1d52094a0a6c42d0566260401883c10ade15b479980cb008a053431280dd074a504c558837b005e0d5c2d4824719c905362168445088e0acc4c08031078215bc2b68f330cb2035c8b9814d18e613e41ab81d319c9053610594330da205343df896526920ff40ec4659856600c41e0856f0ada3ccc25f8ac10cb231cc36a8ad106ad196625f8f330416013c2e98ea9113a1efc4b2442d930200c42b7856d088a4ef415f865926f60b1c14685f106f63ccc2b78523088e0f042b680cb008a10b484183a500ee352401786d503a6075c43c888b22d202aa216c445086a22c406b842c95e32c0c5028ad90f662bea4c0c981079126c64848ac513612a06191833d1501282e50583df07ba0b2c43c4aeda0de222256ac94723ba256244dc5130446434c128889a95a3013c80a82cb113921660b2816301061d1e3a390bb10b12b3617f80dd008a507a4feca1705be07840a28b0912c910b622284471e66082c21690bb00ee1efc4fe44ef804a10ac2774acb8a5a0dfa562c1fb1df91a8e19e86a295870cf48184abd957a47745614ac18d664b1c16f814526911c863908ade94ff1984266462382ca29fa210c62308412aee009801f07412ae6846896a92ab25642388954956f12cc4af40f783f2435407b4825904a256255aca6114e62cea2f9c4cd085a17ca559cb33081a2ce2557c965078129de53b923a947b10342388bac845308a46fc422d9b52330c1168df88c7b0e7c47b436186c218f2483c90714790d0e1a18ad48a571304295487981ca21e2475cf33000623aa556c21319352a8e29a8c408e7f195c39f44e989d20c6a378c2050de1288610a90728e9b07bc3a649fd942625921d0c3a113d507c60f8926c833b2a6c0ce819b19d50ca61a08371065228822dbc5b703cd0d0e19a832906862d22410c82113f92a760dd817b030210d254dcd431c5e066468743eb87d64dba455c8ab0f8d2a469b1894683e307dc0f8432f86e22c7c1978abc951302d455f4a8784e609fa53fc1630106319a155ca7f055631a469842ab85560aa46a04a7f9b4236d41578d2e94fb020c53cc07d005d0d86353836094ef00ec83f4a739b5237f41558dbc94e33e5427f4a619cee392431786331d011ad635a83c894bf07ec96d4a5d8d4e4db252bcdc125d634ea521d2a908cd28f69a08bce945f4ca45184a2d881e2ed2514cb3908e22cd242ac05510a90da60ee8369080510067548b450801284e4ed87e31d5d283e84d81b893ff27c421b8c0893e3119c23486a724e927a669c80391a0120864f4882093db0b1c18481e693d7276c203461d8c3a42424f4c19b033a33b24f3d28d1795153e7738ec68803100c20080eb0a9d06de0ee81d7036d27966e28dc10c563722151c2a31a71277e3bf89ef0d1639ca4edc0e717c527667488b8a938f2ef48cb8bba938b047442849c396b60cdc51d4241848237024dbcf1704e926b624982de8b9b173401449a999f203d46de47a98f52117a174cee705d1260e55b8983151126760c084a2932f333c709822b1ae509066ff8d831bd609046cc4993807634021b0c6ad0d660d824c0c2f7006125de6e18d31033233e23bfcdbd1bfa0abc69c42e785e225da172c2e505cd04563bf8b7505ea0452355c1b103561aaa38acc8d16110fae1f58a2914611206521840d14790dde024854106ed0d1e38a848086430d1c190497992b202d4527434792f22dfc1a38a3492f30cf419d8a5692d31b44519494d87b600ba173ca6314de0b9c52f49438a321a2227ed27109f916662cc8e528143028458e4095870a025217dd3d705f5158e2b1894312d5158e19d8e2c87b32d0456b8acb064e2bd21d1c3a314c908ee1ec823a82df05bc2b148a195b20bcc58040d393a626644d5896f0d92034c450432d865a0ce24a2cb1316fe0c8c5ac4943867a25e24a0c9f5016a249248bc6a92875242e4a28b5e911b0f5c017441783c2105a43ec1d70371216607481e48e57250419e872a908b2bf457b840d12651cae4a683231285159686e92508a5710bc90e4525870e21f463a41f183f607c448545078a6247f479743af93be27a423889ec82af055c4db833113450de65b88b6d08ee26aa1bbcf5b0ac90b8e303860d040501de222846300ed062680c82030c3a1caa0b7c16f05de21120b7c91105e2245a08ac77f135903361718a8314f20b9c54d405da2ba0622023c16f019a29940b6805d022a20140238377019a05bc4c48ec9086e41aa1bbc04f00ba264c02340cd82de)))) (q (q (ReplayFast.packedGroup 6 0xeec98e408b86f20a02044c08900f2022a162c0f505890036006831291ff054c41a48f79d7600c2477cc71104d231e0818b5689bb00fc93986cb020a1372462c6a71d8d13be34a83ed89de0fb2461c90906d51c76353871c90574adc17c467f8cfe19e426f882a912b19549504893941e06f2445c1cd01e6068a43ad3e50c6618bc7094335866e0cd4502456783ba05fc2b34691837a1a44502485f80063ccc2e98537076e15242a982030b06118489083b290b3216442f414d8006053232cc3ef0cb121ce03c828090db0bbc1b5485f873a23f466884068b9b0bcc2e64859873a1aa4359929e90970b843f748378aae0f1a3f7c065008d1c7e3f7911088532abc1e4437986f20eec2144379906201e41bc80311b590de638f8535000620c4083855700ca01e4018883710ae4f9c1bc88479fe641b46284837821601e4423471f9062042c03c871f106e211e9c2889f1fe613cc83689f1083612e4578483780063df497e8107020620c42bb80810e3e1b1c4f9804f00f200c42b885470d3231f447b806510ae20dc7f9906d06ae090c34a8f41147120de001855700f20de626190ef28860de453a938c8e3f000c7be92fd0e3d1fae03c800316022bfc4c58a6715fa50143f5471f906201e48808107000600c43638e4f1c8a344c71b8e3d13e61c7a418c079120116de84e85b690334f9c407c60f1b591f7e03c803086030c0480044c389862db40fa89ce898707f426146778d8619da2b5c08d008d13de25c84270ad613dc35692be8f7f0b1c0f3475b802e007c0444755a04622c23a9c3a708d9082e0ee820a8e8f0e9c1b0472b8b1221420afc15f14cd1c4e33584ff0fbe3af2384ca6314de25ec5fb8a6c8df3109c59b46f18d4e5132371d1cd17211a463488cef13ed1a466a58d1903323972345c33b2685051e1d281468d13332c0a98d3c8d0729145b18b9f110e2eaa26bc4d7160119c603c8003280a0e7430744d780f2000c57e8aff13162b642128af8858b17143384085858a02140f2437180f2000c348432f8332349a0a3c14726a101ae06f80e300d6503a194c3710652135c197465982ea0b7a303d10515c917ae06b91728b7b04e40b54567a0b209d2299d2d7287e17aa28ed2c721a60ed2156c0a7055a1472288c9c31651127e81d8e6a88571a0c7e543a984b632ea156c49f07c508160228818814b09c47ae4085814a0c3c8bf817480f3211c7eb816300f2081408181e5009e0214384407980f2041c7eb42998752424a14aceb7052909364c788ea80f301e44234169855a44aa042c263018d01fe5d78b670f662eda03cd16b010a000c2bb916b049a01e41028455010a058c08181e50532000c47783eb1b8901e6102916b207e01fc03c816305c205a41ad82b9088e111425c8510849b45ac1268003010a15da126c53308aa45ac0b182f70ace0bdc8b5808502c608140018103009e07943ad829908561334303860d0eb219fc33c81e728ae23dc4cd8a23049910ae0b48205088210ac1fc456788aa02140b48003088a10ac3df82850e5514ce8b5807f02c6081417b8103009e079447f81828a23106c3788688849b43c451d824d170d135e564832b140110a60018576865b3ff413a87c726950c1e29986e2830f0f5c41b418386a20c2c0c18187060e439481c432986520cba0b4c169108d064e0c9833d0676296a0b4c169020e05a403f807902c60cb42148a2b0cb110a60b4807f040a0cb403c808502c620342888709185a10dc09086f903c905a61968429040a05a44498895009d10a6418832c86d3437c7a982510cb6128214ac29504050d9e26b810c804714bc01143458ace2af2196c2051f520bdc1b38455000602148808345086e01fc03c8753040a3b24196903f101a142428583b302062ffc1b4899b13bd0cb63a98003010a44041b38455040a040c5ff8299065a20342868175050a27bc6e2436785ee44041a284371d9202143a98205000616f41b3871306aa40fc214868b11de4b02389c20502060a645ff45bd868a021403f8163040a000c16387131dea2034286909b17ea46642de4713842e08141aa8a11052e1be45ff434585ee0d12378c0191096217c43687b310e51a262d4865997ea013a1a2c34508aa1d4c221816305c210ac32c86888857021403f820508561be43898ead0de2061c76088751d5243da344c753088611543aa80850f7e50ac269868888533c644f78e04868b0d6c3a9844300fe058c1708659085210ac1a280dd258e2fd41098713030e0d421a2c205042e0a7418383448cb3081481f91010ea6110c04280030f7e1a2439587bf010a000c78c92c1118a1d1c3aa86588d1344040018e030d164ae4705874717321a246ac47bf842e3c7c3aac205085e203c38942a39b2e0a8c6de4299830e0a623a9cfd90a7220347ec8205202643ac0864747a5722e8c2b08ba48cb31964461472b93de1a2c70246898ac217144098b628cb311c451f84af1729117e38887a72006474c22f462392122b122a7c909136207cc4a4420b83c204844ed41578eaa0d8a0a6c14d1e66111c22281570da22e742a884cb0d120be432c8351009e082c2d8845d20463eb43128435048a231a0abc14d05f211142238f33027a055c849804f0a9e0d6c78482ff0106507a2a7d2e10c4601da0abc14d05f204f422284471e661964027815706b6) (ReplayFast.packedGroup 6 0x24e403c8990945350ec76f4a238a6a137c1014a118a5a0544154819b10690c4e01f831289ef13dc3538a10943f119c52e846894231a944d34a0f829600c2500c2cd008d27f60418c5487df0fbc0ba49f9a026101a24bc6af092e3aba4fbc1f92745060e0ff80791e1201f40418c670fad05f671a817d030524562fa8f708237080448a811b057d240e364890312211c86390892e905320a415249f184e209fa4efc9df0d1d096667482591a5527be68481991c1d277e1a886550d0d0286050909c845336a41148d6881f703ec70849c3923a29242078a50937f09c494e44118822289a4ddc6d10ca613624d3d0a3084e47d24d1c0031e661e941bd82e28dd33c2c50244bd8446013a0a7c4bd029d181e2bf86e8829f28140a7860686db0db466f43858d5a3cda04ac5b1070a15bc2b68e690129266e4cd8003285923be47790a4892b054c24a41f783ee07ac527497b850642e24a1c1ed03de26ac03c8946923307fc63248b7827a3b6a3ffc0410ffd21ee43b8a1e8faf07fc43d400f8332003a350c5af215622da33bc4e3139e0c361868aa48ae700dc4a144d18a6e15ca245cd091b92096c70a43ad896219140bb81ef0ece1d8438b875d0fe206840d1848d091619dc7a881130b261a821c1c3ad12322ae2092c1110249095e36684d080e7095c6eb4049809201cc31587d704562de2153c2a707050c1e01e83068e971d2c8df46e382a600d4371471b81ea1c6a4a1c22b27fd2506236811c8e2714bc389491183de455244ecedf020e23ba43ec04d010d21e63ef828090db00c40b2859e860f0c1c9144847886e1a3a418cc3b029920a67a991b718363ba2005c0f500661bcc37e806f00163b8a3ffc0570772022212bcd7b04ae36da3f5c40b24ed1f8669c803519850ea665583a919991e66a2b82de8d1b18941bd45198a321a323c3d40500062112051c0a313b60f823a9c2b7234d1bbe04e8ee48dc704442ed919c855f044c157911b1da5009e01388788da714c4770462383ea21b21d0c02107411216369848480b3016484746218c421d4a2a7c54f09c2188a2f8c3790119158e0fe84e112ea01e452f45418b622272292c5290a49025622a809489af08047fa43a180260e8202ec54900b912ee22a894281b7158c06d44ad92f601e449044958a62434441444858ca612ea20cc57f0a0d105e4a08a66875b07ac0f681ef122106760ce8a9b1a2a065c6a24393971e12b45c342ef80f200c4177804d075a424a177c04d00062d84001804d072601e44dd82ef15310e4e026807900062d8403289bb03ea1b8c86090030e221d8c0148efb17450d0e0ff8c2c86032b7c5898301159d0ce619c86cd0d862f4a19ccb6f0d7e2dca007c039070e1ddc386800f14ed02f601c80bd032e003e007812686633a74444432d93060a02191c03f09690b6e00d8046819f28140678afc85ab077443e405b9ffa1f1c02d832c857b1e1c4fc4253942e406a121c281009e16c413a423183fe01e4799808300fa058c17f8c2c830707fc03c8f331c6a417453e8f3c82070d0c081818282f707fc03c8f33037606f479e809b02f600fc53c4183964e2b1c1918b208207198c19c8331067a2c7a05cc26b009d02ae3ff8aa48103011c026c7df009901ee4108a04809b20c46d98079030602e4055804d1062041c085810300f602041bc8d8d19ee36a40788da50486357c6d885c50a5212141188dac8487357c0788db11b5a35dc4d18215015200bc08c89631b5508c62a087d90fc21f6c36d87990dba3bb48ed8418830720c405dc10719ee20c41bc8183017508666d885c51b5102ee1bc88311b46252c0788da9017613844188079000643bc6d641839b5208c46d840ab906201e4083810b020601ec040837901e2085c10c80b901560af49f381830122046a0c1d3b319ee42046d140ab843220c4026807b01020b5424c821700f2040c0858117005e041c1bc80650006094c1da813103b61454055824302ea36a40c18857063e0adc423811d09290b560268f768487090c02742539eee094c16e4219843220c403d808106f236c46d4810302160af408380f113450af610b80a902350aae1558b3a843320c410c8da8846317146d942199062041c9f38379030736cc0018aff0b8a36c2026c003110601e4083804d106247ac0c1807b25ea086403280030fd6299c57f8b01270a4b54377823083070134418810706f2060c7f991eb000628145818a6715b22bfc580833f2791060e085903e809b084c085810300f60204001804f110601340c181db059e05243338ff305a9013602782230006220c03d810b25ea084c0408379057a1a9c352864f009a40fc1c981db014e0b6c16a858d255a17c476443938006020403d821311060af4026810b207e040c0f2814905ab20c408393e709ad013635285a90dae3fcc02642bd809e088c03d92f504260de415e8611255a146462d81e705a24e5a15ec04f0446000c441810700f6042c97a8213020602041bc85a903ca0e4c20b82d50b064ab4101860b0579060e0f288770305268e6d98cf71b4a369c2e2916685eb268c17782f5168d268e4d382f1134521e610185ed10f1181603c86049363066c8ee498f899e21341788748930701e417c4981832e28124b2d2fd0d8d0a861508111137d252617080469213066c09445738a920edc2b9431386f2)) (q (ReplayFast.packedGroup 6 0x48b406484d7021201ac556415582aa20d2113c0031e66182c3098522844339ec3368e7c822b0b8411082270ba60bb47bb800302de3ccc785854f0ea2013c304856b008e15b403283bb0a8242ac08a847310d2275c42e86cf05ea3b5c7f285c2822b1d4422c944f022911663a88df5081a1d02113c0030ade15aa110c2e1000615ac2e9804f044218242c4800302de25240ca83bb1e16424c9ec8b2b044e4f5a1e7c379008d034626580d105d90bce009801d11a21d0a0fbd051264a1d3a06cc4b920e100b652980d903ee000c48e82f312de07cc0168a4b08ea27d403690030e221d8c8aa8a3085e707dc52982f3005a292c001891d14620f3c52780d90bf210345248efb0ec61e9c8ee84ab1c9a17d40278b2b07eb0e442378458879f4b840fb42f383ee00b45258a5308e216320fbc02d1496294c52881f708ea11c44b78a4f09ea2954518942b095612e42358645149907de52989f511ca294406c802d1496186c81e88010ed228c406c899f0052168448e40d994621f3c529402d9476294c016891d03ee293c51880d912de0bcc23b8bf7093610345288a49073a3cb40f086251ddd07de63981f6805b000c1e7802d0d524b54474906d03ef29541fa8a04805b27d41e780031fce23a496a86af14a601e44b78a4f08ee07dc52886c5090e49b42558a31005a258452c448780f225bc52987c90ed2121c51843cf94a6000c52886c500f225bc2d38a4f24ee1f243b483cf13e9169e2d3800314a221648368a4914aa16946508a048b4f01e44b7800314a2294c3f68769269e28c22d0c07912dd11ae235896f00f224740fc8a0509d7164c561446b83ea0bcc50285930d450fd61fa8a5100064b8427c90710daa24744b78a3103aa12ac25c870506ba1b0c19e8a4d0ec61d9c3af87610c8a1cb43ae87f10cea17d452982f31ea2287423587cd0b4217542ab89f500da08ca235c4ab0c2e11ac20d843725ce05349648a2487eb21645248a3101b225bc2c981f5067a20fc48e906b095612e48178a4c805b07d4179938d0ece1f1452784770fd613ac016842514762924525839d084e24121e7c623146103665188079123a036403289f5264a29242d382f114a503665298a310f9e1b2403c891d03f20dac3b3878f079e0e441ce80d91492325c52843cf8d9201e448e81f906d61d9c3e287630ff216d4527813f212231641e78a511e6212ac59b88370c2e245431a43cfa5c2293c0b690131e7a0b8451883f5079e204a1fac079123a04fc20685cf14910f3e9708f8b027e214c25590410d222cda06cca530d9201e448e81f906d61d9c3c787c50b6a293c1c8839d1492169c1fa80d900ca0f2c2558f3d0d260f3c59b469380ca05b47c588530d2319a434682e28cd31b440a6838918b516d697088728b4f03542d388d514a5169e1f380f1138610342c6d2e1149d146606a89f6897b074c2d340498456012210fc543043d118e08c84348867109c23182ff0999108615992c68813014420442fb81aa1d32169c9c10c750b3e8e18adc852f198c3494289923a2adc4ac42878cae12942198888842f0274852415780f20ad417c40ef87a61a42066c0cd01de011a066c0ef0c1a033415b85e7042e0b1c17c893700f2148c14486b481df1a1415b80cd009a0a246a68297060a183414380ef0d0219ec18f85e70506085c2fa804f084217b4171893713da0b442da8bdf23260e0c17693e702ad0ac663193d8819b0b3c49b82d3058e179c15b909b019a0ac414440cd859e179c15b893705a60b1c84d80cd0563231c02340cd850e1a1415b8d4d060a0b3c49b82c7056217d42b584f5019a4f9c4988aeb15ae2bcc60e8e4c859f013c10b875885630adc76485e70d0219ec84986b90c4a24dc10b8be10292426c342860d0eb2268c3f1827f063e01e47e28c630e9e266c17d4157940a262c55f8ad90246055c1584289856e0a24077835085130a2415b83050a72179c84d86850d0219ec10b82cf097a09fc21087c70bda080c2c6843b142912f629c86810bce085c29189ed18660d0e8808046851314e414482cf85860b4416785188513179c29c867b0d02013c2108026850f0a041448681042e0d0c49b82870b5a0b8a240c48112350d0e077867b0d020a24887914301620c1410b85350ba211744f682db142d0a262f382b701de450c14e427385123c32077c5e7097a19ec1a78681069a0a74012801f028209cc50d80ef0f7e011c854819484e712f41a682731ea6179c1a7829d004a1a14710889303ae490449b82d1048509ce25e86810cf60d0c3df82810bce085c33440ef84e603bc54343438bce12f41a7834d053a05041a1893705ba09c40274343897a0d342f3834f053a00940a083431436092c10b860d142d092e135824a868712f41a685e7069e1a1414e8017003e085c1a18f65008d14662f38217126e0b7429189f0897b183425e40ef8b5e03ba25ec4cb05021b4444a8c871c1a179c10b904f0a32297c0ba81ff05f212f252fc2b5097b12f416e4a5d814a013a26bc10109ad296e03c81bd1c1a05ec7c392031e1126be0018f330a4517b613180c70bd922d6136932a8f1307740db8685037111ce5bb89af08e61e220e8c8b503a11f3645a87cc926f1a0433d81e6925b24bc49c892d126e3a248534a45827a24622efc5df1f5d0a4e149835a947f1a9436892349457) (q (ReplayFast.packedGroup 6 0x26ac06c89cf0d9e064400189131df61d9c3e28227262a27242d78c3301b2273c4d58efb0d9e089c8ee87630ff2028c2fa89d304c242f44e540a3907606444dc80d9139e26ac11391dd09563bec3b387c50006244c3679315139242dc0e380a3029a36b2051c1811d3a41a41c5838926163b2c576852b07aa028c31e422781b2273c4d58efb0ece1f144dc86cf0322000c48981f9023a089c13084ed0f0a213a130d083038d089e06c89cf032226ac41d8227102612ac29e81911865089e36880031de6213a0fbc33d1315064606c89ab139e1b3c4bf8003122620ec4e989010c961d8c3b387f90f8a26e42b6856f0322272420693151026047425582270da207da113c1c706d242da0fbc56f0ada155c4168c5b134617d430b8634832326ac4bf80031226273c4e9864b0ec61fe44808557107615b42b7822703ee4e748ee81910bea12ac62d41f783ee274a113c9d30da2064447e811c8323273c4d5883b05a6477430d84ab216e071c4e58181050d036600189131356274c36480d9139a262c36a90711e1612ac290802c8157164c4c540878156021c16e92e113fe24044608dac8157011c88080870daa06442ea9009253a08a2043c343044e064416e80b1261630cc0438aa9154a43b45309091087a10ec55080ab08e239c2043c2dd016206441168003045221540208055010e42441c48227186609843c58dad048e2fcc906879a84c306441168041000608a402a8087215216fc4758855044e30cc13c8a450006015404380b104c109e625082c1057610f40bd828d07d5089e0c885d1044e08b411381910ba216c42d6900d0451089e0c885d115522984113875117e629ea055caa5155602ac259921d005906461a1800304f202c4404800303221d340b6874f1009202616e88090e9a2a3a404c6d525c2167c48081d51b5a11b4460474d85ba000c1a185a783220f1a16ec00310110646020819113b2169c4cd4191982201040c888f30e921d3479641919822010441080b105ba01f48488835100220dc2678a3d17762ec406a898f215234bc09e8190907f14f46194191899e304402080651e6621341ae86c903f203dc1b58767123200b40cc819103a2113c2298e3f086e38ea41bd0a91e5920d60208c1101620b747998dad103e26fc4c7878b218e27aa16ec6f700a6015416e482192a6304413e480d85f2081c7d448099822011a400c95512b91fb602086f68fd7027499c47e3804a02745ef43f187e237ea340c107019509ce33d8681014a09ca124c56d0491115e19884568f9f174451147c99326373a3b5c5d90896108a064c0c9197a00cc67d40a793b600bc0538eae8ed328dc1ad810a8eb31e5c17747518a72179c4d7403999f600e469946b78006155c4c79353099d197e00184dd008e197c00192651fa24c2c05889a305720d6c77f92068cbf000c9328459088d029e05381e487032764a2d942c820b00740098105020e49cc1c0462d95c2000c497448b95fe000c49943698cae487a085c48b087a197c0de810b0c5a00b2085c4a1091610f43a8810b0cbe1f7c0de843b2202254c985878720ce0a9435b8369166e370a3a8d42b0061197e44e84a0891712843ef84a10216440444e865f1b7a21141e9848b099e18ac6e2465f90da1b5443c44a18ffe440402084a1071e14e415544a18942042c880804d1b7a3704155843b087a06f432f89ff20e250ac207465f809a042c880804108aa254c3a8930b00fa419c625876a8943042c88080410eb201346de82ab087610f43b489530e924c2c0ef865f09421b940bd876b966e263c7174769809a3fcca158f248eb343ac155475192a6047405884668e9b07740eb90a91011042e08583b9112d1d0e0eb94268217203428585390e861d346de804113b2042c573474d901a14e40208537055600c403c8f9b0d524d6a3a1c0410e83000c2d3462d887a2082187c9f305490aae160862d0555042e08382a5021601e4044927b0702094418782bf006224a2204c05708111cee9008c1c8e0b05b422a873b007e315223ec44908f91bde43e80888043004c010801f2666301235cc07d0106304a351c563103a28d2349c07913710b160198529058917c62f880468a4305dc290469193562744489902b139119d601e926887bf10f427942778fd209dc1ef9403288e0792337c43d0d69188e4d589d510922732305c9ab13aa1ecc4e644f7897213da26cc4d90ae9096612c8d3e8b87000c26845b5921219bc53845ab820e1daa252cff909491286250921d11f1124e06084931435169e2d7935a8613079c18485e28b431d24a2d88f28b1b16ac0d78c6689632e1c51d84b1171d15065a28d6c8a472034284910a890f27ec923446fa446121c237810102120ef41db852308aa0afc16082c3022e43240e24523890e11bc06081010086286c25ac04f04c6031c2494487a446010c23781091fa61bdc00183bd0a6e011c164896488df488c021925308d60ef475c804701320afc1618242881f256c51c840f117d11ae065846b1e66488c1de8043009e03a450d80470592124c04e824288d7009475c4459808612d214ec0030ae1002643480088497365c6e78dfd114e34e20bac3051902027428d824b053a426c0ba80170282318c79c42f581960d6c05f8f4919f1032601d8037195501860308aac80d7010c04f80610426) (ReplayFast.packedGroup 6 0x199a13cc4bb036a316a132c2f70c9d072e1e181cb201508ee289823a84c33264174425f878211bc1e34257942e26b211cc1ff247d08d612d8980844f0bcc327421984de2ea45564205903630ca101cf8b0d1a0d841718389029907de8c585051e2107b60eb878883d71a941c241cf8b060ab20e6c1071e4d050e00a87e28073050c01c41cb80861bba0e3c3b90a45069e06687f6834307ac4a1401f803e0e820cfc5150be5064623a845e828f058c10240138026051a0bcc53303c9056ea018a0a81f703ec6d941458a6a19fa098c1ed111504ae22a8294824716e444d410d820e1372075d315175903460758079253603ac00184e109560344095810d14762d6c5c586930ca6266c27284e304ae1d8c3d38123038618443cb83910886106c21393cf1709048e0018b8b04ae1d9c38b87630e222ca428891ef024605e40cf8065170a02b421384a4825704343878a3a821b13844cd80eb02561e5c25580d103021abc29588bd257a0514086412b8956138406880eb117a08040c0802b13364af40a0810d838a3ed2075c0d109c2266c25589d901d6194c2d790890f4a0f5479982e3137620fa075c4e11336276479980d109ca139c27184ab171e12cc016810d170a03ac17084e116b60dac3b1871102560bdc0ad412b85c202aca0d900281d7266c79989d9021a06042d7813126fa04ac07584068263266c79989d9030216bc0c88407070203ae0eb80eb037204c416d41918a123ccc08680871ffa0eac023888f03023a740c8803f242e51720c8c88d142504c60eb81e1190e005c2c690948257442c023410d8b5e109c90f86ad0d4a0fec1d38657182a110a068c39309c2266c27284e709c612ac5c384af005a04344ec804f215622ac7fe812b02920b8476d80d0825736b45478b5b02561b442d7894f0262028c17b8eff10e22ca43ad935b0bc6004c01f80410a2e3c640dc878907f209cc3c0413186d61d8c38888bd00da501c80181cf02622e1407b82990d1a458c31080ad185a0b8c101838d088d04ae4a78b8709c2075c0ff8b0901a202ac46183cb22e6501c3b38f55039604dc3ae8b4b170a1934764841b091d043645e899b01c6043475784030d521abc2a685b305c61a1a086d173040201e40688dad0062043478180c30a3e2b9c2498580823701e479986b9010610b418e40d7951224fa069c26d04a219440f340b381c601341ce8fed0b9e0f049168bee8157028c4e880d313aa02cc4e789ab098602ac01690b72042400419f89130ec21d943f887e7137201344c5859311ba13ac856897f008e269431f869b139a171c0c58557079212a49e1804f178e0e2c33084e88157034c4ea89ab03ee02ac06b8235135602cc4e780d313aa028c4e890a7203a3f6c3b089130d2e1cf410080e3032202b44c5859304bd02ae06b823513560d7405989cf0146274406989d50d7e12ac0e380ab07ce1694205859b1ffe26747f7863f084e26944e58327214e289c3b3875f0f1e1d5c3e6830308a207341fb40ab81a6275405189d1015626ac06989d503ee02cc05189c90236281c48980d313aa273c4d589d10d7e429c9ee84110ec21d9434d87f10fce19cc2e4862b13a5046e05989cf01ae08d44d582010236038c85387610e7a0644056825f1315035e05989cf01a604ac06b8201034212ac96f81c68343035c10081a1025602cc4d589cf014627442e589c901c606420d0c0a313a2034c05589d48323043402689b88257028c4e880d313aa02ac05984c31356028c4e8812b1392421c2d2811b1fd504ae05680b31356273c05189d1107604ac4cc86411226080406180c101c6262c1328239134904ae07685bb0f8e035c10080c3018201843cb40d781460a02059c90113a63fcc01689b901a6275405189d1107626ac80087670eba069c0c889c910b202cc27884f30d52074c0eb8eaf080e0f2c1cf8ff7139a0cc41c480d70ac225fa06bc0d313aa26ac80087670eba0f2c7fb89cd13a6272c30d89030bea035a059c9b91fe600b40d38191139221644e5891301a627544d590010ece1d7438b833f128612ac25c89cd0c16188c4438177091a40bc0d0841d0bf602cc8b6878d0255069e7f9802d01a627544d5833f2002028c4e880f120d60eb425c89cc83230f9c4a189ab01a6275405189d1107220f448981a701aa169435f835d200203f48ca938911ea27dc3b3875f0aba15642c780b30f1e0fdc89686eb0dda1f2c22686190f99046e06981f713a9034e4dc8c730322262c05189d11356273c08d8913140e0864069802d067602d420886910d3e047208dc9cf0322262c05189d113561b3408d802d1fd21d9c3e28261023a089c84392fb11922732130c11b005a273c4c589ab01460cec26181911ed6289c255869704c20bb413c8227139509e64c589ab0146274408d802d0676274c30d837512fd09864c589ab0146274408d802d1fd21d8c3d389d30322070c96a879707ea272a113c04d25aa1a7c1ce86b318c216cc5218437078108664d580a31fc2273c068891313a2274c36288c309361d7c08e87571fc62734987831f069e0d344d2897b1ded046e08d81918c22064208dc9ab1fc2274c41d8191069e070c10c8201009a038c7908abb0186030443b811a8433273c05189d11392234c4bf419185da0be405189d11b660a041e7821881b3032c1e940a39202))))) (q (q (q (ReplayFast.packedGroup 6 0x7160e28df4839b34e46f982af1be9071669c86e31b2d06c61e38ec2833b37f43bf90fc832b10ec15f4167967610ec3158dfc82c3373c75a843b1bf9055e10a8f9704a20dd40184145812641f411f40a1815a4f5c4318cc310f200c40b281630172000c63780a1061641ec2858145136a440400b814d09b105160b186d106ae0d4c11882ff05722102082c4f10e8613ca073c079015503660368a6680bf0714009805f005632146ae4015803a005437b408181ce3f9c48b84648037006c040408f820a065200dc0d9011e005c02383bb003614d48498157120236b40a2811d10ae13e40d3858903aa0b5a0abc0d9002e006c48093e7028b227c6d640d9802e011c00d8166811f000c00d80170ad5020600b808f01020a02047c01b002e17c200dc535011e006c2a48574811f006c29a8079011e3ccca0e85770c3a4b844f18df4811f005c29a8c3d2152101c2bb92e1133501ce41690668037005c0b6808307760ef403e84bd215201e4799814b0a6a03642df85d30ba215b49708f2d09be288c2bd808f027a46148498919028a00bc00d8253142e132414181a706f6405432b8fb1029e3c7c14f8d311b4201cc5028301125a299c0ab85991bf5055e390840d05e22c1a039c073137a044c6df401ba30a005c00d858705a20f6c1438829019e1e1c15d82e517e60d120a2c5d100f23ccc2e98a2309be005c25e8535004a450c0a283e505a20a1c6038829057610e450282e50339051603c8f33002e14d41298a17051e0dec30a408f8ba201e479985d31446137c00b8535028a3d840ab8c55005e023c84b88a911ae069c1f5878b19f238947148e271c46143c7194157804e013a0a2c017215201e412140d9802e022c0b6401781b2005c43940ef8daa3da200bc0d905ee036403c8f330a6a03bc2f382c311020b1c4d7837b08b609240a288991a9a005c1c740ef81b204f403c8f330a6a1e442b680ef22520d82077c0d9027a055c7848f3d01de14d43c8856d00f23ccc171804f06a20914333415781b203bc3428535027a1e442b680791e6620b44d182cb05c6080c29e86d100fa0ef41dd8165010611040ab81d90172511c0b0825682f307e40fe893882c309dc595804e82af3b3c217894c81df036429a813d0f224b842b685bf00f23ccc17085f50aae0a742e983610ba220b483381e702c212ac2658617087a10e407783bb0106055c01686ab0546133c481884c82af082c79640ef8af6198c79e8f5f07d634c433a8dc70a0e36da06cc0d9240e090407783d30b0205e40ab80030fd50366903824101de06c40bc83d3039a14d435a800301b103be0f880ef03620be415a84f903a615b4120920708aa05e41b085e90cba0c620f8c1b10a6a055c2b885490475055e077920708aa14d417c82b504c207541ef40ef81de06c429a800325fa3df40ab8379240e11540bc804f04c207541b38003028601d435a40ef82f2032c0bc92070482036417085f50aae03bc2558afd160218e441981f0871b10f4077429da2523e7c1d64241836209042a483bb0156481c0bc829d1e0e230400188bf00da227c06583a8853b09042a48535053a15c40b09070853b09040d8839d053a0eec055920702f2032c9c288630752213c186429d8482152429a829c848309048498c73023909060d88241087608ea120c241110205e401681b1240e115417085350aae11041c5838d023a119c23488850d5a076c48383191b862d949c2438da0e2287c83584f309e2256c2ca88bf03ae1aa48ca84071471090621e81b1047700c41e041b18a6a15d42a38549036210e42338f47240e05e42bb800301b22b9a0d8d20702f215dc00190710e9e032c077417985f214d415c8179283a15d47c185470a9206c4001823b0872131c260846721822a8c3ba8f03070237d211dc1790a6a3e0c15c8e0d154506c62bb8179857205e40db81bd0a6a06c42b683cb1de2174c0b0843d0062146c00182e1078208ec12080031612125c7b083ce848304741e986c0836314d4045866e82f30ad415c853502f2022c35a843d07a105e615c817903620eac1ce861f120906c60bc82b91de2000c15a81b1006203749638ec904d210e49c2827b07e219dc6c241e988aa010c43d41b19de2000c2fa85570a9e0e7a0bcc2b91de2000c2fa817903d2074c0eb81b111ee0904796811d071a37d2120c5350ada0ae400183b704823e1c214439f80060b846fa83a1073e133a120c00308aa452422b41798ada0ae422a83611de20ad414f83e7087a06ac21c85ab078208ec015842907ea07841fe8f1702f204742c0824087eb125c6428a0108b90f9e2b682b908aa0d8428d80031c1a2a742bc8eb908810f4622a8e0d04c10f3e52e824287970ae41d6c45506c10eae1dd90691e5a06540db42d18b0e0b4422e43a791463c521d0c95d26a6251a1cfc2e100064e744264393987630221c6c6b710990e167608ec686ab0ae449b8354842308446cb43758d7231ba03dc1bd00f50da61948655146d0d862e987ce869b178c1618025213a090a193c07d01061f5a057c0af11950b9e4b582e712cd0c767828766860707d43d4915485e701b466342e987a632042c042dda4024ae216dd1b7266e1022169c14f07a228da156c18d18c50a663c3868b11d106460c885572829035e06b802c852b3d94413804100aa00ba143c31d229a) (ReplayFast.packedGroup 6 0xc7c1708724832b04449eb83c903230df40008a66822304440a28da882232a3c0008191003616c40018d010ba62b9c9eb8863014237f41358241283634e4962814b25fe04446cb41918b6225c46198191032a29944318a971a020b8453280a100ca0c7c5418fdb0bf212ac9d28867068d065602389710322000c046819503fe0b746fa41958006105c680419195ce05be68093d70b1208a49cf80a0825b000c304811502de02d4173812d057905a6027826d00360ae40b48c33065905a615c835306b605fc7f8920682cf0c1415b835282c30d244324145828a2d6a0aec10d008d05165c682f1151d049e0ff8c7b05d504961be81710a6214b400d8e7e807700ec8ec411f83420d8c3b387c50ec61fe40c7811f0d9e3e3495d8843095604940c88bc11f962ee2092c4ab17aa3f2c74c411f97962eec5528bcd0d9a23b208bc0d11ed5043e03c80312799040e51b817f020503fe4a2833d02b9034e4528afc818f0ebc5f685fe816f2fb479140939a620f4c0a983a8810b127c00d93b280f703a4632406987e2494c43140679886088202ac5291bf50046670821d19b100060278263018e373c00887ff2202010469c8ddd1bf20dbc29f807b00d209a413780551b021bdc03c8df5010a000416180671bf6365c12a8dfd22461c7a000cd390ffe37748808df90a7e010402a86f7029637d46d48633000237cc03c80b708fe024c38587f3087637f40b484ff086e08e484c8df68127010402a8df50dee052c8808df91b5218cc03c87ff1a72377429f8001012637ca05bcd390f621c34049c129031e10dc0658c28810b01543ff80410dee37d40a591011bf2377429f8d391b7a02146d48633012637cc000c44b1e961eac3d886db0e1a00041cd40938dc210ec55a408580aa1ffc02086f7212644046fc8ddd0a7e0dbc161816518de37ec6cb81850a5215fc08882fd0a8a47b42eb84631be501a66e7804f002201ec88087ff1bba08a46b48df500d202146cb89631be606548808df90ffe37746fa8d691b2e258c0b38df2810b283c6fa87ff00f644046ee8d39010a1ffc6ee8df5212637e40ce8167167614e42f38df30ac217b430a844b18662cfa042cdbd220237e415a8dfd0c5630bc2da81fd1be501a66e787ff1bba34e4020803102ca02146cb82b300d102166e791011bf21ffc6ee8d3912c605846f9407ba2021ffc6ee8d3900820a7c03d82291ad237d4042803102ca01a46cb92c512c610ec6f9406980d237cc08f8ec101d21c8a034cc2f00d237f2042c07b1a7201043ff877f054614e401885e70bda37746b4829f0296059404980e9010a2f7a049cdbd1bf6098c087811f022e37cc13588031b020fc43c1857f0e1a1ce4394823d0656049a03dcd3900f636f415182a9058636a203dc04100aa1bdc03d853900f2019c0d38bf280f71e6c16192c480d314e40d340678062058c0208263018e26fc137805510aa31bc16589190d720d52011c9fd052600ba008cdcf03b2013c6e78011004637cc033807b1a721f8419685b10ba601a44f68ec080f700440118df300ce37ec00d8dfd1b7a19b43bf809300f60fc44238ac681270ca4987810280f7330c0088dfb003637f46de866d0efe14bc0e2801b06220b1c22e81f080cf008c6f98011003634e43f0846f00ce218c21b807a80cf0acc6cb81110422006c2378d01053e37ec6fe852f1986098c61d8ddd06de012c0a28d810b1235a42a1823b0e0e20546fa40238022006c6618dfb1a721f84131841b06e6044c0338c3b1bba012c0498023056611bc1088d971a0205146c085891ad2258c6fa40939bfa330c0e68dbc8047008c034cd97003637f417c814b1171008e6fd801b1bfa14bc16180230b62174c4f6835106a6063c331904680cf004400d8dfd0bb234e41b98dfb0a5e098c14f92c50efe0b0c6b4820d058e008c2d885d3041627b40128c3b06a6034c6ee8d810a86181c10f40239ad213446fa8c2f1bb9004666187e104c64e9c1348d8100460a7c00880691be6019c4c180fe80cf0b0c9628539087a37dc12286e71bd100466c0820f1bf634e468093d7047e024c39b86fb00d237cc1b981130022019c05b8c29058610f49624069858610ec9624023a74e09a46c0820f04e237ec69c87e104c6008c07f82351a0208fc04987370e1601a46f993a719860b0c21b8df51b2e30a40a9812480d31c2c6618373022600440348000846b37e49d38d390fc237d411a8dbd04a610f46fb843b0586066c6f985df1b2d094e6de8cc31a72054c6fd8dfd039a18ac2da81fc846b499414080cb08b237dc7fd930b18663ffc8c640ff84de09c413483f127ae010c1409273261630cc80582c91435008e9d3826900460fc49eb804301fd06c61648c628047000c9d382691b0237ec6fc85291986098c57f8561004608d41228de90fea1cdc3d793a7036237d425f815308f9091603581b0846b01e41078cc31bf634041b3823f0126080439a8733140a08d43f28c291b7a10dc6f983730226180436f8dfd00d20ae44c2402381e237ec1708539059237f41228d0110fe008c1c493e2848b318c1e18df70e2637a4916806b173509061598305069a1efa11dc1110bb63a4c36c41f1987614dc2b882811bea151c070898308de07c210ac22d003637f2105c5d10ba60c220fec4371bed07c603c8bef08ca25020ecc3430459)) (q (ReplayFast.packedGroup 6 0x40dc3e18701001e027c82f80f900ca028417080110956019c40984e1007a013c9f18adb0d3e0b3c57140a19b7a08543368dfa80d3003c04a8011095601a4033801b15ca204c17082c105c9003e0088003009e49940074011812a006c0018f33002217743d240118022019405e809f00020df404a801b01422bd2008c0bd012a006c06982e101b61a3c04a8023015a000c49e80f90e021d940278ae503f23bec008836281b7034c1708023015a02f4001831f01b624f457280f903f218da06dc0950046006c0018f330f4a20b40868cc281a7025401180bd0036000c069879b01962c0c1a78abe81a7025405e801b0d1e29cc1608ac6817b025400d8df71bf619ac6fe408f811e008a04fc0bd013e41c4536409f813e373c00180951242006c0278a63001e1b3c056845908de3aa4172851914d102f604f8dcf012a006c2558067009e298c007881308de0b9204fc095009e003c001892114c602b455486c9013e0df40fc836b0ece1c0c07c87ef00360534532409f812a298c55486c9009e003c05680031242006c17082e5109603e4380876527620c7c1604095807a37e2034c969009e025400d80031e6601a43d28e47105a0512034c00f003601a40da930e812b198c03385bf05c2204c53180011eb213f46fd40678006019c368804f136a003c00d80951fc2032a04ac0ad0da2000c7998adf14da24e40bc8aef0ada15bc7418b1104f20c7c178935d063a2812033c04f00ce027c04a8a6d05e22c4204fc06715be0256970860880cf003c03385e115bd01a600180ca80cf003c056800300ce01a45368939162605e43618363013e1d9c032806d1e0a264477f8a0480d31784007406780ce29b4778848680cf02f403380118d3a0c7c00d800f015a000c04a8ef1162601a4008831321550256502819312220cfc3b394611279019e05e85d30006019c49c893d067e1ba2033c0bd0ba601b40338f0b1f36036a033c31f017a174c00d800f00063ccc589832101fe4f8c03381ab012902f600780ad007a000c9858e79201225c435d8b1115be29b449c817905e20dac3b3870301f249949cf8e5b019609a485780fe813f2b7c49c918106c901a656f893901fa2c1202ac0031e6620fa01ec0231a72000c2ab809f007a01a46e78055113a032c932818f1bea330c42d88ff274e0b0c1514069a4ca10f444e877f04a637d201ec09f0aae000c01e81111b9d00f605e809f007a00fc6fd80030b7e0c8c93292531d6601a48a040bd9b52034c05e8dce81a7027c001804324ca01a406940bd9b520df42ab80bc813f37ec02a85bf1bee04b42fa81671b9e00f404f8df30226055c6d48171198608545088151229614946de886b053e198c8e741718aae059c6e7803f02ae027c6f980550162000c4da86d11b5205a40a58fa310d60aa40c782671b7905a61768827044d055e04f8df31bee059c6e7803d00aa0e1c3b887dd025a000c0ab8cc311de063c507886a82af37ec2ab8055261616fc2b98d6902ae30cc02782691b02451c1f882b9058648d204fc09f02af16c4027409f9bee04b40b38dcf02d2027c6d486130f15027e2ab81671b9e00f46fb8055070e1dc43ee812d02d2142c0b88c3518661794985800305720d6c04f81c1113a452421a8cc307920ffca0d409f835206bc28585090162000c799809f0cbe0f241df803f02ae013c10c83ed136d05c62ab8dfb00aa000c2df85970a4a15f42bf8de91b02013c05c809f178e4e9c11490a502ae02342b38c6e82d317942ab8df7007a01541c387710fba1dcc3dc87770e1a37ec2df89af186618546fa829f02d236f461a89090336165c25b850108ee0d7a0b4c1a70572365c1508da882cf37dc096843b1bee37ec00184591bd215f41be8001025a01542df8df302d2165c3318c3502ce1f4c89b8c011bba28646b4416789061de43ce910922c236040b38d9682d31f643ed879d0dba140c1e6412d9bf6015400185bf1bfa05a46e78459025a37a20b4cdfd007a462c0fb857f053e1dfc96281751b0104b6335857d2316165c00087db0dba15a43158df48223499421e82c1156903960a9837681a70b840b6836d032a265205ec3c90289008e027800f80460df4000800f2202000c680808705c2105c7f993d521da12ac4334023801e008c36881110ada000c799801b0ade316c2558e83063e340463984cb01a600b44bc80b51342251a011c023001e174c68092e1025a02f44368da8817b0444007801b0141008e007801b0222008c050c14d008d008e00785d3022215bc2b6801b0b62000c7998d0100ca02f407293d710c602841348da9025a01f4041802304960fcc01340e58222003c00d81710f92373c1dd83870ee21f743b687312156098c68080e51b9e16fc6fd86d30b3637a2072cdfb047e360205ecaa9138204440078aa9077642ac032801b02e21f246e78263000634041c3876d1d4e02f49eb80a11bfa09a46d4862f1c3e086c73740bd9bfa29a44908a631bea18bc07e400f92e203941708d0102d2019405081912766373c018814b13d20e1c3bb870d0dfa34e400780bd0c9103966d481690b6230cc058811100063ccc0ce860905ca01f4041813d04ca093c072891904ce053c6de419d9bf205bc55481958c6637d20b4c04712e204440ca8269274e2aa41e4819110c637e40ce862b1bfa10f40b4419d90c6) (q (ReplayFast.packedGroup 6 0xec6c0400780e6001c025407380f243b46fd800320da057a037c3c915cd00d601188ac800f01341708007006901664c1804c809737d402580e680a7000c57f807901e2183c515869f112203fa025c0790096014c027860915b20004092826300062bfc56987d10b461d8c39680010046330c11787fb229e3d3a029c0790c12000c57f80f115521c2453184ad00a608240fa85cd0c8611d42d2859f14ca29ac47e8a6880a7012c03c8709000641b40af8e748097000c5068557004601e407883c906fa00040258709095a41b40a9815f1aa101261d38f15073a008c781851b0a3e13ec89f8049003622c2026c04700471f7c02681450176008c02681448047041c1be806500a6008c025405380f241b402691ff06f20194001805915d203ea011c7ff004642ac177404b8002012a011c07900821bdc02987ff002a0134177875905b61acc0114059820e01e4026804b00b201bc029805712fa2aa40278a83119a42ac5498a0305dd01be03c87ec80b3013418f93c71ece0e8a025ccc3009a2a3a024c075079100d60008079006a36a417c83f10572012201ac04f04d200d4000837d01764eba01ac04f04d200041be800310f223ec9d34007820e013c000850d0a1601e401a801b00920f1464093af1bf60be414f828d009636f46fe8d9704aa19b4003404b9902439c08393af013a00041be800320f60d2c6318141059a16dc45886d6809301e41f88da91bfa0be41598058806b00041be8079045a4e9c29d8269240e0fc2019c0350066012c0a580491976370c6de8dc109c6002c6db8dc70a620dfc3b987ad08f211246e38dc11b7a3a5c838895b011642d2019c04b1b82052c0248cbb006600c46d0404b809232ec0268dc31b7a37042718455015650ac4ac8aa500de3714045801b00e6012c5e7406f801636dc6e184e315961dcc3b787ad0f2611fc3188561082603545b680db2009012e6e18dc90cd6371a024c00b00ca00d41e4801b088d00d66e18dbd1b82138c5c48c7328563fec2798b8d015612c40e981d508ea41045c240338c6618bc08a8dc48017371c005843d1b8600cc005801b1b8a14a4698804b1b7e37040858cbb1b7a17142718f2b1b72107c0858cbb006a37146e08d61169a0392005c0330092371403792231876002a037c04b088501262ab8048809734c4019843b1b9210dc6e1804b00de33e2025c04b009101be255866b03321a3c0de8a468097488c019c10b00660f1c0198dc5009633e40858cbb1b7a0b146b085c51352122c20a93da809700cc025843d0091012e0198dc51b7a17146e0810b1976370c02584e300de000c8358bca80df042c21d8d3102a602aca15817b1e7a2f2c47c802d0946077c483404b9b8600cc6e489e50d1e19ac5ea40499b9237146e0810b197634c41558049223a35841618d8e806737040858cbb076e36e46de804b020a370c21e84371a6237246df803502a63cac2ec81130896108c3d1879f0de61dec037840d072d002e6de8db91b82042c65d8cf9135200cc21b830f1b7e34c4089801b02a6372400587a30ed500ce0198db91b7631e48b3877d1d8a16fc6b0888327b504166e08dbd09c612ac1db801b1b921a3c3358bcf072641c4835942b020a103a08ac01b1b91036e05681bd12ee00b201fc8b7007d028e3c3800e807f00fc6d680670006209c027924f270a04749f382691eed00fe01f82ec80d32f3c5db931512bd00fe033803f001e036c034878701464c9440740a39142028a088c34f0409036e088808303fe003c01f80db00ce000c79987870b5e04541dd85bd13d5045605890108223019c0ff803f0e7605146d6410d83f6418c76b40ff960e11dc4c6403f81b63ddc11c8067007e0454403403f80ce047406d80ff1de61a9c0b088d705b200fc1488753010e1ed207fcdad00ce03f6001898f001d00fe6d6800302d200fc1e940db916e162403386e501b60a9430493851b59036e0018f33052a1b942c4829f031e036c24f80fd01b60d3c0018f33052a1b94027826f0b12019c40c8445088e10cc84940fd8c124f6412c81551805036e00d806900063ccc14a86e50b12019c1df8f3b073a240440c40d396120252062c4cd088102f604a86a101da049c0c083e2813f051404f8003007e01a4365810d0e0a031204fc09f1b5902867968094813f01a485484bd00ce027c63d89e2813f000c26240959336003a047c00f1de6266a033c03d0daa28cc970801b0ba2019c92c80031eca021c849875480d3000c046402388da008a033c6d51de60eec27c81d71e5900f600192e10119008e6d693e71311004697084cc801f00f46fc8023001e000c03383f1013a3ae403380110fc2006c3bf85bf1b9e37ec6fe8dbd1a7219b418385050a0d0046011889d0021019e0338023000611ac6e740678022008c00d800300ce0acc16391490415019e6fe80599a722e5c6cb401180220164047804680b3003c008809500d2152c02c806727ae000c09e8a1b019501a60338011008e023c00190a90485019e00880031e66011c011803f011e027409d8f3902d5004601e8df9008e003c00883f110c6000c10b81151b510046007886307e202740018f33008e00fc62a8216801f000c04a801b001e008c0568069002229cc160892a8023008c0568069002212ac033800305c2204c4974069802212ac034806703f6) (ReplayFast.packedGroup 6 0xc36b804d006a003200cc04d00f20e6417c400980420004001800927a22a3c5558aa5155201e40558003154e013454282f9084a070c96a8aa08013198c547800300420134170800100f24f440598008801b00040268003001a00a4027801d00420b8403c93d10d3e0022006c04d001a00dc01d801900a614dc02c80170102111a02cc01900761624029853701ba039a006c00d003a0d6c00e8023146e32ea006c03b0032003429b8053809a008c5f7807900060be413082b3006d0036011804d007600a41e08017003a008403c80030dae0be401b8357088e00340428225059606fc266400d809a00ec00b802300f20be401b84470956007414f802100a600a41e089750aae03c404e841500b209640068c02813b013403c82f905c2000c7038421018e11cc1ca89dc80a7007404e8371009a00ec1708029013a155c00e802100f2013c1928053130d027604e80bf00b20376026803b009e09b4014801700f2111c22282f9006e0acc963831f01b902fe04e80be81bb0134011801d1ff20084170800100f2000ca1b802d1176047408f9342817f00740428037146e038c6984085809a00ec00b8023010a032400e802100f20d6c15984210c1e374470483870eda36643a58d3a813b00a401183c10042013401d8017003a0b8420a82c301ce016404e8f1909aa111401b841b0cc22bc204ec02900460f0420a80e702a6008c026803b002e00747fc844701020b4c6984081809a00740108a7e80b3008c7fc8bef01d1012601183c9005100ee011804d00b200dc159801d1ff200ec109858900520f1c2aa8357255a339201dc04d00b200dc03c8421003a00841708009004601e44e2401d803a00dc02c401d8092008c5f7804d0006013c7d5835101c23134159803b1ea616247548421010215dc64c826104a214dc00e84288103013401d8589009e01241a884211ea63aa40108001004601e400193d1210e1cac9e186470b8a1a2201dc04d009e01241a882b901c23eac0108001000609d41658ef5088e205c04080290166027457f803b140a02fc2e28e85065e355205fcd571a520664743409d80463fe45f78079023a0ac2040c003088e205c01080231ff22fbc00080030f0e22cc15880718e8a18ac35e404980463fe402680791055008683680208053000c0148b8a804341ac02682e1000612ac038831f00b20ae404080ad06ae00840168339034244fc2378699116205247648c63083605cc0c58af120c21ff45b9835916d50086040804d0042008c038805900064ab47f380490d690206026802100e20164159802308ca037c5f7887f279a000c7f380dd0d4e10a405f82de804300a401040498d4a072a01ac6610316027426d85b6804300d401680710956082402684b901ca3f9c35d86a50d5201240e5831f015a008c03c800300422bfc214814918c605cc8308b8113661ff48258b7a8093008c0408405184e0122072c003171502fe40b866480e3000c0388059006e02b425c802d16de2f4c4438bc480e302fc255804d05c201c4016805910160cfc3b38717004600dc05681a5197601e405580e382a6370205fc02d00e21afc02c8037015a12e40d08ad928ce2daa038c02d16e60164038833b160501c60268037015a07bc25582e126c21d9c38b81a302ee12e45e44029805210fc072402996b61b341ae80fb009a0b8403c8071171e02fc0558b87170607d401486450b4a1d7c3b08fb90f9a1fc4573833d11c2189c5c640bf81f6000c574407181f6000c05f8ae900e102fe07d8b8e80e3039446c80e5009a043c451908b015a038c5ad80fb04120b8403880bf01860184455804e817f01e44b68a41017e40ba038c18f067e221c0388683152a1a6c5d340ff857244a207dd06d01c903a612c8153056103965c4804d05c2000403c80d10e9e4fca009c0c10046004c26b40cf8002000c4e340bd8202030c27d8493192102ee25c85ee816b0ad49064093a196129a046c0230119022e30686110caa1ab404590911e7e42fc1c2408b8cf219ec52d86530116033c00b861106d2371474c86290c6201e406582e10d5e1a9431f88010f7a00b41ae859d016a1d7c68d87cd0b8217544f3408b802e19ec308867914b60da4328845505c61834356808b1cca371435786a51cb217542e289e68117115484887471f16266c72c407587a6207c533407380e6000c931407380e63d8c045868e80e7000c065800300e63f8402781af03520d3c8a482f917fe03b40749193012901ce03a807302ba1a3a045c01b186501d60018f330aa21e94039c01b00a9012e36885af1dea3da4779801b283a277c02781ff1d5203b432c86b1017900ee000802300f2161433883c6806f008c1b3820900f22fbc01b8ff9119e4934000800300760a9445a8f531176421c14c80928077008c1b3820900f22fbc01b8ff9119e000401d88b51ea622ec3c3403b80460d9c104804f00021f1c3c3403780463fe49268001000600dc02682c3082a0c541528aff0076006c9de403b87d61e5201bc023009e21fc2c4804f215600041528786800f000401183c713350006026803b002e37f40038d011bf601cc0008023009e0d9c1318201006e012c4318d39054e365c15991a2806f01cc00080071a02008c66180371bf603c49eb8f431b0100ee0398001000e000c6808023024a03c49d3888302de)))) (q (q (ReplayFast.packedGroup 6 0x6e40bf82f706a500ee03893d8804b0bdc011c023063e040c75d402383fe00cc1a9817f0043034c0dc4013817a158c0098180803f007c9928022803f00842d7801f00e630cc368812308ba013c00d8f710e3a2cac75480ed077630ec01d8f3d0596011445587c707ae12440ce8081024200ba011c021004600940b680490046009401092e10792404c584817b01623bfc133838d04ce0f4c52b82f709a901260118025004200ec00b901310623cb201dc16d00410096010802500760eec41b403b8042009425e80b10b5e00fc02487c1009e01d413482d31b81009601080830b5e007c012804f01da31bc0ba80c1029e3702012c1630faa055a011c02100464b8401d804d215200fc5848025030e01a2012c0250046008402690a91e5a0eec2d780b1161200fc01d8a2901064b8400f80590bea09943de835b0f16091c42b8b0115fa21bc57c4059a866111a026c023007616bc010808325c2007c0b28163014e1f545fe81570232031201dc1c7112d008e010816d0046050c1e440238042404c64f8b091e5a05b479e85af003e30ec1c583890baa4c2c011805920160c6c0a78dc5004205b48098f2d18764c2c2d7801f1612008c79e8c9f07160e242ea805920160c6c0a792e102f61aec026803b19f101660548f5322e63d840178081053610bc21886f0807730ec98580b102f6003c01d8059105e0ea48b98f6122fa1e8408f813a80b32bf450284e3032e32ec580835720161e8431583051ec2047c673404d85c2003c0c48ce901e603d43de802d21ae2bf43018b00807703d40c440238716404c0b04021804203c405885af1866008c1e4803f007636b40248609007e4f641e9858918a21eec1ad4049a87648f201dc0f1286a1e1408e4023804203c405885af1866008c020803f07721da40838025044d008e023802181e200c41e3839107920b84a1a87850b5e007c00785bf05f201ac0118415023a4f6466381a50076012401083030c59008e08e88511552340c01180f5198d008e011804d060601620d2c0f51a0501ae05885af2876010c01784b5051e0b7c035840081e303c41a1804701be00541dd801b28b6424c504414380360532078c01b009e20c459540d981560364004401383f2004a069c89d00f2018402785b1034a069c17c834901e202c40d08a1b059205040a18f5303320f2406941a183c209bc7d240f1834e018402781a505f20acc90380f1113a01e42e9846f0342078413780ed012a14741e041a7913a01e40d481af17fe078478441a180c2013c2d88a1b05920b340d041a58dea01820d0c141028616da034cc9314f900060008068833f0004240407b992601ea0cec0010481066e64984ee8333000475c41959926080a0c9c00119260a520c8c0010701062e64982488313000440041858002169a053cc93014d060600086a282f7000422c41798002103a0bacc930d71035e00080d682e300042d0416f800209f20b5c00105e905a6000830c82cf324c3344161992629120afcc9303d50576000841682af324c48c415580020e0a0a8c00112150526000898e828f00044a9414580022b520a0c001048504ee6498330825b00043ad41279926051a092c00112a9048e6498550823f324c0cf411580020a22089c0011049043e6498eca82170004548410980022762083cc9313d5041664989da820300047a440fb99260622078c0011f0d03a600084ce81cf00043a440e58002506a071c00112a1038600086c081bf00047b240dd99261cfa067c001109d032e00086ca818f000442640c39926285a060cc930b5102fe0009252817b000440e40b79926195a059cc9303090276000931c812f0004915408599261a52040cc93027501e600080ca80c30004140405f800209fa017cc93005d0166000892680a70004492404d8002248a024c001121d00ee000893a806f00044a7403580022562014c00112b9008e000890c8043000449a401d800224fa009c001123d003600089468013000449940078002257a001c9570003001c7f980070402008c1b3801d0052008c0038201000200241268021078e0e4402480032686013403c80ab05c2004c0f483a5001a033a009c029000e08040008009049a00840248023078e000c9a1878702020304061807901564c3c9e880610016004c9e18851067a02da010c101000e03040618201009a008c00b80210b86018404b805e80430134011801704be260a00ec0010012093400381010186124a006c303116500260148c93000e08040118f21161e007c05e40078006002464c804d002e01e417c800d000e0064640801d03862a34363401d8006002464c800d009a01e417c8007002e0064640804f08de0a7c0108001004603c40a78cbb1a622a343e38db71b8e1e1c24a82e880330a3415f4009800e002400580488013008400080030532003458788bb245a0122003c04d00f20be4004834b03860acc0068003009e001c00c8c6305920b3436381430b6e3d4c21540198012013403c82f90566070c1a5800705720034935804300320b2c199401983b6013403c82f905723e943538b9c800f0034084913f000e15e41564007809e0034999804d0042000c16481490d8e050c455825102460ed464c80068013013403c82f9057200240068021004600742668b370032010c237926b036235b200ec3570042) (ReplayFast.packedGroup 6 0x3a40c4802d147a04c45dd8bc302ee07440d18453089e03d466e403f8956009400f800f01d2039c2ab800305c2047405580c7028a1b248ee91bd177500ae0128015076e424a012c01b00e90056003800f0ba2000c00b801b0032011400a8191012a01745588070800b001417c40158286000a003c003002e00ac0194003804a007c007800d06ba011c0328067007e00b40098041000602ac4808015129603a43649155000e2ec401a88e301aa056407b8135026602ba003c0cf1b59000e02080b1008e019c01f8013010e00b40068025003e003c041814901d200548aa894b0ece1d741df8dad06fe1db43b987790f5a000c7c890108007052c058800d003e003c2248f3f03364b6423d841b0122138c021840d00061ecc4b4800680872ebc0bb84888083009400f804700ce03f4006800f01d200fc00991550ec6155c073806513c100ee00f9435001e2a3c2d78c33016200cc5c480d127e6278c3a789f925b20ffc0088540803700ec00f801b15cd00ee00d8ae70036003c3c386d50076166c020856f0ada1fa427c81d70ba2079c16581408083006c007930b01621e1c478804e80132bf40068009021a2bda01dc0470036010a012c033008d006e00c801b004a00ec054859b1ea62f1c393801f151e4ed446f93c304b62d348be88c50692040201dc02500360064152882f0e8a00ec00f8ef3151e072411588db058628fc15c82f700ae038a01dc0250036003c00c803b039225cc073403b804a00641528a330da20104330803b1d36481a01dc00f0032013c4b8803b01d101060128019054a013c3a2800f12e203a451986d1009a0f72012c0250032014402082a5009e17442e980170036056c02d80950ade15b405b845d014a4f6431282752026047202dd221090a1982012c01900a2010415285d1009e1f1c164825901da174c00f90ab00b618940e781e50b061124052801b105e005c9ec8ec901f6009429380c918060e1c3b987ad088e054c33e81b308f6138403b40518082005c2cd89f3003e152443085ea8083011c00dc00f003200cc00f859b0082440400d93d90d7a01449f380670c5e03a2028c14d0065010600c8033003e166c152800f0e8a01040188165009e058c9708a330d621b4407483e1009b03fc02b40418066007c007801927ce019c0a4403d93620132019c09f0066014402080cb025a023401e80950b5e01e403983fd18de020400b8c33010a0f8c646806a810b144c28583d50b1603fc89480b502560632040ca0900ee11148ad846106f501ce0658051008201e4039808d006600f404a85af05c230cc05883b12122278a03cc03d00eb126404a4073a83a005c8ad406b893a1102028c08900a2027401e80a080670234010803e803300cc00c803f0d0100ce44e8018805744040a640198066006402380170056053200cc04701a600640238033004601e200cc04705f200cc00b80190066011c00b82f908de01cc035941d002e0b1c147845d0bde420c097406b802e0afc17c4069858e02ec22e4033a616011c0348589058601ac01583c900ea0c5c164807300f2013c13783d9190a00ca03ac58905924c2c058800f00e602b418f804f0342286c3308a3312e2088c80584d30d76197c0b98b0902a241840cf4069808e034c023806b05f200ac9d9930b01620f2403982370b7e28cc1ec86d51b8a2d349d280688057011c0698199005602640a0800b008e066404d802b01a601cc16183150ac901c60828b0880d73bfc03c40699976078c70d405f899a0534059809280b309ec41780d3008d015e35e862b27b1013608b8a268087019c05140159b46011c6d4804d010e010c0358015040e3e2200ac7ff1b5a01040c9801501be015c02f90ab00b1015e8808056808736b48808069008601c402bc0670162015a038c7ed18be051c3f68c5f0ffe36b421e8c0902f1010e0348043010e01ae3ff9101030a0422034cdad220221d2026c04700820134034801f0e8101a603380e880af1ffc0208015010a0472026c057009901662cd88af17be017a02bc7ff02dd01360438bd1145a00a2021c43d285500ae02180be801b01345b7802b001a4b84055404d8b7e0182006c04d16d20034542802b00ae2dc4a328ef116dd015e0a58901005a003402b8b6701aa2a14036805910222b6202cc00d009a2da4542806d03e61bfc388926f16e1015e006804d16d22a145ad801f16de51945b8404d80563b2420d8057005a003427b8c7316d628bc5b9817726f21edc38c804c80af3fcc015404d9f6e2b62015c00d16b62db40158f13003e042a025ce9f05aa219c024c231064d00ae0078060804b174442f40238046005c77f9101029a0182011c061004300840ff8023035a2ffc30287d50129008e17b802103fe00940248073035600ac0118139027e0ecc28485151f3e3b0c3da402380460126012802103fe41747ce81b70eea012402b9457009601347608285165101360ff8ec9083e0ecc28a8658809710e48d3841f0f3101260db8e350c0a025401087150eea06dc012860503fe146ca0e83ef011e0ffc7fe88c4804b181404a85af004a06dc2034025827a008e302809500421f546424021804206f40398024804300840248055004500860108049869e034c0244021802e0084302835322f23dc409e804b012900860ff817f004206ea024c1bd03fe)) (q (ReplayFast.packedGroup 5 0x460168005012a039c1e483c70022001400d80191a82265c4f784371431004600b8001000a02541e480e901ce00b4006801b0c5600446f6401795660072008c0191d1a00043158005000616fc66583370bfa4b0400582c323464efc9e187450e35001e0018001000a0b8400d80650066058c00f92e1000e1ffc00780b102e2031c23680e9024a07e451e915517621d8c39680110c5608ca008cdf107d2379a003c033029a000a000c003000e0b8400c802325c200040a284ab0096000c00382e125c200040a284ab000a015408a4001800e000c170800d0046007c9708025004e2a94008813f03f245543b387c50d92001400c80b126163b2420d802b000200bc025817d05fe02e49ec8016805f00b49bb87b3134e2f0a015c00305c2001c0068023003e4b840128027154a0654008402780060b84003800d0046007c9708025000a00642fc91dd01ce12ac0088ec90096015437c4025979a03a42fc40118006001c00681f900464b8400f82e10d9245543b387c5002203ac5dd40118006001c00681f905c245543b387c50ec61fe4364802325c2007c30d863b0ab6157c01280010da20042012c003000e00340fc82e11c9a008c9708d3b029600649b485f7004a00b40948e9b02fa012c383831f0956477447188e717861f2c817859115f9009600392e10006003417092bb05ee2ce2011cd3b0006001c00682e1004200b401e80151711005e001800705c20084302801f01c1005636a8010800f00540038ef100590056003802d0156001400182e10036003400a80e502d2007c2fc91dd012e12ac036930b1ffe044c08882f8802b000c0188cc6802300145194007831e001400180190062001c9ec872b02ba340a003c003006203646634005802a00441c5800718e6000c27c81d325c241c42e9856f187610dc00281d703aa21b42b68017009e008c0528a8d02be1cba011c0631ede009c01740158006050c008d41d0066001c2e9800305c2006c78592e109e2167c406815503ae2c24016800d0156039400890f718e60a34034401186ba00dc5c68b83170a455409b8158800f003c012801f01ce00541db856d000e174c2e88003002e0e2c01580110aa610dc0c58167004604740558e03007e0bcc089403f8006006c32d84a7021e11740ed81dd0596018a011c0250022000c2b68017002a14dc21b8167083600ac00f8007001e0b8400d8f3d0046031c06e8b37005a01fc70180e9031228f45dd8bc305f62f3a008c02b004a007c00780e9002a0edc2b68537000e174400180170aae0b8400d8443095600fc79e8023018e0374009801106ba45547418ef50ece0c7c30b92830e2e) (q (ReplayFast.packedGroup 4 0x16c400380090a72000c00d80190d0a24dc02582cb059a030c5108350801b002c004800700060004010843b0f423b2427a89e28017001c00480030016008421e80ef001a05aa005c00900324b840be800d146e002a006c0070012000c00086d101164ee2004c04f001e00cc03e80830006058c0b2800700320024024818300f607b405c826f1f660d4a004c003001e0594019800d000e002400880d7066a371c3d083510cf6033408d40118012006468340098006003c01992e1002600b400c8039003e019400682e10b7e004400b800906760d8c3b387610e061cf407c80351046097420c8cfa802f00b42d8800500321e1c00b8c3306820d6c67c40118b62003c01992e100fa020c001800d000a006c06b8335261630cc1ad805f01b5003e002806f001e001c00180050036006402780111a0e4f0c1348127054a3c243d081011f2609ca008c00f009e007400280190022300c1348f8e803b001400c82a504d2237c12d8b4c80230064064800f000a4ecc1c387710fba001c001801b0b7e00740938eb31e12004200ec003009e001c002801b0b7e09a41458eff0afa004614b87a0801f2a3c0298003001a0b8400c801f25c2039c54f8aa527aa0354367810d095627dc032886702b9001e970800f000e000c00282e100363bfc0088ea90075) (ReplayFast.packedGroup 2 0x184001800705ee00040028015270900160008005002a0022002c005009e25c40038003006201642c4801907520004210811c801302ac0b48477288601b40144007800e0be40014007809e0024003801900160034007835b087a012a007c00d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34050 : (runProg 6 (evenMask 217) (s34050,get4 s34050 0) p34050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h91 h96 h102 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s34050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z5077 u86 86) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),Z6019,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2989 u42 42),(R (R (R Z7281 u18 18) u82 82) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z180,(R (R (R Z4278 u38 38) u86 86) u102 102),Z180,Z180⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5257 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,(R Z6604 u104 104),Z2295,Z2295⟩,⟨Z3216,(R Z7831 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u88 Z382 88),(R Z4686 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1470,(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3395⟩,⟨⟨(R u79 Z648 79),(R Z4929 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5751 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4016 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z960 91),(R Z5127 u96 96),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R Z2105 u42 42),(R (R Z6184 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7628 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4390,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1291,Z1291⟩,⟨Z2342,(R Z6676 u108 108),Z2342,Z2342⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z455 u74 74),(R (R Z4768 u84 84) u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1501,Z5531,Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z7019 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨Z694,Z4978,Z694,Z694⟩,⟨Z1798,(R Z5782 u36 36),Z1798,Z1798⟩,⟨Z2806,(R (R Z7227 u18 18) u82 82),Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,(R Z5152 u36 36),Z1048,Z1048⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6219 u18 18) u82 82),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3125 63),(R Z7662 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z275,(R Z4560 u36 36),Z275,Z275⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5334 u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u106 Z2381 106),(R (R Z6756 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4838 u96 96),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1517,(R (R Z5653 u36 36) u96 96),Z1517,Z1517⟩,⟨(R u49 Z2598 49),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3533⟩,⟨⟨(R u15 Z726 15),(R Z5017 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5806 u38 38) u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2860,(R (R (R Z7243 u18 18) u82 82) u108 108),Z2860,Z2860⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4212 u84 84) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5196 u84 84) u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2229,Z6348,Z2229,Z2229⟩,⟨Z3175,(R (R Z7725 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4604 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,(R (R Z5370 u86 86) u96 96),Z1394,Z1394⟩,⟨Z2454,(R (R Z6867 u104 104) u118 118),Z2454,Z2454⟩,Z3323⟩,⟨⟨Z591,Z4877,Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5714 u36 36) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R (R Z7177 u18 18) u82 82),Z2665,Z2665⟩,Z3615⟩,⟨⟨(R u79 Z751 79),Z5047,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),(R Z5833 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7261 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R Z5084 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,(R Z6076 u104 104),Z2029,Z2029⟩,⟨Z2998,(R (R (R Z7286 u18 18) u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z190 u84 84),(R Z4290 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1260,(R (R Z5264 u84 84) u96 96),Z1260,Z1260⟩,⟨Z2317,(R Z6632 u104 104),Z2317,Z2317⟩,⟨(R Z3225 u118 118),(R Z7851 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4718,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,(R Z5403 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u79 Z659 79),(R (R Z4942 u36 36) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5757 u36 36) u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5135,Z979,Z979⟩,⟨(R u106 Z2112 106),(R (R Z6192 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3079,(R Z7636 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4478 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),Z1300,Z1300⟩,⟨Z2347,(R Z6712 u118 118),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z4782 u84 84) u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1505,(R (R (R Z5542 u36 36) u38 38) u102 102),Z1505,Z1505⟩,⟨(R u49 Z2542 49),(R (R Z7029 u108 108) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨Z705,Z5001,Z705,Z705⟩,⟨Z1809,(R (R Z5786 u36 36) u124 124),Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4116 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R (R Z5157 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2189,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3136 63),(R Z7670 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4572 u36 36),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u91 Z1375 91),(R (R Z5352 u86 86) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2390,(R (R Z6760 u18 18) u82 82),Z2390,Z2390⟩,(R u63 Z3271 63)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4855 u96 96),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1532,(R Z5662 u96 96),Z1532,Z1532⟩,⟨(R u113 Z2623 113),(R (R Z7121 u74 74) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3543⟩,⟨⟨(R u15 Z730 15),(R (R Z5021 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5810 u38 38) u102 102),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2882 u24 24),(R (R Z7247 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3764⟩⟩,⟨⟨⟨Z149,(R Z4230 u84 84),Z149,Z149⟩,⟨(R u88 Z1156 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3192,Z7731,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4608 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,(R (R Z5374 u36 36) u86 86),Z1408,Z1408⟩,⟨Z2471,(R (R (R Z6884 u18 18) u74 74) u82 82),Z2471,Z2471⟩,Z3328⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4905 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1630 u24 24),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),(R (R (R Z7181 u18 18) u82 82) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3619⟩,⟨⟨Z758,Z5053,Z758,Z758⟩,⟨Z1978,Z5859,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5091 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R (R (R Z6103 u18 18) u74 74) u82 82),Z2050,Z2050⟩,⟨(R u106 Z3010 106),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z194,(R Z4304 u86 86),Z194,Z194⟩,⟨(R u91 Z1265 91),(R (R Z5269 u36 36) u84 84),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z2326,(R Z6652 u104 104),Z2326,Z2326⟩,(R Z3229 u118 118)⟩,⟨⟨(R u1 Z414 1),(R Z4740 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R (R Z5413 u86 86) u124 124),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6972,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨Z676,(R Z4948 u86 86),Z676,Z676⟩,⟨Z1765,(R Z5762 u36 36),Z1765,Z1765⟩,⟨Z2762,(R (R Z7217 u18 18) u82 82),Z2762,Z2762⟩,Z3689⟩⟩,⟨⟨⟨Z35,(R Z4078 u96 96),Z35,Z35⟩,⟨(R Z995 u24 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2119 106),(R (R Z6200 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3088,Z7640,Z3088,Z3088⟩⟩,⟨⟨Z255,(R (R (R Z4518 u38 38) u96 96) u102 102),Z255,Z255⟩,⟨Z1311,(R Z5299 u84 84),Z1311,Z1311⟩,⟨Z2358,(R (R Z6746 u74 74) u118 118),Z2358,Z2358⟩,(R u127 Z3255 127)⟩,⟨⟨Z512,(R (R Z4789 u36 36) u86 86),Z512,Z512⟩,⟨Z1509,(R Z5550 u36 36),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R (R (R Z7042 u18 18) u74 74) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨Z712,(R Z5008 u96 96),Z712,Z712⟩,⟨Z1814,(R (R Z5792 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R (R Z7235 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),(R (R Z5162 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2197,Z6244,Z2197,Z2197⟩,⟨(R u127 Z3152 127),(R Z7685 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R (R Z4582 u36 36) u124 124),Z300,Z300⟩,⟨(R u91 Z1382 91),(R Z5360 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6767,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z579,(R (R Z4866 u36 36) u124 124),Z579,Z579⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5671 u36 36),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨(R u15 Z741 15),(R (R Z5026 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2892 88),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4248 u84 84) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1162 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2248,Z6472,Z2248,Z2248⟩,⟨Z3197,(R (R Z7823 u104 104) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z353,(R (R (R Z4616 u38 38) u102 102) u124 124),Z353,Z353⟩,⟨Z1412,(R (R Z5379 u36 36) u86 86),Z1412,Z1412⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6901 u18 18) u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3357⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4915,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z7186 u18 18) u82 82) u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3635⟩,⟨⟨(R u15 Z762 15),(R (R Z5062 u84 84) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1984,(R Z5871 u124 124),Z1984,Z1984⟩,⟨(R u113 Z2958 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5103,Z917,Z917⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6173 u18 18) u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),(R Z7341 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4334 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1274 91),(R (R Z5274 u36 36) u84 84),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2330,Z6663,Z2330,Z2330⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),(R Z4757 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u95 95),(R (R Z5454 u36 36) u96 96),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2533 113),(R Z6987 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨Z689,(R (R Z4957 u38 38) u102 102),Z689,Z689⟩,⟨(R Z1788 u36 36),(R Z5776 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4085 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z5147 u96 96),Z1027,Z1027⟩,⟨(R u106 Z2168 106),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3095,(R Z7650 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4548 u96 96) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1327,(R (R Z5316 u86 86) u96 96),Z1327,Z1327⟩,⟨(R u106 Z2375 106),(R (R Z6752 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z539 79),(R Z4795 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1513,(R (R Z5555 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2575 113),(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨(R Z719 u74 74),(R (R (R Z5012 u36 36) u38 38) u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1848,(R (R Z5802 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u127 Z2850 127),(R (R Z7239 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4190 u84 84) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z5190 u124 124),Z1086,Z1086⟩,⟨Z2210,Z6283,Z2210,Z2210⟩,⟨(R u127 Z3163 127),(R Z7714 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4592 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6832 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨Z586,(R (R Z4872 u38 38) u102 102),Z586,Z586⟩,⟨(R Z1551 u86 86),Z5704,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2652,(R (R Z7168 u74 74) u118 118),Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u79 Z746 79),Z5032,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,Z5824,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R (R Z7256 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨Z172,(R Z4266 u86 86),Z172,Z172⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5225 u36 36) u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6580,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3209,(R Z7827 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z376 u24 24),Z4634,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z5384 u38 38) u86 86) u102 102),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6906 u18 18) u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3376⟩,⟨⟨(R u15 Z634 15),Z4920,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5741 u96 96) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7191 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3642⟩,⟨⟨(R u15 Z766 15),(R (R Z5071 u84 84) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2003,(R (R Z5961 u18 18) u82 82),Z2003,Z2003⟩,⟨Z2976,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2976,Z2976⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z5078 u36 36) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),(R (R Z6035 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2990 u42 42),(R (R (R Z7283 u18 18) u82 82) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z182,(R (R (R Z4280 u38 38) u86 86) u102 102),Z182,Z182⟩,⟨Z1235,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1235,Z1235⟩,⟨Z2300,Z6608,Z2300,Z2300⟩,⟨Z3219,(R (R Z7832 u104 104) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u88 Z385 88),Z4694,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1471,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R u79 Z656 79),(R Z4933 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5753 u36 36) u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z5128 u36 36),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2107 u42 42),(R (R Z6188 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 (R u91 Z3062 91) 127),Z7633,(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4406,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1294,Z1294⟩,⟨Z2343,(R Z6679 u108 108),Z2343,Z2343⟩,(R u63 Z3247 63)⟩,⟨⟨Z471,(R (R Z4773 u84 84) u96 96),Z471,Z471⟩,⟨Z1502,(R (R Z5532 u36 36) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2538 113),(R Z7021 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨Z695,(R Z4991 u96 96),Z695,Z695⟩,⟨Z1799,(R Z5783 u36 36),Z1799,Z1799⟩,⟨(R u63 Z2811 63),(R (R Z7228 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5153 u36 36),Z1063,Z1063⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z6220 u18 18) u82 82),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3126 63),(R Z7665 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z284,(R Z4565 u36 36),Z284,Z284⟩,⟨(R u91 Z1369 91),(R Z5336 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2384,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2384,Z2384⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z551 79),Z4848,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1518,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R Z7107 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u15 Z727 15),(R Z5018 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1867 u104 104),(R (R Z5807 u38 38) u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2865,(R (R Z7244 u18 18) u82 82),Z2865,Z2865⟩,Z3761⟩⟩,⟨⟨⟨Z139,(R (R Z4214 u36 36) u84 84),Z139,Z139⟩,⟨Z1129,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1129,Z1129⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z3177,(R Z7726 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4605 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1405,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1405,Z1405⟩,⟨Z2465,(R Z6868 u104 104),Z2465,Z2465⟩,Z3324⟩,⟨⟨Z599,Z4890,Z599,Z599⟩,⟨(R Z1627 u24 24),(R (R (R Z5715 u36 36) u96 96) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2668 u36 36),(R (R Z7178 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3616⟩,⟨⟨(R u79 Z753 79),Z5050,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z5853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z7262 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z810 u96 96),(R Z5085 u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2038,Z6080,Z2038,Z2038⟩,⟨(R u106 Z3001 106),(R (R Z7287 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4294 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1261 u27 27),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z1261 u27 27),(R Z1261 u27 27)⟩,⟨Z2318,(R (R Z6636 u104 104) u108 108),Z2318,Z2318⟩,Z3226⟩,⟨⟨(R u88 Z396 88),Z4733,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1481,(R Z5404 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z6927 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1753 106),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5136 u124 124),Z980,Z980⟩,⟨(R u106 Z2113 106),(R (R Z6193 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3085,Z7637,Z3085,Z3085⟩⟩,⟨⟨Z244,Z4498,Z244,Z244⟩,⟨Z1301,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1301,Z1301⟩,⟨Z2348,(R (R Z6714 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z483 u42 42),(R Z4785 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1506,(R Z5545 u36 36),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3508⟩,⟨⟨Z706,(R (R (R Z5003 u38 38) u96 96) u102 102),Z706,Z706⟩,⟨Z1810,(R (R Z5788 u36 36) u124 124),Z1810,Z1810⟩,⟨(R u127 Z2834 127),(R (R Z7232 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4122 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R (R Z5159 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2191,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2191,Z2191⟩,⟨(R u63 Z3138 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4574 u36 36),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u91 Z1376 91),(R (R Z5353 u36 36) u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2393 106),(R (R Z6761 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3272 63)⟩,⟨⟨Z565,(R (R Z4857 u96 96) u124 124),Z565,Z565⟩,⟨Z1533,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2624 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩,⟨⟨(R u15 Z731 15),(R (R Z5023 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5811 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2883 u24 24),(R (R Z7248 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3765⟩⟩,⟨⟨⟨Z155,(R Z4232 u84 84),Z155,Z155⟩,⟨(R u88 Z1158 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2238 u108 108),(R Z6444 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,(R (R Z7752 u104 104) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4610 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1409,(R (R Z5376 u36 36) u86 86),Z1409,Z1409⟩,⟨Z2477,(R Z6889 u74 74),Z2477,Z2477⟩,Z3351⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4910 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1631 u24 24),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u36 36),(R (R (R Z7183 u18 18) u82 82) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩,⟨⟨(R u15 Z759 15),(R Z5054 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1980,(R Z5860 u124 124),Z1980,Z1980⟩,⟨(R u113 Z2953 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5092 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z6104 u18 18) u74 74) u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u106 Z3011 106),(R (R Z7291 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4306 u86 86) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1267,(R (R Z5271 u36 36) u84 84),Z1267,Z1267⟩,⟨Z2327,(R Z6655 u108 108),Z2327,Z2327⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4742 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z5414 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6977 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437⟩,⟨⟨Z677,(R Z4949 u86 86),Z677,Z677⟩,⟨Z1783,(R (R Z5766 u36 36) u124 124),Z1783,Z1783⟩,⟨Z2768,(R (R Z7218 u18 18) u82 82),Z2768,Z2768⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5140 u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2121,(R (R Z6203 u18 18) u82 82),Z2121,Z2121⟩,⟨Z3091,(R Z7641 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z258,(R (R (R Z4520 u38 38) u96 96) u102 102),Z258,Z258⟩,⟨Z1315,(R (R Z5301 u84 84) u124 124),Z1315,Z1315⟩,⟨Z2364,(R (R Z6748 u18 18) u82 82),Z2364,Z2364⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,(R (R Z5551 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨Z713,(R Z5009 u96 96),Z713,Z713⟩,⟨Z1815,(R (R Z5793 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4154 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1075,Z1075⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨(R u127 Z3153 127),(R Z7690 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4584 u36 36) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 Z1383 91),(R (R Z5361 u86 86) u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6818,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨Z580,(R (R Z4868 u38 38) u102 102),Z580,Z580⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5676 u38 38) u102 102),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z7163 u74 74) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R (R Z5815 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2903 88),(R (R Z7253 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4250 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1165 88),(R (R Z5212 u36 36) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2249,(R Z6551 u108 108),Z2249,Z2249⟩,⟨Z3199,(R (R Z7824 u104 104) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z357,(R (R Z4618 u38 38) u102 102),Z357,Z357⟩,⟨Z1413,(R (R (R Z5380 u36 36) u86 86) u124 124),Z1413,Z1413⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6902 u18 18) u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3359⟩,⟨⟨Z618,Z4916,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R (R Z7187 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),(R (R Z5063 u36 36) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R (R Z5886 u18 18) u82 82),Z1990,Z1990⟩,⟨Z2961,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2961,Z2961⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5104 u96 96),Z940,Z940⟩,⟨Z2083,(R (R Z6175 u18 18) u82 82),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z7348 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4336 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1280,Z1280⟩,⟨Z2338,(R Z6668 u118 118),Z2338,Z2338⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z449 65),(R Z4758 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u95 95),(R (R (R Z5464 u36 36) u38 38) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2534 113),(R Z6990 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨Z690,(R Z4968 u96 96),Z690,Z690⟩,⟨(R Z1789 u36 36),(R (R Z5777 u36 36) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u38 38),(R (R Z7224 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4086 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1032,Z1032⟩,⟨(R u106 Z2170 106),(R (R Z6211 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3096,Z7654,Z3096,Z3096⟩⟩,⟨⟨(R Z270 u38 38),(R Z4550 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5328 u86 86),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2377,(R (R Z6753 u18 18) u82 82),Z2377,Z2377⟩,Z3264⟩,⟨⟨(R u79 Z543 79),(R (R Z4797 u86 86) u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1514,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1514,Z1514⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3527⟩,⟨⟨(R Z720 u74 74),(R Z5013 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1854,(R (R Z5803 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u127 Z2852 127),(R (R Z7240 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4200 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,(R Z5192 u124 124),Z1096,Z1096⟩,⟨Z2211,Z6300,Z2211,Z2211⟩,⟨(R u127 Z3164 127),(R Z7715 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4598 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5365 u86 86) u96 96),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6837 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨Z588,(R (R Z4873 u38 38) u102 102),Z588,Z588⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2656,(R (R Z7173 u18 18) u82 82),Z2656,Z2656⟩,Z3595⟩,⟨⟨(R u79 Z747 79),(R Z5034 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,Z5825,Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R (R Z7257 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩⟩,⟨⟨⟨Z174,(R (R Z4270 u86 86) u96 96),Z174,Z174⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5226 u38 38) u84 84) u102 102),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6584 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3210,(R (R Z7828 u104 104) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R Z377 u24 24),Z4636,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1447,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378⟩,⟨⟨(R u79 Z645 79),(R (R Z4921 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5744 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R (R Z7192 u18 18) u82 82),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u15 Z767 15),(R Z5072 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,(R (R Z5964 u18 18) u82 82),Z2015,Z2015⟩,⟨Z2978,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z2978,Z2978⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2027 u104 104),(R (R Z6036 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2991 u42 42),(R (R (R Z7284 u18 18) u82 82) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z185,(R Z4282 u86 86),Z185,Z185⟩,⟨(R Z1257 u27 27),(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),(R Z1257 u27 27),(R Z1257 u27 27)⟩,⟨Z2301,(R Z6612 u108 108),Z2301,Z2301⟩,⟨Z3222,(R Z7843 u108 108),Z3222,Z3222⟩⟩,⟨⟨Z390,Z4696,Z390,Z390⟩,⟨Z1478,(R Z5393 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨(R u79 Z657 79),(R Z4938 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5755 u36 36) u38 38) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5129 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2108 u42 42),(R (R Z6189 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u91 Z3063 91) 127),Z7634,(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1295,Z1295⟩,⟨Z2344,(R (R Z6684 u108 108) u118 118),Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨Z480,(R (R (R Z4775 u38 38) u84 84) u102 102),Z480,Z480⟩,⟨Z1503,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z7027 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨Z696,(R (R Z4993 u38 38) u102 102),Z696,Z696⟩,⟨Z1800,(R (R Z5784 u36 36) u124 124),Z1800,Z1800⟩,⟨(R u63 Z2814 63),(R (R Z7229 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4106,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1064,(R (R Z5155 u36 36) u124 124),Z1064,Z1064⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6223 u18 18) u82 82),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4566 u36 36),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u91 Z1370 91),(R Z5337 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2386 106),(R (R Z6758 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R (R Z4849 u36 36) u96 96),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1519,(R Z5659 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z7114 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3538⟩,⟨⟨(R u15 Z728 15),(R (R Z5019 u36 36) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1868 u108 108),(R (R Z5808 u38 38) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2871,(R (R Z7245 u18 18) u82 82),Z2871,Z2871⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4216 u36 36) u84 84),Z141,Z141⟩,⟨(R Z1153 u24 24),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨Z3186,(R Z7728 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4606 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,(R (R Z5372 u86 86) u96 96),Z1406,Z1406⟩,⟨Z2468,(R (R Z6876 u108 108) u118 118),Z2468,Z2468⟩,Z3325⟩,⟨⟨Z608,Z4891,Z608,Z608⟩,⟨(R Z1628 u24 24),(R (R Z5716 u36 36) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u36 36),(R (R Z7179 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩,⟨⟨(R u79 Z755 79),Z5051,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z5857,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5086 u86 86) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R Z6084 u108 108),Z2039,Z2039⟩,⟨(R u106 Z3008 106),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4298 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u91 Z1262 91),(R (R Z5267 u84 84) u96 96),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z2319,(R Z6640 u104 104),Z2319,Z2319⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z401 u104 104),(R Z4734 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1482,(R Z5405 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z6964 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨Z669,(R Z4944 u86 86),Z669,Z669⟩,⟨(R u106 Z1758 106),(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2750 u118 118),(R (R Z7215 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z5137,Z990,Z990⟩,⟨(R u106 Z2115 106),(R (R Z6195 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z7638 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨Z1304,(R Z5288 u84 84),Z1304,Z1304⟩,⟨Z2351,(R (R (R Z6731 u18 18) u74 74) u82 82),Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z484 u42 42),(R Z4787 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,(R Z5547 u36 36),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3510⟩,⟨⟨Z707,(R Z5004 u96 96),Z707,Z707⟩,⟨Z1812,(R (R Z5790 u38 38) u102 102),Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4126 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R (R Z5160 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2192,(R (R Z6231 u18 18) u82 82),Z2192,Z2192⟩,⟨(R u63 Z3140 63),(R Z7672 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4576 u36 36),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u91 Z1377 91),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2398 u102 102),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z573,(R Z4858 u96 96),Z573,Z573⟩,⟨Z1536,(R Z5667 u36 36),Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨(R u15 Z732 15),(R (R Z5024 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1886,Z1886⟩,⟨(R Z2884 u24 24),(R (R Z7249 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3767⟩⟩,⟨⟨⟨Z158,(R Z4234 u84 84),Z158,Z158⟩,⟨(R u88 Z1159 88),(R (R Z5204 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2240 u108 108),Z6448,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,(R Z7753 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4612 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1410,(R (R Z5377 u36 36) u86 86),Z1410,Z1410⟩,⟨Z2478,(R (R Z6894 u74 74) u104 104),Z2478,Z2478⟩,Z3352⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4911 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,(R (R Z7184 u18 18) u82 82),Z2679,Z2679⟩,Z3632⟩,⟨⟨(R u15 Z760 15),(R Z5056 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1981,(R Z5862 u124 124),Z1981,Z1981⟩,⟨(R u113 Z2955 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5093 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6159 u74 74),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3013 u124 124),(R (R (R Z7292 u18 18) u82 82) u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4308 u86 86) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,(R (R Z5272 u36 36) u84 84),Z1268,Z1268⟩,⟨Z2328,(R Z6656 u108 108),Z2328,Z2328⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z426 1),Z4747,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1494 u95 95),(R (R Z5415 u86 86) u124 124),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2531 113),Z6978,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨Z678,(R (R Z4950 u86 86) u124 124),Z678,Z678⟩,⟨(R Z1786 u36 36),(R Z5774 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2771,(R (R Z7219 u18 18) u82 82),Z2771,Z2771⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4081 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5144 u96 96),Z1023,Z1023⟩,⟨Z2135,(R (R Z6204 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3093,Z7642,Z3093,Z3093⟩⟩,⟨⟨Z261,(R Z4538 u96 96),Z261,Z261⟩,⟨Z1318,(R (R Z5308 u84 84) u124 124),Z1318,Z1318⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6749 u18 18) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z517 15),(R Z4793 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1511,(R (R Z5553 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2569 113),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3522⟩,⟨⟨Z717,(R (R Z5010 u96 96) u124 124),Z717,Z717⟩,⟨Z1817,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R Z7237 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4156 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1084,(R (R Z5164 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2199,Z6272,Z2199,Z2199⟩,⟨(R u127 Z3154 127),(R Z7700 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4588 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u91 Z1387 91),(R Z5362 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6819,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨Z581,(R (R Z4870 u38 38) u102 102),Z581,Z581⟩,⟨(R Z1549 u96 96),(R (R Z5679 u38 38) u102 102),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z7164 u74 74) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3564⟩,⟨⟨(R u79 Z743 79),(R (R Z5028 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7254 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4256 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1181 u95 95),(R (R (R Z5213 u38 38) u84 84) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2252,Z6572,Z2252,Z2252⟩,⟨Z3200,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z366,(R (R Z4620 u38 38) u102 102),Z366,Z366⟩,⟨Z1414,(R (R Z5381 u36 36) u86 86),Z1414,Z1414⟩,⟨(R Z2503 u108 108),(R (R Z6904 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3372⟩,⟨⟨(R u15 Z621 15),Z4917,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5730 u96 96) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z7189 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3639⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1999,Z5930,Z1999,Z1999⟩,⟨Z2965,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z2965,Z2965⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4012 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R (R Z5106 u38 38) u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2096,(R (R Z6176 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z7351 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4378 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R (R Z5276 u36 36) u84 84),Z1286,Z1286⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4759 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u95 95),(R (R Z5476 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),(R Z7011 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3462⟩,⟨⟨Z691,(R (R Z4970 u38 38) u102 102),Z691,Z691⟩,⟨Z1796,(R Z5779 u36 36),Z1796,Z1796⟩,⟨(R Z2778 u38 38),(R (R (R Z7225 u18 18) u82 82) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4087 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1045,(R Z5149 u36 36),Z1045,Z1045⟩,⟨(R u106 Z2179 106),(R (R Z6212 u18 18) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3097,(R Z7655 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4554 u36 36) u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5329 u86 86) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2378,(R (R Z6754 u18 18) u82 82),Z2378,Z2378⟩,(R u63 Z3265 63)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R Z4798 u86 86),(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨Z1515,(R (R Z5558 u38 38) u102 102),Z1515,Z1515⟩,⟨Z2594,(R (R (R Z7050 u18 18) u74 74) u82 82),Z2594,Z2594⟩,Z3528⟩,⟨⟨(R Z722 u74 74),(R Z5015 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1860,(R (R Z5804 u38 38) u102 102),Z1860,Z1860⟩,⟨Z2855,(R (R (R Z7241 u18 18) u82 82) u104 104),Z2855,Z2855⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4206 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5193 u84 84) u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2212,Z6328,Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z7723 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4600 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5367 u86 86) u96 96),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6850,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨Z589,(R (R (R Z4874 u38 38) u102 102) u124 124),Z589,Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5709 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R Z7175 u18 18) u82 82),Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z5044,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5826 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3813⟩⟩,⟨⟨⟨Z176,(R (R Z4274 u36 36) u86 86),Z176,Z176⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5248 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6591,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3213,(R Z7829 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R Z378 u24 24),Z4678,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1452,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u79 Z646 79),(R (R Z4927 u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5748 u96 96) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩,⟨⟨(R u15 Z768 15),(R Z5074 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨Z2980,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2980,Z2980⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),(R Z5082 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2028 u104 104),Z6052,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2997 106),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4284 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1259 u27 27),(R (R Z5260 u84 84) u96 96),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2314,Z6628,Z2314,Z2314⟩,⟨(R Z3224 u118 118),(R (R Z7844 u108 108) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4714 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1479,(R (R Z5395 u86 86) u124 124),Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u79 Z658 79),(R (R Z4941 u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5756 u36 36) u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4054 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z5134,Z978,Z978⟩,⟨(R u106 Z2110 106),(R (R Z6191 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3073,Z7635,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z238 65),(R Z4476 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1298,Z1298⟩,⟨Z2345,(R Z6688 u108 108),Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z481 u42 42),(R Z4778 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1504,(R Z5541 u96 96),Z1504,Z1504⟩,⟨Z2541,(R Z7028 u108 108),Z2541,Z2541⟩,Z3505⟩,⟨⟨Z697,(R Z5000 u124 124),Z697,Z697⟩,⟨Z1808,(R Z5785 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R (R Z7230 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R Z4114 u124 124),Z88,Z88⟩,⟨Z1065,(R Z5156 u36 36),Z1065,Z1065⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z6224 u18 18) u82 82),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3128 63),(R Z7669 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4568 u36 36),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1371 91),(R Z5339 u86 86),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨(R u106 Z2387 106),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,(R (R Z5661 u96 96) u124 124),Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R (R Z7116 u74 74) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3540⟩,⟨⟨(R u15 Z729 15),(R Z5020 u36 36),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5809 u38 38) u102 102) u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3763⟩⟩,⟨⟨⟨Z147,(R (R (R Z4218 u38 38) u84 84) u102 102),Z147,Z147⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2236 u108 108),(R Z6424 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3188,(R Z7730 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4607 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1407,Z1407⟩,⟨Z2469,Z6880,Z2469,Z2469⟩,Z3326⟩,⟨⟨(R Z612 u74 74),(R Z4904 u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1629,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1629,Z1629⟩,⟨(R Z2671 u36 36),(R (R Z7180 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3618⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5052 u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1977,(R Z5858 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z7264 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z6100,Z2040,Z2040⟩,⟨Z3009,(R (R Z7289 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z193 u84 84),(R Z4300 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u91 Z1264 91),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨Z2321,(R (R Z6648 u104 104) u118 118),Z2321,Z2321⟩,(R Z3228 u118 118)⟩,⟨⟨Z406,(R Z4735 u86 86),Z406,Z406⟩,⟨Z1490,(R (R Z5406 u86 86) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6971,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨Z671,(R Z4946 u86 86),Z671,Z671⟩,⟨(R Z1761 u102 102),(R (R (R Z5760 u36 36) u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,(R (R Z7216 u18 18) u82 82),Z2755,Z2755⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5138 u36 36) u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z6196 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3087,Z7639,Z3087,Z3087⟩⟩,⟨⟨Z249,(R (R Z4516 u36 36) u96 96),Z249,Z249⟩,⟨Z1307,(R (R Z5290 u84 84) u124 124),Z1307,Z1307⟩,⟨Z2352,(R (R Z6741 u74 74) u104 104),Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z4788 u86 86) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1508,(R Z5548 u36 36),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3512⟩,⟨⟨Z711,(R Z5006 u96 96),Z711,Z711⟩,⟨Z1813,(R (R Z5791 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z7234 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4146 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z5161 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2193,(R (R Z6232 u18 18) u82 82),Z2193,Z2193⟩,⟨(R u127 Z3151 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4580 u36 36),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u91 Z1381 91),(R Z5359 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R (R Z6763 u18 18) u82 82),Z2401,Z2401⟩,(R u63 Z3274 63)⟩,⟨⟨Z574,(R (R (R Z4859 u36 36) u38 38) u102 102),Z574,Z574⟩,⟨Z1545,(R Z5668 u36 36),Z1545,Z1545⟩,⟨(R u113 Z2633 113),(R (R Z7154 u74 74) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨(R u15 Z735 15),(R (R Z5025 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),(R (R Z5813 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2885 u24 24),(R (R (R Z7250 u18 18) u82 82) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3773⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4238 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1161 88),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨Z3196,(R (R Z7777 u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z349,(R (R (R Z4614 u38 38) u102 102) u124 124),Z349,Z349⟩,⟨Z1411,(R (R Z5378 u36 36) u86 86),Z1411,Z1411⟩,⟨Z2479,(R (R Z6896 u74 74) u108 108),Z2479,Z2479⟩,Z3353⟩,⟨⟨(R Z616 u108 108),(R (R Z4912 u38 38) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2685,(R (R Z7185 u18 18) u82 82),Z2685,Z2685⟩,Z3633⟩,⟨⟨(R u15 Z761 15),(R (R Z5057 u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1983,(R Z5869 u124 124),Z1983,Z1983⟩,⟨(R u113 Z2956 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5100 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6172 u18 18) u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3018,(R Z7338 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R Z4310 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u91 Z1273 91),(R (R Z5273 u36 36) u84 84),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z446 65),(R Z4749 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u95 95),(R (R Z5417 u86 86) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2532 113),(R Z6985 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨Z688,(R Z4951 u86 86),Z688,Z688⟩,⟨(R Z1787 u36 36),(R Z5775 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5146 u96 96) u124 124),Z1025,Z1025⟩,⟨(R u106 Z2167 106),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3094,(R Z7647 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z268,(R (R Z4546 u96 96) u124 124),Z268,Z268⟩,⟨Z1321,(R Z5309 u84 84),Z1321,Z1321⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6751 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z519 15),(R Z4794 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1512,(R (R Z5554 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2570 113),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩,⟨⟨(R Z718 u74 74),(R Z5011 u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1847,(R (R Z5795 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u127 Z2849 127),(R (R Z7238 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4186,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,Z5189,Z1085,Z1085⟩,⟨Z2204,(R Z6276 u108 108),Z2204,Z2204⟩,⟨(R u127 Z3162 127),(R Z7707 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4590 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6827 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z585,(R (R Z4871 u38 38) u102 102),Z585,Z585⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5700 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2647,(R (R (R Z7165 u74 74) u108 108) u118 118),Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u79 Z744 79),Z5030,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z5823,Z1912,Z1912⟩,⟨Z2912,(R (R (R Z7255 u18 18) u82 82) u118 118),Z2912,Z2912⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4258 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1218 88),(R Z5218 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2261,(R Z6576 u104 104),Z2261,Z2261⟩,⟨Z3201,(R (R Z7826 u104 104) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z374 u24 24),Z4628,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u91 Z1423 91),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2504 u104 104),(R (R Z6905 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3375⟩,⟨⟨(R u15 Z622 15),(R Z4919 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7190 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3641⟩,⟨⟨(R u15 Z765 15),(R Z5069 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R Z5934 u108 108),Z2002,Z2002⟩,⟨Z2966,(R (R (R Z7274 u18 18) u82 82) u104 104),Z2966,Z2966⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u27 27),Z5114,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2104 u42 42),(R (R Z6183 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u91 Z3057 91) 127),(R (R Z7378 u104 104) u108 108),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4384 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1288,Z1288⟩,⟨Z2341,(R Z6675 u108 108),Z2341,Z2341⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),Z4764,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z5521 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2536 113),(R Z7018 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨Z692,Z4976,Z692,Z692⟩,⟨Z1797,(R (R Z5781 u36 36) u124 124),Z1797,Z1797⟩,⟨(R Z2779 u38 38),(R (R Z7226 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4088 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5151 u36 36),Z1046,Z1046⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3124,Z7656,Z3124,Z3124⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4556 u36 36) u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R (R Z5331 u38 38) u86 86) u102 102),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u106 Z2380 106),(R (R Z6755 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z4817 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1516,Z5574,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3531⟩,⟨⟨(R Z723 u74 74),(R Z5016 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z5805 u38 38) u102 102) u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2859,(R (R Z7242 u18 18) u82 82),Z2859,Z2859⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4210 u84 84) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1100 u24 24),(R (R Z5194 u84 84) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2214,(R Z6332 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z7724 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4602 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5369 u86 86) u96 96),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6864 u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3321⟩,⟨⟨Z590,(R (R Z4875 u38 38) u102 102),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5713 u36 36) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,(R (R Z7176 u18 18) u82 82),Z2662,Z2662⟩,Z3614⟩,⟨⟨(R u79 Z750 79),Z5046,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z5828,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩,⟨⟨⟨Z178,(R (R Z4276 u36 36) u86 86),Z178,Z178⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5254 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6600,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3215,(R (R Z7830 u104 104) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z379 u24 24),Z4680,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1468,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2511 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3394⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5749 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z7194 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨(R u79 Z785 79),(R Z5076 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2019,(R Z6012 u108 108),Z2019,Z2019⟩,⟨(R Z2988 u42 42),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34050 ok34050)
