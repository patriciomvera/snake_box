import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s33847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 8707745998485074772004) (lf 57349)) (node (lf 1269903) (lf 1117002671837872200) (lf 1269903) (lf 1269903)) (node (lf 11953940565910847266882) (lf 1080959575597416494) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68727060930605) (lf 1062960569982378058) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 4899151881) (lf 3211609) (lf 93463857643562) (lf 4899151881)) (node (lf 1400875) (lf 9150404794865009737744) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 113255335444544) (lf 15906480325) (lf 15906480325)) (node (lf 68727329169461) (lf 8707628889501600137224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 107212048072720) (lf 9002983993249698086980) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 1117002666804314136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135254427492502) (lf 1080983764853276756) (lf 135254427492502) (lf 135254427492502)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 95668450885678) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639543) (lf 1117004868243882012) (lf 8120639543) (lf 8120639543)) (node (lf 1892547) (lf 860288694903832612) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7969822183543728963604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3440961) (lf 7969939285930133831716) (lf 1597575)) (node (lf 1335331) (lf 138552156643452) (lf 1335331) (lf 1335331)) (node (lf 56629748359175) (lf 1135019268364009524) (lf 56629748359175) (lf 56629748359175)) (node (lf 1080994218402152652) (lf 6272523563778688778248) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033517067) (lf 3211625) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 1053944578863022218) (lf 900805692213133336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15973605518) (lf 112163608494152) (lf 15973605518) (lf 15973605518)) (node (lf 1135043461982748852) (lf 7969876220142187741192) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 720655664502898824) (lf 13691805720) (lf 1098993765584617552) (lf 720655664502898824)) (node (lf 101716973740197) (lf 1117010363385823256) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885015) (lf 860264503768612872) (lf 16711885015) (lf 16711885015)) (node (lf 16980599021) (lf 9002839847275296391180) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475188) (lf 927841584031383596) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 1062930883168305172) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7453313359374526644262) (lf 4630683653)) (node (lf 125355399856260) (lf 981902377450422358) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 1117004869988712502) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 101160439038008) (lf 9887652990688889487364)) (node (lf 11745419407) (lf 138546786959384) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 9150566955237920948296) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 1098953083654373384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 89620667170844) (lf 14161240211) (lf 14161240211)) (node (lf 16443154581) (lf 981870486713892892) (lf 16443154581) (lf 16443154581)) (node (lf 138003407855771) (lf 105012487913480) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 8707836057283482812428) (lf 1007735) (lf 1007735))) (node (node (lf 1279038238836817932) (lf 107214866645050) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 136347495432236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927719) (lf 1062942977796333610) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 7969741127546529169444) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 9002956955159259398182) (lf 4764803079)) (node (lf 819750800901554310) (lf 1135043458626453624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 8707601867903835865096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3359103) (lf 107757508804676) (lf 1171471)) (node (lf 63225610002451) (lf 112162668757016) (lf 63225610002451) (lf 63225610002451)) (node (lf 48933972254741) (lf 1117010369023246422) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 6789140486433576091660) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98966046916740) (lf 100066497314860) (lf 98966046916740) (lf 98966046916740)) (node (lf 135801968418967) (lf 112160655540252) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777825) (lf 76972189941772) (lf 1777825) (lf 1777825)) (node (lf 2105473) (lf 7748380189865518874644) (lf 2105473) (lf 2105473))) (node (node (lf 1286285) (lf 131954482479168) (lf 1286285) (lf 1286285)) (node (lf 1564859) (lf 138552156323884) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 909834883244310596) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 801730898994544676) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 972867685371658276) (lf 90119)) (node (lf 1564815) (lf 13691543636) (lf 1564815) (lf 1564815)) (node (lf 125907840344261) (lf 819754093865517108) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788193594314407980) (lf 129749620613200) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79174032212100) (lf 3473755) (lf 1098971775352045610) (lf 79174032212100)) (node (lf 32438747488267) (lf 900799095949033488) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062962225558880396) (lf 117653516222528) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028083) (lf 9002812823478508863496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 107212852920344) (lf 115454224498758) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 117661435084824) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882133) (lf 1135043453861691476) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 765688907835981836) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 112163273687086) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 1116978477548601372) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 90166329393188) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 7453367392674450538516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3547567) (lf 9003074047650059616292) (lf 1335443)) (node (lf 417827) (lf 963883580894396494) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 100061195796534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3195245) (lf 1062947375842721842) (lf 11476770955)) (node (lf 59926403964941) (lf 1116978477548142616) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 1117004871196672072) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 945830694041993224) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 117658683621400) (lf 8707836095766389784658) (lf 3422724115)) (node (lf 16443154611) (lf 1135039055815114776) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 738665112055087112) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 7748515293456293724172) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111123) (lf 107214598209590) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 1080963973643681836) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 882796792805621798) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 9002956945263654748180) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 8707691956389057855526) (lf 11074084997)) (node (lf 3691372583) (lf 1117010368419266646) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 1135007169977679926) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 3449251) (lf 909828285167910968) (lf 86321394720907)) (node (lf 1425552) (lf 900818886352863256) (lf 1425552) (lf 1425552)) (node (lf 1089990970954113218) (lf 9298276015816687157320) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131065) (lf 9002983960264349253640) (lf 8121131065) (lf 8121131065))) (node (node (lf 15944596496403) (lf 112161126055964) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 7379481341585722294300) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794205) (lf 972852292678778888) (lf 1794205) (lf 1794205)) (node (lf 115457138689183988937637950) (lf 6789140490831622602772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361557) (lf 109962102112320) (lf 10537361557) (lf 10537361557)) (node (lf 16980025501) (lf 109956800512044) (lf 16980025501) (lf 16980025501)) (node (lf 16577781927) (lf 1062947375842844722) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 7231889378995314442276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 79169132363792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 963880277192015936) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577880275) (lf 747672309632122888) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 3506559) (lf 909834882237677636) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 113254932676632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308436063486623764) (lf 1135026966556016730) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056315) (lf 738667310071709708) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 109964249595948) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 918844285615931420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 860277698713649172) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 765693305882492948) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 138551552344128) (lf 778273) (lf 778273)) (node (lf 1441222253865320504) (lf 136347495596076) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 828752496087728164) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7748542328248197529636) (lf 1106053)) (node (lf 2214830097) (lf 119860458971226) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878649893058) (lf 1116991671687970868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057873101) (lf 1062964968028889170) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 109960827576454) (lf 3514795) (lf 828760192669122610) (lf 109960827576454)) (node (lf 90068884532266470469812234) (lf 927853683088670736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139599) (lf 981902372551442496) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028021) (lf 828737103596027912) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389081661512712200) (lf 98966985670680) (lf 972892974139195462) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 138552156323864) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882073) (lf 9150666044325327929434) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227619436) (lf 801717704855011340) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84628054252200188107210760) (lf 1135002774548742190) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362543129) (lf 112161863352364) (lf 4362543129) (lf 4362543129)) (node (lf 8929278100447367282850) (lf 105014366961700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 8707745989688981749780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3260741) (lf 765703201487142950) (lf 872488965)) (node (lf 1466531) (lf 1117005970372755534) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 1135007169977516086) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3211631) (lf 882806686732550200) (lf 11476885643)) (node (lf 1351139264859242508) (lf 4295327768) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12396716465226540187664) (lf 963880277192114248) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 909801896888844296) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 131954482479128) (lf 5570453523) (lf 5570453523)) (node (lf 12416622757) (lf 819740897712635932) (lf 12416622757) (lf 12416622757)) (node (lf 12765696389844703002650) (lf 860288693024784392) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105597) (lf 76971183226892) (lf 2105597) (lf 2105597))) (node (node (lf 8043618171440365453450) (lf 1116992774085738550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751532957843482) (lf 1080966172666970156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 945860936248999974) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 6272640672762163413028) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 7748515307749944885286) (lf 13221601413)) (node (lf 6912663591) (lf 1117012562409111587) (lf 6912663591) (lf 6912663591)) (node (lf 14497161352) (lf 112162668806202) (lf 14497161352) (lf 14497161352)) (node (lf 13577380161132323242064) (lf 6567779555349635563528) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112709673787525) (lf 3219847) (lf 1062950674377605176) (lf 112709673787525)) (node (lf 16107552912) (lf 900819985864507416) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 1135020369486250062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 7231790286609372577804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46730922074117) (lf 963877533110681628) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957927) (lf 7379517370382741323804) (lf 101717107957927) (lf 101717107957927)) (node (lf 1679517) (lf 860277698176778252) (lf 1679517) (lf 1679517)) (node (lf 2105535) (lf 738671708118220820) (lf 2105535) (lf 2105535))) (node (node (lf 10805813397) (lf 113260637044800) (lf 10805813397) (lf 10805813397)) (node (lf 16912957596) (lf 1117002666804314156) (lf 16912957596) (lf 16912957596)) (node (lf 991335) (lf 105015709057080) (lf 991335) (lf 991335)) (node (lf 3522847) (lf 7748398213060121411620) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 828755795293700138) (lf 11208417415)) (node (lf 3825524745) (lf 1116971880478343184) (lf 3825524745) (lf 3825524745)) (node (lf 8634058123378647646346) (lf 1135017065582231616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 945863679390908484) (lf 11745239183)) (node (lf 100617462112403) (lf 131948912050200) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151126) (lf 963883575726997582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266875) (lf 9002749775282748817420) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642899) (lf 113262784528428) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 8855337961075482624028) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 909808494965243924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 801722102230433812) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 927851487487967304) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1117024657037197356) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 118760074313798) (lf 16040943819) (lf 16040943819)) (node (lf 3522861) (lf 7969822192339821985828) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 945846087204864036) (lf 1597573)) (node (lf 4362346513) (lf 131955086458947) (lf 4362346513) (lf 4362346513)) (node (lf 1026932878448541828) (lf 8855337974269622157364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091597) (lf 1098997069152944216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1812045835) (lf 3260771) (lf 7969822200036403380274) (lf 1812045835)) (node (lf 129204361715851) (lf 9150566924451595370512) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 1135026961187029056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618513076) (lf 9002839845076273135624) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88520417976457) (lf 10939269144) (lf 9002956974950468698186) (lf 88520417976457)) (node (lf 64325255864341) (lf 119852807913496) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426767385) (lf 105015306608690) (lf 66526426767385) (lf 66526426767385)) (node (lf 1711438235534524524) (lf 7453313345080875483148) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 6107144219) (lf 107214463991860) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297269) (lf 1080962874132037676) (lf 136901614297269) (lf 136901614297269)) (node (lf 827461) (lf 972882533879054372) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 7748542319452104507412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8707664934791293583398) (lf 1409392645)) (node (lf 6778363941) (lf 131954482479188) (lf 6778363941) (lf 6778363941)) (node (lf 4899528713) (lf 8043681236124437119030) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3178869) (lf 7969876246530466807864) (lf 1155085)) (node (lf 11142328850567594819598) (lf 117653515894808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 1135017065582329928) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 9002920909869565952008) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 138551552344088) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 112160655376412) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 74773166604296) (lf 14698569883) (lf 14698569883)) (node (lf 2072813) (lf 1062926485121794060) (lf 2072813) (lf 2072813))) (node (node (lf 10477894764999764770828) (lf 900822190994817082) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550758555) (lf 5637668908) (lf 12550758555) (lf 12550758555)) (node (lf 909415) (lf 1098983323579875366) (lf 909415) (lf 909415)) (node (lf 3522841) (lf 747687702794911780) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7748542329347709157414) (lf 7231862348606289805445)) (node (lf 56628540137479) (lf 1135026965952036954) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 918844287629197370) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 7453223270889304653832) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 3441021) (lf 9002956965054864048184) (lf 918813498284261508)) (node (lf 63225610018867) (lf 1080963973643681816) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158341) (lf 136353133035604) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 9002677717688710758412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980840616371454885892) (lf 1134996726765027356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 9297978754052024352796) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663))) (node (node (lf 1319069) (lf 117660831105088) (lf 1319069) (lf 1319069)) (node (lf 532543) (lf 117661435084844) (lf 532543) (lf 532543)) (node (lf 991305) (lf 101161445752888) (lf 991305) (lf 991305)) (node (lf 3309861) (lf 6789203550022498926628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677795335) (lf 3473751) (lf 9002839863767970807850) (lf 1677795335)) (node (lf 466981) (lf 918820095554453520) (lf 466981) (lf 466981)) (node (lf 112713566560397) (lf 119860458373184) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867109) (lf 7231889363602151653384) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 900809545336029200) (lf 7969939303522319876164) (lf 11745222791)) (node (lf 133603213631667) (lf 109956800512024) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415255) (lf 9298140911126400680014) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 747674508655378444) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 131952334995500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 112160655704092) (lf 4362543159) (lf 4362543159)) (node (lf 1876163) (lf 860278799299035172) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 828743699994705940) (lf 2105585) (lf 2105585))) (node (node (lf 1319063) (lf 981894683016511560) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 900815587818078254) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 111057050402890) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 7453367401470543560740) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 9002893903664964468772) (lf 90117)) (node (lf 1564827) (lf 1135017068199903304) (lf 1564827) (lf 1564827)) (node (lf 11953940559313576148996) (lf 9150566940944269787182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792429613) (lf 115455096930384) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 1062942977796128810) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 900799095143661584) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 981897974504865856) (lf 13758931085) (lf 13758931085)) (node (lf 112434528969722038816768052) (lf 9002776794681489833992) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18143082815497) (lf 1080971122617221136) (lf 9003074065242245660740) (lf 18143082815497)) (node (lf 8929061900174174208146) (lf 1135017065582231576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135254360342678) (lf 1117012562409111636) (lf 135254360342678) (lf 135254360342678)) (node (lf 16846250171) (lf 6789167508031340363788) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 107214061174830) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136281) (lf 1135019266753396764) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 8707691946493453205524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3473729) (lf 9002956954059747770404) (lf 1204363)) (node (lf 303139) (lf 138552156905596) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 918836590779252790) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135039063399416012) (lf 6789032397843495747592) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 80396297311661228071944203) (lf 3228009) (lf 909824986230341682) (lf 80396297311661228071944203)) (node (lf 8633913991695749628042) (lf 112160655245336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895118) (lf 963882483865796680) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 113262784528408) (lf 1062968266563715152) (lf 1204243)) (node (lf 101716973740181) (lf 1080983764853276696) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 630578720997998600) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599021) (lf 882782497476739084) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550643867) (lf 112163273752630) (lf 12550643867) (lf 12550643867)) (node (lf 16644513974) (lf 100061195714604) (lf 16644513974) (lf 16644513974)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 1098959680724140052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 828753596270444582) (lf 4630814725)) (node (lf 1026919682161262724) (lf 981902379597906006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 1135019268498227254) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 666607517010395144) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605194) (lf 3375481) (lf 972878680487936056) (lf 9887652997286160605194)) (node (lf 16040452263) (lf 1116988373152940056) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 9298140907827865796680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 7969939270536971042824) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 107212853215260) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 1080949679992438812) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020317460381850) (lf 74773166686216) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007711) (lf 9002983962463372509196) (lf 1007711) (lf 1007711))) (node (node (lf 1279039888305586188) (lf 963872585778118714) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550840477) (lf 138546787123244) (lf 12550840477) (lf 12550840477)) (node (lf 7986798631) (lf 882810542271004722) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 8707610890496253411364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 8707836071577133973542) (lf 2617368583)) (node (lf 1035927981531652258) (lf 702640708586242064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 9150566947541339553850) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 9002749773083725561864) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3383707) (lf 972885277557702724) (lf 3154255887)) (node (lf 63225878437907) (lf 1116994970222805016) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610133) (lf 1135024767532761174) (lf 64327403610133) (lf 64327403610133)) (node (lf 1121531563521802424) (lf 7231862344203410636812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810733704834072708) (lf 10939269164) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 1080949679992602652) (lf 135801968320663) (lf 135801968320663)) (node (lf 17181638816) (lf 972882532268441612) (lf 17181638816) (lf 17181638816)) (node (lf 8658067577) (lf 8707610881700160389140) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 136350381572160) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1080977167783411756) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 107758515519556) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 8707664933691781955620) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 1062939679261245476) (lf 155659)) (node (lf 855771900466610318) (lf 13691805780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 112713432342661) (lf 9150404814656219037748) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788191944845590572) (lf 134148203872319) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 900799099506311300) (lf 3490139) (lf 9002956957358282653738) (lf 900799099506311300)) (node (lf 58827831894059) (lf 8043681215233716191248) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 131948912214080) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 7231952413996934955016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907356971112272592904) (lf 10939105304) (lf 118753162035270) (lf 82209907356971112272592904)) (node (lf 31339638579221) (lf 119860458373144) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603545) (lf 8855419057754612645974) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727732084845) (lf 7969759128750899150860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054144109948558278664) (lf 95668451049518) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825639449) (lf 8043744272225569259548) (lf 3825639449) (lf 3825639449)) (node (lf 1990851) (lf 909832139095752740) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 882786896194338836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3178821) (lf 6789167522324991524902) (lf 1597587)) (node (lf 1351843) (lf 963883583041880142) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 981884780365217846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 630578719991365640) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3244397) (lf 1098976173398556722) (lf 13624254603)) (node (lf 59926403915789) (lf 1134992876326060056) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 1135019269706186824) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 972852292208869384) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 117660831105048) (lf 9002984000946279481426) (lf 5570207763)) (node (lf 99517816152213) (lf 1135043453861691416) (lf 99517816152213) (lf 99517816152213)) (node (lf 67626072694859) (lf 860278797419986952) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050869) (lf 7969876222341210996748) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550627467) (lf 963870386754863158) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 1116992771199516716) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 105014501097510) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 8707836061681529323540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 9002839861568947552294) (lf 13221568645)) (node (lf 3154436103) (lf 1135024764781297750) (lf 3154436103) (lf 3154436103)) (node (lf 14497161412) (lf 8855419040162426601526) (lf 14497161412) (lf 14497161412)) (node (lf 7584211053) (lf 9002677715489687502856) (lf 7584211053) (lf 7584211053))) (node (node (lf 112709673787531) (lf 3506553) (lf 7969903268128231079992) (lf 112709673787531)) (node (lf 1966254) (lf 112162266054680) (lf 1966254) (lf 1966254)) (node (lf 981902380672499858) (lf 113263388557390) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8120901689) (lf 9003074032256896827400) (lf 8120901689) (lf 8120901689))) (node (node (lf 29139004465171) (lf 112163273539612) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 918829991964557340) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980336845) (lf 1062954524547579912) (lf 16980336845) (lf 16980336845)) (node (lf 2105595) (lf 7231862348601457147924) (lf 2105595) (lf 2105595))) (node (node (lf 10537361549) (lf 109964249595968) (lf 10537361549) (lf 10537361549)) (node (lf 12483723420) (lf 963880277192015916) (lf 12483723420) (lf 12483723420)) (node (lf 135255904018598) (lf 1098983324385181746) (lf 135255904018598) (lf 135255904018598)) (node (lf 3440927) (lf 765702101304426532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 7231952432688632627242) (lf 10134560903)) (node (lf 3825524773) (lf 900799095143333904) (lf 3825524773) (lf 3825524773)) (node (lf 8634058124478226456770) (lf 981894675969933376) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 7453232278088559411208) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 3539327) (lf 7748542345840383574084) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 5637668888) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1117024662674407536) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 7748371178268217606156) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 13691543596) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 900805693018800156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 860278798225293332) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 112163608395811) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 1080981565829988396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 111057050353734) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 7453313358275015016484) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7969903257133114802212) (lf 1138821)) (node (lf 4362346525) (lf 119860459233370) (lf 4362346525) (lf 4362346525)) (node (lf 918844288368394372) (lf 918844287226544180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104127639757) (lf 1098993765584617535) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 109960827576452) (lf 3162467) (lf 7453313365971596410930) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 112159850397712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523106831) (lf 1117010363385823296) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641205941) (lf 7748461248061741924360) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79724190736521) (lf 100066497314840) (lf 1098993765584617542) (lf 79724190736521)) (node (lf 64324987412501) (lf 981897974504865816) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865737) (lf 105013293342740) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711438235534573684) (lf 9002812825677532119052) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 84628054252200188107194376) (lf 1135014320159031342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120705081) (lf 819754091852234796) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 90166329475108) (lf 1876069) (lf 1876069)) (node (lf 3457291) (lf 9002893894868871446548) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8707628905994274553894) (lf 1409359877)) (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 918844287360761910) (lf 5436416071) (lf 5436416071)) (node (lf 110620845065368920025317422) (lf 6051198663690790535176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624369291) (lf 3285391) (lf 7453367412465659838520) (lf 13624369291)) (node (lf 1433647) (lf 109955994976280) (lf 1433647) (lf 1433647)) (node (lf 1513271052884049936) (lf 981894675970031688) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16712130775) (lf 7748542312855034740744) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 136350381572120) (lf 10134659219) (lf 10134659219)) (node (lf 12416622741) (lf 837755296490553372) (lf 12416622741) (lf 12416622741)) (node (lf 12765696389844702937114) (lf 882810539452432392) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549869) (lf 972854491232124940) (lf 16980549869) (lf 16980549869))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 12550824107) (lf 109955995140140) (lf 12550824107) (lf 12550824107)) (node (lf 15369543845) (lf 972882534013272102) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 6567788577942053109796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8707745999584586399782) (lf 11074183301)) (node (lf 30239724199943) (lf 1117012562409111619) (lf 30239724199943) (lf 30239724199943)) (node (lf 118760746287240) (lf 102260219052090) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175194349) (lf 6789140484234552836104) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 3375485) (lf 1098979471933440056) (lf 112710479126669)) (node (lf 1966224) (lf 112162400288792) (lf 1966224) (lf 1966224)) (node (lf 48933972369477) (lf 117661435084884) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 666609716033650700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801155093) (lf 981891931620196380) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 918834390011133980) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072733) (lf 738667311078342668) (lf 2072733) (lf 2072733)) (node (lf 2056439) (lf 7748371182666264117268) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 113262784528448) (lf 10805813397) (lf 10805813397)) (node (lf 138550948823196) (lf 1135017065582231596) (lf 138550948823196) (lf 138550948823196)) (node (lf 8121098313) (lf 909832140437930040) (lf 8121098313) (lf 8121098313)) (node (lf 3178789) (lf 7969759141945038684196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 747680011046158471) (lf 3359063) (lf 7748461266753439596586) (lf 747680011046158471)) (node (lf 466983) (lf 702640709660016656) (lf 466983) (lf 466983)) (node (lf 8634058124478159274122) (lf 113263388508224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 89619861700624) (lf 972885277557784644) (lf 13892722831)) (node (lf 133602945179827) (lf 136347495432216) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 981897974504915022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 6272640659568023879692) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 10939433004) (lf 12282159239) (lf 12282159239)) (node (lf 3825655861) (lf 9150485866255372320796) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 81370236452884) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 801722102901522452) (lf 2105597) (lf 2105597))) (node (node (lf 778263) (lf 109964249694280) (lf 778263) (lf 778263)) (node (lf 581699) (lf 1135039055815114796) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 118753631862854) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 8707691955289546227748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 972867685371740196) (lf 1138823)) (node (lf 10805813393) (lf 131955087138928) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 927853685504589876) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590605) (lf 5460866824533992112136) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885787659) (lf 3309923) (lf 8707691962986127622194) (lf 2885787659)) (node (lf 837765199679471754) (lf 85764859985944) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15973605578) (lf 1117024657037197376) (lf 15973605578) (lf 15973605578)) (node (lf 1135043461982863540) (lf 882780298453483528) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731940489) (lf 13086752792) (lf 8707836091368343273546) (lf 9731940489)) (node (lf 64324987297813) (lf 131948912214040) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900403601495457864) (lf 105015709261880) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139105067245805) (lf 828739302619283468) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644171) (lf 1135014320561684532) (lf 3959644171) (lf 3959644171)) (node (lf 12416630964) (lf 100059853537324) (lf 12416630964) (lf 12416630964)) (node (lf 827429) (lf 1062954526426628132) (lf 827429) (lf 827429)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 9002812839971183280166) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 136352529055828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416069) (lf 8855337975369133785142) (lf 5436416069) (lf 5436416069)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 3277173) (lf 8707746009480191049784) (lf 24740957921293)) (node (lf 11745452199) (lf 119852807585816) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 9150548940839411433544) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 945830694042075144) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 89620667007004) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 927827290380140572) (lf 134702591025301) (lf 134702591025301)) (node (lf 16846119115) (lf 909832137216704520) (lf 16846119115) (lf 16846119115)) (node (lf 1056891) (lf 1098955282677628940) (lf 1056891) (lf 1056891))) (node (node (lf 10477894764999764770828) (lf 900827140340645946) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16845856939) (lf 117653516058668) (lf 16845856939) (lf 16845856939)) (node (lf 974951) (lf 882798991828877354) (lf 974951) (lf 974951)) (node (lf 3375389) (lf 7453232293481722200100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3293521) (lf 972868784883367974) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1117024662070427760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 8043681238323460374586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 738665111048454152) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379338) (lf 3473789) (lf 8707836081472738623544) (lf 918820095555379338)) (node (lf 32439150206995) (lf 1116992771199516696) (lf 32439150206995) (lf 32439150206995)) (node (lf 46734814781461) (lf 138552156323924) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956054201) (lf 6125057699778824273932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 7379535384781250838556) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 882782499154460684) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615))) (node (node (lf 10537312397) (lf 119857706909760) (lf 10537312397) (lf 10537312397)) (node (lf 516155) (lf 119860458373164) (lf 516155) (lf 516155)) (node (lf 13282196226605658701896) (lf 972882535221231672) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3326245) (lf 7231925407792333471780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3490135) (lf 882798990151155754) (lf 1677860873)) (node (lf 303113) (lf 900799095143497744) (lf 303113) (lf 303113)) (node (lf 15906480331) (lf 131955086458944) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867093) (lf 765686708141637640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 900827137522073616) (lf 8707809066472044118084) (lf 13892706439)) (node (lf 133603213598867) (lf 963880277192015896) (lf 133603213598867) (lf 133603213598867)) (node (lf 135254427492562) (lf 981902372551442516) (lf 135254427492562) (lf 135254427492562)) (node (lf 16980598971) (lf 7453232280287582666764) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 136350381572140) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 963882480913006620) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 860280998322323492) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7453313349478921994260) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1080973869248479267) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 95663149285422) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 945866978798223434) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 882795692287361060) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 909817289648947236) (lf 155653)) (node (lf 1237135) (lf 113263389204558) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 6863008549512073887796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788193594314408036) (lf 118753631862864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 110510650499207) (lf 3391835) (lf 8707773023381373927466) (lf 110510650499207)) (node (lf 58827026571307) (lf 1116971880478670864) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 1080977167783411776) (lf 130305886822541) (lf 130305886822541)) (node (lf 112434676543674628493180980) (lf 801715505831755784) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361882121) (lf 1135014318145765392) (lf 111056043720774) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 113263388508184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 1117024657037197396) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 7231889365801174908940) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 900827139535339566) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 8043708243428550230044) (lf 4362543157) (lf 4362543157)) (node (lf 1990891) (lf 882795693293994020) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 9002839851673342902292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3506497) (lf 8707836070477622345764) (lf 1335435)) (node (lf 319523) (lf 113255335444515) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 900819985864589366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930598604) (lf 7231754255613330292744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722763) (lf 3309929) (lf 1098976173398474802) (lf 9597722763)) (node (lf 24741897609229) (lf 981870486713761816) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 981896882375311432) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147507) (lf 9002893888271801679880) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 10939432984) (lf 1098997064119550032) (lf 1543675923)) (node (lf 12148170917) (lf 1117012562409111576) (lf 12148170917) (lf 12148170917)) (node (lf 16711885001) (lf 860268901815189512) (lf 16711885001) (lf 16711885001)) (node (lf 2072827) (lf 7453367388276404027404) (lf 2072827) (lf 2072827))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 16644513972) (lf 963870381587218476) (lf 16644513972) (lf 16644513972)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 7969939277134040809492) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 7748461264554416341030) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1080981571400237142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416009) (lf 1080963973643927606) (lf 5436416009) (lf 5436416009)) (node (lf 16040714415) (lf 7748299118475156291592) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 1062950674377523256) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 819754091852234776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 9150666034429723279432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8658034805) (lf 9002956938666584981512) (lf 8658034805) (lf 8658034805))) (node (node (lf 7748434236364146507923) (lf 900809546141335580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1116978477548273692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794253) (lf 945860934235734024) (lf 1794253) (lf 1794253)) (node (lf 974959) (lf 6125057704176870785044) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 1116994973108994106) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980074677) (lf 112163608395820) (lf 16980074677) (lf 16980074677)) (node (lf 6912794663) (lf 97862910869554) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 9002758795676143108132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 6789203553321033809962) (lf 4764852231)) (node (lf 1035923583015338118) (lf 79167790186512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 112163608395840) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662547) (lf 6272640657369000624136) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3408255) (lf 1062957271447289924) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 109955995140120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 1080983771027472474) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315055288) (lf 738667309400621068) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 98966516703364) (lf 13086752812) (lf 98966516703364) (lf 98966516703364)) (node (lf 7010591510958326464662) (lf 1116978477548437532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 972854491702034444) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 136352529055808) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 117653516222508) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 9002812838871671652388) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548875) (lf 3506487) (lf 1098968476817080356) (lf 548875)) (node (lf 1318945) (lf 117661435715670) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 900818886352961588) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314358828) (lf 134148203995216) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 900799099506311300) (lf 3539291) (lf 8707836073776157229098) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 8855337954478412857360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523139655) (lf 136347495596096) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 828737102924939272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728588) (lf 13086588952) (lf 129749620490310) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 131955086458904) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882121) (lf 9150566962934502342742) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926889558125) (lf 6789203536828359393292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107210772) (lf 107214061338670) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 95661806960684) (lf 8120639541) (lf 8120639541)) (node (lf 1990819) (lf 909817291058266148) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7231889380094826070054) (lf 7158066364012550996100)) (node (lf 1368227) (lf 981897981551394894) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1080963973643763766) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 7969624018563054534664) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3309933) (lf 9002956961756329164850) (lf 11476787339)) (node (lf 1351104630041640972) (lf 98959536521240) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513271052884099144) (lf 927851480038883400) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7986667575) (lf 1062924286098456584) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 119857706909720) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 783712100156801052) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844703002698) (lf 860280996443275272) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249050861) (lf 8707745985290935238668) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957909034) (lf 1135007169977434156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676901) (lf 909832139229970470) (lf 15906676901) (lf 15906676901)) (node (lf 3326229) (lf 9002983966861419020308) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 7453367402570055188518) (lf 10000375941)) (node (lf 6912598055) (lf 1135024766928781398) (lf 6912598055) (lf 6912598055)) (node (lf 118760746287240) (lf 9150566945342316298294) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584194641) (lf 6125057697579801018376) (lf 7584194641) (lf 7584194641))) (node (node (lf 112710479093899) (lf 3539321) (lf 8707773031077955321912) (lf 112710479093899)) (node (lf 16107552912) (lf 1116991671687872536) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 981897982155374670) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 6051198665889813790732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698520733) (lf 1062924286098661384) (lf 14698520733) (lf 14698520733)) (node (lf 2105591) (lf 738671707447132180) (lf 2105591) (lf 2105591))) (node (node (lf 10537361549) (lf 13691543616) (lf 10537361549) (lf 10537361549)) (node (lf 16912957620) (lf 981894675969933356) (lf 16912957620) (lf 16912957620)) (node (lf 8121098343) (lf 882806686598291512) (lf 8121098343) (lf 8121098343)) (node (lf 3473695) (lf 7453250307880231714852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 828755794622611498) (lf 11208302727)) (node (lf 2617548809) (lf 112159849906192) (lf 2617548809) (lf 2617548809)) (node (lf 8043708269824413548682) (lf 1080973869248479296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 747672310303211528) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 13086916643) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 117653516058648) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587207) (lf 1135039061183922288) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 7969732107153134878732) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 13691805740) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 6789203541226405904404) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 112163609141320) (lf 221199) (lf 221199)) (node (lf 1441222253865320480) (lf 1117010363385823276) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906726091) (lf 6375997510) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 828752496758816804) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 8707773020082839044132) (lf 1204357)) (node (lf 2214797329) (lf 131955086458915) (lf 2214797329) (lf 2214797329)) (node (lf 8412634141899923931268) (lf 900818887158333492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 1062968272133914712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1138699) (lf 3195235) (lf 828760193340211250) (lf 1138699)) (node (lf 102816082649227) (lf 1117004867438575632) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1080983764853276736) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664461493) (lf 7969822176946659196936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 102265520603160) (lf 1098989367538090058) (lf 9731956877)) (node (lf 31339638464533) (lf 1117005965339246616) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972287513) (lf 105014367084580) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711438235534573676) (lf 7231952416195958210572) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 98960341893164) (lf 66524816023577) (lf 66524816023577)) (node (lf 893029) (lf 945860936114782244) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 945837291111759892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 6789203551122010554406) (lf 2483101701)) (node (lf 3557138469) (lf 117660831105108) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 900819986669961270) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3408241) (lf 882806687403638840) (lf 13624500363)) (node (lf 61026049777679) (lf 13690568728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1080973869248577608) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7969903241739952013320) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 136352529055768) (lf 10403094675) (lf 10403094675)) (node (lf 16443187381) (lf 85766202294300) (lf 16443187381) (lf 16443187381)) (node (lf 14698569931) (lf 882780300131205128) (lf 14698569931) (lf 14698569931)) (node (lf 16980549869) (lf 1062926485121712140) (lf 16980549869) (lf 16980549869))) (node (node (lf 15944730714125) (lf 102265520652346) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550824091) (lf 13690732588) (lf 12550824091) (lf 12550824091)) (node (lf 1099008066820014244) (lf 1062954526560845862) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473689) (lf 6789149506826970382372) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 9002893904764476096550) (lf 13221666949)) (node (lf 56628540203047) (lf 1117012567442522202) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 981886979388473402) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 7231862342004387381256) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 3391869) (lf 7969939296925250109496) (lf 702640716170477700)) (node (lf 1466419) (lf 100061195714584) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 119860458373204) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283609) (lf 7748299120674179547148) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 8855256896282189807644) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980222109) (lf 860278797688422412) (lf 16980222109) (lf 16980222109)) (node (lf 2056431) (lf 7969732111551181389844) (lf 2056431) (lf 2056431))) (node (node (lf 10805813389) (lf 13086916672) (lf 10805813389) (lf 10805813389)) (node (lf 16912908444) (lf 113263388508204) (lf 16912908444) (lf 16912908444)) (node (lf 991345) (lf 101160438980664) (lf 991345) (lf 991345)) (node (lf 3227941) (lf 8707628904894762926116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3408215) (lf 7969822195638356869162) (lf 1122313)) (node (lf 319497) (lf 702640711002193936) (lf 319497) (lf 319497)) (node (lf 13758980293) (lf 13690896448) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 1062957271447371844) (lf 11745222795)) (node (lf 102816485367955) (lf 138546787123224) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 1117005965339295822) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 6789149493632830849036) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 117658683621420) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813337) (lf 9298059818845317169180) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 972882532805312532) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 9002812830075578630164) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 6715425586424339398702) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 129749620613190) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 9002839860469435924516) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1062939679261327396) (lf 1204359)) (node (lf 1319069) (lf 136353133387896) (lf 1319069) (lf 1319069)) (node (lf 56630151028807) (lf 112162266316852) (lf 56630151028807) (lf 56630151028807)) (node (lf 9298240007368016167116) (lf 6051162634893771505672) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5033271307) (lf 3342691) (lf 9002839868166017318962) (lf 5033271307)) (node (lf 1053944579064422562) (lf 819740897712504856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893189774) (lf 1135043453861691456) (lf 13893189774) (lf 13893189774)) (node (lf 1117027414004498612) (lf 882780299124572168) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715085) (lf 109964249595928) (lf 9002983996548232970314) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 136347495596056) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691760790363645214744) (lf 115461539487826) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980599029) (lf 7969822179145682452492) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107389979) (lf 100066497396790) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475188) (lf 900819985864507436) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852630117) (lf 1062939679261450276) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 945837291111841812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 7231952430489609371686) (lf 4630618117)) (node (lf 98967120789636) (lf 138549404860500) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 7231790284410349322248) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 9002893914660080746552) (lf 80999653353768227677749252)) (node (lf 11745452175) (lf 131948911886360) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 9298122893429356281928) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 972852292208951304) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 12148056213) (lf 85767544471580) (lf 12148056213) (lf 12148056213)) (node (lf 14698504347) (lf 909801897895477256) (lf 14698504347) (lf 14698504347)) (node (lf 1056887) (lf 7969939272735994298380) (lf 1056887) (lf 1056887))) (node (node (lf 1279039888305635348) (lf 112162669617210) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16845856923) (lf 119852807749676) (lf 16845856923) (lf 16845856923)) (node (lf 843847) (lf 105014769614890) (lf 843847) (lf 843847)) (node (lf 3391773) (lf 747687703466000420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1062940778772955174) (lf 1006706695)) (node (lf 100617059360903) (lf 1135039058432458864) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 8855337977568157040698) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 7748371176069194350600) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 3506557) (lf 9002983986652628320312) (lf 918820095354028164)) (node (lf 63225878454323) (lf 1135007169977434136) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158293) (lf 981902380201885782) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 6272631652368769122316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85771907383428) (lf 95668450738220) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 918836589034422300) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 76972189859852) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 10537312397) (lf 119859854393408) (lf 10537312397) (lf 10537312397)) (node (lf 516151) (lf 131955086458924) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 1098983324787834936) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 801730898323456036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 882798990822244394) (lf 40133852274697)) (node (lf 466953) (lf 1080943082922672144) (lf 466953) (lf 466953)) (node (lf 13758980237) (lf 136353133035584) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 7453250292487068925960) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 112161125957648) (lf 9002956971651933814852) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 981894675969933336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761685926038) (lf 1080981565829988436) (lf 118761685926038) (lf 118761685926038)) (node (lf 16846315739) (lf 747674509326467084) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 136352529055788) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023607) (lf 981896879422521372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 860285396368900132) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 828743700665794580) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 1080973869248479299) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 1116988373153087534) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 972888583004946506) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 7748515306650433257508) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 90165322760228) (lf 548869)) (node (lf 1564823) (lf 113263389466702) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 819754092523339828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 129749620490303) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 110510650499205) (lf 3440987) (lf 1062942977796210730) (lf 110510650499205)) (node (lf 58827831877675) (lf 918844284810625040) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480269) (lf 1117005965339246656) (lf 15906480269) (lf 15906480269)) (node (lf 112434676557187076642734132) (lf 8707664918298619166728) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 44532435656717) (lf 89620666875928) (lf 1098989367538040902) (lf 44532435656717)) (node (lf 1482805) (lf 13690896408) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 1135039055815114836) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298289549712696230074) (lf 765688907164893196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846089) (lf 112161864310830) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 1080949679992766492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 105014366879780) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 882786895523250196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3522881) (lf 9002983975657512042532) (lf 1597579)) (node (lf 352291) (lf 113262784577614) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 112162400370742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399366860) (lf 630578719320277000) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403029131) (lf 3178861) (lf 945853783786258482) (lf 10403029131)) (node (lf 59926403964965) (lf 1080949679992307736) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1080976074177642568) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 74772159971336) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 13086916632) (lf 1099008059235991632) (lf 1812111379)) (node (lf 12148170901) (lf 1117024657037197336) (lf 12148170901) (lf 12148170901)) (node (lf 136354006221000) (lf 860277697908342792) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719085) (lf 882782498147827724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 100066497560630) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 981884780365135916) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 882810541465698342) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 8707809040083765051412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 7969822193439333613606) (lf 10000343173)) (node (lf 1368103) (lf 1117010366271782998) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 1116992771199762486) (lf 5973286921) (lf 5973286921)) (node (lf 8855513644349823500462) (lf 7969660047360073564168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997286160605188) (lf 3424633) (lf 1098979471933358136) (lf 9887652997286160605188)) (node (lf 16174669969) (lf 98960341893144) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 9298239987019668127816) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131097) (lf 8707836055084459556872) (lf 8121131097) (lf 8121131097))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 2072795) (lf 972882532000006152) (lf 2072795) (lf 2072795)) (node (lf 974943) (lf 6272631656766815633428) (lf 974943) (lf 974943))) (node (node (lf 10537361557) (lf 1135014320964337722) (lf 10537361557) (lf 10537361557)) (node (lf 16980074653) (lf 927851479636181036) (lf 16980074653) (lf 16980074653)) (node (lf 16040911015) (lf 972882534818578482) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 801734197529428010) (lf 4765048839)) (node (lf 1035927981061849222) (lf 819734300642705424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 109956800512064) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662515) (lf 6789149491433807593480) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3441023) (lf 1098986069003124804) (lf 5301723147)) (node (lf 92487031319406406334308386) (lf 13690732568) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544182333624451366932) (lf 1117012568046501978) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153058410180837560) (lf 7453223273088327909388) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237015) (lf 109962102112300) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1134992876326354972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 1062926485121916940) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 6789167512429386874900) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 138549404860480) (lf 270351) (lf 270351)) (node (lf 1441187619047669792) (lf 131948912214060) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 7231952429390097743908) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 909817290051633188) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 117661435977814) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311429) (lf 112162266153012) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104396091627) (lf 972892981051457618) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109960357789828) (lf 3318163) (lf 7231952437086679138354) (lf 109960357789828)) (node (lf 90068884478223274941366282) (lf 9298059812248247402512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 138546787287104) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028069) (lf 7453313342881852227592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512728584) (lf 95668450738200) (lf 134148203872326) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 136353133035544) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 9298140915524447191126) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025499227619436) (lf 7231925394598193938444) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84628054252196339615170568) (lf 981880387217866798) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119897) (lf 900815587817930796) (lf 66524279119897) (lf 66524279119897)) (node (lf 1597603) (lf 90165322702884) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 7969876226739257507860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3227973) (lf 765703200816054310) (lf 1089541)) (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 1116992771199598646) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 8707493781512778776584) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 3342701) (lf 9003074055346641010738) (lf 13624270987)) (node (lf 1351139264859291684) (lf 100059182366744) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1513254010252492816) (lf 8855365006862502707272) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130803) (lf 1098953083654291464) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 119859854393368) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573461) (lf 810733698323677212) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765570287405265141786) (lf 860285394489851912) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249050861) (lf 9002893890470824935436) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698373275) (lf 1080971125167358006) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 102258876825644) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 105014501179430) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 9003074038853966594068) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 882796791798988838) (lf 11074117765)) (node (lf 3691307015) (lf 1080983768276009050) (lf 3691307015) (lf 3691307015)) (node (lf 13490487432) (lf 9150666024534118629430) (lf 13490487432) (lf 13490487432)) (node (lf 8657969233) (lf 6272631650169745866760) (lf 8657969233) (lf 8657969233))) (node (node (lf 86321394720901) (lf 3187075) (lf 972878680488017976) (lf 86321394720901)) (node (lf 16107552912) (lf 100059853537304) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 1080977173957705806) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 6789068428839538032652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46731190542357) (lf 107212853379100) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 819740898383806492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072781) (lf 1098983321566609416) (lf 2072781) (lf 2072781)) (node (lf 2105583) (lf 7453223277486374420500) (lf 2105583) (lf 2105583))) (node (node (lf 1286299) (lf 13691805760) (lf 1286299) (lf 1286299)) (node (lf 138550948823196) (lf 1080973869248479276) (lf 138550948823196) (lf 138550948823196)) (node (lf 925799) (lf 882806688410271800) (lf 925799) (lf 925799)) (node (lf 3490079) (lf 765702101975515172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7453313361573549899818) (lf 11208351879)) (node (lf 319525) (lf 79170474541072) (lf 319525) (lf 319525)) (node (lf 8634004080183119200394) (lf 1117002666804314176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 7748380183268449107976) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 107212047581200) (lf 9002920942854914785348) (lf 9731956871)) (node (lf 102816619602099) (lf 119852807749656) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 1135043459230433400) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332443) (lf 8707601870102859120652) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 113260637044780) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 8043681221830785957916) (lf 1515577) (lf 1515577)) (node (lf 942147) (lf 81370236370964) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 7231925398996240449556) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 112163609403464) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 1080983764853276716) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 115455096930374) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 7748461263454904713252) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 9002920925262728740900) (lf 1335429)) (node (lf 4362346521) (lf 131955086876784) (lf 4362346521) (lf 4362346521)) (node (lf 1026930679425286276) (lf 8043681235024925491252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057823949) (lf 1062968266563772504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 3228003) (lf 7748461271151486107698) (lf 1006739467)) (node (lf 129205167055019) (lf 1135019265948090384) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556239) (lf 1117012562409111616) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982863588) (lf 8707691939896383438856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956873) (lf 107214866432024) (lf 7969939306820854759498) (lf 9731956873)) (node (lf 64325255864357) (lf 117653516222488) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865689) (lf 105014769737770) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436586065756268) (lf 828739301948194828) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3959660571) (lf 900827139937992756) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 900818886352863276) (lf 8120639513) (lf 8120639513)) (node (lf 958565) (lf 945846088077295652) (lf 958565) (lf 958565)) (node (lf 3195149) (lf 1098959680724058132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 801731998506172454) (lf 4630585349)) (node (lf 3020201989) (lf 119859854393428) (lf 3020201989) (lf 3020201989)) (node (lf 5973286983) (lf 7896107283534492270646) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7748515317645549535288) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 5637505048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1117002666804412488) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 8707773004689676255240) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 138549404860440) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 900805692213264412) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119123) (lf 105012487831560) (lf 16846119123) (lf 16846119123)) (node (lf 2072821) (lf 972854491232206860) (lf 2072821) (lf 2072821))) (node (node (lf 18143888187405) (lf 107214866481210) (lf 18143888187405) (lf 18143888187405)) (node (lf 16845856947) (lf 113254932676652) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 1062940778773078054) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 7231871364596804927524) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 1062940778772873254) (lf 13221798021)) (node (lf 56628003266567) (lf 1135026963804553306) (lf 56628003266567) (lf 56628003266567)) (node (lf 58829979639883) (lf 1116994970222854202) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 738665110377365512) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 8707809059874974351416) (lf 7526974222789667537028)) (node (lf 32439284441139) (lf 981884780365135896) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 131955086458964) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283577) (lf 7969660049559096819724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840614172431630340) (lf 1116999920441557020) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553096503452) (lf 747674510333100044) (lf 138553096503452) (lf 138553096503452)) (node (lf 2056383) (lf 8707601874500905631764) (lf 2056383) (lf 2056383))) (node (node (lf 10805813389) (lf 117658683621440) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 13690896428) (lf 1564735) (lf 1564735)) (node (lf 925769) (lf 105015709139000) (lf 925769) (lf 925769)) (node (lf 3260709) (lf 9002776810074652622884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924423) (lf 3424599) (lf 8707691958588081111082) (lf 1140924423)) (node (lf 3825508361) (lf 7379400270195359711248) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871749) (lf 117661435084864) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867123) (lf 6789167505832317108232) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 107212047908880) (lf 1098986069003206724) (lf 13892706443)) (node (lf 102816619585683) (lf 112163608395800) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 8043744299713359953998) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 7231871351402665394188) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 119857706909740) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136309) (lf 927853683893977116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 1062930883168428052) (lf 1990885) (lf 1990885)) (node (lf 2105593) (lf 7231952420594004721684) (lf 2105593) (lf 2105593))) (node (node (lf 1319067) (lf 981894680869027912) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 918834391219093550) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 134148203995206) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 882795691616272420) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1098968476817162276) (lf 1335431)) (node (lf 1319057) (lf 136353133650040) (lf 1319057) (lf 1319057)) (node (lf 47833655336967) (lf 1117004869854494772) (lf 47833655336967) (lf 47833655336967)) (node (lf 1135039063399416036) (lf 6124949611188743929864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885804043) (lf 3178857) (lf 882803388868755506) (lf 2885804043)) (node (lf 1053937981793255562) (lf 85766202163224) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130855776895118) (lf 927853686846767176) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135041812513980596) (lf 7748515291257270468616) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10805715081) (lf 13691543576) (lf 1062964968028782672) (lf 10805715081)) (node (lf 12416622771) (lf 981902372551442456) (lf 12416622771) (lf 12416622771)) (node (lf 14564384969) (lf 118760074371160) (lf 14564384969) (lf 14564384969)) (node (lf 16980599029) (lf 8707691942095406694412) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537361555) (lf 107214598045750) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475188) (lf 112162400288812) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693637) (lf 1098983323445657636) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 972858889278717972) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 828753595599355942) (lf 2483200005)) (node (lf 125356406513826) (lf 138551552344148) (lf 125356406513826) (lf 125356406513826)) (node (lf 5973286981) (lf 1080976072969682998) (lf 5973286981) (lf 5973286981)) (node (lf 16040943791) (lf 666607516339306504) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 909828284765225016) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 136347495268376) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 8855419050058031251528) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 1062924286098538504) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 12013756563) (lf 12013756563)) (node (lf 16443154597) (lf 963856087935975452) (lf 16443154597) (lf 16443154597)) (node (lf 120410684874907) (lf 74772159913992) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 9002956940865608237068) (lf 1056863) (lf 1056863))) (node (node (lf 1279039888305635340) (lf 112163273785402) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 138001260044443) (lf 131948912050220) (lf 138001260044443) (lf 138001260044443)) (node (lf 843815) (lf 972882534281707562) (lf 843815) (lf 843815)) (node (lf 3440925) (lf 7748380198661611896868) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 1098969576328790054) (lf 2617319431)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1135019268766662714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 7969732104954111623176) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 3539325) (lf 9003074058645175894072) (lf 918820095555379332)) (node (lf 63225878470707) (lf 102258876825624) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610181) (lf 1080981572004216918) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284664) (lf 6567779557548658819084) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966516703378) (lf 98966985670700) (lf 98966516703378) (lf 98966516703378)) (node (lf 135801968418983) (lf 900805692213428252) (lf 135801968418983) (lf 135801968418983)) (node (lf 2105561) (lf 909804096918732812) (lf 2105561) (lf 2105561)) (node (lf 1153058960071049406) (lf 747678907372978196) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1286293) (lf 131952334995520) (lf 1286293) (lf 1286293)) (node (lf 516143) (lf 136353133035564) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 107758515437636) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 7453286336677250744356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899086345) (lf 3178841) (lf 8707746001783609655338) (lf 4899086345)) (node (lf 1333096278577676296) (lf 819734301314039824) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 130305886871693) (lf 138552156323904) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528305913909) (lf 765686708812726280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 112163273441296) (lf 8707836088069808390212) (lf 1187857)) (node (lf 8929061901273753084066) (lf 1080973869248479256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108004270019068054) (lf 1117010363385823316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846315707) (lf 8707610877302113878028) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188949) (lf 837765199141748782) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825655833) (lf 1080976071224852508) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 828752495617966116) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7748461254658811691028) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 1080973874818842696) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 918844286823890990) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 972888576562495562) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 7969876235535350530084) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p33847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219445590cb016a02ac83a8f1d0bca0aa48cc514b844e08a48d3907490cb178c08987a91fe216cc85c83f1012a433c432877d1086463c22e48658b6642e41f881130026455c86e857b105646148a547a98bfa044c8ab82330b6a21943d451938ae2229c467889290cb178c8c947a98bfa455c11985b50226464486e8593219602ac78e803b04de411c3c487e10efa1f4c8d591bf062242623c4c113219602d483a85e52322088c04a801b0af615cc147811985660992089c113217204648dd9046859b0fd42f185708233455c86e82cd0af615e408c8ff10f52044c85c91b91f0200fc2d590db0446164c2ba8573232a099483a82b30bca0a9c11d87d30fae1df43c487e1051e0284865847510c9471632d865d21aa050c84c486590ca11c28dcc1191fe20b342bd85731bb609bc8238265058246e28dfc22300760aac11d47a98af615e418d83111f02426402381370059044e08c8ff100860fc411182cd22ae43740898045008e3c747c0918510661e343ec917d054a465a089c1191fe2010c166915721ba164c2bd8579005a471441888330f121e343d487d90226465e8ca90748227010c8cb81231bb60a9478e811302363e0406a831b09ca06cc0ac5197844608ec8be83111f0204dc84c4119859a15ec2bc8049005a16cc85c915721ba164c08c8f1d007a465c8e291bf047947161f89185080e3e0426c813921a946fe18385ad21b615ec2bc8049005a048c86e85930aea20ac417877d0f0a1fec4558325213208a432e82eb074e0a8483a91b58bca0aa430351978b5a465c86d4119859a046c0248088822704640ed813502260352166c57b00220b348da85b3217201048a5d14b1f0146d61668ff1007646fc78e51af8b5a16ac7f88043217120de1dc820a859b0b3483a806d208e46ec85c91b51fe2430c21885bd07e6016c00e80110b26100c415877d106e109c24585930b5a436c201822522ae43742bc8575238a178c865847310621e242bd823d067a46ba8e2c593080620ac3be88930ae219748d3d1a72131470e41791c1918222aa166c06d208e46ec85c91b51fe216b486d85e5218610c411283f30b2647048df8f1d0136100c415882f0efa1e143f0879911560a3c0608607056603fc32482cca37f01ac03480111bb646fa08cc1d5023203528e0c06b00d200446ed82a91e3a46fe08d80d5237b07540e5820aa37716cc1378ff0a36f16cc7f851b580da46ca8d8c4cd21a946be4328f80a2af46c48d791570b623fc42d790b90086088c2d490db0b2615ec2bc85731bb646d411d830704de09ec8238e9500da4654133826520ea0b048dc8f81061e42641ae91bb005a04fc8db820aa37717941f885930af615dc00a804506063c741d3809b0522100c8cdd19b0fc146e62bd8579008e00b409a91b7823e02228dad1570b623fc42d490db0af615d41539075053e0aec8d9c26f208d46562bd857304de46528abc5b11fe216bc85c804307e2164c8ab919f0805455e2d88ff10b52436c8c880950036088c2bd857310561df43f0826f208e099415d82b322ae41d28d8c7d90f1a20cc2d88ff10b5e42e402183f10b26100c8d7c5af233e42e2432c86509ba14d486a486590ca45e28d6c78911761a128d5c2230b2615ec2bc85770ae6376c8be823b1f0209ec137830700aa04dc74a904706060c04036835d04ca0ed401680f5041607440ad51a98d7e05dc1b451a78af615dc19283b30605469615482a521b616b47f851a38bae181a8d0d0d50a6a133a8cfc43b219d4676421919b919e20aa8ccc607232f19348675195a08e0aec13251938b56436c2d98ff12322164c04a83f5219e19348c78607227a11728c8c2a7055641d40548f1ca31f1234861518d8036004c046518b9086233c3e9518987e246147c080230026100c01e8f1d230f07740ae51858b4601042728406a307162c2bb9181890610628bfc4dd025605628bec5a5063608ea8bdc6bf02ee13fa8bcc5290a6a43541fb865b025613128bbc7d722eb22cc3d451739086233c3ca516f80a210520b2c7b71122232a0afc165002a057a049c0a901a902460498011012118361fd916e8c1318342b28608a2e304d40ad516f8bf202d4237516d867e0cc47c2516b81520aec14f4135826a04cc10551698ff6233c45c51498c8a127a209c3f90825001e0038003229120fe447883ea2cf233c421516587f210628b1c77d106d44ee1fc913aa2c317942f18fcca2bf233c3f0515d86660e928adc30702c5456641c8844a2af179414751558456452a8a9c78910c945460038001229f16f4213514d89021062450c7811141452e19e823c8fff1e243ff48398f0220e28a4c5e308b9451e1158337047945161fc8416a28711748a0c7fd0fcd44fe305913d9086233c453513b8b5e106289cc22b0479212e09b81628ffb1e344254241845609023eec8cf0fb91f8e3fe87a391821f8a122c22b04891a8609c81628c4f22dc3d1417582e205d401646238c4e15d4311469b82e605bc01643ed9022238c469437787b20fb2084c0bb02110dd635085770d350dc61b88375071e0ddc567437586e230bc1ba8af286e30e241b8838715b544de2188441087e3aaa89aca13226712dc507513180de01c4105512d80a244b2897d12f226200c401a8ecca26344bc719803b1c3544be0198039007e3872896c4790831) (ReplayFast.packedGroup 6 0x3092266c3fd09993d767ae8f6109ca41427aec4dd09b23d72915c22b009248042b98240a453084c0cb81bca44f06b4912c0ed0415488e0cb855b244212dc441888511c6235c3dd8875037a079427847c590521f12910c19d0de612dc29844178096105a90fc6370c6a1642463c8c9118d2b3e1cb838107262b3a90ec3970726246a90dc047011147462d991d0a4333e4c88084d721f930be1f8804102ae475420244cd8ce2133256dcc2f15b5418635d8500a0ab3d9483084db20a913360a184cca2971dc48a591ff0b21485e4f28391126914be0cc84b70a5d48562c0802104cd46060289180a4270124908c06d0111483e2f2809b0ae20a3c44e87e990361fa220cc475083130be1c8837f185d483602b841895b72b6c1bc8af2a41704e42675209803200840445207a3fe4802902c04702ba480e00e8088a40301b413351ff8b92171c3af42e984520ba28fec3fd027213328a5c771229547ee1fe84cca3f32b441bc8ae4a3ef16b412051f5808e023a8f9c36b02e6023a8f8d0e721de123487b51ef81c60ae28f6c5f9016a0a82146c22701360a328f5c6430c7e1642148c22701360a428f4c7790ac5466e5438b6901762f12608c4410872438a605c2a923352b368af8794958b0dc45628acd180e0e546054acd86f60e0c6084ac586e22b34562837d158d479e3a9874b0dc947963b28712a3c70f8433186670781450e1fa85e72286477a8f0c03d23b9477e11380a1052147762cf8406a337167c2f283f1044e026c01e82912336101a419c88f1065090e2d98057048545de8bb81568f57223c3d5423d809e08f28edc3970d0547662d487350d31475e39b8374a3ab20d43d6c81b0f59474e2d68656a3a3015c12051cf8afa15fc38351cd8aea15dc38351cb82aa06f28e4c7570eaa1d4c12f836d040a0b128e3c0f3093d46ae3b383ea868708ac1a191aaa38b0fc42cf8402a3770aec74151b98b421794113809b237e0a3c8af87d2a36f1fec3d351b181be1dbc3af51af81420a3a3fdc8cf0ff50cde11583372357014c12151a781e604823c8c7910b4a16848814791a0021674801434d87ba0d32041c0370806020c3c8882ca34b00dc20151a1903a1fce47187f2a33307f410481208f7b235c3de40df8dee1bd42c840db81b6004c06f4265845a09928cbc0ab08dd46560f6810c8a670664299514981fa45228c8c0ab08e1463e0278240a313013409a802ca2f31bcc0ce83aea2af0f84381914b8c6a1d7a89ec3e10e0a1d7a84cc67102860c02613c31309ca04a40ac48ab87220dfc61348658b8a019c21447e18162160c2c0857d0546069c016479191a21e423c4c11b01110b3609b877c8227044c74a82cd0f111ea60d985290f1b1c242ab477d809a076c0ad456f891a433a166c1131d2a1ea42b790cb07ea455c2c985b30b5a42e486d8441080620ac3be88930f1a1f8413a904710ca430c2de82cd0af615d42b98227045241d484c82bb053a0bbc1314865a1ba15e42bb865b238a46c23f0c1131d2a16cc85c84410f5215bc86583f50b26100c415877d0fc2219413a904690cb15ec11e80110b5a436c2f1857b0ae608f41328015009e0acc15d914b1e3a41d404e91a5051d1e360898e950b6642e422087a90ade432c1fa8593080620ac3be885f22ae43742bd857709d61e3443288ab060243560bb86bf0a0122ae192878c90cb048c8e2814321aa1364261478d82263a542d990b908821ea42b790cb07ea164c2d690db080620ac3be889322ae437484c82290cba1e3416646e78df61d7a371c6e70e9a1b8a421c1e101b91ea601b8035236e42e22b7c1131d2a15bc1f887a88adf044c74a856f0f531ea485c4785a3821f523c0c87311c61eba2b7d15721ba210c0898e9508821e14416878110ae20ac3be885f07fe15bc294853522f243547c0865b098a048c098909910ca114c650486588f615342da80530656058a2b7c56f02263a542bc857508e211cc23d847d0916436c8678f1d020a1934258484389ca13647c090d5027221923c2c593080515be0898e9522ae43742c9802301563c74018884321720fc4220856f10ca10122b7c82f0f0a1e640898e9501563c7405a9075234a02542b7484382263a543d4c5b30f1309ec7f8456fa19e046601881050181044e8ab90dd02261ea432e9099023242e42d985ab1fe2436c8c8856f219602ac78e803b23561f4c3be87e10f1246ca2b7c113023242e42d590db0b663fc48c8915721ba1ea432d90d50ade15b404a80230b2615e42bb84cf219e14a4326845f227a181a08cd15721ba1ea42b7856d0226008c2c98843219602d4055886520ea3c748d290cf0876046420090db105e19343c288ab0c0d456e8b1882a9087044c8ab90dd0f52196c86a856f0ada025401185930af215dc8cf918910561df4421845f0a52133a432c5790aee13648d047a98f52436c2d590b907e216b47f882230226455c86e8593233e4624415877d1126046478e80ab0152432c83a85e70ae21e362de90c28233164c8ab90dd022616ac85c919f231220cc3c687d9105e1e143cc85ad1fe246bc00d88652196465c415877d0fc216b47f88223012a006c2bd8573054a179c137828f0232411a432c223012a008c00980b520ea0a94062917d047606cc8ad8f808f53044c8ab90dd0b261ea47f885b32172467c8c4882f0f0a)) (q (ReplayFast.packedGroup 6 0x4b0602391b900594afe13c8e98a57b46e404452bb8096104a95cc7b310420faa95bc6190cad4ad60238160a56716c411f52b19cb609bc73652af896e14b2956c21500f6043a955c377037e4aa63e18824a54f4a2c20241a180ea113a0cfc19f034200b2952c16903214a8e105835d05894a8635b875e8cd719ac3af42b78c620ada94fc05304894a763ac82c4a537065c37683b0a53317bc14e52978ece4a561bb92938e2a4a46459881ea51f214c44d528d80a2104a945c7db10694a261f59287a46e0642942c69b06d54a0e0758498a5031c142a1527f81ca10e424c410d86ee494c08642fb8dfe069c17d83c08f7f1efc3d9818ca4fb1c5493dc7c511bd3c261558f08a4f3067437983b09e173c2c155908ca4ef01b41325195a32a06fa93ac39107d149ce2d58410a4e305ac0c8526f8ece0dda936c7390cad1ec63d8818aa4d716b411f526980fe043a933c2010241499640d88dca4c703cc2504785855646fc3c2860aa4c315441ea525f829e06f292ec4a124b71d64280525983161ee4446525784261db41bb52558c76195a929c7a5104949461bb82b10fde208a927c197037d493605580dca49718ac20d8498a4931dec41551ef837a1ec63de87b0983f47bc2a78c1ea46f1edc412522183321bac90ec4b70a61486631882b8a42f189c3e0520fa2a620c2903c6eb0a6147be8f783d4a3e708742b151ef8aa2307a8eec8330f991fa63f487ce822301ec05d8110a37301a4035820aa35f1e2c3e647f18e2a1fc446f51ab83ea226a8d2c639094145f602280d5003602228b5c5a3246d453e31c8656a2971bac299514381ca043a613c04922712b6e71984dd1cc52b3e116914a91d7089c90748e987c647ca473c22d240d020e1f8808291cb3e3c90c452f8ab214ba084c2110211238e2ac922091c302848a148d7a43a485a20cc3fb083123561ef91ee91a32b3c56d48cf87b246aa464c3f123b9230615591b891770fc48d248b78bce46ba299c5590a6522461f9914e911f00fc8be488b8082309a414c22f22d50b9611482e4856f0f7c15b4293844e0a4a147c227051d11861fa8460884b0fcc212442987e610a21a7c3dd069d096e112825a85730f7c15c445d87ea11721d6c3db075908ee111823a85db08a417642eb84520baa173c22905cd0fae1ec83ea87d30f641f443e787b20f9a201c3f1080510061f88400880f0fc420344c387ee130a213c3f3084d10ae1f9842a897f0fdc25f44c787ee131a260c3f7098114b62ac852c8f8f20a43e348279052209a407c829101d1fe641487f88fe320a43f847b990521ee20fac89103e91f0e44887c290a72244429481b9122222a3d2c8910f491ede44887b6801f206c00747db90361f6a3cec81b0f39200e40d88028f17223c3c5485b911e216a3cdc88f0f35219e4478866814722dc0514851916e21423fbc8b70fed1fbe45b87ee8fbf22dc3ef486f919221ba402c8c9100921de46488769167235c46a488591ae2212436c8d710d9204e46b88128fdb235c3f6489791c6225a3c7c8e30f1d220e471888290e7238c439484f91c6213a408c8e31021201e4718806916322cc45d485991822162423c8c1108d1e6646087988c672344319488191a2220242bc8d110ad1f4646787d08ef7233c3bd485f919e217a3a4c8eb0e9122764728748913723a43a4489991ce1d2244bc8e10e9118ce45886328ae322642b84895912e15c2449c8950ae11f4644985708f9f22742b847cd913615c20fac7cf03e91f2e3e681f48f8f1f440fa47938f9607d23c7c7c703e9028e3c980a2801f1e3c007478b8f16003a3c3c787001d1e0e3c1800e8eff1dfc007477b8ef6003a923c05522c90ebe1ed83ae87630f6c1d845318ab214c2278c55b09e113ce2ad84f28933157424c445b87ea116a22fc3f508bd11661fa8458898b0fdc2625231845e48c28a6c3f92299105e1fc8416a40308b4900518187f24602906c3f92419482e1fe920a847b08ac11e51df8bce477a8c8c3fb232146161f89184a37f16848df517987b645e28cbc3fb232d21961f98864a30701448c1516f87f245ba8a3c053228d0b161f282c4847f08ac11f429b845e0a6a14fc22f053d0a76117829ca25b0fec896441587f21052208c3f9082111ce1fd847288db0fec236446b87f611aa1b3c3e306cd0dae1f1836a86db0f8c1b644c987fa13221e0c3e10781099e116826684c708b41314269845a09a2150c22f05410bf611882fc860308c418044d187fa1342265c3fd09950986116826086cb0f8c1b2436987c60da2182c23106090bfe11882fe860708c418142a3845e0a8a237c3fb08dd11c61fd8470899f0ff426752158b5a463a8f6c22f23d9163e2c79214868716c41a142438456090a84cc231213146a61f191a8a48b015489d524391ae235438951b785d246dc0ac524183be057a3d9c8c90f6548fe3268fec8f931f240fa523d8082101243dc89110f520264648808a47745a41745239a4661a0a91bc683246b1014919c833117941560948c2e9ebb3d7482a5231857a02b414f522f8f5622f2916c5c90dbd45362d5914ca3f3183c30a859081f303e407a802c880b0fc420250f9803215e41204fa58b0200841324f8f9f1e135427184df1f193e3e7d284dd09b23e3a7d2cfa509ca43e27b0cf61072247e2828c39106f22a727b0cae506fe) (ReplayFast.packedGroup 6 0xf8c468532b8bce11726dcc01522c936d600891649b5b36b41454db18b2e0c4c6d8483da2a620f26d9c55d01d607d23bfc8390efd299e533837d14d136c632e8d5490cf219c3ec4daf8cbe1f426d6c3e307ca459400882609b4f15f400d82689ad717b48c8428b851635aa6d1c5ab22c935e61f282c897571f4c3ec87d522ce1e6c8e0845d018212a43034b938b7a1092145cdaf05162e4c6dc84e51b4e368c2d58db51b5a4cac9a887d523822eac6bc85a51b5719343034da58a6a46426d1c28b172636e42728da709c636cc5d58d7917ea4d625c9cb93066a4d1a695c0a10bce117a623c09d01890a2e6d88bab1af200fc1458b93060e0f8c9a887d30fb21f5c3fd87ab116205640ab93611b4636e419a8da5030a0dec1ca8db3188e1a4c6954da38516084c5c98307269e1a143418767072a0fac6d28821063e20246d192ff05d134ae6d58d2b26c22eac6bc803f26a21f644198bf51b4e101421d8dae9b572eac6bc803f1b622e4c1838dab26a14d865d5859b1af14d469958bab1af200fc5c983070b3608ea99ac1e107a136ae3ec87ab02ae060419a8da485170a2c5d58d790b362e4c183932b1ad600fc11d87d304464cd46dc934f26a2369c028914d1b6a36b46d583f30b7a1f429a8d3351b724cac6b584e517714cd61458da183c22ebe1f0873707a10a2e5d7828b1b4e2eac6bc914d00964d625d7cbaf1b69355636384e30d052ebe6d68bab1af2166c5c98307265635ac01f823b0faa470499a8606851735545d58d790b364cac6b5803f17260c1c11d87d90f361f548e093611b420f845d783e5171a0a2c9a88db51066461499e8db903661cd41e8535187c2182c9a8933ca6c32eac6bc859b17260c1c9958d6b007e08ec3ea91c10fb21e6c1f083e526860a7414d8db50bba0254062860b26a306cc9a8535f8b5e46026b5cd6b17260ccc9a3535b8cae0b2a9a3cda5175609e46bc532b975635e49958da1054a35541f2934726b54d762429164a6b72eac6bc935984f634aa995cbab1af248bc9a1932aa6af199434b534f8cba4d3c6d14db1825604a46d88da326ab0f841f181430ce20c129a9c04b08294d4638483d0a69f0f841f186590cb60c140a18db09b5b17946d68da08f331e64060534d99360e0c6164baba68a2eaa9a4c5b104814d1e08d82c8a45f0f841f2932e97574d246d28b9307c21d443ad83e5067e36e45d5922f0dbe1b2462b8bfd0506368414e829b0aea004c120522f9aaa2e4c19e8d6b00720cfc6dc83251b464d246d283070b2e48bc272934697572e4c19f8db9269236941f1934d269e1b241bc8baaa69f4d246d283e317820e045cd534d97260cfc9a487510eb61b7a9a5cbc106f62eaa9a4c33117254d1e8e88da6a68b1d743a883e50596485432b534387c20f9494c522f8cba04a491782e910021fec3d588b902ae0e54341522f86fa0dec91751db8cba04a49a182e910021fec3d588b923b6055a9a1c37f070248be0ab922f0d054d060ed83caa67f199c17f533d813603126d6c3e107ca17742f182a3016a36b23ccc7990fa94ce61f186d9073d4cd63268daea65f02a414d53278b5612042085325887216f40308428a63f16bc20b4c078cbe04c42614c058b5e2fd6224841697272fd46d1931f17252fd66038d7907c64c9c5c9c3e307ca4c945fa83e1180a301c6bc8b930506368414e829b0bde02a4995cdb505563552991c3e10c16031438481b3079d301e959933b1b46090c6d39335264a0f8c6dc932b1ad64cbc02084e52672301c32e82e910021fec3d588b902ae1a0c1ca9322a6770f841f182ff05fa15dc00a8244a6734c7c1898da2a65736e41f083e325aa4cac6d1830d1b4a4cde994839ca66b166c2cc8d790486369a992c3e307364c92999c65d0d054cc639a83cca65f0f841f1812302520bf46d15325a64a36941bc837f158d4cb61f1839aa65736e41f19329183e0e743648da4a6531d441f1875b07361b7a992d31f1b460f8c9928d79264f0c249915325a63e368c1f193251b720c349915325a63e368c1f183431ad60c2c991c39b1b494c8602485b104894c7e1f083e305fe0bf496a85770cce00546b582451b720c6c6bc531d87c60f9498dc06d04c14c0e2889302a6330f6c3768896900f201c40e410d8eda0864086466f904e1d22335c66f0cd54c5e3768714a62b16bc8b75313843e47a2988c77b0f4e055a987c7770dc103b607680ef00594c360849253a4a60faa985c6bd06d94c2610f8562a60f1ab40b6834ea60b0a0c94d530382d61aa427853018d3600b41788368a31302a41179188a5ff0e0c0b486ab069d1b2e36386cb21bd4bf63008718a5f705dc28152f98d521b3297bc191174b05a40b58ba490e3050409e820a90d713a4435887111061ee429881eb03154a563b386eb25294bd61f081a304154bce03e92a4a5e3191407e84a0a5df0a0c93c52ed83a204d2975c17904154ba6409881ea5cf17bc14f52e58332472a8cac2110f4a1f0c8ca52e3808a03523c9c7930f660622970c5a90d314b7e03e8190a5bb17dc15052db8dd61c5296cc1910f6e20323dfc7bf03854b5e0b78364a5ab04dc17e52d38352082a968d27b037d49f60cb86ed24fa06fa299c6eb0a66499438a52cfa4f61c4a966c04d01a94b2e01e840301824b263ce8834a58f228441652c581e64692961c13502c1))) (q (q (ReplayFast.packedGroup 6 0x66e1f08735079a0f441a081b31ad204a402091b6814735f400083491aa20f8c0518d6905ca066c6048c29072a0d046be82e500020d240268d9f0cba1a0c0ed88b902ba1fec09182e885cb0f841839340833700041a483e315a9028e6be812900820c2c051815702fb45d4418840681470c2c020812900020d2468a817f02fa36446c38067000217141f8822507ae10bc202882b22c61f743fd877b084e096c172819b091a124c14480a30f95308e16c8d271aa234bc61183291b3d308e16c8d27184635446978d2d1b0535062df87d09a5b34b41938d689a5b4d546ca84d90cb60c1c69688bd1a771a143848d3787c24cd2697c3e103c20f2a696c8332309349e192933a865b0f841f18667065a0bfa195c3e107c60cac96a4c238b2e0b642cc82d51b06308c1968de89a4b17943034d21802a008c06b48938e721892448c5770b0a1892242c04d230d0b661378000851711fc6b5400185b20004145827b263a4db469742e380c2224216cc2d905c635e4242875d0ea2195c9b842e38516224c17191511a4e0a2c6d38001054a4d92171c00104f60b8a186c7c710fa4c0a171c8931a4200042cd828b07c20f8c1f282e304760c34183826104c64c74693801b0afa34cc9a882a3080634b441a882f0bca026c3ce91c126450b8e69080010b360a2c3ec883305c635141454893851636bc000827b1a6e3484000859b05160f84449823b060e0c3c98e93411a49224e000859b05161f6441982e385c6100a186c0010b3608cc145823b061a224a69bc28b263a34846e1828b1b4e00042cd82d926a2100c415916722a234dc69682a71a9611fc69d8d41266f02842f39159891a11728a8c27b0001370e1458dafa6e60002690c0010516010c01d80351b5e34846a24daf9a4e0a2a690c2d90516121498e8001006a00ec02182d91a66348469b8d4b1b8611e46a080071a75349e98e8d2091231234213400185164c7400088911b5e349c0188d50800336bc0004dc3887210cc6a04d8b8b66463a003c48d000e45648a84001a66e224400082d90516361c693936b0872360c9bd8da71af535e6145931d233235e2448cdc305b20a2c1f083e307ca0984131931d00b6006c2be82a31b5e361c6938d7b1b0610e49bd8d5101364ddc23b8d911b1612342f38890a6ef0f841f2828b07c6098c2be826100360a8c6e18daf1af60b6402d8d871b064c74693843926ee4dee23c84851b22362c6cd85e3091a0284448c89126f3456422e53778eba1d441f291990cae0b429bac0112289370e6e18daf9b5e0a2a6e1c3e505160f8c13185b70b324c749a88403105a22849b886490bb61b0c6e1537187ca0b2a9b7c66523f54dae02180371a4d0b661458daf05b120fe41f87cca6cf0e0c1ca8b9a9b5f0f8c1f28daea6a310c42208d369b5f4d446d7533f8afa18926d7c3e307ca09846d6c0110481369e1f083e307ca353e14e8da705350b666d682d91a63166c2cc8d82873f077c1e842d9851636b46d7839f05b20c346a7827904f64c746984d4f851636b499f931d04f60cd46a7533fa63a4dbc02183f104460f841f183e504f60984131931d26da4dac008801b0ae615f469782a30cba34b499f87d322c61f442f39366a67f0f841f282a31a5a08ec15286251a420f2406e5337a63a0a2a97cc16b25f24ca60b2818c9b5f36bc6c14ddd889e149a6e5c5a90e661a5a6e1c3e311a20e8c6c04daf9b0e0f8c1f2931d1a4e0984131936d003600742be857f1afa0f841f282a31af608a403084310b7a0fc445d882b22c6109c214848b09d611bc8fd8d8b1b2a179c6d7439f85b2370c1868ddd07c6367c9948c1f0d920e7c6c04dc385b20c346e18dcaa0ab139482a4dcb87c60e6c3a8875b0dbe307c98e827b1a9e1b246984dc3a6ea0b62186c3071b86372c6be830d1b024cdc18393749bbb16a43999370861b0c1c1f0830d2662367a6e5c307267e372c18493751bb94dc61f183e526e21a7a6eed3371bb9372e6e18dcb26eb0f84998533787c64cda99fc3071b860f8c1f28311267d4dce98e936f84f634ca9b6c3e107c60f949b9826085b30f841f183e505b24db49b79373803a0c149b8c57f04c54dbe1f183e504c14db61f183e51afa4cfe130806d04f634ba6e1c3e107c60f9417f82fd0afe00741344c2387c20f8c6f4933f1b850b8e218844118450b8604d80c085b30b8417182d91a8b4c7469942d985b2224e98e8d4a85b30b649b69363112617949b2489385b24db4449865f1a894db698e8d3a9a8b0f8c1f2826104c64c7400d857d1a8a4da629a847091270b641f8936b0452224c41c936787c60f941308263263a016c00d857d1a6e34ec23784310916224216cc04307e24dac11484550bc64d9c9b482d90f9a22548d1c8332382468c201536b87c60f942db85bd04d201b469b53678eae0f843ae83e307ca4d9c2be85fb04d2006c14d5369808608ec3ec8833080610c4611d31d1a6d0b661f083e305ba0b64611536787c20f94153829d26cb4c7469642e385c24c7469342e187c20f8c1f2827b04c2098c6c18d871b36016c00d857d0b6e00dc22082a31af60b846c5846f091622448b1882b11750b862f283f104520f841f180a1080620ac3e8877b05c60b84611536387c20f949b0c5f9016a0a8a9acc87b113536b614583e307ca36b49a8c57304c54d3e2f287d0a68f) (ReplayFast.packedGroup 6 0x15c71985a5044600bc1fb82a510c622543e887a30fa60a4411d83a7060e224e39c83cc90c704642ee88928ba31ce43d3440d881a2b6c45e805700961744017811908221ea472c809d0e721e9c72785e710c6155c0ec8e5b1d06213425d845c9d07137466d87ad22fe19f466c86231ceb14948f4486380ae012c72c809d09ba196c095852910c522f602b804b0ba204643d48e59013a137432d812b03661ce43d385571c9e14a42f38863898a218c423845e8f571b1c28d47a98bda224a3d3c5ef0c49174608c8051009600bc11187a9111e0c6c2d284dd0cb60fdc25a8e7522fe1e9c3d588bd0d0a1a0c38485d10c4a17743e84e75836602ec54987390c4a155c2f585ed0a8638c610f92669b3f0aec97347a98b4a0c6c26e865b02561ea256dc40d0232012c02b802f002a00447318eaf1d822b6c47587d322ce224c2ee85ef0bda3a0c75c809b22b12b6e15288930bde3a0a475c59b04760c3c18a826f1d123a6473a835122ee15fc133440f8bda11ba206c12b009600bc0098011081a137420788eb10c6470402b804b1cc22b6c3268e5a95b7012c02b801319ae165c7308e5b15b635a63bc865695b718e431d863508de39643c682a9053e393a475c0570096398432d8013098a14a472d864d19ae1de432b863911d611b472c48eb8c72332c25dc48d1cad103e2d2831b09ba196c095840f0f52107e111888f054a09bc7408e7305760a7c2be8264881f169418d84dd268110360258057002a004c0088ecb1cc63abc2de826f1cea1034155859507ee09e413382651d320d4415991bb1d12197c475440d9d820aac2ca857d0afe461c8df87d5238236ac2f28e8323760a7a08cc0510096015c02a802f002a004c00885730b2615d42bb85af0b56103c206841f0976137408c8ecb15b638c48c391bf0faa47041558ec10f1a3ae423792f104de099473a41198022004c00a802f0976046426e91b6823300440098015005e12ec26b84dd0aea09ec814902702320aa47eb829f057609d47e241199b3e15d42c985730232405c238853b04fa09d47fa913f1f89046608c879d115e1e3480f4119813a046480f4571813a030225dc57307ee12ec7248e331c96386c32d857104de38d413282b30576230471b44bb8aea164c8ba84bb1ad2454613d8f589ad315d42b984d504f63d3c7aa84710a7635a413e82751e923d1489fc26704ca0b0c1ac877f8abe1d7a25dd15104f63d6432d84bb22ce1ff445385e307ee1dfc3e685bf1e8a44fc3c68f50a27f0aa47a389eb85760a7a3bfc9eb088a3d4225dc5e3013a0fdc22f84b709763d342de843900c210a44f5877e8f1b178c6d5441f805e0054009841f227e1e328bac27b1d99454613d8f56a27f44fc13d8f509b5f0c447b94d45813a178c22e478d8aee15d42c983f71c9238cc7258e1b0556196c2b891bf0fa61f643eb915f10be1e6c45886850d061c243648e3b0f1a38e46a2852908e2155c72081b3188d1e3618f8303074e0ecc9988e368ae3088c2bb8593060e0c4418b8e391c760c041818351074e0ecc71a8e370b7e17943f49330883f15d42c9802f00264544996841f1cb632842198e56883f196c09583f704460c6c20f8e2f1b5e131429484711c4e38a42de85e30ae222c48ba878c9b5f0c6c111886922a6217c3ed88b9111e1a1434185d10bfe15c220fc31b0cb6107c42f88b92671107e9a8865b0256130c262852908e23ab475b84ed013a3b1c6d7841f19414d4618d93418cb604ac8df87a98fa61f643eb885f0f5622c4262917f0f521a12996c27b227e4cb4803533b8b7a10e40308426a6731a0c2ec8ca085c716f421c82e2a66317941548290a65b10e4650532386a2099a97dc31f06014afe13a8edaa2a3454471891b784f63bc28a8d151205209ec7655151825615dc2ba8593005e005400991511cc60aac8c391bf0fa61f643ea885f0f5647040ac81b3236e3a246a2852908e2155c75c87090bc6182a8dbce63183a0c7c95f5187861e3a248bb826f1ce945de183831506020d4474c5151a27e09ec80f513f888a32826f4c35106011e368bf868503661e326d7c31b0446196c09583f70ef6003c45c88691b5d370e3d681569b67196c095822305560c6c44787d30fae217c4588daf89861a0c27586c30a4d369e8bb91be9b4b1afc97d4da1808608ea6cdc09d0bc644fc22e4d95804603726a5c34107c2077c6a54d878a6a482a6bec3e1066a4cc2051c2d9014535ee19a83749af308941278251235d35ae19a86d923ad354610992aa9a8b04c46a24d4b8e6e0f3a6a2c65f098934ee6d9889a9a6f1ccc697c5a90d3d34b62f686249a4f11f46d24d1585d622fe40187ce89271b34466882707d50ea63b583ea8147308c6c180a31b0235f49968d5109260f841838333066a35a46cf81290082197445f88bd0f5605640d983a907a122fe2d18d3a8753367c32e85a3008204a418383f11aa2345400083d70e121a1491788b9117a22fc6bd87fb0f560ba4175815902ae05a41d4820f00c61e3c3dd81be80c7089404f8063001d124e6978333066a35a42728d9e83370ccc99c40a39aa2028c69b84931b2a34bc1e48d270682066a693c36f068a302602687cb82720572249c4d90e6e367a172c5850d2d066e6b484e51b42367a051cd7d00020d246a880a30ace167c2d18d9b1b3e066c18582e51ad1)) (q (ReplayFast.packedGroup 6 0x7e42b1542b827e501aa14c213119d509e442881ea5a321c4267440d905a4f2a0f2c19925a24b6a0e1c233081a392c1878e8883830ecc1a241938382078c0e1418f832607940c741eb83d606f2a12c3b307a1508e0f083d4a8431dac944541f872e2bc2a0ec3c301b9506e0388266962f14342898b16a513085c94454198906104aa0bc48301b950568068f4d06263f729f9c0a727e5504e0358502a8230cc4613540f99ae180466d466f8dd619baa06c60118fd502e3008caaa81306bc1e053f180e24fc2731c40d1cc5201e3b58217100d44de89b8ea09d5f3abc2188ea4a80f0ed41815405853e500e00994018036023a9ffc76327fb1aac0b491aaa7f71b642da53f980da01ac1b640e9802203a29fbd00b086240029fac3750b694fce0e580d4a7bf01349ef53f186ae099a9f7c51124e14fb605381cb01b94fae4049306900f4bfc40383eaa7d30df455753e787720a829f2c6ad27c7106c27953e183c2036a9efc1db02b61efe01180d4818f083c3df40c3818e000c06153dda3ba46129edc47d232d4f6605480d8a7af04ec18053d58cba45aa9e9c65d02520baa9e8c129274d230e44b88c30d994db600d829ea4ff12ac93f530d87ee4db28edc21926190c6618c91daa5f3144497c4111842204423c6c5a10f19218e28688629b5716546d552fd8eca4bf2979c21525e5239e98e88e69c83169c72053978b524e5a9e7c03d080d4e962cc93a49b630c4c6d846e787c21b9a2d2c2230b49492e252924aa797169c9e553bf85524efa9e6c21324dd47861f891e0916f089c45b488f8446223a9e5c04308054f26219843b1fed4f1e1e693c587aa068c1e053c3845608b47e28f4509ca3eda99cc59926714f06028847924994efe04d85e5051d014e02981df067a058a1a6c6ab06994ef63ac87550ce6487a754c44508663aa29ddc5f108e54ede10d80ef04153a6e74d84391d364edc2198e9c9d374eec9db8e9aa777110422290e0a77310c421d9006a15710c421d910e918339fc7158ebf1182396a6d7cdaf061e0c6c8554daf9b5e3e8a7b8cf7106220c3c7cb4f719ee20c6c85253b7887610c475353b58cd60c0a9d9c0f3041524ae10b818c925324a4495859094c7084c10c821714c549fe31580e5104a1e94429927f021d4ec631e85908ca318043b28650a75f02cc29e84709c83010c72053ad81520a829d5c76f0db9493e109924ea75312346674db9899615dc6dc520d8b6648329d3c65d05d14e96218923ca74713b460353a18cce1a629cfc5b1067e08fa9cec5a90bde4e5a9cdc5a923b21cd42c2861ea4770cd41d24db18252197491d8db0a2eb16c48ba53998902195a990c33f26414e5e39a861e8f1b0aac3c652cd83b64b329cac04904814e4e26e86828f9b1fec11487d105d617743e6532386a20c0400e9322a723012c8c3538f8662090a9c6c041080a20ac3fd812905d24bfc617538b905e4704302538981520a7a9c3c5ef10514e160ed9266a707076c0af478980da01143c4538180a245129bfc04f26e54df644f85da995f1234657534f844e16549a7537b867a08f29bbd2b903194dce1989138a6e3013c9a4536d8262197c68a536b8046004c0ae5365a58e100a9aec8350f3a0b829a8c30702bd4d062469158a67f4b240625339888222ea996c1df253f0ccc0af528f8cbe0d24174515580a64552003c433000d499e19983d4a37717bc15044bda51e1262211c4bd08461dea8dbc047230f01b4047517f8bde187a8bbc79d017d0cbe2cd803b047504de3338137065e0c0a6d0c5a71b4145d619c823ea2b3019c2e28426a27f01442d5935c9d8f454c3c34eb98aea0a8275ad1ad10613a662b9933e9d0716ac9234e51802a132a720c4072516368271fc58509a1370e6e188349c7302d42fc847281d3006c06a40e781ce03a43bd4e37a5221c4215bc0eb056d2206440882c9c6b1db41f44e33a5221c4a6d9c44b011d369e2d68d55866208fa656c04923ed2eae2d68a25867a4a7a475c5ed08d5218e354816b0ed60e541f588210f6621dc0c8843909e51f8e3ba86e48dcf1dc437347d790e247ea3e6c3a705411696155888e89770a94740441f85d61f8c998440d881a0c441898e32881b38e418d8e508523012c02b802f002a0044148840d083e398c24084751d823b2c75c82ab0b4223ac210c09d0bc62eaa20fc29109021034148840b0096015c0098011084239842d2831b09ba196c095841f0fa61f5c42f88b109861a0c6aa84eb0d86149c7634421881a137432d812b0522102c025802f0b3a108418d82ab1b6646fc6d387d30fae1f5442f88b12382130c341851108ea3af43c68eb48843012c02b8e5b0096015c017840d0522102c00984750b3a39642f184bb1a8a21248b388a70f1a0aa47278e59013a396c2ce84dd0cb604ac1fb87ff1cae12346a2884d0ffa218c14d9149144a32b400784210f99218e1d383b31ca20c4c175440d80960154148840d09023922206c04b00aa392c32d80571c66169414883f71c7e16f402b804b00aa38cc155822308ea390c72085e310c50a460258055081a392c1488e3e95b71dd445ec6dd112b1d6432b429180ae012c02a8e330522004c72185bd1c920aac32d85a504460fdc1378e3510c617742f289eb1c6d218e8c98daa8523012c02a81190522174471b429180aa012c71f85bd0cb6) (q (ReplayFast.packedGroup 6 0x309275ecebd04f6406a135c26b2a3909de39c811d022a1d3c984951104ee0b2aa8cc27d04ea410a13bc74f0792520467f87370586151c94687592a321484a17951b0dbd09c6632839115ed09ae138826b1cb509c613882771f7954768218fed04da3a42a8dc31f066252942da91eaaa3314143ac85272a2650dc4689514aa2f410c13a8e90aa2b32846548b6918ca2bdc3b581eaaa270e8c18f9448a32318f48c894d4a5635404958426b84d639b2a88d28d1d35543e85a84411d21543682382751d29542e34893aaaa130b0c16555078bb2175c675550598663284a318bfeaa0709d413d8fb0aa0309d413d8fbca897512c73c843b1cfd512e222944aa9ff38841538e1ca9fb0a9c77944bb9c5e12ec73054b58be652d2785c2a71e152a061188a8094ff482c53f94f6a9f70104272916aa9f319c453f54f78e6e0d123c8c59f0f21534673b82a71ca5533e62d8b5aa75319349d454538c9a329a9f4c6950b6932eea678344962f2c5c65d534b96fe12945bb52efa6964fa455f4b4b87b22ddc5ae8b7d15462dec5a5855d033a085c0b59452a1cf053c97c4b4b96962ce261fcc3f16192d2e5ae8b7d25de2d2a620d0e7087610cc8584b5799d62c3c66c8c410eda0dec0f54a9d953a2d5a40bc8170fee0adaa17c75d26ef21c42654a9d872a2a7267fc017004a037265dccff29a232dc2858cbaa5a3053c9bb524f8eba4b4262dc21704262a825adc3e7104a20743e1942f10221dac5ad8d51249e066462d54a58eaa1d64a5254f586fa0e5456940c782d2031a0c5c217031553ce2438120a9e31d3c3ac94ef8d221b7aa76c0cb01a21a6aa75c1f9040a04825adcb6f16b62d249778b36a9d32acc0a78bc8a9cf0fe422654e58dda065c93d54e38eaa069ca6d83c0a4f749ec38a4b5796ae0dec55454cfa9b60c12a65c21704262aa2a17c7c31702532c0df42a38eba17cc15194cf015a082a979c51925e50fb61f6929aa42f41842c84a858fee202a53ac217041e29d2540d4db005913a60a9868109d1042e90b810a94ff050c2674a71a85e158a215c0670855299e5388a67072a0e0c53f4a71950a29c41bd8a8081af005c01280d69f3f3af47cf90cea9c3149c98954df8f36030254eca9f06fa2a727b8c4311ee1501e3ae875906da082ca6d9406a9bb05dc2934c3f98f630fc0b49420a9b71d74a6cc13b2871535e3b683eaa99f02c4a6754d581e61272a69c0ef00e53b5e01880331dad4d3656c837d15e121f643e934ca217442c22284331d55442e75e84392215534628b8511196133fe57c8afb0a122c0258bcb170a1e146428a8cfe962f2c5c58e85071641533e2f982a29f3f06047cf54cd80460c0a61bc16b02d230daa36d36728d9532e0cc819718c553262f8846e814b029c052820aa98f1d74a549461106d531609f83b505f9530e2f9829ea98302c410554bf864a0f02a5ec1c501b952ee008801b01b952e6015802905f6487aa5bc635296b0f1414e54b381ba008c0ae54b184020f02a53c383294d52be117823113b650244da54ad8ed60e540f554ab872a52aaa50d4a10f5d0fb61f69316a957145c46754a98be60a720f5c14f03d5031e0a780c6a94f1d8ca5354798a2e51e2a53c20f0a2e053c33d949ea94b1a3433954a3896e3e524b3c96912ce1642a22c21307d542ae8559444a94306643c741eb841e07ac1f55377842e1dac0b49376919f053c10b88cf03d7208441287b30f8607aaa4fc1690d564ca2a4ec2810781526e1c38c1ea93307e427f4acf8eba1d543ac921f159e08bc118948aa92f0da41b3817304c952563aa875905f2522ea45836ca92705a43558d3aa923148486a548f84524c32a46c5252611522e0ff83c0a91317a430f5487845a08c41b353898be64e220f5c1eb031952162ad92210dd6221444e54838bd21882925c0eb24954ec632093b0a8ef1d8c33d86cc9f4f05dca3b8da49f233e9c2698f90a903006401380dc975b0dec5d6547f8eba51f609a815ca8f751ec5e88abf0a2a2fa2a3dd47b0a32145c5e4547b9566144c55b547982a619fc99454778ce20db29b3c3fd09f54d2e9b3934aa8eb08c41fe86710b212436485890d0b2151ce4bd897d0b2151c61798368a8df1bcc0ce853097db2fb4286850717d12fb65f2851317d951b60ba8500a8d7199434e5469834a133aa33c6ed28cb19ec389546384923d723dcc5010f7213eaa30c0ad053d517e8fd8542984333bc33f8c20a1e743cc218910aa8bb1bac0cc945b8e2649ee93d81bca8b305ac94454578d02307aa2ac6811f5d514e40987c8a1cf430421890b4a15742ac21990e6a6534ca4366545187660a72a27c51f23d1513617791a8a897110483e544982ee0db2911c16d09e1398e0a792229b5f36bc80f8f5106263f820e1c1c31cc51b263648f3aa88f38ac2208f26989f313c66285151a09313e28c8517196921f61ca837b189d21e628f90d48f7305c426741e782d2106c35684f310f221f442887b92496079c0c85445a15643da9dcd3b91ff5510628c816b28810d360b4834ca88748dc49554418836505635484f2a26f05a40c64f719ee25052608cc11226d50fe22084391fed50f60218406a8771d9c9445439827e082a215c5c5085505960c881650d9950de0bb836aa86b14843725433803a022aa18cebf08724432876d3cb21d950be0fc8500a85b) (ReplayFast.packedGroup 6 0x493421680ff0a0a1c2496894ff1e1254ec3c884b30c0a215c45452358c6e18d43ac92349977193c39c80c7010e045c08f83c928fe1124042811b2a121414a788075059654a42a7863f0c864fa4a7b94750c8a536c11883c5197649362a3846a99771d6491a8c3f1976162c01680b703fe140c9268bdf156a2ed45d29420a49b493478452d197be2ce455a8bb5173e4b445eb524d8c9a53fa91ad48706ce0dac17981670b22248450f9421139d30fe61f8ceaa0974d742014f538eb2234446b948706ce0bcc8f54f399e3641c41528fec9e03412c1378ff48ce70e44587464f8eb2193ca8580c70ce629fca018399078a0f243ae821f0a8e148408b81b11cd346e49754a7f802a0074047464f8c9e18ec33980c72696549498946738c9e4c4c19a874f291a1d5479c831f018e193c08d833108924fa4282863b296a0ccc216934b0c6e18d41b7807501fe1d641d18a7f2a26059c0b7854f0a8e132c3398f0128e639a47844f018eaa1d6433986370c6a3d4c7848f009ea71d543ac86730c6e18d47348f01921a50845da4e698c9212cc42b882d1cd2282c50493bc9cd33d7491a8f531e024f2c73490289e73194c327c3351e72193c063911f8096153c2094f3985961d3c88f93089e133c24a9f8f39054a407288fc0c70c9e500c08f80f10e720f141e4875d0a8e447c047801d036246e288fc3c507921d7400a8017003206c4a8d820b09ee50ba831c47d24993f26812826f20c5193e32792369e0b3c1415582a91f913c1678282a71dc5421e2f8846a8c9f0b2c0638085043e153c39c95090a8e147c292833108924fa4282842d06de01d418380f1285e0e8c53f94a502ce046ca9483350c7e190c327911f1e12421a88fc64d2a99421e5da8ab5284251ca327c64f224e447c79c908721ea407426c82a51b41193eaa6864f0baa2c3c9448c7caa9b286c50b91eaaa971d74438942f0a724baaaa4c43f086e4382aa3c017003e023a82dd01b04de416aa52c2f3294955164728f8f09c2134c7d452378e9e4c220c5d4d7246e062aaa1c04b229954be2d58416a9fb064491b83e6a69701b4a8e52f7a6962da2953c4dd1e513d4e1378f52a46b3d741378b5aa0473d4c8118f589ea713642728f52a11b1db49444f019e0209bc77846878b46010427292350d0d11fe055847f01b93bb6776908c969753f4a7f40c7818e4c4ca974a7fa54e0e8a063c0c72a5e18ec3ac9543169653c410f85530a9e151c09094eb01de54741b585050a4e23442818a7f1d36545253fd1d1082215dc53f4b4baa86031ca9786530c7618e410f85530a9e53ac09083c501c203bca8e8b4aa213104c20880150aee04648fd8ebb9d52442421c8eba9697151c19894b506de141495383a30a422d2c95895231e162ed410983e710421ecc5e28ab5088a4bda5a5cb4b16c1550ea9780c72a8618ec10f812101de547422791d11cd5550e3a79543291a0e8aaa1c0c72a5e18eca7592a72a3a03bcaa0c21f024154fe7849086a54f1d6495351a7843e469a2e3c5c704c554f6616837f15e11fa62f387e9116d54ee2f185e520dd53f67e382a91dc13c26a7e82a71e1153f677482a91f9d3c2e7e98f0b29fa540aa9ccbb506f22e7aa9bc2731c3d54d613e82731ce554ce13a9048aa530afc16554ff9fe63c7c15290769e170aac78554fd85524afa7e9d52929fd3c2e13694fc9ddb3c2c7e982a91dd954c61529032aa530aa41558e4e9cd30aa41558e691f9142368468f41054a4092a91d5232a523982a91c27b2a4554be063821f059654b60788120aa5702040c84d058bb2175c68255258eb25486a89852690c7085c431532b81424caaa6fd4df0fcd3f5e7eb8fc909b23f42a88c3a31cd546be03391aea82f09bc70f52a7863e0db27a3c3f9089d36866d085a700864a9a734cfd709ca3d1a063c0c71cd2544422783c900a2120c9e0941723a218ec9c480c70c9210b438480ff22ca164ca9292b10966215c454952b2a423982a95d5290c12181415385e31cf954a61378e72aa4f09d47dd5525a56212cc42b88a904f65484a91c2751f8554868b08604a82f014431d951d00360f24a0b551fa07a09d47454f7f9eee3e1426c8f7eaa23194c7344c2f8256136c617528b9b424a2c9e54e69aa2239a48c04e6baa3e39ac72682731ca539ae13c8e6aaa3f09f413d82751f6954762e38264aa13171c16182649cd709bc7334e698e72542416586452a22031c204920d0aea4f6ca8e8e6904de395c7308e592752396a734ce731cda39a49d48e6aaa3b09ec13a8fbd1f723f0c9d48fbaaa23113c06354cfa99e139426d90d8a99f42f426e90b69d8b152c0d84e9f809a51f265dc3a31975391674f8e3d1c8a13647254e9f9d3e139426d8ec49d3f3a9426e8e9ea047136c81154818cba1a126cac0151b29518e1378e649ffb196c3424bf984ea3d725adcffd1e9613748014b51896e053c7ce40c78a9e031a5a4ce951fe209b4823427791a2044a063d51104ee0b1c39c811d022a4c4c2a98cff2902151c9468737018e1484a78942f063e0cc49fd93bc818f0f1431b94bb04ca4a343ac80b9018e463c198833d064a15dca4b924f16922d445fc8c6728c630925a8c21316b60e4c1bc8c3c96932dac5a4946316a1031e05c863729760994946948119fe1d642da921f0a0a149c7d388d1299e2b945af8c67018e))))) (q (q (q (ReplayFast.packedGroup 6 0x37229bec551109716ac2d9855d1096367432684ad10aa458c5c98d889b931574ab5484b8b56212c6b3864d0aba555a6b2cd651a4709ec6914d65889235746b285bd17261b1c8b1937c909716ac2c9856910961f4c4f5d16311532e4c6fa484b8b2615a42ae884b10aa55da425c5ab0b2615d48b395731c022174183831b062235dc4258dc890bb00ec11d82a504de37046db80b513d515a62ae864d055612b442e885710b61f6c45488a5237e181c30485690cfa176a425c0551095355eac987d2890b355c6fb84852b2d37962ad8bd92b062f12242c5ad1b0a55f42ae8739090a37946ad848727c22f5496286229bcb1ce42ae8dcf0fa61f648b3885b095a1924ab9862308f637826e7c739111e373a242c7390b5a3614abe855d1bca378423d86230c9212b442a885f090a356c1528dbb016a367c1378da8890b15d42424de58e7255f42ba855d0ab23794ab9845908b6356c2f38095090e36ec14f93e1058e188a6f2c55d2af221126e7cd6d04f2077c6e744859a4e12146f255979aae379cabe855d0c9a12b4acac8552b27458cac8cb931bbd563600980889b37366c34091be9b9f499c6e7558984f634d26cbcd970a3e3282ab1c55d2ac5365e2ad8cd29aaf55f42c9855d1aae365c01e8403105620b48b18857172612b432695889b2f37dcabe85931b2e1364abf915310621002ac4cd890b5a37d26cbd57d1aae56242ba85930aba1564ac685ad1b2e349c6c68d891726563e41d9163108e20ac22d800308055636abe8d572b12563c5c9958c9103156c26f86c70802220428d558f8aea164c2ae85591076458c42c8847105612b4201864d0006116cac0558d8aba5634256864d1be956362c9855d0ab2215442b9167105a100c001845b1bd615d46938deeab1315746a985ad1ace1934aabc4ad10aa458c6b8cb931ab9355e6fb957d046616d4ac48d569ab330246b84d578b26010c2019557105619248b3958b0aea15742ac848708f6357c22d80950142356414f82bb04de355aac4c5932afa010c90785770806555c415864922ce55ccac48dfb0e72188c2a2920b2b0a35c2ac5c7390c4534f669e95898e72561e23d8622aae715742ac9572ab0b13942ac855b196633ecac1c51f0895483e26c8405241e55faac0cd671c02349c708557f8ab2156c32d84beaafb10ec2198dde890b196c2ac855b098e048c09584851ad955ee53f815c919315642ad84d90cb655ec4644d6f89ca30246b7557ba41e12fa28ec55b0306135c28e956d10be21faab7c55d0ab2178c22c4df7aade55ec42a91631bee2e4e2ae855b172555eeab7855d2aed55e642b9577895a12bcabac64901fe0b4aab9c09d08b555c6024808eaadf10cc6fb556d8ab2156c09584c0a42f0fe42049216aad7329c64f95698ef2453aab3c47722c9228e42c88a2aacb4f2caa884aeaaaf1574aab55638c9a12b2ab0c65f05d1557e2f1845e8fd3089c3f4555d87c61ad43af543f8d661b7a96ec017004a03627b7d13104d1266e4cd831b06223dba799cf2b08623cca72ad43f1caa10c472b4fdb87764b724cdcf4b06263f6a4ccc999147e298433f899a9333515c51d867d1331515e33d94568cd319b4334875eaab71adc3af866d0a05556666d8c1d0cfa3362aabd3cb2aa212b2aaacaf700f62a1aaa9c4b32aa32164417554f8cc619843af41bf842202ec0df554d8df60f02aa5c6eb0e1d49a610c84a724d1486607592189bb7376c1054781829e142c0c6878109e154fe3de881f07cd54ee35886af0b2154a63ba91f90d5e1a2436f410f8432043aa92c501040a12828b9c57122e63512929c21900f6043e929810eaa3705ac354876b07d620843d98877118e24ac98184dd0d9950560b5851128294b7e10a92deaa2b1cf41f554db8d124eaaa5bc3e307462344a5254b5800209bc6cc54a585b23602a46c7710cad51fe3598500a8eb15dc3dc54738b564512a38c5b3228950de19a83cca85f08b416253e9a53a0db2172c5a905ca187a9aec5730afa187a975c05508254b462f5861ea5471d543a58656a5071ddc2b1524d89ca3682604c1dd181129d610a8a74a46f1ae4a38434d87060d327d3c6bf1f4d48d63189282a11b1ddca464d158d7e50da211c3f3084530f61148d14984b0f9495147918f224eea063c0c7246d1e4632286390595193e57b8c65211a329a063c0c70a8e1e442a783c9023e045c32792bb280629fca7883c50a4e14143ae81b1041605dc4688c412a290e0661e83810726309261ecc3d06f231ba3c8c74f0f224c2258ec39107262c727a9c26f2055235e7f9826f20911e4639c80c70c9e53c40428759089254243c888d111ae521c1b382f3064a4fa47a9921f059519ce91a867318f948d61c9839715cd2d5e821826f1fd91e462a78739018e021c3c88241078a1a541e485750b26193c042811b023e54243ac832506ce0cf4224811729e22d5c31d94a90c721924282842d0e1203fc968944f0a8e552c23592352a761814456885b09663c6c61fc2a920e12d5e32780c70f220f2404295090eb20c941b394f100ea141461f850516ae175463e4b578baa2d5c5c05235a0ee43147c190df21ae42ec866822707e616f48c2865b0bce47723c8c7370f2132ee1558fc68f23153c65d86350c9e1ce406383c908924fa431d94b70c721924042811b2a121414a788075246a) (ReplayFast.packedGroup 6 0x49ea232c5af08210a265878ca90f562e020a8c1510939094e2d79145002e16420a8cd290a3e05441298d290a0a0a2c2ac8465094218e4abe8cbf0a422bf4660828906e330e41c78329182d0a262ac8cc1051619d43a3874303d207cc39f93290d9a053c4628b6f1166154c661864d0e1d094e32084a0833707240ae41519a52127428f85210e7e07cc0f485590e861d1c145868d0cca199c32c855b1a7a29445298b2506e2553c1f283e307c200049b18d1d1a32345c0cd8c03189a318c1298131098e05441448ec686e3156431c85d71a21066e33286670cb215642ad83e30002347468c8d130262131c0cd88691a36200c1b8928e9a7b1cfc0f981e90ab21d0c3a3828b0bb21a3633385050cea148457e8cc118721b34a3c88c5182e22cc3468713198530e61b78383235230e2232c3fb0b5e4514208801708c921661fd85a910b134a6250942d24b5348e3a7874d2a4911862309164835306a40164cf5a5061acca4c49eba5260faa454c55b0ab232448f98b8b11521ef440f93cc915315642ad8b1f03de07a492f8cfa88cb11942c84881893612743ac887f840a140a3d5c14f0f55108621091be8f6306bc94047ab83de07a40f981bd01021ec23bfcce119c619ec669470199ce19ec67446fd995219ec65545698dfa1c042c8451b8c72127a256c055228912162d1920e88ff15742ac8cf288b70c9412244598bea17c43bf428b88b637dc1458459090a11fc21984451bbe2fd469c447f88b637dc14584590c9a165c2429583095a377c6f5847508fe48342b444ad851619342ae937c88ff2fd48c0920d0a35116e6fb828b08b21934242855d08b6560c9be8ddf1bd611d420c841108c3012c228445b8866110c6f944598b2e10ecab1885510ae458c41684ad238a00f46ae840109b235bc6f7428b9bee165c22c828b1bce10ec22d84d91bea2e4c8b1846110563804201803d1aad116e2cb8de7087610044159163095a37d2145c28b090e116a230c55d0ab2563a22dc4591bee165c2ae855908c21eac21d847f172620ec8b188471056100c001803d08b6357a3d5cd5b1bc255cc42288391bbe12b62198b9288ff357467b8dea88c311ec14544598516120423f8e17051612142ae855917ea353422284ad1ace11e47008df5172620ec423845908c217746e0882904ea36da256c48508fe385c5fa8d4d088a0a2c2ae8105095e21548b3957308ea380223fc28b0886120424184751ace3804ab98845107222a2145c28b08fe1214025916488ff1eac14584ad08fd21763638cf490b317b42c844ad895a12142288410895b1214906913f17ea146c2428bf5241a15742568d291b1204145c984af1097216441d44ad890a2fd42568b9304f634e2256c55d10762164423827b095a55cc3248d3c8a37348c6a9447f85161eac2428df70ab6491c6bb847f1c2e1b1c271887f0a3511fe906884b08210a2e3d58df70b2e0a2c23f885d007a100c4f5882a90bb1eac145847f1bee165c2428d6710ba483c021918f1b3921766b385971c22220470b8d9709ca21726abc4551c22560429a8585241656146bb4d4990722e4a67bc03d2ae6467420148418ca61d7a23fc4851bee15746f2884108fe12bc25680ff0c921884a4185dd0bda154c06d8cf70176126c5bb4cf78aba15646af8459108a20e46b8447f8b2e15742ac885510ae458c8b3882d1726100c8c28401005e000c01e84d908b633dc6ae855308fd33de6af8d591bf52106242855d0ab2189431185dd0bda1924256885522c6459c5c984591bd50a2e3d58de710820a2c6ad95951aae041469a8cad1b0a33dc8c58d489aaf15742574d49890a17446dd84610f52378267bc4851bee373c15285d11b7511862ae85590142179c230428b890a15742ac828b0bba17b42f78de11b760284230884510725642447c77326110a2e2ae85590ab6188431287790aa6036c984851f0a8e33dc1458639238d21066f387ab1082223c90a8d5a911f12142ae8559111e17a42f68c9f194a471c2a4919a911f15643128547194921066c295890f56379c6c28df7108235b46ab888f04de0244a018da90236367c6ad82a51b75210613791b71b511eae242842d087610cc2088dde890b12142d587ab108210cc6fa416383be0c9c0b14841885a10cc2228d490b6636244208deb2ade459c453878d090635726a4c445086610b423a8841a57634e23d5c4850b6637dc42087ab0c9a3524ac1827b1b1a07849e055838aba55bc2568dff90ae21126a4c4851bee37fc6a45579a6264f82abbc7750cad55ae3ba95578d661b726ffcdf70a0a121442084831bfe11449464dff9bee12144208d6582364f826a4c8410f5619346b28d4902364f842ae8479095a37fc42a91672add35963d58841090601446b28449082535963268d65172634e26b2c55d1ac94df65c98d659076216425647ab8b6616ac6ce88410f56359470b47ab8f5621fe4f5887e9097212c6ce4dc9803a05726b2c27b1a9a046c22480908f571eac26a84e31c2221766048d76909711249be47ab8ab61eaa420cd650c9a16ac6b385b31b3a212c2ba85931bea2e4c420883b0fb6211cab9885d1c0135962d585b30b2615746e484ad10aa458c5c98d651be94df613d8d4c9acb1574256885522c62e4c6b285698ad236226b2cd651aa5217642e831b03be35da6e4d37d0b56)) (q (ReplayFast.packedGroup 6 0x8cc4cd90a1061e3e4a5f6d47522c914362a893130aa6188c28644d389a6137c79f44af807a100c41a882d0f3a215c05f84af012a0274245846d22351c061c9941e8a272c9c1c88c9a8a1b1434327821d0ac61d443a7855126261524941855324c60214225868d07f247442d785930aea15dc2bd819f08d6132408d8743059603c4105867302260e941d18357060e3f2482d8b6d0e022fb42108f3d0a263d0a210c03b055610825f6d0270a2640825b6d40f17ad1dfe1c88b2a8e871d0c3bf8ce10a162c3a3bfc5090a2e2c223a1cb0719a6144466c4701a22e144c88e461d8b1215ec30e45138efe12dc380450d8aa2193c10e85630e9e15242869263280211b2286d3130aa2154c10e85630ea21d3c2a49283238e4aec28684cb022e21c2286c1df16da188c286851317aa2f745f687428a1b334c66c8cd7199614343a1c4a521e5144e3a18c0319ca33ac6678cdf096e144c20d9110980718042e98cee96db188c6508bc5194e32ac30087428dfb08bca17464f843a154498985492506154c0098015019e021c02580470092218c311864f162e132c978846d0ce62db41d28c030dfa406c809902527524022601cf371e66514c7a046fd8c46300c19a86fc980732845e282ab0e852db686d8c411e3a3fc41558bc48c9f08742b1874d0aa21524941855300ea140427d87b921aa19941d1864e90c74c4c16546fda1563e3c3bf8cd918ea218c583464f82ee193c4688521261d193e31181f90c9e4a0c37e90dd1e423fd486f82ab28f5193e0b385051882193a37ec1f92506310437e8ca095af0f943bc863b0ebd2a661f1816f2872233635a836885e30bc41b248859e0a41fc80082a51e5921fe02b85b30829092e125877a8e8f1d1c16c8d828e8f1d743a883e50e8e34cc656935a8e8f09d4000405f844a017c0c093108e871d0c7d590ff09b644a23a1cf9109c2135c87d460b8bca182a39fccad02411cf6113809b0ef51c4602b947086eb08948d7437180365632145c73d0e7612dc2788531110a21d20f7d4a1031906b61f286430ebd05460a8828b0cea1d0c2ae855903de07a439f81ad06e233e467983750aa22e145298b1286eb05442ae855919990dc60a8855d0ab2153c66641ad8a8e0dc40a8828b0cea1d0c2ae81ef03d21cfc2a281ac86e315240a8855d0a8a2dda0d6ccd1160a294c66541a9835a06a2129c7350c490596454871082a305442af81650a8a05443b987790ab62a641298cdf18ee338c14586750e8607a439f855b16120e543268e370751094e54c81650a8a05443bb855b19c105960a8877302ca0dbc43f86c3051615641ba8253182e124a0b2c87f0ab605443bc8559187205443b9887f0d860dc414586750e8e15640f481f30e7e2a64282851f0d9a1a5c46685af104e2b5c577816518d52b5e0f4873f07d52a66691815090ff054443f85590ab61ddc686487f82a2348c2af81508927124c1ca837d15ad124e577838318550dc60a8877710fe0dc42494a518e264a441d444938ab615646868c91163e094c2ad85590926145c67d4493851619d43a381e90e7e124a43fc37102a20a2c394855b0ef215146718cdf051619d43a181e90e7e156c63b8377252247921b8c151051619943a7874d10fe12820a8c37102a215642ad8cfb0a8a334a1b8c15106e2158c0fc81fb24b90dc62ac851f0a420dc465985d91a050dc6290851f0a0a054414586750e8e1d0c39f854706e22be465b8cb9072e1b3492188c486e3147c528416586e205920a8c1510e6e0a2a129c5590ab632441ca8b1e82a3156c12981510ab2343c2a28ce284a7054412985491532094c2a28151051619d43a181ef03d21cfc2ad8a531611094e1298151180615445b68a98987317546854c0382a215642ad8cdc96db15642ad8c9129562c7a54cc5590ab62e2c2a28b7a91bf553c21a86969153237c144c82706ed094e0a885590ab6094c14491f3153222a4687854f19b92a660a8855b0a8a151c5b68b0902a20a2c3a181ef03d21cfc2ad8a9916f52db62ad8ce2953319d452942898ab2156c2928d0d0a8a3382129c15104a615241448a5185161514232957c85130a2c33a874303de07a439f855b16da2bec52985471979094e2ac81510ab62c7c14586750e8607bc0f4873f19ba15442a78b8b14a6343a0a8c28b0ab205440fd820901e6094c14485630a3e14846608a990956344431c954f1b96195a346c461089510d62d4865685131b0c0a881fb0516158c28f82890b5e119423a854f26ae2202144c15103f6158c282851f04a603cc1448371086a10bc0488d38886b024469a4371887a10d46ef4289851619d43a3855903d207cc39f8afd15160dc403d816484a70544079820903f60a2c33a87470e8607bc0f481f30e7e094caa785450ac6152428f85210a8e14146e583750cae0a24601868d187229e42558b7e84a715143ac8151040a140c145866507fa140431e86410cea1d0c0f781e90e7e152428f854704a655f460147ab8af6163434b468d8ba62c320a8cd290f561a340a8851f0a92294261cc675029e4ca41b7838314a6310c60bc3292351300e6558b6915ee294e967925e94a30a2c2a284652afa32ac5b48af7295631923d5c54702a11a360a885471a5205442a485450a3e1484250828b08ca1d0c0f781e90e7e55f45b98b011992053c31c8cc50c9a) (q (ReplayFast.packedGroup 6 0x268a694d20929cd24fe49f8da512a11f1644687c524be246a68dcd1b139d347e1fe86ab0d5234764cf8da513b1346e47b802707f200641fd8551037e035424441bf8a9e27a42a289dd0dd615444a1819913aa00ac1fc80190bfa121c4b280bb037e1eec3e1888311ba14c438b815d09ba13647684cf98d6614849b344a38c8a128a611c9b70dd61ec44ee44a387f603f42514c0387f6146a5fbc639093526a61fe816902d629ea1a6c2d505de0d344d44baf85de233253dc9a91b4a28d2532c66d0991266e291956a8e5b1cb4390875e9127554425847d58d261b8a3d6c545099d1e1605984728efb14dc38342db93360b6a344c21f25051a0e2d486dc8c1717a42f5875e8c13199434f45f9905e470430445c38eee47ca2e0c665099d15963ac874f0dc914ae2cd85990b2a4002261c6890d1e164225ed5510841117e2698f3d09b23d0a211c0b50911108601e840287af010420143cf8cba0baa1d5c03d013603043ca879d22be20d4147856508050d2684680888233104c08c8410865b1ddc290930886570cac03f808114c90cae53d807b15650b7635f944885b7300c80142578a6a53e212ad0df19f23c82125c703078108262fa853b08e1055e05a85f9053d04e633484ce826f1994062c535099d018e2ba85850d3d017e1bd92a480a752d402991d10e8d014e0008207041207f410183f100a63854a5a93431b7e018c01e809b026e35d409c830702ae371c094833f066238646ed84e500be03120abc139296a081c104875103fa080c1f1875b065a0c846ed86e111a104e60298e1507c2224a09bc0531c2a2eaca5a40c5995a351a031c0531c2a52d490a8d6280a70ffc1f083e300a638640318dc7065a4d5461181370cce36647078d7505fe0aac26d83071c81018e03180c5268a3662062c06301720ffc11980a280c7018c6df85e50b3e0fc40008d63007a0aa404d80c51b3204e40d9933d0f2a1e6c8af87d926624efc0ab823a8273018c6df8d63018a366404d82a9007a17942cf83f1000204e48af9331277e055c8df87d923461f520abc22505ba0b6c3e882570ef504e61f087d3114e08ec30583070e120f3a062cd63007a018c6df80531c32167c06281b307c20cfc1e540c585520f8499e879d115e0cfc30587090799018e0298e19175e014c70c83e507c24d846fe8001245e358c0318d75040e08240fe820303661cdc0ab8ddb069204e406282ab079a0cfc6cc40c58252027401e83f1044a0314125879482af1cdc1f0943682730f8c1f2855117ed018e0298d4b1c31014e2cf83f10002089468f83e107ae0f9403184d909ca383c6ba93550272371c32e805302ae366402182551b7e4d849178dfd1ac6178c04e8421237e0aac3c287d30fb21c2c38691670fa21e6c6a285c50b86170406080e5097909560ab8d990086018c2728d7509b2383c09c93551b8e014c32e859f07e2000411285e5054e08ec3e9915f0ff61f4412a93a70016093414742558002081c10481fd040609541a493bf1bb6358c199877c82af018c26c8e0f09ca34d46ba40538622014c6cc40638b3e0fc41f083e307ca018c6df93611bfa178c9178d63007a478404e882b106a20c48b387ad1162117c6a2832b1aea055c18383131b8e0bfc2c2945082af217c2f18001044a347c1eb82591b8e4d54707865b0256130c7fe852b08461f4434181570d52505438685c126b109663fd82250cba04a43e8877b04b24e9a195c7db000208941d58d990656371c32e8d4087570f841f191bf060e0c4468e406380c634e468d8e0e80c717942cf8d1f00020f5c6ba83ab23c234a40318d991a66371a1d5cd750bca167c1ff8d1f00020f5c6118dc7230a018e18981290cba01041f88225105620d441887fb0fa21eb403188b1274e0bac2e0888b02ae1a0c34281970756083c9ff4d399a52366469ac13900a534ce2f2859f07fe0fc4000822506564d546118d751c1e00f404d91e10256196c415877b22be1f4412b93be9a530f841f182a71c820c1c18d83111aea347696a8dc69a37196c26c859f07e200042df934f105610042188df09a3319ac18243ad85020eb268bc2c104c9344e1da8304964f21f45934d118ece343e0cc8d509a1b1ae41b5836d05e60e92685c26304c215f49b64cf9855241e214dc29b015b02b4a6047df8fbe202a673c6b50dc9339629b84c899a33e0c26d90ba884316842104ccfa99e3dfa666c38b072e307a610d55928ae3082660d4f91b4932f622492ba993707248dc4c91939e273401649219242247c01643898712526c587438987120e545654c4d842e4ae261cc1312ac12fb63ac934b06d52db610b951a831705a410b818a8ec316242bd86248d9700f420192c9017d193e0bc850d838e082a257c1df0a92154410e85630e9a193c2868bed0ec24c4c94185530d9614040bb811b02ce01d407f81b30c4630e42578b6d18ea2c1c66a8cdb1857085c94a44af985631f463f8c7b15ce180428b90251e82448c87f85a7087612ba615cc2b19d6339c5878cef042e310e3009294985753d41f4881f116630ac5868b110cf64bf261ccbb517be2f5c55a92ef1857145c94446cb843a158c3a6850d0d9607fc28046cb8aa6087494193130aa2193c28685490ac64d24a0881170ea2188c3a68bed041609040bb81710aee234426781132a8a2db43658cd89807) (ReplayFast.packedGroup 6 0x22044d28a33129a529c49149579402162c2bc86970c5a2144015801907f60ff433d84dd138e1ec452c84b7149a2204519815d12ad28062c585790d2e214401583f900320fec1fe8a0121d643bc33d84dd14463e242a8815c940318b41fd83fd1402298468dc54d0f6226fa530c58b0af21a5c1fe83fb14c24464883842f0a0e44745008551142627bc25b851f141d29865008851143f19ec52f4a01805600641fd83fd14021364272815d1f3128062c585790d2e00ac00c83fb07fa446426d815d1f3523161fd91148d9b1aac1be86cc8e1f1a741e286968c5b214453087630dda162c2bc862d0d2e0f6c28383fd1402152468d8a0b142619ec2ac88c51b4a283c35484b711c644ac441881b0abe234c518889b0e1e286c31485fd0cad231668d8a0b14c2287c428850713461aac3b189e5070651dc46288b328cd346e2a88a0094f71d8c5284a618c5a287c4ad8a5f8aa2288a52aca3317ee297a524c3fb07fa1514440849b148618a48d54a3b8aba28d250fc1b3140318b44b6c3a707a118b62a3862c902f085ca6b462d8a9e28040ce86f310a218b450d8bf7140e287c4c4896d0506205c1d84a1f8aa6153c4a58c91058e1dac47f89cf12d90a263b588e305122232316c54f0c5a282a4bec85107fa25f2316c54f0aa6252c5008851143e32443b4854f033a1bcc2ac83db00560084013801907f60ff431689891462206c4718a0f1b4a220449089a3140e083ca494a318ed20ff4316889b0d521aac6998a0e943f153c0158021004e006492b88250f8648a40a789209403153c50949cb896e488a4bec6a90d5629ea4abc48d14c124d67d184d91f1521462c58579143e153c2a2869714aa21444e58a4890a325f450f855112ae2fdc5188a3b0a0e00ac1fc801907f624d40ae814f10a2296c28f8a0114c2308c7c5848d1f11308e26c842f1f4529861fc8f9709b23e1a4e5c97d143e15444ab8a3b17ee28c425b89cb14b6053c49a4a5b87f60ff47cc8f9d091a3e524e5ca1f0aa2272a4beca1f0a9e29842a28a551a36308c52d85790b0e0fe41fd897d0c3e180424480b903ca083c49a4d3d8c024a5a69dc599274a16f48ee48f1841e08544784d1f854a3c7268ec08f1d35346e3b2876314b525c630089709487156c2ac8a42866f0f641ef833696930e54a14491787f60ff448b49a587fa26946d28a2a8f1f0ff40b581690f1d24fe1fe86a90d5624fa51ac6311a7526b628383fd25f2527c5218da5135927a63b3810e93c3106c91a450793c227a451a891d0a0e249a51ac50b0a1e27ca4f4cb4913d2141468d444d87f24c4c22649e193c228d4282858b0af2161c2c089290a2e145452489f51a3742346944c2392ae154450f4b498a22142449349e99476142c49a444da41211324f2c02b0042009c00c89090aa224824f0c50526ce1d341fe942d09f927767fa9079054a3c824ecc76707d1275610981990379274e37587670e25273e05d8d50939700ac00c815c936f0b1c04649b388be3caa4cfc2ab1e39260e18e802107f200646d949658d6a0d9a4a1cc911319246e217848d084246746a248f7887643ca263c55b0ab2131a085c1930422042a402c48701b915be3d8855689df0fe422543379922261218ec3f918220c74a7384ef0b1e15bc13d827d04ea411c19b8fc08adf539c738826f04e6397c19b8e9489df15bc277827921f2397a277ceab29ce0ff46d289f51d8613bc18e8e950732038c48e9421140115bea7383fd1b4a27d418e90f904fa15bc1cc80e3123a280410b951b13e515bea73827d07f6432c8618b491f4a128c2b789f0866f15e419b833910a227ca18ed4e707f2265c47b831d12363ffa18ed4e711ee250c4b28997063a539c1c5891c863b0ff447b9021063a13644f9431d91ee0ff4810899701c6260c18e8805133e208447d8e35262627fa4cfc07b1239260e26d89f292cb397c4a1d4e7132e246e11a896891ef15e400c82448c5b18b431589890946281a444c59f0552181c8e188ba90a30fe41fe8f8f22021f167d684db22551e3e4d98da5149906fe1fd94d481c7038c6a089e883771414aa240e381c6250c2a889ce81c71e3c648898307be273c0dd89e51a3e1d8c0df80e30f8a2274409930512c91f162ac854513b9038e6a3878f07fa0fec4db87b113ba06640dd89e50ec6347c648898307be06fc2ac874901c61f1c3e289d9290a27523e2c3fd1b4a267c0b4891a8f1f0fec1fe86ed184506fe648898307f618a4318849b13a5038e648898307f6038c0758d1b11ed06ee4e78c9113060fec0dd89e119f227644ea854513ba06fc91088f71112423442889cb29aa492c4e941bf833208443e292208377273c648898307be0fe41fd83fd17ee274c48d855d01d6083c69e88f70a8a06fc4ee848913aa066405c814f03761eec441878f244205a468e4d3d92362fdc4e981b3005600641fe9313211a151429089cb13aa05744ee89d9029e106ca514bf787f62fda68dd4d513a532466a08d3d07a2350469e89e91a3627843b28943005600842bc80270b0e0fe400c83fb07fa1ec44ee8c9112ca187c3008489017207946a3c20f1235346e1638d1a9a83153c4e74d3d9a360b1c68d8d3d139e161c2bc861f07f20fec06984889a7b15544e7492f86b2099a48bc92f0f62245a4ddc3fb07fa26ec3d889f89a7309ec95f4d339b4a)))) (q (q (ReplayFast.packedGroup 6 0x26144f883e7103a1fcc13a9218848b085c1868507091e27d40b594fc831f038c10b857900320914186850707f2128c41087b310a206440c7816b13ea395418d8eae8947038c10b84a28cfb006401084ef011e0fe474d891c8cf3208c1f344ef804e149427744a3861a0f9a24bc0270c5e125c2928931061a00841fc801913fe023c040867c892f038c3c780270e2607bc7d284a324120ff46d284970cf2214c040888180fe23ba429c30d07f219f633e8e8a8cf324744fa816b0cf11c4e90483fd1b4a0c342c585790b0e16040b382051806125c33c892911de248c48e807f0e2519e610b867910a3020403d88fa8cf30c3428383f907f63a2c7468e8f03221ed4313867913e212348a188fa8f1f18bc01385250032008404790f9058e3e94735471388363a3233ece8d0cf310bc7484677a9a23a5a317c507130518b635689ca861b0c342b7c42d092b00841fc80191a390c3624a830d123a125e1fc9209089d12561868027211a2472247c3f91d35115e87c8e6a883b25c451943efa11a009a1e3c76f29dd0d367e984ba861b0e4407141ef8d6a0daa085c55903dd009e085802b0042009c00c830d0a9e2482186c3fd061a3694085862d10a2141c2a789bf141610744d183c702d20e0c4a5820f029e06648f7818c83df053c0f7430d8216153c2a9834d061a281c4a58a0b005600840138019124205740a78a5a861b042c2a7841d0aa6252c0cc834d141e151c521885100560084013801907f6128ca6a849d131223fc07083df042224840b5830c869b282c899841c82170d3422b895b07de042c247858b0af21a5c01583f9003224e40ae814f126a296a22bca5f069b042c428867b091e162c2bc86970a0e1254375834d08ae147c8924457883a042c247858b0af21a5c31689bb221e00ac1fc801907fa115a24ac58b0af21a5c247810b10a219ec70588c507de443c24a87630aba00ac1fc801907fa1c4c46988970d461aac1a68da526ce268c28f89a108af43dc890855109b60574611441d8c5a0fec1fe89bf0f62284a1f7c10b10a20fec1fe834d110226942a88a06869b042c247862d10a200ac00c83fb07fa0d3433d89c71446293449c87b10aa229640ae8b5112b50d36085848f0b1615e434b802b07f200641fe90f72242136c49a815d143e154489a410b8c5a21441fd83fd1416270451f87b1146e15640858a2717ee28e42e9834c821728fc1fe83fb0c5a27043d88a370ab2282c085834d93e615bc3c7410b869a123c1fd810b08624412085c34d091e214451f83fd07f618b44e087b1146e282c476858b0af21a5c1f78457083a19e433b84310aa2253c33e862b0c5e18c424b8a390fa223c44c682c71056240420393cf006e042a33ec8c307fa0fec31689c10f6228dc375855910a21d8c4be889b112e214c40e9235131a32445a48926883b10c4887434d891e214451f876307fa0fec31689c10f6228dc37588c30ab225f4505858b0af21a5c1fc890508ae438424a8899101215444a7856f13e6107449391f107f20ff424790f1147e18b44e088ed10a219f433c8999261a0d3484f490587f20fec87448f18cf219dc9ee48c387b20f7c4a1478f8aa2253a247c48f147e282c0a883fb0aa2253c2b789f30f1e289c5fb94d5147212ac480478f82a215bc4f983fd07f618b44e087b1146e1bac428876312fa12942538a3912020b1c4c683df0c62225c40e93cd01c515be1fe83fb0c5a27043d88a3703321bac428876312fa282c28383f9124e26a4107856f144e1e3c4c68c91072a0684a10478f87be28d22b7c20f13520fec251849d131a03841ef8a48891f162c2bc869710a228044ab848f118615bc3c784db0a8a241424689a511e21da43b18a5491e318b442883fb121228b448b94d511e20e5c4d649098b1615e42c3858107f612dc5268a2b12a224a4a6a88f128b9241626d802b003205747cb478f90a21e3c4ab88c30b1615e434b83fd22262804246848f0ade2694482456f8c5a0fec1fe856e920b0ff4015801902ba3ea402088510ec6444c217848d1c2618b42c383f907f6151448486eb120a14c444188d32a9617f48e284891056458c8b3915926563d74414908a9213254c0a78916920b1d8c0a883fb03321bac4a68909127e254424d93030c524d623c7c8c30b1615e434b83fd22262804246848f0c5a21441fd89c712b61ec452c81990f1d230e24788510cf6256c1fe83fb0c5a271c3d88a590332255c27284d9005600643c7815d14b51e3e4ad815107f626945198a4d0946535424e8993120a03841ef821112721e3c186448f8366287c2a88a0102a2162c2bc869710a2141c1fd83fd1446284c3b1867b0dd6286c25b8a0f1b4a22044d18a0713ca0f743558383091e230a50dc15110a20fec1fe91131c2612345038bf71102286c50789e5146221ec9814a1f8c5a0fec1fe8d1a92af18b41fd83fd12ae346c4ab8851143e255c2c585790d2e0fe41fd83fd23e243f453084b71a66281c4408a0e9a6715444ab4a618aa2284a4abc62d07f60ff44ab856f8ade26fa4abc58b0af21a5c428802b07f200641fe895721fa19ec4ad815d1272053c7c6495787f2162c2bc869712ae0fec8f8862d10a200ac00c8545134a34cc25b895302ba298448b4d3387f2162c01585790b0e160400c895102ba24a4530c14f1f2526961fd83fd09d6) (ReplayFast.packedGroup 6 0x1cee8c892628e33083c92f47178be6531a389c76728cd1bf69e493b88dab0e54a10467d8cca1f5a33cc38325e519de10992e48ca30dec403463f8a9a11ca317c5510ec118762a8896a8b8b05446e2458f8dd21bac37694ae8b17156c2ac8a408b0f211c9954581937242344e2457981ae0acc164456f8ff22232283c03d267913be1099296897716342bd85890b06243224cc27304f23f0a247d54d079510a63b892b686172d5c0dec27304f23ef2086cfe11fda0c2c7a840fd818e0f2a06bc1bd01fa15ec012858901ae10a4247854f043e03c430f86fd0e9e15442b1854508e61264090810d017212ec4ef89630c02279a25dc4bb12aa29746888a4e89771db425d89591a1e295a25dc601127634444bb449982362fd424440218432008224ac21929ad123e0de80d708520b4a22bc54508e510a62c6857b0b12160c00b82c70c7615442a785450852115c8a28e9b12ce23e44a289f71392280c05d8d1088af1de49cc844e8853007c00b8088883b08ac11683fd9a72505c70e410d845608b4a9140d7837a03f450280d7058e03c437e874f07fa285c4e68029003e009400b93090852141425289ed211a147c50e8673124228245b68a0c81af06f408692dd01ae27b447e801f045608bc00b841d136e25ac03f8fd30976154c3b0441d91fa03f450289ed094e10a206bc8fd01fa28144f684a71292035c20e8429845615ec2c4822f0c423c244b5441d81fa28144f684a7003e005c4db896b00fe02ec715410d91fa06f4116822f0852043450b863b058a07ec20e410d929206f407e8a05095203944b580bb021a2732214c8fd01fa28142bd8017043a15242a98a11144228248b2841d142e187431584a9085214943b2822b045e4b744b586010ca2221477688b509be22ccaa5444d8722494a214c553043a107430e8a17141228843d58a1d0cf603f450284a9224e18044b5441d941200a400f8025002e39d4a2789cd0ce6248450e8743141a0864a8d40fd81fa191437e43fd83c233fa0dec1bd130d0fbe98982c8837b153c2a88991127a0f44013895d13021d9c4c78199139e23d41fe858d005208ac117898b099e4f341f79295104a207c15482ab0f8622cc7e881bd09ba274a1fec981042e243a1f7c9810ece34444c7802707de25fa1fdc2a51ecd0fe610a807b0311009e0d7802687df084c1bb881d102220943e1819701fe153c4c886ed2536354494b922905524efc04d803929bd0dd631f82c4866f1dac087431d892e1b8c35a839a86331c6439d8716861b106c427887309321d149f1424585ee0f020dfc0410b460c620ddc2bb0595063e36786d50ebd062e8ad840282c31d643a786dc828f1ac42e5410b9f1e23940dd87c4811b012c04640e38ece38cc1f4402b8b8a0dd2013c231045e1c141e04021a4fe535a00cc4ef003215bc4b440198c5e009c292867d21f218bc015802700420fe42c083fd092a265c3bb89f30032214413a827b037e27c407186d90732099c7db8fbf09b23f12071d0f9061a0fec7f48feb091a3fb200cc02b132e0064010808f0af2063c32490f9061a009c0718e6b0b1e3e9416182bb0d6a557433b83c725a1038e01589970cfa0064010808f0c5e063c18680270a0e0fe41fe86d90732391407189a1028e062a070c5a30809022e7f890db054e41d2015c0270a0e00ac292908d24120c72015c0210032042c122808b003200ac183816101c2123c48e844d13e5091600c810b004210a4122410b804e141c0108019063a1a2404540e1804e141c010801901c20c743448d290115038620e818f061a009c28383fb07de33e429289f5066e247447d89f302d612a410a89f113de151424e855113f20384085894687df1074122c3fb29aa0c1c013802b003233e429289f5123a27c44f9816107de054c12289f8883b0c1c0c78649005615e42c3801907f612940b0858b29aa248c5138a0702a6153c22b8a330c3e1074a2a458b885a00841fc801901163a6a226c1530899115e0c7830d004e162c2bc86d90d3e1ccc3268f82889b0c3401383f907fa3e747be86d912690fbe2a289ee85b72fe472242b99ee20b6a0c7c3ef031e009c292844c831f0fbc22b818f092a0ae2214c08f091d0ae61868027134223ec96282c713e22614075863104920ae43fa8809260e33e44fa43ef87de27fc22b8903031e26bc214830d004e141c498816901c6085c0c88cf9037e1ebc5228a2f10e64f921f7c45707de240a22bc0ff24123d1c07f8021031e00640468457091e2682251c6270cf1115e00c802101fe0234214818f0b02099c25184570a0e006401080ff011a0c7401386d901c6141c00c802101fe0234186802700560fe41fe821919f224744fa89f3186e06443568e450f5e05744398549139627e2251c019004203fc046848e885301d47a384a30042063c2c082670e2627fc48e89a1058e01e44c28249085209ec87c8fb88853063c4d089ff058e261412492c513e21e3c2cc84288f1f0fe41fd904d091a413a214c249061a009c36185bd0bb6227c90c91630fea4fac214471380ea123a251c8511102247224bc7750db9091625b8a5a831f009c24b80190732038c1fe8da5061a141c01084ef011e0c7436c867d042e063c52289ff02d60204a7e418f8032008404783f9031e3a6c4cb418f81c60fe40c792c5058e091474d8217061a)) (q (ReplayFast.packedGroup 6 0x640164373803216420e1d42925220c620adc0d705660b240ad80270b1a15ec2c4858303860dfc48641c3804e070c06b82b30596258c30e893b04260f9c40e87f324324b144b7415b8386009c00f822d002e25841b9895f02b60884485838b07de23cc044857886e7009c116823112c20b744ba80d7056612ec33e897b06e60b222bcc07b1ccd0dce01383970a22187449d8963041e546c4b941c38cfe162c0e180d70492009c118822d097615e44b0837312c619f4142836512f6059ca7580750da91a662b295768cff162c06b8249004e25844bc867d0baa25ea33ec231045a0e644b2466f88761082318c3f1084200f4924462f84de3d222c5c0d70492009c00f822b045a005c4b0815b04420fbc0448e6a87df18741e541c381ae092401389610b16056c013895f045a08c42c6801f045615ec012801712ca242c1f7808911e603549ef807b0aa61a640e1458b81ae0acc1b982c907df08ac116811b1cd50dce013822d0462035c124896105ba25d4485816b05660e6416582c912c625ec14282750da90a162829312849b04a432e8c3c8443035c1598231045a160c117891e804f035c159802707de0b2a0adc28512460e92013c15b01ae0acc11082cb05921874142824d0c62009c1e880298ee2031c936402781ae0acc16482cb002e007c04792c50892046c30e8285005200942c483a7078a009c2c583730c5e17f42398489124118c6116822f0456163ea8194631c9d0a1600c80d705660b2c2c6857b07360e941e583d50d6a2b3c373424d81ae0acc16482cb0c3a009400b824d01ba0a141e8841d818e10a2142c0d705660b24126811b0c3a009400b80dd045608b41e28027050a548c15380b90c3a120c115844f1caa25144fb89c91a22280a142c0d705660b2430e8025002e2012126c0d705060acc11082c90c3a14140ad801f045608b400b8285054e0a943178d39083a023c2168851049a0f140138372850b088419980d705060acc16482cb0c3a056c115822d045e163c8978f0b2a46194ca758e310c5e18c41e28761090208b4118822f07821d4c1b683a30d8608ac19983071ad6035c142899d04923ecc7db8fc527861bf49ea463187a210a44de4285842e0ccc6b5836f0a0a16341188029045a08bc1e28027078213443a986e906da0e8c36182850b022fe494b8a3c8c5f24544838919078a009c1098937252a24b22c7c0d705060acc164861d0a0a007c115801700ea023c2168853049a0f140138373120e24dc496891904263444154929486e7035c15982c905964b1403a861d06de14141ef8231045a18bc36183a306e6059c0b5836d1452292c4eb8a410d4618c43b3866f13b10dce06b83df06e6160435489e713b625044e8858f0ec606641078a3a8c5f005c00f808f00ea0dbc28282850b020d244f14581842e53f21b9ca4b2876275a142c16902d6291c1cc89aa849b270c48a89b502d61b542c0422182b6035c118801f04560884116822f002e39ac044811b022e023c08f8917085a112448e8373060e18bc7ec8fc71f6a3b847f38285050609341f885990842523c4158fef0fa219f432e89dc8c5f005c00f822d045639ac04780d70c5e0a0c33f834911a119fe06b82b3046208b42c1822f12ca0d94a4b81ff0ea60f044e28397122918be115822d045e24e21b9c22d045639ac00b801f0112023c224842d023608c41b989650c5e3334499838d122118be48b80d70b1a08c41158221045a08bc7ec8fc71f6a3b8449a8fe7050a09348ec83f10b322774210865d23b90dce116822b1cd6005c00f808f0892022408d891702b6163401492b523f60dcc4898995134e0e2c0a98f4886e7035c118822b045a08bc1248fb51f623ecc7db8fb91f7e0dcc14282830b3216f4a47415b81ae16341188029003e08ac2bd822d045e005c16e862f073639ac0ad80890236023c48b84490a461a7495a88630492244c4ca89b1134e333433f89dc90c715ec2c6869d045608b47da93c3199a24920adc017003e08b41158e6b0112046c48b808f0c5e08c416e80d705661634014822f0596187448d815b11a23d247f88fd91f6a24d412491d91b622772317c22d01ae0acc00f822b002e24f43178e6b10c6022249ec22d003e08ac00b893d1cd6147c047493d845a08c416e8521074524e61398fb0926b08ac1178b4a8c5f08b411882dd01ae0acc19a862f0595247e1b2949703fe1d4c1e0462faad60e8a30ec5510c3a248c317811b123d24c616e83a2923f154c00b801f011e1634115857b045e1a5c48f8a1d139a28843398a090a2e1d8c10b867b14a22774a8d86eb0746152443c8cdc92533bbc1378efe924f000410549238c5e007c00b8349011d247600082731b01246e35985230fc5245e13c822d045e2424487c2a51ea524261378ef48407080c3af490585ba5382317c61d0aa608ac116822f03c23c2c317952292071d9c98b49018b3e246a47fc0012a9d23f6072926891f70afc38b4245834e091247cc399175d23d61a0924091e319b467248ef827e344a178c16f05e123b62908cf491cb121c9f048c58d5e536a461c1511ae522d60a88de2913305446a1488182a23762429c1511b2521460a88d60900f054470447f982a237e23fac1511c051f160a88e0c8f5705446f6478f82a2381207cc0190566035c07c474587ba4ff20f3c50f03cd) (q (ReplayFast.packedGroup 6 0xdcc4e1866b292d08e612c882a846f08dc11c82ab152e09b477e8ef91dee2a5477d4a979c4a38ac7148e1f0316389a54ac48d13192a062468d451bfe12c2530cee11fd23fac7f389011fe5297e15590ba94bb3fb478d82ab21a1296e2b98dac943b0c94382429d853a0f8c50b83b914390efe1f181770d7e082c1df875e853b0f8c14e829b0bee286a52cc27d1cbd295ea7f8a57055232ea52bcee1054e3c0a4cfd0db133e3fc252ace6b05b247fc1314a51a6fe293e1929496949b0c941988368949709740164a498c1e185406f8a02948f1c8c2f58624948b30dc2c04a4396062b945508d1115f90ade5fd82b7190129069b592cc947f270c1b44a3d87a252fc1ea4a3b81624f9a51cc5451c7124d6272893494530f5451483d0946f086c0e580cf276e263a4edc9db145e0d541e0490d809a243251ac2ef07a128ce1e080fc946302a4a0e932e828b0c7c199814492bf18044af4a2f87c21d7c4ebd15713ad17ee3a985fa906f20dc14d4a2da5ce26ac9a19224945723cc36e4a29863e0f02513cc99262e3152134d22d0dbe1ad41344a178bee285a2fdc5fb13851c1638294089447197476f452380461b64291854d09961872490c04527e6248227cc4f90895288605280dc85eb032c069802d07a2069c17a49b5803626d250fc9ab28c2285c50ec20b14370d6c3af4a1787760a72509c66923f528461e083d08e0f15343834a0f8ae6525a506d13104c1282e3a983b706d928263928730940f183c3b88a058c2a1c8c501c9c30ebd28063a983b706d127fe1e682f9278927e61cc89110dbd27de037826681fb03f41e849f5819e263a4f9c36b06da0c7c1d249bd878626f24f8c1610aca24441cd49ef8d6a0e641e349ed8ede55724cad139047e00444ca49e78c760acc06b83e50eea23cc3af49e5a3fe099a4f1c75f23fe270c13349df86b21d7a0b8d09902e10bd617a83c08d071d4c34189db8bd6275e37f837293a34a8435d8372939f16ac3d349cd85f60f0438284c89397136c2728f3e939319a43eb49c79da23b6426c8ed48e631cc43af49c58772072c1e849c38d7a1ae41b949c18ede0acc06b86d1035a00622fac5f50ebd26fe28b9476937b15d49d649bb84164a840bc49b98da21b5c3af49b78bde0dca4dac02302f126c63af83c10cd61b024d7c4f90ebd26b615980d707ca0a840ba88368c9f4bb40e8864e93570ee405891ba93530f148f646db8da61b6c3af49a7818e522237ac6250dea0dca4d2c7751222268e47986de934302ec5af483f8c161cb431240d5a0da41c4839902b20de419483585bf07e6019c246865f044a166441f40a7814e03524cec4e50cba34ea4ccc6b50dbd265e2d6917e932b15cc1334993868e4f42497c5c9125d26064c0861e9323091c000820b07de3dba4c7c267033e0fbc105498d8b3e224c45d498b8ea61d2c36f498989f20d8c0bc4009896221548b1916700121f424c3d1fd1dd52616246933b1097212c2584983952a2a4c33d8a9684a716a4129498191e612ea4bfd54f06e51b9e13285c90dce3a620c5c18b2681036605280d892fb1f8c37185a911e525ee0cf820a92f3047408a820a8c1316bc304497787aa50941a24975827605e243ec87d269a2c9a2b6c3b5036113162b685dd098a14a42394867a37e219c9d149738cd60c024b8c97112e63cd4152908292e70a9c1558f068a8317d423942038a82080a233c1a908ce02da184c973062a0c247b949739efa0c3c84a49719dca402c1548fca92df06ac0d3802c92d702cc2384969aa9243ca4b3c16f0289258e076812092c3086c97a449580f608541c892870929257e0cc876512bb4b6c932920692b703e416249598576055a38ac1430ce237a2217c42f00cb168c01e865d07e604a4272918512720c4c445882b1062083c8b581b50ff622c49e882eb0d0a05a437687630e2a0fb4459873d00ca1f224abc5a32479255618993d09117139444591d501c107168b881c50415254e4a88bc486370c6c9264951a816329a031c5a91a5e018c33086631082187a4a7c76328c9184e109953f0ced15ae116871b0e4e184c8ff837288bb1ddc2909556884f00ec01c8f48801315b42b5845d0012109a4a6c64d23691e663cc832e8107041404149398b4624e24a5c33107a9251e32d934e8d3b15fc34e483d89ae10dc41e494583be4d424a1c01104c90b3619382cc92730c4c82a483d89da24e441e8c0692830e2c1c28ae4927f0044133493d9c7e11ca49cc4ed10c924de2cc8041080d24d68c280411b8524ce2d1923928790e3e16282c887130e2463e8ae7071e303a496c5850aee188248ec7350c450b6616c891c924b0cd460b48418caa2102491c6110c2e0dca490c04525792446349868b06e505c6488817109f9247e28291e88dc31acc370491b8a22516248ccd370cad245e07d802c922b09749f449138332481ca139428922313ec86a86b7060120fe41f8426921b029ca5e490b8eb21d3c36f44c382a60e1c285816b28860f9a00cc019098515a600c8568835300640d4419f8032067a483c0192a5123ce00c953a90c70064942480580322a0234dc01929d919fe00c93b08c3b00649de40ed803203b22c8c0192601163600c91888b1700648f5458980324b022c1c01923f115e600c921e897700648d840df8032037a1f7c0190d3505d600c8174805b) (ReplayFast.packedGroup 6 0x192416387790cae1d7431a8117000e08e408f84bd298602c410594a9074e055c244934b0ce635841d183a5068e0d4c18380c70536196425988550ff60b9c7f1826f207112f6699901c847310b4a0240078ef2195c003823923a225c416394c30973500c206c449262508e600382c70ef2195c9a586370c6a1d6420693211b9e288c11c440d800e0b1c3bc8657269618d43248cff0a56103436184b91dca3ee47fb85bf1bbd12e6155826f1df1103616387790cae001c4b8815709122d2431a8cff0c9203fc33984b310aa1fec8b3840d09720e946b98f168973045c3bc86570eba047c16394c30162082c31a9405289e26d41a394a9074e02540ab8489000e0c1c14d82ef078619642ab82e70a52557c851440d8912031c6e340078ef2195c31a82c70c9203fc98980070d864234a02840d23a22fd467f8f090b2616f42ed88a309651036361934b1bb612e2003d31316960b1c3bc8657269618d43ac800723a2012c2248cbd280a15441ea952114ae23a4468400796960b1c3bc86570c6e18d43ac86491446001c61393950b2615dc14d9411184e4c844ce80ff081a293c25984bd164d10365278ace8537047c32b8635058e055ca6194a9280a1224011944f23f61ec41e18556800f0b1c3bc86570eb218d45a58a232696192407f852b000e3c2478284b310aa215c4168421279629744c383a4800f0b1c3bc86570eb21d7431a8a2326264d2c08b811f0c6e192407f81572986501424480b1289e082ca2889b5292e0e949968d6b060e0a6c00389011dd1001e6a384b3000e215c2068f248537055c24482ab12020a6a511ccff046634a24c3c5bd07e60cd418f8a61054e4d3c5118ef0897337641f9852b1e0a16f42ed889f114a458c4198421279647142008edb1dba0104432934f1d9a13ac25c8659130d377e2ed92c70841376e67f8dd9a642373ea08890a94c3298476e4a4f949e309a52ec2c70ef2195c31b87550eb229740ab8a5711a2056ca4b8dcf13fe4fd42bc4dcf86520bcc2da857896970b1c3bc86570c6a4b140638c2719fe4c4c2a785530a8e32f48438dc7211a2d2c6328c1316d232843098ca49b8f309c9a583a50ce6297415589089b8b009c00c4dc38eb23704025802700321b74047839b17ea01ac2bb94069b831b7c60286e494c309bc7794a5d891219cc5308a5c99ff10b4a028cfe9b7f113c68d8dbf047a463c2b98a510702098ca994dbf84f609f47f94dbb8702098c13a903e849b4e140138db312f2072c6ce83d507a20c1c19a83a7049936de7278cdd1cb100261f98e7d19ca178c004424d87e616542de827b22c23d4480f824d1fc136ce0ff8a29019236c60678c989b5b0d5c1d142f5a31e15cc027823d14a24fb413182f494230c945084da984fa3fb26cec1cb076a0f426ccc2751f7110e621c8d99054e395c22290069b3339ec2229080887310e42198bae9b2f164c2cb9029066a4e849e34d939cb22a0472d4d8daa4e39626c4cff304f63a5a6c2c27d14ad360e1938a109aef09ec7704d73855635cc7f44d7584de54c2601d1871805353e4b783d085370fcc8078f511fc2407c2ca85bd0bc6027401c865d0252093401583a71f7a0a6c1ab8d4e9ae70aac5408fea9ae305248bb4d6f949a250a6b6cc2728220fcc78f90bb209241dc01e842100ce0c9419e882b0e7a426c0948f829acf03fc24486731ac650448624d63a822358686890cd109641226afc3f3152e3c0c78a85950b7a09d445d939f1dea20ac12a8943269e0c9432e8f0c8c7f4dcc6aa894b002615d431f846e928708fc89c8573128508e611c81571abe3574a088f169abf0aa4817941104e641b211ccc27091219cc11c83311e2d08e69ca857324ee164c6139321060e5044192833d2162431c81f90bf21223de41f8803d0842178c04e8238933b35741f99411064a0cf47818f211e2a3c3476782270bca26726aecc2706de293e52788d09ab70c9438283d09a9707fc51449938ae615fc34b4007800e212c6a6490181fe24047718ee7000e352a480c0ff12022a047fc4901807a4714480882b0ff619cc53083a5066a0ccc18f83a3060e405c7a789931fbd356613d8ebe9a6708cc784827904de2974699905c9aaf09ec7154d538a7a11ca6a6cef71df6352e24688929a8f0aac1198f0904f209bc52e8efd1a6749dc03682610afa0d5c51d820a9a5334cc68d842d27ee4e54024857324ee34a26a1d10d086243d2699cd331d3635068e88d410866111472b4d41969210e472d4d339a66343e8e88d0e9a671bf49ca857324ee01242168d29a82223a468ec8d11881346ea188433088a3ab2689c2330556344c22284331c4d344e5a484391c55343e67f842d28060a7c2ba841699ff3c24219897099f3544c1d24cf581fe396c72b8e5910963242449c8932389339673e848d1cf5337624684b11bfe4caa603cebf1d5a3a8c6038eb699770e5c1c88b6485eb534c17a42ed800a0bb264cc3ef0745324608d8e4c9903046c732484ba68212344254c55872e0e446374c178bce305a611c3d507a20c7c3824c17814212349bc9340980f123444993ca9807500c1f789f297f3046c7404bf79a2a149a5d7ce7f054e396a5b6ce57054e39ea5a8c24918652d2e24482709693401c1558f30964f42ec78a82a920d52b3e8388f1b0552434254bce771d2e0aa47114a9587c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ec745403187a20f54004c2ef0781001e16387790cae18dc003811b0012346c0188ead04f6402c8e8823d231e113c2d8805a8063001c08d80091a361de432b82c7271218d496286490062474411e918f0b62020c01b937f0eb2242c6df403781fe3afc01b80b081074e245fc827d26fe41da018c0070236002468d87790cae0b1c9c48635258a192407f80a10062020c07e827b203a337480a40fd9d7e02c666e8eb68143001c08d80091a361de432b82c7023a045431b8635258a192407f8027014209ec80e84bd2001028668d80ff1cc2301c05591972776034c068826f01fa39cc0d7899081073f5413d8bf880b71d6402d4009858e1de432b80070236002411e80c704564e243aa875903c228440ff82f4806f031c01b405ba6fe29444858dba806f02ac8cb93bb01a6356a004c7790cae0b1c0039389023a045408d86370eba4b1432480ff087200245b68083045a091c2e3951d068e05cc008805b003644c40ca827b200e3f2c1138a3701fa0e9c1da81af1fba4eec80283f5014200dc058834d0ff60bb41da8fdd074e047408a87fb0ef60b9c0948307038a3d32058c6590cba15e42d7900c806f401405083f50bca089c80385951fee00dc4c69339105620bc8af91670ef647041498d2b0262181490c856f240d020e3bc8657058e001c9c4800902362db46cc82a70a510026003811b0ef2195c16393890872047408a86370c6a1d743aa8759258a192407f8083045a171ca8e81730036007489885950b7a002413d80b1006228dc07e83b5035e525c11c89851f9a3f7c126834d90aa12ca126c5bd07e6458c9a793250cb2197c27584d1202108e613d85bd07e63f3c7f0823904f645842de8595113e229c2ed86050d861c2412640b181fe1924003811b0ef2195c163938908724b1431b81150c6a020ca8e85c702e6006c3ae811d226216542de8009003a0d3431f91972776034c058463f930a09ec7fc84bdaaa64ce225cc85709650d3613d85bd0b2a08b41f9875d1ff63f3c6d48a37006e0d4407e84031fc21c144158239a2c64d3c99286590cbe13ac2689018801308b43ae80ff175e28dc07e81af277636dc1118008846f120c9f640b1835e03f2041d389087203fc2ca85bd016200c4041827504f63ef44c28fba810703fc5d7808319ea0894004c2a7001102c69c48439016209d407f827b0b2a3ef47db8fb1130a22ec2f28fbb1cd620bc05591972776470406986050e12308a058d389010609bc9ed8cf4810732441538c80806311e48cb402b80a25062003c7790cae18d43ac82c70c92001ca75802b016200c475682750ffe415a018cd1b046e38c43ae80ff097a00c477f82751c5d00c68e88239006216642cb939f220500c6018806123a209d413e905d20a640cc82480830806089c04d9147106a18c46b88f628473474475f82391d4502c6003802b1c6253ac3bc86570eba1d5416395230b8e547400d93b729860d3407e83c106a209f46c4402b800e1de432b8635258a0b1c32480b123a200ac4b894c3003654743c382ab1b32395a015c649058e4b143bc86570c6a001c05891d11c6253ac3ae87550056171ca8e801b276e530c1a680fd07820d446c2402b8c920b1c96287790cae18d400380b123a200ac07f84b902ae3c2a25cc4b90c7e22144258ee704f638a2442cd571dd118fe76d827b1c3d12e61558d93256226146c640b1a9d61d640588237097218fc3ffcd6f0b8d18fe31f87879df209d4713463f855239ec294c275205d12e6015844f016238c43ae84b9097b547410f9130897308dc07f84b90b2a14a48a38787097a212c3ff85e5110a09d470d8e250c7e010420187092715221613a8e288fff09d471044bd81fe3bdc70f8ef3006e100c2f28d4d097a20ba3c3ce2b04ea3bf2294d4eb0eb20dac7b08d5e897b470430287090c7d12e6a7582a90b2a16f425c8331074a1b0c2ed88a51066108473c8275205912e63ac836b1ec22a5c13a902a896309d481840b1816225c411bd4612a8102c671894eb0eba1d5407f80b1069a3c2c13e85c72a3a295c1a893b7146502c6227802b02ae530c244801b193e5474958848d046e3632015ce9b1a263502003c7790cae0b1c9a5800701624744015905704de402a015c2c70ef2195c31a80070162343c8e8934b0c6e4b1432484b11e1200ac49487591b82012c8e8811f0eba03fc25c84bd018e0cd436e84492806023c9dd91b9034a308a25ec7591b82045c08f8755073612f41e689ff278a0d4ca0344bd8eb2045c08f8dc30892371436e402b800e02c48e882c70ef2195c9a58929058e1de432b934b000e02c48e884b107e61d546ba8fc31faa0894033809b097a0e9418380c7066a0ccc18f8d9720523d5c7f1865d007204a43c3802b0ffe0a1c1e744bda3a209cc52b44b989720a94819884b210912e67e1884b202912c616387790cae530c25c80b1800e192407f80b11e6a4434872843b0473166414d40b1800e0b1c3bc8657269618dc31a87590c9202c499093950b2608e42588d6d06de1b7c6ae44b18866350a11cd321269603fc0ab82391ace358c1b7890a816302c478480070866221429582c70ef2195c9a5864901fe24a414dd553084102c62958007022e047c3bc86570c6a1d74163864901fe055c11c84bd0b7a02c436185db114a20cc42d84b1091a43b480a40b181fe) (ReplayFast.packedGroup 6 0x319c5728c7118d631a410781990516294a44ac89507222c0a46cc6050b324d942ed48d387aa0f340d191e31a5d20fe16380070c2e18441179343142e23cc420428980c6268a051c133000e185c41f8bf5004a0b1c00386c30c921c1ca0192e711a600043a38d3101460a242df843b1bbd234e0128133000e186441f811f022e1c1c53f86530db614842a883d507a20e641de8e68914b2be46338c35114705a42c0483f800e009409985898c2e184430c8589066a35f403145898eea009c515434d8b5235f42c44133907e001c89f8007107e00943ba82c702664c4c1a688a30dbe262c35a8a54914702e42d486cf148e028c420434d804a4c4c369883f069a1dd4003865303c21c3a41fc007107e16ac01287750266194c523955d058e29540128007107e16ac52381330ca6466436d845124e520fe10f883f0266001c1a68e99058e466444f8e6a907f009498986d3000e04cc329834d1d321d843ba82c7233253ac7188121113e1b6c305883f07360ccc02c80ed028a1484478483f93f2282c1e64707a11a009235dca47031d162652389b8826700948468132857302cc3a8802c8267045c08f8007069a3a64012877500ea1d84a018a7f0a5204cc3a98757148e17ac2d486df0dba0dbc282819b0416059c35d858906a627e415c8af70b02319215cc2b91596160460746bb94fe148473441a59e4e0a9483e419b877a0f440d291cc8267001c0128775058e500c97385290ca655740cd884100021d1c0518289087604ca144cdbd054a36420cdc02503361b4c989419b804a066c367931283370d3400380250eea0b1ca0192e71122194caae811f022e29fc3ad86b31cd223bc9e38345008e066a110c14501d9009601280070bfa1aec14486190c220884989821f0aa2151424084870a0a0484718923114521ba42278e9b0d3622546378ae518d6319c5af87630cf6083c0cc8a528d3731c46648b03197252b45ba42b78e0e0f42110c0070c2e184430c83e30442270c18c82b7147e21042b2c3b7239e15341e84221845a08c4110836507a2034ca7542b786e60c6415b8a3e86331a6ca7542b7a46e0be41e642898d760f8c01280070bfa4c4c10f82c70ef21ce428287611d32224444f85650b56273c52386250af220fc89f914d0bda1a8c35f91a71c620054a2f8e6b06de276c95882890632228c3b182b725b6289a15bc8d911a6231c3f9947717f60adc1418c529147315c6438bfd0506540c67243198ece276440f88b325b60c644818c630cf63182144ccef18be2c446748c7f19b6338c10b82888acb009422780250d760f8c10f82c7000e1ce474c889f0aca215244fc26500221adc898489598b64a5a42ace9907c639ac1328011003601c435b92e7276e00261ea83d11402002235dc025000e1aec10f82c7090e46647188a0d2a211eb6aa786968d77001c35d8e99004a0e8c16382631cd51c3e1e8913d0aad1aee00387230ee200941d182c714a91ade9f68e308c7f3d6c27cc2751c7510e64b4844311ee10cc871413396a22ffa012c0070caa0b1c099931d24ee15cc8ff8a4708f600921c6cccd09f20e141c68af2840f45a49994025858e04cc93b8573000e4c7432a91ff148e08b403682610afe045c08d811f0ca600943ff8015010e53843d68da48267001c103847b02b6081c00386530caa185c30886190266270c2e58a2f05eb15441e84133840e046c00382c70ca6195408f8117004a4b9c30b86190c9203fc1d188d105ea10b40428087005a1d4431f813b026615441ea83d1068a0bec38743bfa0ea347c7f842f5840e001c30c93130aa20f4429386170caa194c17a89230d6e28ba17ac6bb0b95009600386170c221864009801b0046009432c93431476285c516875f138626ec4da86bb1245081e00382f5010e368c17a8087010a045c08f80070caa194c10383e302b612f43ff83bf0bda02d40598625041616a496288eb073f0f8c29d8a1b07c614ec3af836107820e7c21c47ff87c612f401683ef0ea2082a1dfc20707c60bd40438085022e046c08f80070caa194c16386490046009425e86590bde28ec3d38a1725320efc50f85930aee16a4a2f84d10ce62d5c3ff8805a07a09bc7f347ff885a03fc2ab81df199e554c200475d84e609e47db44f9983e0e5c1c98ac6840f001c10384f9258a103a27cc207023e0bd400381170caa194c962844b11d602cc27c89b50eb913e6a5b853b09f11e1e4848ee089f326bc9134207823e0bd404284f9000e0d343b088d10746021c08b811b0caa194c07f8659005a1d44103475da96e082a3a8c19f034e0f42103ce990ec210b4324863f040e05d409d81330ea2291c2d489dd068a30823a8c9b10ebe0f3436086610689196605b819f03560f4227cc2c7142e13e231fc20b124e37446eb884b1ba518168358f15054a3f9a2b7c16b0b0113e600386550ca60b1c9a18a2d25ce1d7c27c89b485eb001c17a85298b564d4a17ac2f50a5215961d2831f120914a617a8d1529c112f61f186550ca6183c5024439868a1c141e6434d8e72001a17ac2c70746234462082ed97fe30cc6548af700b63192173c805005a21c430e429387c2082a126c445088243d211cc3cd0dba0cd42b241c583b6360c1ea41738ea21d7432b40fdaa1e00de222803681630cc41d240a1864a309a041c74d1129016e1248650806f)) (q (ReplayFast.packedGroup 6 0xbb6282807504d100a60148024817b00943b8815b017a0e941d18221818e12f432b40bd82b602f41cd80c70ee2542c46286570d62160a0e5c553004902f635a93ab118a1c7c347857913d901662be85850d82455a017cea925610096012836f000e072c01780bd07a24c4c3bc8505051601641d185270d7e455c10f8e9b005612047188121254648c451440598a8a1de410f931307a2252c93383d502b60b1c29080590eaa3a6c0158e3129d61c5c514405987c21b6c32b83bd14ca121c24094eb02420164110428b97a62acc5d98b370473233c5e440bd8aa200be05e802f07460f8c1d281cb004a0b1c989821f0ef2149c35f9513113e18dc38740ed9c62048402c896701d902f601783a50746072c01294e10d7e544c163821b07c6227c31b8e991ad100be0e58239051600bc01287750cae087c015855729d623ec611402f851608e40e5802506de47443ba865702e6119456d85050a4215242098411023200540178577099e0784003821b0c6e0b1c44f81b30c9203fca7588fb25623aa45e98ab317662f2c3b380bd28b10a2e11c802524e508e60e58025000e3a6c5e241cb804a056ca0181cb04720e941d1831f0516012c8c38c9918064c2c686892301050a2e0e580252806046c163828b0912055c2a88c230ef21032145c23907460f8c0e58025022e047c0ad86110c2e270c42093130aa20f441de94dd041508e60e580252806047c03a836f058e001c3ba84b90096023c962806b04721414176865702e618a4a6191b9039e0f5461183990a420e7c5dd8b9b171a2ee4124828a873f0e7c5d28580873f0f6455b8ab915822abc55d8a9b0d5a1d9ca4242ed804a54bc25c42398eea045c08f82ed073e195c04192f5047112e63ba81cb004a500c08d82c7097212240ab840d0a9a308a25cc4b90da61dd40e5815b058e194c30b84c307aa0f441cc8a2f2636051a261c551039512e63ba81cb004a500c08d82ed09120e7c2a6840d8cae453c9dd439f8eea0f5419a88bc85db1dd40ad82c725ce184430b8a2b066a234a0e5c025058e072c1ea83d1063e0bb41d193130a4e1afc16e93f926961b9c6b442ed83960f540128399262614841e883e114fe045c08f8e69035e155a0e5c117023e00940e583a307c653840bb829d839e082a0e5d3130a424c4c282807506de001c13440a39d32195a012c2ed053a4234012815b074a0e8c91d831f0396102418c887902b6087c3bc85510cae0f4430e88fb0145072e84682ed053a072c01282ed254642341d183e3074a0c7c14e815b058e0e7c08e8051146236cc510439f87a24a8c1638e3129d60f0410f87790e2e195a0e5d2a307460f8c1d2815b058e086c1cf8115019e072c5188db304150e7e04183e3058e38c4a7593b713e654746b440e38dda038a176c025090200942d587a7148e1954329829d211a4744216836f000e192407f83a507460ccc1f1875f0d7e0d64142913f1c6244bc51481b3256209a405ecd392a06026c05e82b989721e5a14ec40d00490a0e23b8d2c8347085c26140a38e0a52e4265402581460e9422780250eea195c003815b01460e6c1e683d503460f8410d836f00ea504408b808704160fbc225816706a614149fd85230505028e051844e84d32ad45ec816b0505028e0ad802506620cd418f811f022e0214043826907460f8c08d82c701064c4c051848902ae4a8c14e83570572082a173c0b300590a764f985511a95028e1d183e3022e046c08f807502b60b1c14e927706ae15f410588370ea2028c32c802c853b1414041836f000e27cc0b38283956a16045da42698eea0e644cd81730cae16d4173861d136a489c9bb4025889e00941e683d504361954329815b058e046c08b8085010e4bd41cd83530ffe0a74382865908f64b144754025889e1954329815b058e047c08d8117010a021c012908d07461ffc14e847b0cb1009619a86550ca6021c04281170236047ca0882c70ec24b1484683a307c61ffc14e86590bda23ac051839f244d001e00387390049035662a8ae507262c02012c007004a32b490a94eb058e16b411f91f70022035413282610b92293206ac0d5004a001c656921529d61c1c8cc86550ca609a4aad94e084d3001c01291d1242a16b41638707047e0cc48fb8cad29d6004c06a832506ca234407e82ed1c624b9c329822b1246172c3a9855114210356012800723ee0044656921529d6004c2d6823f06620c949cf87071c620b1c9738655002a4744115943f1346262c13481ef0bba161430885ed0782517c74d84d11ec203545ff828318b11c1e0128007195a4744227469783fe02dc1f745b78c2a183c32a88f313461c6c42041458b521a5a099c5ef280903be2d487ac814706a44b540278d6a182c4fc4025804a04cc16380070c2e184430c80a3028a087c2a8848702420f541e894eb0ca603bc47c8261028e009c4d2458986fe30c20a2c0a3004a04cc00386190ca6162410f85210aa21204243932d07aa01648cc94eb1c62048436d88f1028a009c07645898b12001a145d307101a202c43d87f70c5a486464140a3800e04cc30b86110c3200943ba86c30bfa1924051883f0e0e551c479897d13463704282867511a626942db8637043e14842a8854505b2063c08d811707a21ba41de81470416461c0b3802f0516310444ac2790df90a2e46c889516be) (ReplayFast.packedGroup 6 0xe4455e4701961a0e4463d45138e02144a3bfc77f19392316978860c84d309a45cd837f156122f651a8344915700ec01f8ed083cf2e942c08b9b177e2edc0f38bba913f2af45f5850b17cd222e3a9874b0db922265ef8ab50a222f623ccc7630f3113be2778c2906fe2baa11bc15b011208dc1b942fb8ede0bea1e3c3c726b921ee2bb861e90d719fc2504863995217546534855841e053ca72483f8baa2e0241bccd90baa335a406cc7519b22c1c669880b8ed61e623ffc01524051fde45b91411a551fa61028d0d0ec1186e03889888ad7186c2b547a78b2a25323ccc39512351b0610786c0870b1d341c24797800e269a3c0c04111151b363b586cc837f13940df476182b6248a3a8c53508ea15d423880230e6f15dc2674717864a0ecc2bb8575299a0a82014c24700511c1e00382c88dcf179444446c182d61e0235dc51729591ade1fa87e88b23521c2c8468f8af2172a32ccc7d18fe19ec63a445788ae122230ed0b51efa139486945c79aa61222291c8ab0a4516de1c88ac88b13053c33d945a8b070da4a4383ee8acb0e4c1c88b148a9b521c431452395ce0de456944ef87220de456a44d18eea1b7a265c58915e9123e3b389ea83274aa40c9447390e204e2236c5790ebd10764e8875e80a7014c17d43e984c6296c1304385845a1d4c4e188e685f723cc515871b0ebd0bb6059846c858f44c4132429f876e0c7c9da428987aa25841e6428587aa0f349e3835325e909a61c88379155d092610d8117010a021c4bd423780da051a0b9c21b01a60482051c76b07d101660288236805f210430585a90e361892012c6350c6e27c2003c02f000e153c93040078146001c02c802f058e009411e823f128653ac2d6808313e60bb2012c0a3005e00940ad82c705b239ac0b98249097a1342124c2c7004a00bc051817309de39aa0b9ce6b04c2098c17d801b003a15f42bf81f704360a7c1808133891e0f52051c0a30a9e00bc93080a380ea001c02c805b004a056c16381330ee20bb425e865701462fb2099c02f022e047c03a800700b2016c16383d5079a4bd417680a382ee0a141344059804a00bc0518775058e001c84681331cd6091c96280590d6a1b7c1248e9b0b5e4dd40b9424997662e3c5cb8ab3178e0e1410b921923420f9a02cc0a302b60b1c02c4133a11a009401780a305b21dd408d940308e60a2435a86df049204cc32b914f083a1222124c0250eea1ad437285050dbe001c0ad82c70996195c31b8248899712f4448860b0b523a641b944738eea370404181330a510a2608d80a305b21dd400382890266020c32b914f09121b7c20ec63508e61cdc2a683d482671dd40ad82c7026616dc30b861111a6268a144d539044331045e2417384ca54742bf891880b339ac16c877514aa171c131898b25461c6c02c8e9881471dd49cf823f1216474a02cc7750cae10a43088617051100be051817300b208840178025262615441e8944d0a4d028e0b9805904420f8c0178025058e028c10f94e11a2a5134265889f1b4a14dc8e740a382e60164110802f004a0b1c98987790a4e34549a580a324ed05ce20e817300b200940ad85230632102491b85790ef24e62291c173058e009420e91d11cd6016411084ef87c62154268d2a309970b1c10f877923fe227a110c15b0ee2088220ec173089d072e01d879882e700bc02c83e3023e045c0ad8087010a05cc20e84c3041605bc163802503961de42a8815d07a20bbc1a284cb2696237a265c4cb01060d9a265c6530caa184430b8a950973270c2e541cb995a4e541928083141d05ce08f802f000e4c4ca27850500ea09a402dc05b17820e4455f405b87260e5c558405980b24c4c25c802500b64744163877909024a8c52a405ba3a2047c65e8c05009611240478551090203b48a28173068a15dc47791b880b300bc012805903960b1c00388d101fa2ecc5c78bd1173a016c55942fb9cd60b641308a0d00221ada0e5c44f00b3016403a93130a0a00bc012800711a231045d98b9d11462aca02cc1170236047c017815b058e021404392c5097210742618779289e15442a283d107c201641058e6912ea26d414f84730782538c17d84890ea6072c49144c3833e353a25cc02f000e0b1c176440d9fe209ec74a42ed97222ed45ef8b9f00b62ad2124c07524ee34545da8ab5072209a2076c0472af500be3ba8025000e056c05e86570bfa0bb4989821f211a1484282802f07c6557435a860b004e1ba44c588f104a6159433a939f068215442a28481090e03b403a8249081a2eec5588bb9166a2ef4107814f096e21aa206c391158213bc54d424998820a2a017d3130a42423410f815b0eea02f432b82ed058e09249cf868b0d9e00bc2a8892307a20f8442083bd141a172a124c775000e056c16386df0d461ac4357892324e610349628e9b171e2e745e38ab31ec205a4124834f150a4862206c15b0d5e1ac4491875b058e045c53f81331cd2073c47783d10e0a155a017c2d9005d0e7e74d8f6085db241c35883c683974c6c2e540bd8c6a18dc488890a805f1a4c35d4029800247fa012c0bd00520e9429080250a9e00943b880bd000e00a41cd81cb07961bec1d2955d0c6e0f841b782c7211a087c2a3839f05da474465e84130822046444f80150aee134401742ed85da3a6a1cfcab317662e5c5e581a31791))) (q (q (ReplayFast.packedGroup 6 0x6ec67c4237804a0244003811b022e047c0d282cb25e2042c1d1852702ee1afc105823703b216d4aa3829d0586097c3f0429d9f4e1cc211bc4890a7a08da085c091000e0e8c08f811714fe0dd414e8527021610e406f429d82ee369410582858a72133a085c3a50746024400382cb022e29fca01954706ea47ec0858047064646dc0768c9907860a720d2c0250122069436c86888493122429d8540834b009404880070596047c08b9547034a0e6c35a868908b24fec142855309761d5415f82c304910a1601280910d1211643bb85050a4206941cd8a7f256a001c165811f022e046ca01836f00ea4bc41a9856f050a0afc7ed955c850b0f5414482850a920d5c532838e86a71ddc2a2835288b300940d287390122001c930862286a723dc24441cf8df627b20d2c0250122001c165811f022e046c53f94030732069434487770a421b4c73485fb039e0f441de81af0772239c2ab858509110696199831f07320c1c36180250122001c165811f022e046c53f940306de01d42c5935d0c460dd490085450d12148423d84cf0a0a39a44d5845921561bf41c783530be60694499865b0cba429a2f9c43308763c8c152907a8b17031c3b783c50e4646ec47382c48b0b0b14611879088b3263445243758b0a21ea07cccab19522bdc63287991945037e65b85d51969009601280f9000e0b2406f923a863b18ec0ad86110ec2270c12f85ca81f3009407c923a85cf28e42444237891211643c240f98596009436c844b0b5e1b5c36882b301ae03e42f982bf0376172c4bf40f9804a1b6422585af05a60acc06b811701f20dd416287550c86162c4f89495138224441e640f9804a1b6436886d7089616bc16982b301ae0214123950911fe03e41cd84bb0d3d03e619a802481bf1b64368844b009616bc04480df0d16199c47440df811201b43ff80f902b6162c4dc82c50bee08da012c025074a0b9c292831c804b037c012887907450116022878912b507261778a2f0ea6270c14b94b106e9037e06f82c905ce072425ed2a301062b5a0e4c0df004a0b9c16486530ffe0dc438381c9009616ac04480f900da0b142f782a1078a18920e4c0df097a072490244bd88960b9c28280df004a1c1c32a865307461ffc0ad836f00ea12f444891fb0ade1c3c1c7c38f0fd3408c5ad470f86b20b041ab81d90e1d1c1e32a865307460dc40ad861706da184438389c311be3f6c3f482c106ae0d440ec89288fd30b142e587e88fc3157c48c85568e63162c162438f84de3d72012c0df07321494941877703f60b4c0ad849715b60094445844b0d5e1ac42d588e706e617bc1c7436d8c320b4a1a9cba31772228c55b42e781be0b4a0e4c04703a6072495e42458e0a0914235875524c509261a983ca81bf037c12442458782091417340dfa11a0e8c06f8087010a047c08b800705960acc97880d70e6218341b6820b06ae0b143aa80c7210e15245144731800e0b2c84683a3063e021c042811f022e15442a787e08adf334c583856f18e917ee0638a0886db06a417640df81be092684683a481bf250c08d800706de01d484683a301be0b2c159887901ae09240b3836d095e1124244880b0baa25321b6c505095d037e84683a3063e045c4a18087010a047c08d800706de0b2c15980d70fc20f14063888f089212242da85fb03760b741b6820b06b60fbc2e5829901be1dcc46f436d80ea202c282836d03521a8c3988c7516c231dc5738c791cc63142398c075120215bc2ea8ce08bf70b2c15980d7058a17ec12f80df0e611f8615980d713120f4426182951932082a284c7e1130e14242888aea930f2bcc2858c8c8fc3324c576851719110db60ff836d05761f8493b494d98fa16045874943823e045c003894d05960acc06b8991037617bc15f89a7074a0e6c4c386db12860eec1e649a7800e0f244cec5510c4526464a6800705960acc06b8249010e045c08d908d07460e9434b83c92b0d26367ae826f1fae408c7fd8ff7182e3fe24a6c087023e045c00382cb0566035c4a681bb0bde0afc4c689870db61c8c1dd83d0931b26ac10582b301ae0e8c64c8943052a0f424a6c0070596021c042811f022e42341d183a5063e25344c4c2b301ae0f4426183c104161d541ab82c4930f112c0a385ab13012616003862289770a4c25d497b82aa054c551496b859249541694969800e0b2a1a9d48b06a60ed4105496189aa3ca2455c8ab12c24a2c3e987d90ff61e6c0608f2918723c3a4b0c8ab0475253606389438e5a0d6c1ac820b13560b124a0cfdb058924a600382c907a218ec32b863b02b6195430b86111386237c5178fdb23910a768dd93e883b3076414e49278352150a277c36f03de13ba491c7590bf5246e27b844a901733ac63d8b0d1016337a48cc5690ebd24263b086370b95241e3bb8ce6920b1ad436e461f8e56239a2f8cbd10baa2f3a17fc5a90c161c6c30f429384be051a101c5f108d503169b48585018904fe1018472827704fc09d829305fd240e60f85d90baa3062431d50710c524062ea8b0e91f71dbc36f45f595f230540a68b6a8be317c42fa48f78a824eecaae45b7928216dc60648ef93da0e6a475d55d13c90a8e24e849b25e207ec10282a291d34fe41cd45f38bee17cc4dc48c5918a055a455c0431155237e1f18a0291b30e441bc8adc84135324104875e91a7) (ReplayFast.packedGroup 6 0xe7e4e389cb254e3cba193c61912d50ade1e883270e090a2e1f08a130f6102f61538f68805f00543df40278ef20adc05e84bb077e0a2c01391f3005e1b7c35a839e805f042c0174027877e0adc0ad80bd0a963a64145877907a20f541f080270a45152e3bc815b0c1e185412989a2828f1acca1a40bd856e0efc0ad85510c32185c30883d5017a051c4d244bb8a4a114a15bc28b056e19ca164c3b506c90ade1df828b02b6185c468838d0b160b2415b428b81fa0efc2a5865305161de40038e6b2a3e042c25d85ad1756090400a844f233655542a48e3b194204e426d8e9285170efc30886170ef2056c735828b273e268a145c7790a960efc30c861701fa194c0858009089e12ec30885510bfa001c282815b0516149c34b869b083a298c374848e8a97152c1df42b791a20f8c1c6877902b61864308858b11be19ac17782b68d3347ec667402f8eea1b3c017469793422a0a33fcac1175a2f0a333ca9b06f62cc20b2c76702c917ee72384e51d9117de05d8471953a2d3c54f838316c902be05784708ba3470c201458d86ce0d944e182050bda1a5a2c5c15b0ce62344308853a8b0b081434b454ba42a39aa280ca1d07a9132e2e58a2e85930bcc2bc42bf99a2435a15ecfe91f8e3fb47da8c171fd509a6745827b1fcd088658e8aeb072e32320e2c56515d1002600482bf0d120b4a004c451057a00240e2815b12fa18444838269264e08820e2c00708a200240e242bd857a0afe15f91d105921144004947a882b02a4421440d803a152a1dfc0070ef225aa15fc2bf05a61a2415f8453001251ec02d840c8767175c5f842bf88a6001c004832b057e241c3f182690d663a2c74a843f15662f2c2858bc8857f00240038453038b0cac02d947b1d2900260e2800908a24c9a004c009038a1b8c3bb86e508a616a448386890b860afc0ad88f308723d841d9861105a50ece8cd858a857f1a242e185f2857b1ddc344896a838b00243bb81c526120b4a0e2c6990011052646c84ca801307142c680f9057a0a5c169877923e6158c39c81f703f20024468858d038a03e414b82d3057a114439c87790ac607dc8f981f90012194c0fd82c507660afc1df8e9517563b5c0a443b38b56120420a8e99127d0afe2c681c501f20a5c1698739057a1de42b181f723e607e41ea8451057e28443a98501162d0afe2c680fd01f2071414b82d30ef2158c8f981f90ca611440858b1720c2556c2c2876123350af62c680f9038a0aec15e954105a61de48f985630e720f440fc83b306ca2344a86858d01f20afc15d82b301ae042c2e885ef1cd647dc2d68013047e46ec7ed83c5132e1de420e8b168ba3114c2d584810ba116360e280f9097a0b4c14bc21f2a5907160e2827705a6087c08a888f29e6188a13bc00711c9071622880f9097a0b4c984888f0e96508c0f083d1038a0c948c7804f04ee4fb406e80a9078109de984874d0a8a032ca3a8583162e09da0e2c0f9097a0b4c0f093090e96223c08a821f02160a5ca5d85f7121a16340e245f781f212f416981e1052e52ec44783d128464c243a7811508a217dc8b793150ae622f40e08267058917de07c84bd05a6223c33980fd12a2362214bc0f9097a0b4c984874d08a20acc06b80d10906032c14b8e9b28da035458b808a852f03e425e82d30196034444781e107a2045410f8451052e26b458b82c889f7037405484fa8be7121c06d458baaaa388a12ec25d01f116166bb8e228847108c016429985320b12206ce95217211042f8413f827e082a0a4cc1108a63a5478e90b91f0241d4867859907ae089c04d8105106a29ac3ce8079017e052431842c98592103225dc4bb04fa54da2b7c2bb01f1155615d8d0a8a97006c0d891308a8300446e4453b93860d9a27ec0f905a603c416244fb81f20b4c08a82c48977388c13a8ef483b7076c22cc10b0099105e57f860116050c16a068c7a82bb5364182404d809a29040ae8115023a04d21f2c0a901b90e3e748827b1fd90d4e32690da86470afca614303a0e243441538fec85a31f7c1a742cba2f613ec27e85c928350b2613c8a58853b536418142858cfe126a11bd4110049069697882d0804b0094085c3e501f325a41644025804a024408f8a7f2806551c07c804b082e00b42ba91b902160e8c8c38091000e0b2c08b9547180628ec94e410b804a024408f94032a8e29fc07c804b005a46e403584170aee15d48c380070596104c08b810b0a9615540d883c5285628ec9f4839a8217009404894032a8e29fc07c804b005a01ac08b810b07320a22085c0250122047ca01954714fe03e4025802d2372105c2d78575230e001c16581170216058451d82c482170094048811f2806551c53f80f9009600b48dc806b082e15dc369810b050a140a085c505004a0244a0180f90096104c8c3800705964bc4a39811702360dbc03a85450aa2042c15f81a512e23c2421988a5046e316c1f3882110ee29145688afb0c5a2bf211bcc6d18d22d7c6358c7103cf12dc4af41a58122001c03a828b03ce175c55e410b92821b6a07cc1a5247606941d283a3004a024408f811714fe500c07c80c7111e149c3b985470aa61afc0bb875f04161bec0d840f9834a0e8c0128091000e0b2c08d836f00ea4bc4085823721aa10e42578b1705163bb417380f8846f00940488007034a0e8c29386bf046e)) (q (ReplayFast.packedGroup 6 0x45f47448027030211041338c2f235247ec85645f9a3a2009a296c8e509ff121c27bc739130913a6121909d195a12a613e8e88894312043114243866249ac121833128223a2422084a0848742bc9bf8f130662504474485950486428407c88bb056620ac8af93bf04ea41a42b7903a8943090c850449f9eea0f5c21890a4893b010401e8ed8892f3c64864843b0c9a17e421044959e923f9c26d8fee88c71a44293445f89ee082a012c7750049113622f89b2888f15dc2b9932281df1ccc07743df8c9a10ec2a5433987ee251a19bc68d08210b3e23183368533149433e87d511e507e60cc921c8323077474f40f3800e024200cca9b003203e2012c6df0cae1abc3588760803300945398b3500322cfc0b5839101e62cdc28792df0f6a189c47e92f1167503ce0128a7300f62cd41c8821700322cfc0b580f3092a06445a187b310420fac3b58b450a4a11442259543097903ce00c8b3f0a162cf2012cb35042e006459f800716860e4440b88210f66008459b908d09d100860b5850f2a5500660128b4301e62d140108b37211a29cc00c8337167612a40728b350eda1132010c0f3168a00841968a72804310b40128b4301e62d1429086b30eee006407f928311da07ec0fe8b35096a1d7c01086e90a6e2cec5a0849f08aa14b44468827102e0dbc405402180425244333402581e62d1449d801903f22cdc29086b30eee4a0c47681fd0cd21d7c95191e70dba4c9c69b843f067200920fcc5210d661ddc3f18e751336195c47681f903fa26e414c90610d0503ce0798b430ef2176459b851f261229cc10a8019066e24ec2b18b3503f207f43b5839507d6208440f88c711662ce42a78545059e2cf45a38b410d461c4c33d84ff0ebe2cccaa5866902721c0c2fe8023005e485c22b42cf966a0e5416740f381e62ce219bc51f1a46111c25040f381e62cc43558b35072a205c41088c7059f153c5a389bf167903ce2ec8879166d00663148019166e03cc5a282cf092e2d0c00386390c7629cc59d8b2d01ca2a6c03e821522861e843cf87b310ee1fcc33c944111aa2cc459f82471a2a0dbc19b8b34859f03cc5a28019166e18d459d86390ba62d0a079c019166e0b3c31a8b3b0c722d0c2558a73167203cc1ef849c8c6b129c252888a897712ec2ab430d81ca450c186879e859f0b3c5a184978032175c59b42cf80322cdc00386390c7629cc59d8b2d153601f410a91430f3e213c4f08b3f0a4251fc0fc928280330b3c5a185d500310b3e59e8b390a8a2d042a78a9b00322d1c33d86eb166a2d1c0038a73042a0e5453d40198eb224ec5a282cf0a4a18d431b8497003224441ea42cf968a2a6c8468a73059e2cec5a187590cfa0394254836f255a189c411881716690b3e31c8b43059e13a62ea8b44859f18e432282ce88c71d3c3ac851f14e10f7e322863907be2cdc167d08d059d0f7e31c8b430a9e2d1c3b2846316821bac23a8b3d153614542ac8645165a0f7c31e86410e9e18a44518439110e206c290886f11362cfc35684b7166213a43218b2e91472cf423a854f08722d1c2908b3f08aa118c5a086eb255d222e5a1800714e521ee52f8f148d3f3f6c34f4581868a22f44ba43ab9b423f1c1d58ee0870f0e1c2c04843999e3d9c7c18ecf18163dda405c09100111f8618993d289a70d64131445f89a6117c797446f8aea11ba026c0d300991f7e846802a8f7f09ec72147418e8251da3cccc6d16e232fc6888cc68e5f05c44ba465197a22e745d98651156513de27b87d682db30dc57d816d15a1117e22f896081bf341406f469d998246a22f8d089054e407a2e8c72f0e461cb416185d08acb15cc34e453d8586277a222c5650a050c262228ea2821b0c2408643b38be217641d942ed8a7a0bb23c8c5a31d6901ce03984c28a7f050429f478587960ee40d381ab076a292c9f442ff8ea61d2c17f453f816614fc49e477d8216288225cc12101e203e20ebcbe116722ed44898bda82e343540b840d981b6075c06c43e38c2a183c25c83e28e1f085c10c8a6e85fb0bf44b94707846e113a0d6c6bd03591bf65318a9e8c0f1d3430346e5a06e09d4742460b8c16108233ec7770a4a1b921c7c38f04fa09e472d43e387c61c3a321c67d0e0d0a4e3218292853f1d2c14f458b899a1bf214cc5eb0b15051e3bb814681eb03d414c475b845e26da398c21b13e9014e3b78052885f08b44c7415182a210ba12cc31304b11c3e3b88a48849b16b412646838e961a0a383c6b513f10fce1f98d3a853f1d5414f46fd8282273207bc64501ed1bee66782731eb91b5e04d933d159a0a3a34fc3230ebd061e7f6928b216906160c281871c850b76a7c84c9099e0b7416088708d37234466745658e9a1592305c03d267d0a4602582911cba09bc7374569809636342b4827b0521170e29285c286ab0f8c1aa860a811b01b404640fba29203ea336c1d11935126e00a943287c3166c2cc8597200504fe27b84f5027d03de07b84a085fb0f8417e444783f6158a0e9c1d30a8103ee24e849b01f6547221fcc11088610fc2238e9c8ba317443af40f781ee245a335d4d91a31181e3a785ca8a1b14841d241d383a614322e8c0290c8d162e390866d0ef915a6759826d20b115963a987590eb6107209dc13b060107162b28c87072e07122a5c5d10c0d150e00a80231d72090225dc5690a85) (q (ReplayFast.packedGroup 6 0x295c0b78871263a08b408d811f022e0214043802d099e119c9139165123505be03a85030596059c2828449199e06aa0aed31d045a047c08b8085010e5364016815d04ce15fc09d415d823e05dc0ce8da481d74c74116811f022e021404380f902de0f141e4947d035207140fb94d9005a05740bb80eb1b490576133857f02b907de1a291a90e3e187a0e2c325235248aa0d4c087022e047c98e816f079251f4042846d2a1202b403a81a9038a4c8412085770fae333c2a7880c838b4c743b98a090e4a53dc1af88e683531124447416f810e021423680f9056615bc183811b023e4c7411680ad022e001c07f842d0986082c0d4932106520d04172899304ce0d1c1f781770b0a05bc04a936f038a16bc20c41c594ae14ac4558fe7092a0eaa0d4c11f022e4c74043808508da08b4261820b02ce15bc18380ad023601d407f842d035232b412085b3064a455491585930aee46a41a3816f0fae1a64406844b0a0a15441e883a7108606ac12a8b27080220ac418882d0ff622c442b8955212a425c832909b096607f42e6833883572fa455b86d5177106a608f8117263a021c042822d098603e42b795090352099c612834503be51f20d4c11f022e4c7404280f90afe097c0d483c302ba0d14327851f095d06a604380850b9215fc2b9811f022e4c7411684c3041615bc08d947d0b0205d428f868d08ce1ee20d3c5c90afa17449ae40f79fe63b847f48feb0c9a2a0207ac505261102b60438085023e11b41c688d1268e0dbc07c80ad1b4a1afc8d481770b2203ae179922705b902b623680eb01ee0e5c64981a71976021c0428117023e046c05680f502b64d1c03a81ab041606a464b86f3044214240fb41ab88da069c0438085022e047c08d80ad01ea0e9ca8488d106c64d1c50483d0834f11b42a88672833b489ca7c40f788da001c28980eb0baa2bca075c087010a045c08f811b08da02b40ad88d1268e0e4c1c880eb1552067c10583ef0ade03dc0d58b2481ef11b4468815b010e047c08b9347010a0e4c1c880eb15520dbc0038513071a046c05680f501ee2c840ce876d00b6154c59582210c0212dc4ae40eb872611b41c88087010a045c08f836f268e23440038513071a056c08d80ad01ea03dc590855b0eda0f6c92b881d01d600b41f7859125a61a8c35e8b2524ee1bcc44b862b25e22c52075c00708da144c0438085022e047c08d80ad01ea495c412881b103a084c0cb839307220dbc9a388d1071a056c07b8b210ab61db41d383db034e2c94913816703ea06ac15d80b505462b0c07581c48357119c33941a79022156c1ed88d10de645e493c82d50502069c2c284550a5e08820d3c8d1268e0dbc105836901661a8c07d88970c56071207bc6bf235205dc2c882d50416489c0ca819f164a2aa4379925725d20eba07ac15b071a23449a380f705de03d4016813510e2069c4b340f5871a234417780070a2606ac02d81bb078a02dc382845507860a5407a839329962cac6218b2481eb2bcc57a8a9f15de1da407a429587220e5c65d8c9d192e1d9407ac6010a6502b6236815b071a23441b78085010e0bc401680f5015a03de07b8391072e315a07bcae307262b7a056c46d000e144c2ea80ad08da1dfc236867306c20e44236811b01f2001c2898765010e0dbc468838d05e202140ad802d022e03dc0e2862b04420a54937855129950d861b0846d15e6016c00385130c021d9411088550aa22d921b0c46d0ce50a5668a8b210ab61bb4412881d1036204498c88e30d462c941b3846705aa0eb207ac0f90c4e0a5417787590eaa522a056c46d071a001c06380ad045e13f2056c46d071a031c00384fd01f211b41c680c7010e0dbc46882f1010a00b405a93470236047c08b80f5097602b429d8695068a0f24a3e40ad823e021c1b7846d11a20e341788085005a4d1c0568361016a223c236838d018e4d1c08d84490e5a113225dccad23a21132236c087010a0d22226c4890ce510763a9874d0052134a106c6d30a4d07f632d939283ef05ac10781f9029e49620f6c73304a6224474c85e91b9616a4314818e83271de40ad819303da1854399860f145507b60c981ed264e22443bc856303fa07dc8f980070aae10e48cd880b0a6e001c2f9820d0b521b4420e420d800e55ac8fd849b1452252c2b783fc83db001c3bc91f30be6158c0fb820d0bfa23b423689050dc64c9c21c836f233611345448cb919622dac6338bc9186a49bc3b38d5124a220840f6880923b609b4983446d9d3222440ad85a910b212ea20ec15b0cca14dc2364193962e1de42b181fd02b6064c30a860f0e42194c20e41938c6e1de48f980072336158c106863d19922c0465b8c6f16e649bc0a781928c7b2da457b8ca10d76319231bc007264e024421f463588ee49ca314c5eb0de9189e0118013052a256a274c5af27010dae2c2892306d512a6272895686430c841a8899485bf0f6c11482df25fe1aac3e8880f0de21d2224fc5ab08ee188219ec5ab17e900be0178fe5067a09ec744433d805e3f9411b82792139090e35a88fa805f090c84e84a9184e090c84e84a9067a13a48578595009200bc7898243213a474412090a10ae6127c415915f04e640ec93b856f05664efc834402f805e090c84e811b095100be1698307067a3dd40f080e9005e090c84e918f23a215cc2c985772142) (ReplayFast.packedGroup 6 0x20ac41887fb1162003483b909b20923e0c04d87e1050e0962006c3f1055240ac8328f67044a16fc32e84e501321f42005c003015a0284075842d0502002c0b88599007a100c41588310ff622c400682ab0c0248fc613932122aa0c1c32690950c3a5204869400d8b32426c824826f1fe60abc613932122aa1fac18390df1f06204432e87e10f02139494d8684801702b4001810b02360284075811f022e0214043800701fe10b4006859900160a6c868400b800e021c0428117023e046c05680eb0142000c085800d085a166407f82ab00160c1c61380b68017000c1558007010e021408b811f023602b407580a102160034216859901fe002c99080b785363fb2005c0030556001c0438085022e047c08d80ad01d60284085800d085a166401e840310561fec11780ff0016122405a91ed005a0e9c0918871016e0bac1e7865f21b102de14d9094801710b401e80a101d602b403a80ff0016425481a889309161834849884b2121002e0038a15161a03fc005829b21a5002e01e8403105a228441a879d105602dc0058129025a04bc05f820f23de062205bc65d0ff60ba40b480b704a216ec168827e816f1fec32e82eb05d20fc444085db0fa21f3436285df012a0b7c1278630801b42ec847903d10f616542df8fe7184e4c848aa8307217a3ddc01c8129016e1224859809d001902de7bb8129217a197411780b523da00b41d38871079e42dc66787fb291e22e404cc5ff0d0900361838a19001a178c2ff90b3135233b2006c65d045235e43e78803274d000e08d80ad014203ac08f8117010a021c07f842d016e058c0018095013a026404b800d0b32100c41a879d01860434056818b0b3203ac0508087045e021401692d70236220408f811700ea061c384816723da125c866416792de0f14105819f034e059c0fa882507ce2ac45ca814d0f25061e0438085022e047c05680a1045e00b407592d7033a06cc05680eb085a0f54183815d030d06760c58871026a08bc4408543184e4c844b783c5199e082c0b3819f034e06743b687651785069e10782131561067e1ee83d9173506760fa882507d62ee2086c11f022e046c05b822f02c60254016809d031621c409a80ff0006166420188350f3a030c96b80970132002c4408007021a150c55e8c2717520f14107816907ba2fcc0fa8825279a2efa086c599080620bc8e0882b10be03fc0ce810d1fda3fcc24a8fef1b56224c24584c4821b1664086928a833b41041378fea83174d8c6e9410d81fe0a6c086400d81d60284043842d010a045c08f811b015a02dc1178163012a00b496b8097013200340058881217640f40b88805211e047c08b874710e242dc32f85bf0b2a37340038543157a309c9908ba9074e0f141e18307217a05a41a58c3d17e600642f085df0e1a083c8d54163800e03fc0b190b502e2062c15c80c083171d1c11780391eee04d42118bdc816f03fc0c58163216a42ec83587a7016e22b43cd80c1007245547bb418b81fe026c838906b20ee1664326829a82e342d432690ba82c7166496540b78a561e1c059d2cb1009028605980eb015a0214043842d016e058c0508b5682c7045c08f811b01fe028411882d90f0e53640168095016a235c07b803b055603043ce88af04de1e3482040b7816608c407580ad0236047c08b8085010e10b4656810b29b200b404a80b5016e11245ab8787100a00f40b1816f9fd23ed47f585990315058e3c388050bde001c07f859b0d9606cca3e93970e7225da05bc13b089502ce07580ad02360214043842d016e32b405984490f0e02cc2d58cad16ae047c08b82d902c6559c15e41638462536401680950b5603fc01d826f207e40ac82385bd054a03040e58795060e458c0b884cd208a13b4212848d2ace4102059ccad100a045c08f8cad023603fc16c94d9046200b43c3809502c60af47f48fb5016616642de8067084220ac8b187dd10ca13ac734834704b60acc07c4163807a4f2c41a879d121e030205bc0a101d602b405b8b5682bb193446b40b7810e021408b811f023603ac0ae83070462042ca6c802d02c6082c05b8e690a3e1cba05bc11f022e02b40858087023603ac0ae8307010a08c4a6c802d02c6082c0b38a5700ea345405b8ab502de14140ce416f800e2f740568353211a222205bc0eb1a2a05bc0ae8307016e0be42a783cc816f0c1c08d80eb0462045c0438085023e042ca6c802d02c602dc234829d06e60edc30381ad01f105be056808702360574183808514ae05bc1a491d6833b0e1c5da416f8b6a112420486e31112044a0b1c231298a02cca15857706d5057607f811b015a03ac52b80870462021408b811f294a5364016809502de058c0ae416f9e3e072c7f9415d8f0e109c0e580c11f8e1e7445787a68277001c224888f094103ae075813b010e045c08f931d02360214a84822d000e03e40dd815d03fe0d742c28363026628241e6824b0aa209120aec20b033e1e1209dc0eb263a08b408f8117010a021c09d820b033e25bc1e5413b815a15540758c270236001c98e808504c24bc413381a714ae047c08b857f027605743eb846d0aca172404392c32a1201d40b381ff026628249e3874b01ea06ac6678449095d05760438117023e4c7407592c3184e11b408d80852a1202b4003926302ba46a42aa82670ae615fc2e48565034e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7a1a9c10b1d3d0d3e085853c858f042c163434b8216281a09fc10b027d074e08581d28693042c33543418216284a19cc10b08190ca608594d885ff042c17f431d82161f5a18bc10b2379082608582088407042c10142fb821623aa17cc10b08e50bde08582fa85e7042c3d642eb821639a2170c10b14110b7e085892082b3042c0ac42dd8216279216cc10b0db50b5e085898085ab042c89842d1821610ba165c10b12f1018e08580628593042c2b542b982164af215bc10b1081063e085818e8273042c09c42b582161cb2157c10b1a310a8e0859376814b042c052429f821619a214ec10b2a9d0a5608593b28523042c8dc428782161d7a105c10b04150a0e161934a84ff042c4e442618216278a12dca89179202ec5b542598216117a12acd011a0e322c6888b8684a30c5c05f405f842e017a0c2c1851f3d093e3a989d6849b083c89b424b84262b9a0a6c1b3029a2c1c4bd8aca829b05340a78c1c848b005417b85828463137c27080be845f4bc407c422580ea0022108c2a71a4908162d9939483ef001c5c385d5171107d60ff82c883b33134495412d825a29d437e40c588ea03120e5c5990cdd071638e87290051021608d800701fe20145ab878708760714091808504de1ce4311847b00cd072607f829a838b10ec2cc80ff02ba0a6a0d6c62f1eb5069e3b69444833f01b48db80012435065e3ba925481cf50447518747066235542b980f904ea414c4ca835900de4fc416181d91412252a04cd55500fe0204536405d8882039a019c59d0cba00cc0d384a929f61c34385882b00ba20b204bc4e500820fc432e8129033e478449a80990e1a1c2c4158831041e06d43fd88b112aa1f84999816925361aac40a8819102620240fa889d069e025c2ef825881cf010427281a6813f013c1f2405d8f0224e410787fb0fc2065c4aa865d025208a4272804107e2039c1d885e50fa201742dc874480bb017404f877a81cf1aac1ee8169025208a402083f1102a2064409880903ea22749c680e70b72192c2ef82b50c6506ae0cb931724fa0fb446e873d00ba07d20d4c0010111069e3c880e081b34fb44bc80d8833f1674342923323c106762a992f6831746e4ab84187809e037205ecfa1017a3d4201ac0351ea200cc72d417d8a8e2fca0bac48327c103163a8916500260054062414382860d4433892fa82e716cc126406f80de345a0b8c00102e505be3ab829e82cf17bc9184123800e048a02bc0570ad1058e31d81c882b308b4398415780ae0a420a8c2b707a904ee30b831c826b13bc110412fa52a32ca02ac0550d4104b61078211042629a2091c7390c46265c07c80f1021a4e7410f94f3000208dc0768976821b154c4ce40fb8002023a07bc5ab050500fe2f89126806b00d401f8e4281d703ac3b6876719d903ae63d876518fd030e8e88344817f3e8c07b8faf0c9a02fc7cd81231f2610ec08680eb0186392c13a8f6501f632bc7cb40eb8246030c22740bf9f4603ac7ac80f71f5e048c7c9859f0876030c725864d04ea3d9413e89591f0a3dac9bf80be8247048c0618e4a824747448a8410d8186392c13d827d04ea3d647b280f71f5e030c725864923a215bc7c98f6b08821b9c76c916d047903de0618e4b04f609f47ac916d24d503ae13c827b1f0a08dc72540c381863d6413c82371f09030e61380490186023c0368f6504e645b2061c00105a6030c7b5856f1eca08dc1398f84818701248fb8faf0b2a1924079842d23a23e4c05f8c2722da09cc3c48f64817f179476c849d0552152a05bc20506d227da059c175088902b630b868f0ec10286624837b191d0266020817d02b1021e00384171565003613982791f71002e3ae8804800308dc000400380760a9417040018006000465680ad1fd209bc00180eb015a40fa001c0eb015a000465680031f6a410c08d80a1010e03fc216815b00160034820848d0132559481e409982760002005d03520863ed477a800701fe40ac04d82a5010a16ac005858d29aa410424681cb17420b5c47040859f6a40ac152809b0b3602ca001c001195a03ac056811b0f0e000465680a1015a000c1378fd88007000465680eb015a10b4001800d027609bc033cfed1fce00f40b7400d88f62312001c067044a000465685fd01d602b4043800701fe10b4001809b16ae305c1378d7f1fd617b49cb8ff50b2e002c40286cb0c6205440d981311e921f2c7f7400b8bda127a001c0ad000232b41378fc6800303ac05680030002474446b40018006112405080eb015a046c08f8117010a021c2168001206a09bc8e88fd88003003404c91d101fe02dc000864d00161e9a05bd03f04de3fa2000c0ff016e00047da902b208e19341178a81208202d4016813510e23d6c822830f09ae219a05bc0ff04de36047f88fc701ee08bc05a802d026a21c47a4883d1fdd02668e88b56801b47443c3400b915a216c259400381d602b408d80031dea09bc770932101fe046c05680eb000602847868f1b00163c542168f1f0c9a3bd41f885bf04521664790865d1e2e212c78c800d1e06055c46292f1147100362f291931a49002e78a842d1e3e3bd41378ee10452309c99083071e42197478b800b22aa3b3a005c59907ae13941f988310bfe46b2001c11b015a0284075842d0006002c52b8b27184e4c848aa83f10b3200f418382550806) (ReplayFast.packedGroup 6 0x14007803b26be22d2002c00509b604dc09880ae826f230c166800e800b00144159163075d00162ac855b0262130425f80050ace10c4202413190c220e41d7400f801e00ec47a88c2801f04c440387ab10a2003c01e843107b104c609887f5001e166401d8851026e10243fc413788f617b49b48023026d04c600784db2ada454c4188936801f00ec007842d116a027698f8711072500e617f9489031e0b9200bc733031e0512007c13110a222d409e88c3007200ec2ae801708ea12043fc880707ea0274ab9884d0f3a1f6c0ee8711263e214c44c8223055646fc6239173029601dc00741dd918615642ad854503ba0b3c67d8b8b029e2c7a0eec55d0ab22e14679814f1625005e01d85af1186157489d83db002e012c3c78899030614743fa8665018a0a14582413d8076230c2a8913b07b60054025878f113214743fa85490b8104c642887ab007622d49228b931076211cab984750ff102be32f8131098d0156423956e807700ec3e28851015e04f43fa8055116a13941d840558f8a00ec42880af0906362c42981dd00aa230a0eec4e303d104f626c84dd116a230c028848303ba52ca057c03b10a21f1405788b5027a1fd4abf88611072120c0288403082504f605788b500762144241805108261f142ae855b027a33c428f845d10ba1e3a09ed1830906014420982cf05ee47ec1bc8539027a087c14a40af8f8a02bc403859d007621442ac825710a6010c18887f5080e20ac8b3956f0ff211f40f9431180862322166c2cd0b89095e01d88510f8a02bc40382571186078402791851056459cab790630ff1095e01d937b10a107a63c78cbd078d015601d81db10a100ee3e280af100e0e0c3fa805510a60aac01d88b503d21fe412b85c506221eac218928a83d316742ae83f307d900ee1c187f5018a00ec3fc40558f8a02bc40383830fea157402a81e9116a031438887f9085a1eac6a28d49108907a61c187f50b3a02e42ac855b07fe46142728401105620c429a825722c61fec4588cfb08fe1714167831312aa4ccc3d58cb303d22c6202ac7c5015e201c1c187f51a6a230a01dc55d1a8a21343ed879d07061fd401d82ab0b4a46fc623805511850e0e1c188b5081a1fe420b878f09aa55fc43487db08ea483442985a5237e2514461441788ea0f6a206c383116a15746a28849108a454c41c957f07e6214c3888403885a2e4c3d543db997a48341c9c39311310e0e01e88c883e714d466a41e9870614640f481f30ab60f6c97f932525b1015618381b300a90fce6a2884d0fb616741558d9a87b715742ad842a87b30f648e240af8f8a14b41f98403116a168c216885119ee1fe423d842d007a12143fa85a319ee1fe42f683db118614d46c3846b015e469449643db89ca0f6a201c3f3085a14b4201844910a222643d58b931076211c206827b241a214a206c4772ae61fe2201c481066f16ac19b43f3a64e22d43e285a307e6100c204ccf708621eaa201c52d10a10fce1f987f8880321443fc88b50b4613941f643f38a5a1f1442883f30c6a22d21f9c73908f622441ed84e509b2230c6c387f487b700f41ed87aa87db55cc8ce93ce87b710c407083d9a2b62e4a1ebc5210eee1b821e3c27b11310ec660488c2875f10c45c9439384f6214a1bcc4c923f6152469041bd8c760acc06b86b30eea266c1439255086a18a2044c55107260de4000940306de0ebc044804b0a9a1ad43394089875e15441c9837900020dbc044957100d607bc339408986de0ebc2a88379000206f4044800a875f15441bc800100da461cab8804b112a09c21d5c0070e010e4e1b983790002175c7b043878b920f1a1bcc1e1043612e21b9c0072a7a001c1c8837915b10bde6dc84c884ab3a6c0fb8e51082507de74d81191d750036006800a82e30acc01041218c2a183c17b402186e60084090876d0002087c84684b9017205c42a9854703ee35440cc85d51a0505c60b8908d000e20da0b8c001043e12e405c908d01a607dc2ea8d091a2215146814121804200040038c0101e2087c09080b9070e335c0b8854504a90e1e003854f19ad00861c3837301f2001c010839107562c6a010c0f100420e4c10b83aa8727001c1d5839329ae207c3f688210f66087c2eb8cb1075e49c403a8121017232842a78cb90c0209ec15843af8a0a1a2458b4021800e2c6c65a821707ce20843d983af004233f21d7c00716360ebc58d821707ce20843d98cb50102017c622949101bd0ebe2828689189d0eb610b816b0042143c3d787b310e62084a8a84f28757175c57c4393865a037a1c3c3730726001c5f3908d070d0e4e0038be70eda2adc93a88210f66085c1c88bc900422f9419683878baa2fa2101c2870df2080a1b9c373191a423463380070bae322a1b9c0070baa322a0fbd08d03ed0d9e28f9308846b17dc533400d87fe32b411b800d000202140de8089887609c2006ccad046e00341854067808e48141b38088801b03e4048842d195a08dc6b2818b007a1664201882b22ce0ffc9788371081e019c006827904e63eec2468b05072231ca033c40f00ce09bc81f9041091a4cac5488bd5205602ec11a91bb16ee0f0c60d436b889214a20c5c78704f209cc76d410b8216062a06cc10b01b10da6085947c8323042c0c84367821619b2077c10b01dd07b608581ec809b042c02643618216)) (q (ReplayFast.packedGroup 6 0x71c0e8820a828303241f7831681bb0504a3440ab997a02ac0f08561251a149428f855700a252cc1f291810aea15cc89d920d27c21cec3be80dd297636544da8179018e072a0bcc00702f20b8432382c3074a39aa0bcc61b06b639aa09ec13d111902ae0f080db00a24fb4906805122764604a598d95023a04542bd9183251a0b2c12c81cd05aa00b405587b10a3e151c0bc835706ba0d141e941cd823a460c08a825900a20f948c0857b20c652ec4938755058a03e20e5c00709fa099c9f8835d0185072613d8e1a837b23bc1d241ad88a2550c225408d8672099a021c2551d3607dc20984110ea214e400a857728bd00ee244805280073df40018f77007638ec0d6803b1c76000c7bb804b04de3d6c03681cd011d00ee001808d1eed000e01d864900863e0c0de81c91ef6000c7b3812305a507262d685ed08f61882001c03b00863e0c0018e3b087a16640de8215017e49ac1928f6d0cba08a445d882b07e2179c2e787d0837b010c0e48f828087193401dc1cb1d9e00ec7b383ff03e6000c0e58ecf00763d9c9c3863e807706f47a48043054e00ec7c14043837a3d2402185a703923e0c2f283de83933d2401dc003007506f60de8e3b00063e0c0e58ecf07fe046c90981c8837b072c767804f03c2418c7bd81bd1ef1072e101800303963e0a101c43b0b3238ec082829a8397072c41791c10f4e3d9c10184f90ade3d6a101c1cb105e47043d38f6707fe15bc0e4cf770c9a10ec2cc8f5b0b7e09bc7a4804904063b3c210882d105e22848e085db03921e9c9a482411ece02fc2ba86c71f0228ec2b082b88407046c0f0917c83e73e0c0f980a90ade3d6c27c811b231e4b8c4de8c2683e73ddc21d864d0b2a3d2413793cb1eb620bc8e082110ade3d9a0e6c1cd011a38ea0e6c04b000248440468e3b1eb609bc0d6c2051e91023613d91d11e91000e65681ad039a000c2168529056a3dda001cf7d0f123b3c001836b1eee072c41a879d0519000e3c48ecf000632b41718f8080070a0c1868f6700da32b47a482c90caa3df4001826503e63de438d84331d320c541838311054a0cbc94587d31eee459c17b40038506091c164865511fe0c347b3822d195a3d2416087891d9e0a94001842d04060bcc308897d0d9e37041bc8314800732b47a4830d1ece3b3c152828305923df4003808d1eee10ec5e2847b00050bce12388ff0b52080c21482f286f30c1c9458f76840716a411683790bda0e14312886b04050de67be8f7b0a360de2164c383048e0e4c47f891d05920b921c9c72705c90e0e17f806d0eee0bea1bcc2a517aa12347bc43158c32018a001cecf054a3df402185a71ef61ccc00187d904760c1c03140038b4e1e6c41987fd00061084253932a839b0c347b381cd06231e24767430d82460dc46cf42f788ee3df47bd93371ef107366568f49054a026c2cd954308f63ddc7be8f7b039610ec945882b0c160c1c8af81b30e7207348ef428daa863ddc6568f490ade1ce47b38e99054a141c93b81b305660a32171c5051e9202fc37186c70ade0fec5ef42b588763df2146d3cb1056457c152896d05190a2e19f939a842b4e7c13d8f48839b0e9c1e941bd85c612342c3883a82ab224497041218cba0c4ca7d406b80d60554550410f961618b4584407d839a033c06483ef0595017e008801b04ba1532029c05300fa043c0038a791546085402f8b7b0a2201ec93887af10e64c0c3db88cb0d522de4a3b84b71706151c5be407d85ee014a02fc05f16d21764029405f8242014c5b08a630ed62a8c1ca83eb10421ecc03e887916a6017c28b8b7880fb01f4090c007021f2dfc02986c3107d03de063926280fb29e403d8aa280a72e04188800714f203dc5b481bd16ee129c551807d01ca04840298b8316c22a8c3b3810f06de0c520dec12101ee2da43bb894923d207ec28d914f0bda25f411b9327087d048607b87771546001c53c821516d201f4282852116f605ac0908b77229e49cc0b0c0911d35014e551800714f203dc5b4807d042a1ddc4a480530a0a14845bd816b02422ddc31c914f0c1e185447982b48243129c186405381ee2da45518b790a2a2524029816108ca10e2029d48d0c1e185402940f781f214944a4863b097a048425e85fd0c762a8c5b083910a4a001c53c82150eee2e0c74c848f037a112c3768557229a03dc5ae801505150c465c08b7f06220b4a18ac37b120e2d4a188d08d0bae2da217bc39715450b361379034855f09cc7e24155829e0554564406b829e054c5a6406980d201ac0e94295800e2d54553837b16c50a1618f893084af3d54272902684a30d141e182ae84470c5412841f3805209920f4c35f0b92099c00e82ae83bb056c2bc4033a27600549b74005800a00ca0d5c0050355025e002809680cb0014032414b800a1f2209ec0050f8d04de395871f050d04c61a783a2815f001c05781310bda4ebc07b87070c4a16b474c856106e20a4420792f104ca0032098c0f7089502be07b844e813b1584105405593160bea006c36b001900ee13d8e3a801f198c15b40058f560154002800f007622d43fa809d0aea16a440383af1076211cab78d270ff1027602a88b5086202bc8b1882b00aa027445a40af80aa0ebc45a409d801e4f2c8c7885280ab015404e803a80ab003c01d85af085a2e4c89f912d1076201c02a87f8800b) (q (ReplayFast.packedGroup 6 0xe645d4816901024a2427181888103020403d8bcf06ce29f20d5c395129e145c3a041a183420cb416941a197ce2fc400c86bb177d062e225800b089d05b60b6827b04fa3b820b6ce2304f238720afc13f023600241d190d5162d02b602c80ad14510566000813f843e12e206dc0ab089d033613a905e814f0d24a7b4093a42a0efa02fc05f0b21005e11e809303aa013c00393f3019a0cc48c780f90ae6029c00b85f8814f0b0416a82d08127013c00380a70126036c51e874b242a25aa06dc00701b61dc419341398aa2057a087c74d03d103be3a5824e815b01440d5406d841e092a034c0230489019e2d7946a80ab03240ac40458932235a012c13f04fd005e08d82de801701a4033800a801b0bbc1b2400b8272005c65680690caa194c000815b08920f84216823706e21ffc02a80ef001a02b400586110c2e009402084e5080a088441587fb008a0a840e583a70382270c3f082fd021d01166568069002e08dc07784490016139421681390ca60034012822100021ffc07c8045031601b423d82bc80db243c18d405580d200043ff8139002e32b432a8653089208dc03a806d00aa05b410a880d0caa194c0ad836d0c22185c2a8826102c70f540b183d082db1954329814d042a0d0209cc06900020b4a087c2cd1fb103ce32a8653053e133c087834080d303cc169816d230e012c0369509033e29fc07c82b3046e32b400b87390abe188c9ae85510a8a48040108139117a2664034416d85a6045c08f812301f20acc11b801709fa242caa187390072188c1ba85270a8a3454010924f0d35058e1db8344829b333c13c87e8828b242c01240678002019a09dc2791ea103be7808279055d02b6001827904e63d12034cccf0fd2088c481403980d247d2007c2e5001e051200bc5a9002e1cd401c4017815a001c00b8c05012232b4383800c815b056c00b85a90c32184432a8653053a02b43b088f31325003e330800e80c703e409d88d0802f0a0c1168c050e6607b40318017000e195430880910e0e0a6407740178e660dd417f8016821f14dc27a82b681eb4f349548718815f02bc16980f5021e2bdc846867281eb043c57b80f5211a053207ac16d00a603d45838b11161e19ec0578b0d15ce058c0e1416d821e2bdc2e180af12022c320b1c6011569043e05785d7161903d655a8ae7015e2c342a9805324ae20940b18af701ea29b425580bb232903d62a9805301ea06642a38b0a81eb2b9c0578b0d0aa6014c92b88250f86092c3b98b0723962b2c07a80af161a058c57b810f065a174c587410f818e2c2457380af161a154c0299257104a206c41088770ee62c1c0b193090a8e149c585810f03f22b4c374955c82c702bc5868ae70aa61dcc0299257104a1f0c40d814d06ce151c5848b0b160e19dc4718acb078a2b820a6c0af161a55d4536411980a6057c0a640af800e29b4573821902322c3c33983a9104a1e940578af711fa2c140b19568815f1de400380af00ae25aa057cae702322ad4587816d00a6001c53686730ed602bc58280e50342476a057d56901f2452439c80ae82db001c53682190a92154c5838b0b162219ec0e64119835a2bdc0b681b3023231020b1c05702c506ce11b8e9b08ca117488441ad82ae149404182290fc505b61b781190a461ad433e8163800e024474d8af682af14940d641198232149408c86e30b5e1a320a6c14d000504660ab846525d6141443f83ff0a421ddc95d811908261b7c485898b002a1a8c35a804315ee05b46518ca109e221d443684e7029e054c02982511825055e23286e28187194c15b85cb0c51015e108958b24e6056c32a86530b56291c3d482b701864744112833706d639ac07c82b30b5619240ad8007148e09548b2801501de3a0c1b580ab225e10b428f83a306821ae435e89c307c6058c1fe875b0bba0f440ab80570b1e06cc0828cdd0dae0a944c1900c84ab0e7435c86bd13860f8c1aa875b278d08968e8958b02b649cc06185ab148e194c1128460845308dc228422586d60b6473542158a3e06b2061c5ab148e08542b785ab148e0adc32a86531d064594008892f05ba0bec1af80ef01864f1a10ac6550ca616ac3078db504c10846ac5815b0ca616ac10882150c1e291c07c834b13ce0e8a10ac21123a2562c32a86530b5618942f5833706d60b6407c8131256108468e885ab22ca012c1c742038226138400141c58d62071447d41f38eee26620e8ccb918ce2dac6888cb282e305c407c41b78d6a15320d5c483082905ee2d682ff05161cd4a44818e800b0c4c002405d8cba00f41f88313025201742548781024224e441581b70ec605ec3fd81ab0fc107363b388a913a506a6036808f8352023a07dc049242601b407d401f8022007c00e94bb12c5072e32a86531b3e132c15041c782be000c035c06b0be9069658b8113838e089474a80910896089474a81130396089474a804b038e48448d9408b8226089474a804b228a089474a804b038e06b404581a50399022e0e382251d2a044c9ca899f0116024c2a893d8839b433c0d690db0c9a430c5ee8be3091a11d486541cba72a3fc20e3c2251d2a044c07f939502363fc478e81c70b36048c83a82a50136072c85c919f2595072e0e382251d2a044c000848126a5071e1128e9502264e5408d8001000e433c86d864d133e2f3c21990c282f3) (ReplayFast.packedGroup 6 0x1e611b807904f6020c7528e3d09c63a82041c2310bf501e60be82571ffd00f601e904a80ef08dc8d3406781e20a22030c18d1c5500d601a801300c208dc0308333073601849c792b106ae01849c792b106664a7c0bc806f0ae604e49234061a3a2038c1c740358026474401a40599c8609f400140519e3609f47154035802600cc02581a9006608dc1854033871e03e400980951cb600d415992b105760b0c0288033060e01642238483010501669af8dae80673f3c113809d203a3d447748f0900f24efc04d87e70066018480c4033860e1c546d780330c12019c359813680a34ac415d8fcf044e396c04e901d1ea200d4159805900a205d477493bf01361f9c05a9019018201dc09481431fc101de3cd80770f1503061fa80c080ef3ba403b85710183031480740b59cb601861fb812b0f16018480340799dd24efc8af88a70fce1e6c04d82270b2a363c8da80c1267a173c0818077020206d423a900f07ea1fdc35b878b0dde0494095813d0a61014616082c305760274784805105a64fcc9518197291a28a46d6831680b34ac415d809d00b23c24241805127da0b2c9f885730105016600392b105763f3c04e901d0b2a0acc04085d500b2460407f82271cb6027480e8ee9277e026c3f387e50f461e6c4588571201e031480c83f7025607f43c1901f00f20cd455640598ae64fc414b80590595025604e803501f2004c95882bb016a35642d085e50f7e0a9c13d809d012a0c1c187839b06a23a1204ac2bb056608ec46087d322be22dc1478eb1012a11e4978846f010502d613d8e7e81275464a8b82731cd9020e072916e80eb028c41088c70d99016e19993828027004c7fd805b04f242d202dc2371d3a004c13d8ffa8027004c85a805b04e6413a02dc0fb1d3a004c13e90b480270cc489c8013047a3c9c8ba90f7228e3e2ca088e9d013a43d402d80f901860b4c078907d29d60a247ed83230379016e02d94111d3a01d402d91471f1645d487b94111d3a027487a80931e4e15bc061907c80b74e7c85a805b195a09f474e405b8126016c24490b501061344339405ba1ea42d40498f27000e016c154907d23da02d42b785f9184e012404184d10786017c11a405ba16a020c268805a8187039c03ac0750185039e190909f062604a432e841f074e0cc407c8995079a0b0c1ac82e080bb027470380e71f42449c0b9827520ba0c8402e90a8819b0cc489c8013047e15d48e892b3228e06342b7871705420e9c066819304ea3d7a0c9c07503360c4c0c9419b80ea1b920c9c129079e200441991850185063604e836f031a50448e88331228e3a7469f8ebf256608fc721859f05523b0473f87171d0a025e1898096831b027411b8e5b05563afa0c4c001023e042a0bec2311e96138c801416b8e6e45120aac37b16b1011e0238541011d01ce0ff820100e504ee00d8013011d04c62b78a56822305c4169410998ce32e4387848e81ef53a400c40c3a09e09d474e409d822204ec0aa865301ee056c0b5809d0262042410680c282631174142850c821316ac30a809d027608dc6d38155021217f429683fd01da466c2a480af194a32ac6158c64813b05ac3bc80f90ca605541608131148e1c8c2b9819b27e202720b5c13b0ef208dc0aa81092af247cc0c9910b233602647164155890204ec0768545090e369c2a88619021217f411b812d02a6055c0b0932d02a905865d98bd3252a2f320abcb5f16ea4a545b74155825a055405d8697151e4a5454541559486053c0e48ecc82a7096c0e8413b8e0e120402b4131850e0b64098841c82230b4c084c2370a5a04fa072c0db08a101fe63a8bd701f20acc0108a930432039408480af00fe014c251811080ff01ec08480af01ca328407c82b300422a4c03f82d30aa6087466d89d913d220840f887b3123e4b7a084c391015d039607c807b19420acc0108a93094e4bc4665407b815e2f5c63a80f907220acc0108a9305a601ec31d80e519b2055cabb40e5842e0ea441088250f661e949f78cd3289e0b3c10e8ccb00a6039408441358a020f4207bc3350e6a0d340aa40ed885a00ec0b040e3833e0c2a01dc153085a3a6c11b8c4101ee047c08b811b087229fca01808901c6051c3bb80ed007612242a288f705d604d444a403b81c61ddc74d842d046e310404480ed028e500c53f815301ee047c08b811b02fa00ec0578391075631cc63a84a5029e05ac09d40e39d3608dc62080e3112905f610482ed0d6a0baa0b5c1531d3608dc62080f70872038c216823701f6047c08581ff03de55c408b81d30036148c09ac1ff028e03ec08d84890a8a092429f81352776063c37d41539d36002c21c40f7a4c6310444a8e9b01c64c8448540e388723a6c21680fb17ee3472040c08117d62af40718be7177e068c5cc81530a1642345e78391075a233c20d8bf301ee2f8a0a9cbf1157a2f9c0408beb0d52038c0a7850b041e05ac0a986c1031a12dc3db8bef119626fc0be4153872e2af2071cbbf11a62af400c808117d605ac0d58bf30ece06845f3889f03b2054c5cc80e3031106ae2a9801883432af410b801901022fac0b5876707d6209440d8be7113e152434081d917de2e6426e946f03130f0c5d84081957a2efc5f381a10aa62fcc3b3821706ee208440f87b3118e22cc0d58bf10eee15245f789d30cea1a041eb8b9906de)))) (q (q (ReplayFast.packedGroup 6 0x16c018811f022e00049c88205000e010402284fd00d2022c221808280d3012c602836912ed016e08f804b011e000453f87590e9e158c20985270a8a05aca094045809600042a88412808300c408f804b011e0a4408b8001272208140038041095e0cf4022855112a5010610283d507a20ee41da82c50e9e158c6028039068900c6000911e802b08f400e4005800e020400a8031013a010411b80611e12016c05e8115023a03e401a83ff000a4ac4161827b088240740348ebd0db20b64028832902dd01a600385050306114c57f4061975e3afa020c031002a08dc2b792b0806300540038081006201840208f0880c30054034403f8dee1c0c1e84031800a00541c7800b0d110056003815b000a005401f81230b5a49ac65691f7242a1e5c27e8e310972004410d838705ae099c2f589ef006100fe00a8035000a1b0c01f939f010a046c8aa832500b20244044837304860182048c3ff21a603f40909094810b001c07c803507fe021408f93950276000408580ed0aea4bc42e38ca6810b03e400a803f29d60214003801d000a020404c8325119a0dca042c2bb0125018600a8007006a0ffc03080b90236463c2ba8093105204d422780ed0f310186003801d007e020401a8599002a00148aa832507a201741b98dd521a2000c84a90d30552025a02ec8f912ca03eca75403f802a03e4002823f047a44e49598c27131615cc25c8011012638c410d82670576090c51e4015800e020407c80f1006a0ffc002823726fe45d400a9147066253ac718806109720e6c11f821b051203341e5876f026601741db834f055212c2002c005000e020407c851301e2009c04e8123043e02448c7873e804f00d41ff8085012a08dc1d280b1066a00fc72a944b054e009a04ac3030132463c00e408581f20aec04a8085272a545a042c03507fe0214135409581f20aec11b80b12561001600380810a260254002801d004602542ba80b1013215bc0498a3b0311026661f90d0800b001c0408513012a00d41ff811b00ae4dfc11e85b121a6434407e8e9103b6016430e8325000a425202bc11b012a026201fc303007e0e948ae83a3063e02f41a380570951026601a83ff071e48ec2da4095813a048c2d680919e7201a608d838e80c7033c0a0400d85e2034c065831904160d940068ec51b39015e41587fb12aa419c85482a71fc1014680f8e5b1ea23f842728004808315bc185403386764e0a013c441046e3afa00bc01701f1008e00e8f090ade0c2ca80818c802f005c25e401d803a008c774401d802a3c6c0138050802b0cc400e803507fe451c9599411047e44e47698f3b1c56511c2bb8015012224e41a383011e2100760318033228e0072019c069006500767698063003a38ac0c08f1b012a015c01a8f3b09ca00cc3618e2b03023c6c031833107420d1c02083ff12aa2004419944701c10256031801d1c5606048ba8f1a812300d4254827510563bf43fd832112aa3c4200ec01d00c600cc99086c880c700cc0318069872e3c6a031c0330d8648ec11b803507fe511c11b8e2b00661b0c8ae8f3b013a3ba401a8ed306363c24136856f1df900ce019823700663c6c13c8ee9004f03ec0134033910a00d471583ff00663cec028944700c64cb47694063806a048402bcf1104ea0c8477e40339c5645d478d818106863b4a013c2731df9008e6ab8279003b08dc78d40178182026c003815b013a015c30b861100c6008c00b800b004e1de42a880e90ca64e1c00e826080470274031800b004e03e416086550ca6015c30c8023006603b400385fd0ac215140a98025012201a40b68bab273e0e7a011c55100ad007630c83d500460072048ca7715062a3c5458213252901a6083815701760582031c48100af08bc03180690ca6015c2a3889107a21de40d7913d0f62158427a825901e6059c2c5405780ae0274031800700d2103c00d918d004e23142f6809d0e7205441ea82531d3204d445e826680d31ce42ab406383be018c005852d013a00cc003855300ae03b4650815b03da3a64448821d0ef2152403485ad03ba01bc17c8a871c8a04141cf4069843a053406e84c929f2096427a80b680c7015c04e8062806700cc061844b000e0254019c00b00d210b401980ec80d3030c0344033a3a216ac1ff84ad006501a6227809d000e01a413880991d2101a604e8027071e49ac2d68241002219540ad86530c22098419f801c80c7002c0134023860e1d2c3aa829d0ec202740138e9b000e1ba40608619071e03e412f8f6104d209dc096809d0bfa05b4011832b020a1a5c2478a8e8047394c05a928a803b1d543a587530182186430b815b0c92027400e855107a2058c51786ff077605141f08909048e008c0cf8e9b071e05b406a80f904d2097c14d8651020a02d2011c55108b1007604e80c1000e024430b861910160514011857f00c63a6c512801d0dd217f40798ccf0211008e0ad80ef05e9007630b80150482027406080070936009c3aa874b0ea6184430c861702b600741e68a2f00d248b456280b2803b027400e8023002a1d4c2c880c1000e126c30886190c2e051474d83810167008c00a875302b6031429380b30aa21f2c0b140c5804600540ad946d03490306060818a81870ffc01a40c1a29a102c02b40b59c4639dc1528e528137001c04ac09d1015020e86084370225) (ReplayFast.packedGroup 6 0x2a3200acb7118da0dbc0888c1907aa184c2a38cbe80270e94662811118da004c1e48b710d762bfa009c335063e33140888cc70cf600bc19980bf02520dbc63680a31042231c18389fb13fa2f3c00983c318ba2bfc3768c4f042e26fc0b280750d4e1a942ff8603117e0ba2009c335066633140888cc70cf602fc5b8814f15fd00465b88011197e066407a811080231514653400d807204740068011000e08f48c780c7078a0f242b98575275a13f42a3808c801b00349bf8038801b00441158039009e045408e8141001a08f406380130a9e061a009c0a506c60b82006c039022a08ac0278141023a004400080070026031c00684fa8027004401c937104860454115804f028200041e581f505960c641c48118802300040089541000200440fd84b8802308ac0278115002a007400883a7266900460f093710172004c011800704660f4401381ff006200cc01a8011026a28f401286e9131621f43b286010fe20ac2008c0110172004c119856f013e010401e9051153d01062a28024807b0a0405c8001000e0ab43f78823279a2bc43009534806b001c57a867f16522aac56e925706fa207c59587ed131652741564033804e00c40098033029100c69b8801300460004115831923a23a6c0728030806700cc09a8545013d00ce0098007006a00cc14a8199192a0dec6254033806a078c18393710172004c008800104661d940198045003200f40204045824e06040a781990926011c0224033806a009c0ff83d126f64dc400980230022000401981990092011e3008bbd06f62e9a019c033003100d601381ff07a24dec9b880b90026008c0088233006a011c00c8295006711c4300898b078215bc1398f62804f0f449bd804f26e202e4009802300220004119822b059606540d784c3004e00cc01a8149008e006414a8601009309f47244047800e083c0dc87c10f7a1fbc40f93cd008e2e6c61686010561011e10781b90f821fbc3dd88830f7a001400383dd02d2052c023887d192a242c8a584550922471c64240478eca193415881e5177900d601a804702aa2d9a023c14f014100d611980350082053c0b840459d0e3b2c1e78597040d01061bf8b4e806b05fc3b3803500320a5401ec60124a100d63b392aa806709741b24027800e009c5788b29154e34445914027804a009c57a8aab0eda3542013c7650c020ac43f788db1046009c96d8aee804f18043b2925725b62a92012c01915762ac46888ac08027004c011c331003b000411e80f929d6019a009d1d10002004c09f4015864a116c1ea82890aee05049eb401381f20acc0008013023a463c2bb91550006002408a804f26e208ac039802104b2533a009c0f90586455408a937100060004004855f000203e4159811d0012008401294ce8023004400385ad0e724b44091800109fe38c451e4011800e0432002c001000a00449bf813e8023004c002809d006a0ffc0088007003a00042cc80ff256239540dd8023007a3f3a008c0150022010200ac00501f20acc0098035002a1b64019901b1ea213840104015806a0ffc00080131caa4ac4002809d203a0054199831f00a1004e13d80f90002004c1838233000a0274022803525620aec030928a802700e40098015822a08b400280f90736018c1d282c307aa073c1e54013846600049584011800a02741b78057004d0016000838f008e004400080050302455402c4005800200142ea80930ade39fc8aa80011c86011c0088045071601240008ebf0186004c2cc800501fe4e7c7608687037e1804742803d064a0052024c045008e030c00980110002001c2fe85ad144a06140bd918f24d6007419280491a7e3a9c7218ec100ca3a12024c047002200040c08058808f011402380c3002200040448049012615bc1e883d5026a0c94227808901aa3d8452180b900b901262a780ae802300040238093009247440098001000a03e40088995052e4dc42ea805a8023004400091d1000e01a414b804f047a017c065886280d30004227401180221afc00091d11bba0022008c7530e9a01248e88001000e0fa416e844f00224d2414b81db0c3a037a024c00123a2004c00486c300921ad4367899500b700048aa83250122000a024c00101f20a5c3bb93710dbd011e000838e8083001c00083b3006a0ffc2274039800204fa018c0d503e63d82005c64d057d000611b8001007203b401892bb0aa2002c1ea4039808e1544000803900b6002e08b8041043e4a0c00080390016551c53f813b023615142a881470eee01a403580490d6a55746e09263049101261758049036101ae09d811b23a24e542ba926308ad01a63bb8759121637043458693091221ac9dd4049876a0d141de818e808f010410f87770002011c01c8049022e01a4a7889ef078a029a034c0010072154c02dc06b0b6e000a023c001000e254c27b811b0092011c8688bc5194e04c40ae4049822e010410f8001007204ec95d814701f64e540249321021615d42bb81b7121628ec18e82c52a09011e00082708083010402d40458bae0012020c045045e03e4159800101aa04ec08d80410aa2011c010800301ee01a40918cad0016080c302406988ae0b9c2ba939514ad016e000804b800e218a022c03b008300c410f804100960814000813b2722234407c805b022e153402282c50e9a01a42b1404181f2)) (q (ReplayFast.packedGroup 5 0x6540d781d71aa20c1463f81e518f1004600380eb015e4234001836f00f61d0c0f58010801b0acc06b81150002034418c82cb0986271448a400982b20016000813f000a00340058003013a00ac3268008801b00340018007002600e4015803a801b00540038003211a35ec088932d0072003498480790e9602b200ac015000642341d180390abe000c1e88c23035e02a41b0835b059500560038003000242346bd83a302224cb401c800d043e155c24183d100f204542af851f01f2056c151831905b60b2c1de834e8023000c1b78c7d00da02bc32c807f21ce31da007c3a50005002e001836f0016003c2a8801118e22c0c5ba81a7104a1f0c2a28cb91986053c4ea4011801e151400a801116be2dbc00c8c5b1885005610f80010a0a4a0c0af40118006002c3b2836f0022006c1078015065a00746358c6718de1bac0cc8588803b083c467812e80372b9457e8c5b252900561078015025e319a00ac20f119e058463481e718d50046005800306de180404382391765003e007800b1955003e632800f009602bc001836f0d121524282807f119e014a007cc65001632ac0578ca5042e1bac69e8bc48017000c2a7854700161cec03b400b8a9e223c282800306de0014003819d015e319403f876d03d50026002843b000a00041844003801a087c00084b9002a002c00d8023003e0094069854f0002002427480070a4e0134007899300760044492838104c6000c00e82b301ee021c3008021029e2dd200fc4e9004e045410f80291326007c02a80cf00e2036200fc001003e000400485271326249413340298002002410f85530ee6118c2a3871d003e1a7416e4027800200a400240238016006c000800500464a340138029871a00dca118553038d009e01184f70036002c00a821f01f20b0c0ed8345004e0f1408782e0804f03e4161856f251a001c08a8d9d184a234401d89530039008e08a821f01a6032c012835300450096069854f07a9008e068854f002a08b410f8345065200b46ce82d48037000400d8483089d00760008d8880370004072400b843e00541168001003a01bcaa0800b04c6099416386b500fa525c54c801b003e15142b6400b8eee005400e806f043e0cb4161827f05660084000954109fe1f7c0c8908d045a0014003803b0022002c7b085b700fa557401f8642803b0054196908d0eee00140008007038a00a49ae88f101f20acc14b829300421f7c0ed803b00223d840054015800239aa008c01518da0074663801115fd00762a78ca68027004c00ac551194d004e0098c6d06de04445b8821307ce20843d9801507322bfc61d814f02d209341fc85050d12) (q (ReplayFast.packedGroup 2 0xb4c002855100060004846832d000e010c47881f6800700e40ad8115000a0c5c0648db100050016000813f000a153c44780ab001203b40034009800a153c00080db111d001e00180070016004a002c00306de001c002908d001e0c7c1d18009017203e41e8800d00a603ac03680110a3e05dc8bd82cb096a) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33847 : (runProg 6 (evenMask 217) (s33847,get4 s33847 0) p33847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h38 h52 h76 h84 h86 h88 h94 h96 h99 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7255,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4584,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1733 u38 38),(R Z5491 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2768,Z6623,Z2768,Z2768⟩⟩,⟨⟨(R u20 Z161 20),Z3726,(R (R Z7454 u99 99) u104 104),(R u20 Z161 20)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨(R u110 Z1967 110),(R (R Z5725 u96 96) u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2984,Z6791,Z2984,Z2984⟩⟩,⟨⟨Z354,(R Z4024 u106 106),Z7762,Z354⟩,⟨Z1285,(R Z5019 u76 76),Z1285,Z1285⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5844 u106 106),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4326 u96 96),Z579,Z579⟩,⟨(R u20 Z1403 20),(R Z5163 u38 38),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2532 113),Z6186,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7113,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,Z7278,(R u65 Z27 65)⟩,⟨Z811,(R Z4618 u38 38),Z811,Z811⟩,⟨Z1775,(R Z5558 u38 38),Z1775,Z1775⟩,⟨(R Z2802 u86 86),Z6716,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,Z7596,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z4911 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R Z5754 u38 38) u106 106),(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R Z2028 u99 99) u104 104) u111 111)⟩,⟨(R Z3017 u106 106),Z6843,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4088 u38 38) u76 76),(R Z7822 u104 104),(R Z401 u104 104)⟩,⟨Z1316,(R Z5045 u76 76),Z1316,Z1316⟩,⟨(R u112 Z2274 112),Z5954,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u110 Z3211 110),Z6981,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5344 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R Z7156 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7335,(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4674,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u52 Z1834 52),(R Z5623 u38 38),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2849 127),Z6740,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,(R (R Z7653 u99 99) u104 104),(R Z270 u38 38)⟩,⟨(R u88 Z1161 88),(R (R Z4951 u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2105,Z5781,Z2105,Z2105⟩,⟨Z3068,(R Z6868 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4146 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1333 94),(R Z5083 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2340,(R Z6002 u104 104),Z2340,Z2340⟩,⟨(R u63 Z3237 63),Z7029,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4488 u106 106),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1499,(R (R Z5371 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2607 49),Z6343,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3455,Z7183,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,Z7387,(R u1 Z92 1)⟩,⟨(R Z964 u84 84),Z4732,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5688 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z6762,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7734 u99 99) u104 104),Z300⟩,⟨Z1251,(R (R Z4993 u38 38) u76 76),Z1251,Z1251⟩,⟨Z2151,(R Z5805 u38 38),Z2151,Z2151⟩,⟨Z3120,Z6905,Z3120,Z3120⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4262 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1383,(R (R Z5139 u38 38) u96 96),Z1383,Z1383⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6075 u104 104),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3264,Z7062,Z3264,Z3264⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4544 u96 96),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5389 u38 38) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),Z6539,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7220 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7260 u99 99),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R Z4594 u38 38) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1750,(R Z5514 u106 106),Z1750,Z1750⟩,⟨(R Z2777 u38 38),(R Z6647 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3738,(R Z7473 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1037,(R Z4861 u106 106),Z1037,Z1037⟩,⟨(R Z1973 u104 104),(R (R Z5732 u96 96) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2992,Z6817,Z2992,Z2992⟩⟩,⟨⟨(R Z374 u24 24),(R Z4052 u76 76),(R (R Z7776 u99 99) u104 104),(R Z374 u24 24)⟩,⟨Z1290,(R (R Z5023 u38 38) u76 76),Z1290,Z1290⟩,⟨Z2245,(R Z5852 u106 106),Z2245,Z2245⟩,⟨Z3177,(R Z6939 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z586,(R Z4336 u38 38),Z586,Z586⟩,⟨Z1407,(R Z5176 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2536 113),(R Z6199 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7129,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7292,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4626,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R (R Z5601 u96 96) u106 106),Z1789,Z1789⟩,⟨Z2806,Z6723,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7616 u104 104),(R u65 Z226 65)⟩,⟨Z1086,(R Z4919 u76 76),Z1086,Z1086⟩,⟨Z2040,(R Z5759 u38 38),Z2040,Z2040⟩,⟨(R u63 Z3024 63),(R Z6850 u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4098 u76 76),Z7835,(R u1 Z414 1)⟩,⟨(R u94 Z1321 94),(R Z5055 u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2295,Z5963,Z2295,Z2295⟩,⟨(R u110 Z3215 110),Z6995,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4444 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,(R Z5349 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2572 113),Z6255,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,Z7162,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7341,(R u65 Z64 65)⟩,⟨(R u20 Z922 20),Z4688,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,(R Z5637 u106 106),Z1859,Z1859⟩,⟨Z2859,Z6746,Z2859,Z2859⟩⟩,⟨⟨Z275,Z3861,(R Z7660 u104 104),Z275⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4969 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2130 u106 106),Z5788,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u52 Z3086 52),Z6877,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z460,(R Z4154 u38 38),Z460,Z460⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6011,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3247 63),Z7041,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4514 u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u94 Z1545 94),(R (R Z5375 u86 86) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2635 113),Z6443,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,Z7192,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7422,(R u65 Z115 65)⟩,⟨Z969,(R (R Z4740 u76 76) u96 96),Z969,Z969⟩,⟨Z1907,(R Z5711 u96 96),Z1907,Z1907⟩,⟨(R u113 Z2952 113),(R Z6770 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3885,(R Z7741 u104 104),(R u15 Z318 15)⟩,⟨Z1259,(R (R Z5004 u76 76) u96 96),Z1259,Z1259⟩,⟨(R Z2159 u46 46),(R Z5810 u38 38),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3124,(R Z6910 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4276 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R Z5148 u38 38),Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6102,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7075 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4552 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5401 u86 86) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,(R Z7229 u99 99),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7266,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4602 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1759 u106 106),(R Z5540 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2782,Z6667,Z2782,Z2782⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3763,(R Z7569 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨Z1048,(R Z4868 u38 38),Z1048,Z1048⟩,⟨Z1981,(R Z5738 u96 96),Z1981,Z1981⟩,⟨Z3004,(R Z6822 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z379 u24 24),(R Z4066 u76 76),(R Z7782 u99 99),(R Z379 u24 24)⟩,⟨Z1297,(R (R Z5028 u38 38) u76 76),Z1297,Z1297⟩,⟨Z2252,Z5866,Z2252,Z2252⟩,⟨(R Z3199 u30 30),(R Z6964 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z590,Z4366,Z590,Z590⟩,⟨(R u20 Z1411 20),(R (R Z5318 u38 38) u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2540 113),(R Z6206 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7135,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7300 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4644,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 Z1821 52),(R Z5607 u96 96),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3820,(R Z7643 u99 99),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2053 u38 38),(R Z5768 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3049 127),(R Z6856 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1325 94),(R Z5075 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2318 u46 46),Z5982,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 (R u94 Z3219 94) 110),(R (R Z7002 u99 99) u104 104),(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨Z669,Z4462,Z669,Z669⟩,⟨(R Z1471 u30 30),(R Z5360 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2576 113),Z6270,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3433,Z7173,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7356,(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z4701,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5654 u38 38) u96 96),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z2883 u24 24),Z6751,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z286,Z3868,(R Z7671 u104 104),Z286⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4981 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2135,(R Z5795 u38 38),Z2135,Z2135⟩,⟨Z3101,Z6891,Z3101,Z3101⟩⟩,⟨⟨Z474,Z4168,Z474,Z474⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨(R u112 (R u110 Z2389 110) 112),Z6034,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u127 Z3252 127),(R Z7046 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4522 u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5380 u86 86),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u52 (R u20 Z2656 20) 52),(R Z6458 u99 99),(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7427 u104 104),(R u65 Z128 65)⟩,⟨(R u20 Z978 20),(R Z4749 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1922,(R Z5716 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2958 113),Z6774,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3980,(R Z7748 u104 104),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z5009 u76 76) u96 96),Z1264,Z1264⟩,⟨Z2212,(R Z5817 u106 106),Z2212,Z2212⟩,⟨(R u63 Z3139 63),Z6916,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4284 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1395,Z5154,Z1395,Z1395⟩,⟨(R u49 Z2524 49),Z6139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z7098 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4560,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6582 u99 99),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7272 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4611 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u106 106),Z5548,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2793,Z6686,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z199 1),Z3771,Z7573,(R u1 Z199 1)⟩,⟨Z1065,Z4896,Z1065,Z1065⟩,⟨Z2002,(R Z5746 u96 96),Z2002,Z2002⟩,⟨Z3013,Z6828,Z3013,Z3013⟩⟩,⟨⟨Z390,(R (R Z4078 u76 76) u96 96),Z7807,Z390⟩,⟨Z1304,(R (R Z5037 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2262,Z5903,Z2262,Z2262⟩,⟨(R (R Z3203 u30 30) u46 46),Z6974,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4396 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1424,(R Z5337 u86 86),Z1424,Z1424⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6214,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7330,(R u1 Z40 1)⟩,⟨(R u20 Z877 20),(R Z4664 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u52 Z1828 52),Z5612,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3842,Z7647,Z247⟩,⟨(R Z1154 u24 24),(R (R Z4946 u76 76) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,(R Z5773 u106 106),Z2086,Z2086⟩,⟨(R u127 Z3057 127),Z6862,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5079 u38 38) u86 86),Z1329,Z1329⟩,⟨(R u110 Z2328 110),(R Z5995 u99 99),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 (R u94 Z3223 94) 110),(R Z7020 u104 104),(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R Z692 u30 30),Z4474,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1481 94),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6290,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3439,(R Z7179 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7371,Z87⟩,⟨Z937,Z4708,Z937,Z937⟩,⟨(R Z1892 u38 38),(R Z5663 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,Z6756,Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z3876,Z7677,(R Z296 u86 86)⟩,⟨Z1239,(R Z4988 u76 76),Z1239,Z1239⟩,⟨Z2144,(R (R Z5800 u38 38) u106 106),Z2144,Z2144⟩,⟨Z3113,Z6900,Z3113,Z3113⟩⟩,⟨⟨Z484,Z4186,Z484,Z484⟩,⟨Z1376,Z5126,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4532 u96 96),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5384 u38 38) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6467 u104 104),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3495,Z7215,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3721,Z7433,(R u20 Z149 20)⟩,⟨(R u52 (R u20 Z985 20) 52),(R Z4759 u38 38),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z1957,(R (R Z5720 u38 38) u96 96),Z1957,Z1957⟩,⟨Z2976,Z6783,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z4010,Z7754,(R u79 Z343 79)⟩,⟨Z1274,(R (R Z5014 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2225,Z5831,Z2225,Z2225⟩,⟨(R u127 Z3153 127),(R Z6923 u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4302 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1399 20),(R (R Z5158 u38 38) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2528 113),Z6170,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7109 u99 99),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4572,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6603 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,Z7249,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,Z7256,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4586,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1735 u38 38),Z5501,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2771,(R Z6631 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z163,Z3733,(R Z7459 u99 99),Z163⟩,⟨Z1025,(R Z4849 u96 96),Z1025,Z1025⟩,⟨(R u110 Z1968 110),(R Z5727 u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2989,Z6792,Z2989,Z2989⟩⟩,⟨⟨Z364,Z4040,Z7768,Z364⟩,⟨Z1286,(R Z5020 u76 76),Z1286,Z1286⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5845 u106 106),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨(R u127 Z3165 127),Z6934,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R Z4328 u96 96),Z580,Z580⟩,⟨Z1404,(R Z5164 u38 38),Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z7116,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7282,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4620 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R Z5589 u38 38),Z1783,Z1783⟩,⟨(R Z2803 u86 86),Z6719,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z218,Z3795,(R Z7597 u99 99),Z218⟩,⟨Z1075,(R (R Z4912 u38 38) u76 76),Z1075,Z1075⟩,⟨(R (R Z2029 u99 99) u111 111),(R Z5755 u38 38),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,⟨Z3018,Z6846,Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z4092 u76 76),(R Z7825 u104 104),Z406⟩,⟨Z1317,(R Z5048 u76 76),Z1317,Z1317⟩,⟨Z2276,Z5955,Z2276,Z2276⟩,⟨(R u94 Z3212 94),(R Z6992 u99 99),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5345 u86 86) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7157 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7336 u104 104),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),Z4676,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u52 Z1835 52),(R Z5624 u38 38),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u127 Z2850 127),(R Z6741 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3858,(R Z7655 u99 99),(R Z271 u38 38)⟩,⟨(R u88 Z1162 88),(R Z4964 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z5782,Z2107,Z2107⟩,⟨Z3071,Z6869,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4148 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1334,(R Z5085 u86 86),Z1334,Z1334⟩,⟨(R Z2347 u111 111),(R Z6003 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3239 63),Z7030,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4490,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u94 Z1532 94),(R (R Z5372 u86 86) u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2609 49),Z6410,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,Z7186,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,Z7390,(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z4733 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨(R u113 Z2943 113),Z6763,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7736 u99 99),(R u15 Z308 15)⟩,⟨Z1254,(R Z5000 u76 76),Z1254,Z1254⟩,⟨Z2152,(R Z5806 u38 38),Z2152,Z2152⟩,⟨(R Z3121 u116 116),Z6907,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4270 u86 86) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1387,(R Z5145 u96 96),Z1387,Z1387⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6082,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3265 63),Z7066,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4546 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5394 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6543 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7225,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7263 u99 99),(R u1 Z12 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z4596 u38 38) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1751,Z5519,Z1751,Z1751⟩,⟨(R Z2778 u38 38),(R Z6649 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z189 u76 76),Z3739,Z7478,(R Z189 u76 76)⟩,⟨Z1038,Z4863,Z1038,Z1038⟩,⟨Z1977,(R (R Z5735 u96 96) u106 106),Z1977,Z1977⟩,⟨Z2995,Z6819,Z2995,Z2995⟩⟩,⟨⟨Z375,(R (R Z4058 u76 76) u86 86),(R (R Z7777 u99 99) u104 104),Z375⟩,⟨Z1291,(R (R Z5024 u38 38) u76 76),Z1291,Z1291⟩,⟨Z2246,Z5854,Z2246,Z2246⟩,⟨Z3182,Z6941,Z3182,Z3182⟩⟩,⟨⟨Z587,(R Z4342 u106 106),Z587,Z587⟩,⟨(R u20 Z1408 20),Z5178,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2537 113),Z6202,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7130 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7295,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4628,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,(R Z5603 u96 96),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z6724 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7617 u104 104),(R u65 Z227 65)⟩,⟨Z1095,(R Z4920 u76 76),Z1095,Z1095⟩,⟨Z2049,(R Z5760 u38 38),Z2049,Z2049⟩,⟨(R u63 Z3025 63),(R Z6851 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4100 u76 76),Z7836,(R u1 Z415 1)⟩,⟨Z1322,(R Z5056 u76 76),Z1322,Z1322⟩,⟨Z2312,Z5966,Z2312,Z2312⟩,⟨(R u94 Z3216 94),Z6996,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4446,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,(R Z5350 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2573 113),(R Z6258 u99 99),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,Z7165,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7342,(R u65 Z65 65)⟩,⟨(R u20 Z923 20),Z4690,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5644,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2860 52),Z6747,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z277,Z3863,Z7662,Z277⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4970 u38 38) u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R (R Z5789 u38 38) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u52 Z3091 52),Z6883,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨Z465,(R Z4156 u38 38),Z465,Z465⟩,⟨Z1356,(R Z5093 u38 38),Z1356,Z1356⟩,⟨(R u110 Z2382 110),Z6022,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3248 127),Z7043,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4516 u96 96),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5376 u86 86),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6446,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3463,(R Z7193 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7424,(R u65 Z116 65)⟩,⟨(R u20 Z972 20),(R Z4741 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1918,(R Z5712 u96 96),Z1918,Z1918⟩,⟨(R u113 Z2953 113),Z6771,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,Z7742,(R u15 Z320 15)⟩,⟨Z1260,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1260,Z1260⟩,⟨Z2189,(R Z5814 u38 38),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6911,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4278 u38 38) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R Z5150 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6106,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4553 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u30 30),(R Z5405 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2731 113),(R Z6571 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,Z7230,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7267,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4604 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1760 u106 106),(R Z5542 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2787,Z6669,Z2787,Z2787⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3765,Z7570,(R (R Z193 u76 76) u84 84)⟩,⟨Z1049,(R (R Z4869 u38 38) u106 106),Z1049,Z1049⟩,⟨Z1984,(R Z5741 u96 96),Z1984,Z1984⟩,⟨Z3006,Z6823,Z3006,Z3006⟩⟩,⟨⟨Z380,(R Z4070 u76 76),(R Z7786 u99 99),Z380⟩,⟨Z1298,(R Z5031 u76 76),Z1298,Z1298⟩,⟨Z2256,Z5883,Z2256,Z2256⟩,⟨(R (R Z3200 u30 30) u46 46),Z6970,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z591,Z4368,Z591,Z591⟩,⟨(R u20 Z1412 20),(R Z5327 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2541,(R Z6207 u104 104),Z2541,Z2541⟩,⟨Z3366,Z7136,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7305,(R u1 Z37 1)⟩,⟨Z864,Z4648,Z864,Z864⟩,⟨(R u52 Z1824 52),(R Z5608 u38 38),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2829,Z6731,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7644,(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4942 u76 76) u86 86),Z1129,Z1129⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5769 u106 106),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u127 Z3050 127),Z6857,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4114 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1326 94),(R Z5076 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2319 u46 46),Z5990,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3220 110),(R Z7004 u99 99),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R u94 Z1478 94),(R (R Z5363 u86 86) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2577 113),Z6274,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,Z7175,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7360,(R u65 Z69 65)⟩,⟨Z934,Z4703,Z934,Z934⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5656 u96 96) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u88 Z2889 88),Z6752,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z288,Z3873,(R Z7672 u104 104),Z288⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4982 u38 38) u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2138,(R (R Z5796 u38 38) u106 106),Z2138,Z2138⟩,⟨Z3107,(R Z6894 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨Z1370,(R Z5118 u38 38),Z1370,Z1370⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6035,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3253 127),Z7047,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4524 u96 96),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5381 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u52 Z2664 52),Z6462,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3488,Z7197,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3716,Z7428,(R Z139 u99 99)⟩,⟨(R u52 (R u20 Z979 20) 52),(R Z4752 u86 86),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨Z1923,(R (R Z5717 u38 38) u96 96),Z1923,Z1923⟩,⟨Z2961,Z6777,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R Z3986 u86 86),(R Z7749 u104 104),(R u79 Z335 79)⟩,⟨Z1265,(R (R Z5010 u76 76) u96 96),Z1265,Z1265⟩,⟨Z2214,(R Z5818 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z6917,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4286 u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1396 20),Z5155,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2525 113),(R Z6143 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7100 u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4564 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6583 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7236,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7273 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4612 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R Z5551 u38 38),Z1770,Z1770⟩,⟨Z2796,Z6713,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z7576,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R (R Z4905 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R Z5750 u96 96),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R Z3014 u106 106),(R Z6839 u99 99),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4080 u76 76) u96 96),Z7810,(R u88 Z391 88)⟩,⟨Z1308,(R (R Z5039 u76 76) u106 106),Z1308,Z1308⟩,⟨(R Z2263 u48 48),Z5907,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3208,(R Z6975 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z632 15),Z4420,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5341 u86 86) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6226,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3378,Z7151,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7331,(R u1 Z41 1)⟩,⟨Z889,(R Z4668 u106 106),Z889,Z889⟩,⟨(R u52 Z1830 52),Z5614,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,Z3847,Z7650,Z261⟩,⟨(R u88 Z1156 88),(R (R Z4947 u76 76) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,Z5777,Z2090,Z2090⟩,⟨(R u127 Z3061 127),(R Z6863 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R Z5080 u86 86),Z1330,Z1330⟩,⟨(R u110 Z2329 110),Z5998,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3232 63),(R Z7021 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4476,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u94 Z1482 94),(R (R Z5367 u86 86) u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6311,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3451,Z7180,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R Z7378 u104 104),Z88⟩,⟨Z943,Z4724,Z943,Z943⟩,⟨(R Z1893 u38 38),Z5667,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6757 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3877,Z7680,(R Z297 u86 86)⟩,⟨Z1241,(R Z4989 u76 76),Z1241,Z1241⟩,⟨Z2145,(R (R Z5801 u38 38) u106 106),Z2145,Z2145⟩,⟨Z3116,Z6901,Z3116,Z3116⟩⟩,⟨⟨(R Z506 u76 76),Z4188,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1377,Z5128,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6063,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4534 u96 96),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5385 u38 38) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2668 52),Z6474,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3496,Z7217,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3722,(R Z7444 u99 99),(R u20 Z158 20)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4789 u86 86),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u110 Z1958 110),(R (R Z5722 u38 38) u96 96),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2977,(R Z6784 u99 99),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4012,Z7757,(R u79 Z344 79)⟩,⟨Z1280,(R Z5015 u76 76),Z1280,Z1280⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5838 u106 106),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R u127 Z3154 127),Z6924,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R Z4306 u86 86),Z567,Z567⟩,⟨Z1400,(R Z5159 u38 38),Z1400,Z1400⟩,⟨(R u113 Z2529 113),Z6174,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7110,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4577,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5457 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6607,Z2750,Z2750⟩,⟨Z3553,(R Z7250 u104 104),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7257 u99 99),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4590 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z5509,Z1736,Z1736⟩,⟨(R Z2774 u38 38),(R Z6635 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z174,Z3735,Z7466,Z174⟩,⟨Z1027,(R Z4857 u96 96),Z1027,Z1027⟩,⟨Z1969,(R Z5729 u96 96),Z1969,Z1969⟩,⟨Z2990,(R Z6811 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z366,Z4048,(R (R Z7769 u99 99) u104 104),Z366⟩,⟨Z1287,(R (R Z5021 u38 38) u76 76),Z1287,Z1287⟩,⟨Z2242,(R Z5850 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3166 127),Z6936,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,Z4332,Z581,Z581⟩,⟨(R u20 Z1405 20),Z5167,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2534 113),Z6195,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z7117,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7285,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4621 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1786,(R Z5598 u96 96),Z1786,Z1786⟩,⟨(R Z2804 u86 86),Z6721,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7604 u99 99),(R u65 Z221 65)⟩,⟨Z1082,(R Z4916 u76 76),Z1082,Z1082⟩,⟨Z2036,(R Z5756 u38 38),Z2036,Z2036⟩,⟨(R u63 Z3019 63),Z6847,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4094 u76 76) u106 106),(R Z7826 u104 104),(R u1 Z408 1)⟩,⟨(R u94 Z1319 94),(R Z5049 u76 76),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u112 Z2285 112),Z5958,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z6993,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5346 u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z7158,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,Z7337,(R u65 Z62 65)⟩,⟨(R Z915 u86 86),Z4684,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u52 Z1837 52),(R Z5635 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u127 Z2852 127),Z6742,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3859,(R Z7658 u99 99),(R Z272 u38 38)⟩,⟨Z1181,(R Z4966 u76 76),Z1181,Z1181⟩,⟨Z2108,Z5786,Z2108,Z2108⟩,⟨(R u52 Z3082 52),Z6873,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,⟨Z1338,(R Z5086 u86 86),Z1338,Z1338⟩,⟨(R u112 (R u110 Z2376 110) 112),Z6006,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u63 Z3241 63),Z7037,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,Z4506,Z702,Z702⟩,⟨(R u94 Z1533 94),(R (R Z5373 u38 38) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2610 49),(R Z6423 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7187,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,Z7411,(R u1 Z101 1)⟩,⟨(R Z966 u84 84),(R (R Z4735 u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R (R Z5708 u38 38) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2946 113),Z6764,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7739 u99 99),(R u15 Z309 15)⟩,⟨Z1256,(R (R Z5002 u76 76) u96 96),Z1256,Z1256⟩,⟨Z2156,(R Z5808 u38 38),Z2156,Z2156⟩,⟨(R Z3122 u116 116),(R Z6908 u99 99),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4272 u86 86) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1388,(R Z5146 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2510 49),Z6083,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4548 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5397 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,Z7226,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,(R Z7264 u99 99),(R u1 Z14 1)⟩,⟨Z758,(R Z4598 u38 38),Z758,Z758⟩,⟨Z1754,(R Z5532 u96 96),Z1754,Z1754⟩,⟨(R Z2779 u38 38),(R Z6651 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z190 u84 84),Z3741,Z7481,(R Z190 u84 84)⟩,⟨Z1044,Z4865,Z1044,Z1044⟩,⟨Z1978,(R (R Z5736 u96 96) u106 106),Z1978,Z1978⟩,⟨Z2998,(R Z6820 u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4060 u76 76) u86 86),(R (R Z7780 u99 99) u104 104),(R Z377 u24 24)⟩,⟨Z1292,(R (R Z5026 u38 38) u76 76),Z1292,Z1292⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨Z3188,Z6959,Z3188,Z3188⟩⟩,⟨⟨Z588,(R Z4344 u106 106),Z588,Z588⟩,⟨(R u20 Z1409 20),(R (R Z5316 u86 86) u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2538 113),Z6203,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7131,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7297,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4632,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1818,(R Z5605 u96 96),Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z6726,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7622,(R u65 Z232 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4938 u76 76) u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z5761 u106 106),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u63 Z3037 63),(R Z6854 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4102 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,(R Z5073 u86 86),Z1323,Z1323⟩,⟨(R Z2316 u46 46),Z5970,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3217 110),Z6999,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1469 u30 30),(R Z5351 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2574 113),Z6262,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3420,Z7166,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7354,(R u65 Z66 65)⟩,⟨(R u20 Z924 20),Z4692,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5645,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u52 Z2871 52),Z6748,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z282,Z3864,Z7665,Z282⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4977 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5791 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,Z6884,Z3094,Z3094⟩⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨Z1364,Z5105,Z1364,Z1364⟩,⟨(R u110 Z2383 110),Z6023,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3249 127),(R Z7044 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4518 u38 38) u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5377 u86 86),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u52 Z2652 52),Z6453,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3464,Z7194,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7425 u99 99),(R u65 Z117 65)⟩,⟨(R u20 Z973 20),(R (R Z4742 u38 38) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1919,(R Z5714 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R Z6772 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3946 u106 106),Z7746,(R u79 Z328 79)⟩,⟨Z1261,(R (R Z5006 u76 76) u96 96),Z1261,Z1261⟩,⟨Z2191,(R Z5815 u38 38),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6912,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4280 u38 38) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5151,Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7095,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4554 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5406 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2732 113),(R (R Z6575 u99 99) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,(R Z7231 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7270,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4609 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1761,(R Z5544 u106 106),Z1761,Z1761⟩,⟨Z2790,Z6682,Z2790,Z2790⟩⟩,⟨⟨Z194,Z3767,(R Z7571 u104 104),Z194⟩,⟨Z1063,(R Z4874 u38 38),Z1063,Z1063⟩,⟨Z1989,(R Z5744 u96 96),Z1989,Z1989⟩,⟨Z3009,Z6824,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z382 88),(R Z4074 u76 76),(R Z7802 u104 104),(R u88 Z382 88)⟩,⟨Z1302,(R Z5034 u76 76),Z1302,Z1302⟩,⟨Z2257,Z5887,Z2257,Z2257⟩,⟨(R (R Z3201 u30 30) u46 46),Z6972,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z618,Z4370,Z618,Z618⟩,⟨Z1413,(R (R Z5329 u86 86) u96 96),Z1413,Z1413⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6210,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3372,(R Z7139 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7320,(R u1 Z38 1)⟩,⟨(R u20 Z875 20),(R Z4652 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1825,(R Z5610 u106 106),Z1825,Z1825⟩,⟨(R u127 Z2834 127),Z6732,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R Z7645 u104 104),(R u65 Z239 65)⟩,⟨Z1148,(R (R (R Z4943 u38 38) u76 76) u86 86),Z1148,Z1148⟩,⟨Z2083,(R Z5771 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6858,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4116 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1327 94),(R (R Z5077 u86 86) u96 96),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u110 Z2326 110),Z5991,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u94 Z3221 94),(R Z7007 u99 99),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z676,(R Z4470 u96 96),Z676,Z676⟩,⟨(R u94 Z1479 94),(R (R (R Z5364 u38 38) u86 86) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2593 u116 116),Z6286,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3436,Z7176,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7361,(R u65 Z70 65)⟩,⟨Z935,Z4704,Z935,Z935⟩,⟨Z1871,(R Z5658 u96 96),Z1871,Z1871⟩,⟨(R u88 Z2900 88),Z6754,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3874,Z7673,(R Z294 u86 86)⟩,⟨Z1235,(R (R Z4984 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2139,(R (R Z5797 u38 38) u106 106),Z2139,Z2139⟩,⟨Z3109,Z6895,Z3109,Z3109⟩⟩,⟨⟨Z478,Z4178,Z478,Z478⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨(R u110 Z2394 110),Z6038,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3254 127),Z7048,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4528 u96 96) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R Z5382 u38 38) u86 86),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6465 u104 104),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3491,Z7200,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7429,Z141⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4757 u96 96),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u110 Z1955 110),(R (R (R Z5718 u38 38) u96 96) u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2965,Z6778,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R Z7752 u104 104),(R u79 Z340 79)⟩,⟨Z1267,(R (R Z5011 u76 76) u96 96),Z1267,Z1267⟩,⟨Z2218,(R Z5821 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z6920,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4290 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1397,Z5156,Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z6150,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7106,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4568,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6595 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,Z7237,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7276 u104 104),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4614 u38 38),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1771,(R (R Z5552 u38 38) u106 106),Z1771,Z1771⟩,⟨Z2800,Z6714,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z7577,(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z4908 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2025 u99 99) u104 104) u111 111),(R Z5752 u96 96),(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z2025 u99 99) u104 104) u111 111)⟩,⟨(R Z3015 u106 106),(R Z6841 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4084 u76 76),Z7811,(R u88 Z393 88)⟩,⟨(R Z1314 u30 30),(R (R Z5040 u76 76) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2264 u48 48),Z5931,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u110 Z3209 110),Z6977,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5342 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2546 49),Z6227,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7152 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7333,(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4670 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1831,Z5615,Z1831,Z1831⟩,⟨(R u127 Z2846 127),Z6738,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z268,Z3848,Z7651,Z268⟩,⟨(R u88 Z1158 88),(R (R Z4949 u76 76) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,Z5778,Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z6864 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1331 94),(R (R Z5081 u86 86) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u110 Z2330 110),Z5999,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3233 63),Z7022,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4478 u38 38),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u94 Z1483 94),(R (R Z5368 u86 86) u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6322 u104 104),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3452,(R Z7181 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R Z7381 u104 104),(R u1 Z89 1)⟩,⟨Z960,Z4726,Z960,Z960⟩,⟨(R Z1894 u38 38),Z5669,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6758,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3878,Z7681,(R Z298 u86 86)⟩,⟨Z1242,(R Z4990 u76 76),Z1242,Z1242⟩,⟨Z2146,(R Z5802 u38 38),Z2146,Z2146⟩,⟨(R Z3118 u116 116),Z6902,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4254 u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,(R Z5129 u38 38),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6067 u99 99),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4536 u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5387 u38 38) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6490,Z2700,Z2700⟩,⟨Z3498,(R Z7218 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3724,(R Z7446 u104 104),Z159⟩,⟨(R u52 (R u20 Z990 20) 52),(R Z4796 u86 86),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨(R u110 Z1959 110),(R (R Z5723 u38 38) u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2978,Z6785,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z4014 u38 38),Z7758,(R u79 Z346 79)⟩,⟨Z1282,(R Z5016 u76 76),Z1282,Z1282⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5840 u106 106),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨(R u127 Z3162 127),(R Z6925 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,(R Z4308 u86 86),Z568,Z568⟩,⟨Z1401,(R Z5160 u38 38),Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z6182,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7111 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4579,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5462 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6610,Z2753,Z2753⟩,⟨Z3557,Z7251,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z7258 u99 99) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R Z4592 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R Z5510 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6645 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z180,Z3737,(R Z7472 u104 104),Z180⟩,⟨Z1032,(R Z4859 u38 38),Z1032,Z1032⟩,⟨(R u110 Z1970 110),(R Z5730 u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2991,Z6816,Z2991,Z2991⟩⟩,⟨⟨Z368,(R Z4050 u76 76),(R Z7775 u99 99),Z368⟩,⟨Z1288,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1288,Z1288⟩,⟨Z2244,(R Z5851 u106 106),Z2244,Z2244⟩,⟨Z3175,(R Z6937 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z585,(R Z4334 u38 38),Z585,Z585⟩,⟨Z1406,(R Z5175 u106 106),Z1406,Z1406⟩,⟨(R u113 Z2535 113),(R Z6198 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,(R Z7128 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7286,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4624 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R (R Z5599 u38 38) u96 96),Z1788,Z1788⟩,⟨(R Z2805 u86 86),(R Z6722 u99 99),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R Z7612 u104 104),(R u65 Z225 65)⟩,⟨Z1083,(R Z4918 u76 76),Z1083,Z1083⟩,⟨Z2037,(R Z5758 u38 38),Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R (R Z6849 u99 99) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4096 u76 76) u106 106),(R Z7832 u104 104),(R u1 Z411 1)⟩,⟨(R u94 Z1320 94),(R Z5054 u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5962,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3214,(R Z6994 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R Z4442 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,(R Z5347 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6254,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7338,(R u65 Z63 65)⟩,⟨Z917,Z4686,Z917,Z917⟩,⟨(R u52 Z1838 52),(R Z5636 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2855,Z6743,Z2855,Z2855⟩⟩,⟨⟨(R Z273 u38 38),Z3860,(R Z7659 u99 99),(R Z273 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z4968 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,Z5787,Z2109,Z2109⟩,⟨(R u52 Z3085 52),Z6876,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6010,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3242 63),Z7038,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4512,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1536 94),(R Z5374 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2633 113),Z6430,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z7416 u104 104),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z4738 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,(R (R Z5710 u96 96) u106 106),Z1906,Z1906⟩,⟨(R u113 Z2947 113),Z6767,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,(R Z7740 u99 99),(R u15 Z315 15)⟩,⟨Z1257,(R (R (R Z5003 u38 38) u76 76) u96 96),Z1257,Z1257⟩,⟨(R Z2158 u46 46),(R Z5809 u38 38),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3123 u116 116),Z6909,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z512,(R Z4274 u86 86),Z512,Z512⟩,⟨Z1389,(R Z5147 u96 96),Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z6095,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7070,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4550 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5400 u86 86) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7228,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7265 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4600 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1757,(R (R Z5533 u38 38) u96 96),Z1757,Z1757⟩,⟨Z2781,Z6654,Z2781,Z2781⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3756,Z7568,(R (R Z191 u76 76) u84 84)⟩,⟨Z1046,Z4867,Z1046,Z1046⟩,⟨Z1980,(R (R Z5737 u96 96) u106 106),Z1980,Z1980⟩,⟨Z3002,Z6821,Z3002,Z3002⟩⟩,⟨⟨(R Z378 u24 24),(R Z4062 u76 76),(R (R Z7781 u99 99) u104 104),(R Z378 u24 24)⟩,⟨Z1296,(R (R Z5027 u38 38) u76 76),Z1296,Z1296⟩,⟨Z2251,Z5856,Z2251,Z2251⟩,⟨(R Z3198 u46 46),Z6961,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z589,Z4350,Z589,Z589⟩,⟨Z1410,(R Z5317 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2539 113),(R Z6205 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,Z7132,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7298 u99 99),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4640,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1819,(R Z5606 u96 96),Z1819,Z1819⟩,⟨(R u63 Z2823 63),Z6729,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,Z7632,(R u65 Z233 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4939 u76 76) u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5765,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 Z3045 127),(R Z6855 u99 99),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4104 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1324,(R Z5074 u86 86),Z1324,Z1324⟩,⟨(R Z2317 u46 46),Z5978,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u94 Z3218 94),Z7000,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4460,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1470 u30 30),(R (R Z5352 u86 86) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2575 113),(R Z6266 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,Z7172,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R Z7355 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z925 20),Z4698,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5650,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2876 52),Z6749,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z284,Z3866,(R Z7668 u104 104),Z284⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4980 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2134 u106 106),(R Z5793 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,Z6889,Z3100,Z3100⟩⟩,⟨⟨Z472,(R Z4164 u106 106),Z472,Z472⟩,⟨Z1366,(R Z5116 u96 96),Z1366,Z1366⟩,⟨(R u112 (R u110 Z2388 110) 112),Z6026,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u127 Z3250 127),Z7045,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z4520 u38 38) u96 96),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5379 u86 86),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6455,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3465,(R Z7195 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7426,(R u65 Z126 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z4744 u76 76) u106 106),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1920,(R Z5715 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2956 113),Z6773,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),Z7747,(R u79 Z331 79)⟩,⟨Z1262,(R (R Z5007 u76 76) u96 96),Z1262,Z1262⟩,⟨Z2204,(R Z5816 u38 38),Z2204,Z2204⟩,⟨(R u63 Z3136 63),Z6915,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4282 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨(R u49 Z2521 49),(R Z6135 u99 99),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),Z7097,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4556 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,(R Z5409 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R Z6579 u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7271,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4610 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1762 u106 106),Z5546,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2791,Z6683,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7572,(R u1 Z195 1)⟩,⟨Z1064,(R Z4875 u38 38),Z1064,Z1064⟩,⟨Z1993,(R Z5745 u96 96),Z1993,Z1993⟩,⟨(R Z3012 u106 106),Z6827,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4076 u76 76),Z7803,(R u88 Z385 88)⟩,⟨Z1303,(R (R Z5036 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2258,Z5895,Z2258,Z2258⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6973 u99 99),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z621 15),Z4384,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u20 Z1414 20),(R Z5330 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6211,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3373,(R Z7144 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7325 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z876 20),(R Z4656 u106 106),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u52 Z1826 52),Z5611,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3830,Z7646,Z244⟩,⟨(R Z1153 u24 24),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5772 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z6861,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4118 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R Z5078 u86 86),Z1328,Z1328⟩,⟨(R u110 Z2327 110),(R Z5994 u99 99),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 (R u94 Z3222 94) 110),(R Z7017 u104 104),(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨Z682,(R Z4472 u96 96),Z682,Z682⟩,⟨(R u94 Z1480 94),(R (R Z5365 u86 86) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z6287,Z2594,Z2594⟩,⟨Z3437,Z7178,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R Z7368 u99 99),(R u65 Z71 65)⟩,⟨Z936,Z4706,Z936,Z936⟩,⟨Z1885,(R Z5661 u96 96),Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6755 u99 99),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z295,Z3875,Z7676,Z295⟩,⟨Z1236,(R Z4986 u76 76),Z1236,Z1236⟩,⟨Z2140,(R (R Z5799 u38 38) u106 106),Z2140,Z2140⟩,⟨Z3110,Z6896,Z3110,Z3110⟩⟩,⟨⟨Z483,Z4184,Z483,Z483⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6039,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u127 Z3256 127),Z7051,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4530 u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1553,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1553,Z1553⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6466 u104 104),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3493,Z7201,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3719,Z7432,(R u20 Z147 20)⟩,⟨(R u20 Z984 20),Z4758,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1956,(R (R Z5719 u38 38) u96 96),Z1956,Z1956⟩,⟨Z2966,Z6781,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),(R Z4008 u96 96),(R Z7753 u104 104),(R u79 Z341 79)⟩,⟨Z1273,(R (R Z5012 u38 38) u76 76),Z1273,Z1273⟩,⟨Z2219,Z5823,Z2219,Z2219⟩,⟨(R u127 Z3152 127),Z6922,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4294 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1398,(R Z5157 u38 38),Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6163,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7108,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4570,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5434 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6599 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R Z7248 u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7277 u104 104),(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4616 u38 38),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1774,(R Z5557 u38 38),Z1774,Z1774⟩,⟨(R Z2801 u86 86),Z6715,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R Z7590 u104 104),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R (R Z4910 u76 76) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5753 u38 38),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3016 u106 106),Z6842,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4086 u38 38) u76 76),(R Z7821 u104 104),(R u88 Z396 88)⟩,⟨(R u94 Z1315 94),(R Z5042 u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u112 Z2273 112),Z5935,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u94 Z3210 94),Z6980,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5343 u38 38) u86 86),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2547 49),Z6230,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7153 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7334 u99 99),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4672 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u52 Z1832 52),(R Z5622 u38 38),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u127 Z2847 127),(R Z6739 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3849,(R Z7652 u99 99),(R Z269 u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z4950 u76 76) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,Z5780,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z6867 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1332 94),(R Z5082 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2339,(R Z6001 u104 104),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7026,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4480 u38 38),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1493,(R (R Z5370 u86 86) u96 96),Z1493,Z1493⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6330,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7382 u104 104),(R u1 Z91 1)⟩,⟨Z961,Z4728,Z961,Z961⟩,⟨(R Z1896 u38 38),(R Z5679 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6759,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3879,Z7687,(R Z299 u86 86)⟩,⟨Z1248,(R (R Z4991 u76 76) u96 96),Z1248,Z1248⟩,⟨Z2150,(R Z5804 u38 38),Z2150,Z2150⟩,⟨(R Z3119 u116 116),Z6904,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4258 u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1382,(R Z5138 u96 96),Z1382,Z1382⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6071,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7061 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4542 u96 96),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5388 u38 38) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),(R Z6535 u99 99),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3512,Z7219,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3725,Z7451,(R u20 Z160 20)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4827 u96 96),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1960,(R (R Z5724 u38 38) u96 96),Z1960,Z1960⟩,⟨Z2981,(R Z6786 u104 104),Z2981,Z2981⟩⟩,⟨⟨Z353,(R Z4016 u38 38),Z7761,Z353⟩,⟨Z1283,(R Z5018 u76 76),Z1283,Z1283⟩,⟨(R Z2238 u111 111),(R Z5841 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3163 127),Z6930,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z577,Z4322,Z577,Z577⟩,⟨(R u20 Z1402 20),(R Z5162 u38 38),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2531 113),Z6185,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),Z4580,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5464 u38 38),Z1712,Z1712⟩,⟨Z2762,Z6611,Z2762,Z2762⟩,⟨Z3559,Z7252,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33847 ok33847)
