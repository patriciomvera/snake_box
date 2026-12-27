import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40043 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424585) (lf 1900648) (lf 90117)) (node (lf 6936696433977169445004) (lf 1008885487810838544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 981877083783725096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8117197971152999383048) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454791) (lf 3416479) (lf 108864805060676) (lf 92918464454791)) (node (lf 2751782921) (lf 927827290380009496) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 819749695282135084) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 900812295390167080) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 927851479636181016) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 954858786031042606) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 134150351650836) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 102265520750650) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 7822239228152575868956) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890978005) (lf 954863184077553718) (lf 123709890978005) (lf 123709890978005)) (node (lf 3375389) (lf 120957688315946) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3424597) (lf 7453367409167124955186) (lf 1335435)) (node (lf 1269911) (lf 8264898028930557345808) (lf 1269911) (lf 1269911)) (node (lf 56630687899719) (lf 981877083783823400) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608430249) (lf 91268592222216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5033271307) (lf 89619861962768) (lf 8117477228414757322822) (lf 5033271307)) (node (lf 1400875) (lf 1008898681950502936) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 963864884029161516) (lf 13893198023) (lf 13893198023)) (node (lf 1675403390463279188) (lf 120955675049996) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 79724190736521) (lf 107213926957100) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 6420223628153316507676) (lf 133603213598867) (lf 133603213598867)) (node (lf 990909030104334484) (lf 981886979388424244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056891) (lf 107762072190996) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345582600) (lf 116553870237760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648939) (lf 900805692481929244) (lf 103916399648939) (lf 103916399648939)) (node (lf 193522637217824) (lf 1008916274136809536) (lf 193522637217824) (lf 193522637217824)) (node (lf 3162407) (lf 103366038880306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9002857885863061717048) (lf 9463472261)) (node (lf 15100813457) (lf 79169132593168) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 7822347321140702724136) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 7748434226463977652232) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143932939) (lf 109962102112280) (lf 127558113624156) (lf 42333143932939)) (node (lf 6862972516324592599178) (lf 927837185984806936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159128375440) (lf 7822347323339725979692) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986667575) (lf 8707709956493916209164) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 954870335063883822) (lf 14161191059) (lf 14161191059)) (node (lf 7852204085) (lf 774704902110019612) (lf 7852204085) (lf 7852204085)) (node (lf 1108003719927611542) (lf 109958679560244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 120956211920916) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 116559171977292) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 8265123215508996046876) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 123152819290176) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 127555697705016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 8707854095871248138296) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 79172353916944) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1044945627757707400) (lf 783720898263105580) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 108860778528776) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743109) (lf 85767007789084) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884139) (lf 900819985864507416) (lf 130304812884139) (lf 130304812884139)) (node (lf 133604958691475) (lf 1008901980485484590) (lf 133604958691475) (lf 133604958691475)) (node (lf 16510779576) (lf 91269397528596) (lf 16510779576) (lf 16510779576))) (node (node (lf 83418980840616371454885892) (lf 123151745310772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 8043564128240474112028) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 119854284357684) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375377) (lf 134151559610406) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 1008922875703066708) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664571351072) (lf 7379481348182792060968) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7852564549) (lf 1008922871206674508) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 129755526299716) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 129757136912476) (lf 155659)) (node (lf 8117414155484147122316) (lf 702640711002193936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 7379517376979811090472) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 89619861536784) (lf 8707773037675025088580) (lf 110510650499205)) (node (lf 7046897705) (lf 1008892084880637976) (lf 7046897705) (lf 7046897705)) (node (lf 59928551710733) (lf 837764092986343468) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 91268860657676) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 954855490918711336) (lf 13892706443) (lf 13892706443)) (node (lf 130853629149326) (lf 113254932774936) (lf 130853629149326) (lf 130853629149326)) (node (lf 12544308438262509764628) (lf 100060658843700) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846266589) (lf 7453286327881157722132) (lf 16846266589) (lf 16846266589))) (node (node (lf 14429642887) (lf 963872585778118714) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 7600896313666168111132) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 954865381221597242) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522845) (lf 6936777505910978658346) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8117459203021131530290) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 774698305040252944) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 7600959370658021179432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 9002776794681489833992) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 981874338628845584) (lf 129755660517446) (lf 9597722763)) (node (lf 10994736874783114616842) (lf 94562295316504) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893165199) (lf 900814488574951468) (lf 13893165199) (lf 13893165199)) (node (lf 13724904574675183108148) (lf 6936777489418304241676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731940489) (lf 954857689941966892) (lf 9731940489) (lf 9731940489)) (node (lf 1089973376418857106) (lf 7379454319987958022172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653250196) (lf 5100798004) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007727) (lf 7453376399873705295892) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 119857706909760) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 8265042150715703230492) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 117653516156992) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 1458226) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 8117450199120411656248) (lf 13221601413)) (node (lf 1466531) (lf 954842291477315600) (lf 1466531) (lf 1466531)) (node (lf 1477237857281687620) (lf 8265096200508301541416) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129722712141) (lf 7305739390291907379208) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217707533) (lf 10939662360) (lf 134155988795496) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 100059182432280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 954857686519414828) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023607) (lf 8117450174931155845132) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 10939269172) (lf 14161240211) (lf 14161240211)) (node (lf 7852171285) (lf 7822194192156302082076) (lf 7852171285) (lf 7852171285)) (node (lf 51133398212635) (lf 119852807847988) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 8707854076080038838292) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 119857706909772) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 6862963506918730334248) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 981894675969966152) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 108864268189756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8117450201319434911804) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 79172354015248) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 837764092583641132) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 9002920909869565952008) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 954870333855924252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129754989961386) (lf 100063074762776) (lf 129754989961386) (lf 129754989961386)) (node (lf 8043744303020015894674) (lf 95662612414510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332443) (lf 8707628896098669903892) (lf 8255332443) (lf 8255332443))) (node (node (lf 85771907383428) (lf 100066497396790) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 900805692213329948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020317460381850) (lf 954863182198341686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490065) (lf 9002857875967457067046) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 117658683834454) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 7895990182247599030312) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 123152819290188) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 120959567364166) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 134156257230956) (lf 1204357)) (node (lf 270351) (lf 6346436645261274316816) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 819747498674798632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 774708755769425936) (lf 120959433146436) (lf 900799099506311300)) (node (lf 128105521160359) (lf 92362466721816) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 7822257251347178405932) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 92369916395560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 123151745384472) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 981884780365135924) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443613373) (lf 9002812830075578630164) (lf 16443613373) (lf 16443613373))) (node (node (lf 31337759301641) (lf 109962102112320) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 900805692213428252) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 102262098100282) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 7748479281151949111338) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3391835) (lf 9002920932959310135346) (lf 73733)) (node (lf 2214797329) (lf 8043555114444149587984) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 107761266884616) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 107213658325016) (lf 120959835799626) (lf 11476787339)) (node (lf 129204361732267) (lf 954857684640038936) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071970524325265550) (lf 8265042159511796252716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662549) (lf 7231952416195958210572) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 1008900885470511148) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 7895963154052764991516) (lf 31339638579221) (lf 31339638579221)) (node (lf 1540295949585793046) (lf 119852807749684) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 10939662400) (lf 10537361555) (lf 10537361555)) (node (lf 846779546229620890) (lf 963856087936237596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 954876376337989696) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 134152364916786) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 8560181064089500958776) (lf 2617319431)) (node (lf 1315079681447624708) (lf 819734301314039824) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 110514274869385) (lf 963862686750916648) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 7231970428395444469768) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 89620667072540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234859) (lf 5100699672) (lf 7315234859) (lf 7315234859)) (node (lf 63228026183699) (lf 1008900882047959084) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 8117477196528920117260) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 10939367476) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 774704905331245084) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 981897974504865844) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 97867675353126) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 10939662412) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658617006051033448476) (lf 7822194198753371848744) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1876069) (lf 8043735289215570313288) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 129754989428796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3228021) (lf 8117477222917199183932) (lf 13745036271621)) (node (lf 127005875298439) (lf 774704900767711256) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314800843) (lf 927836086473228332) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 127552476479496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907479523460) (lf 774711505823563816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129754989961356) (lf 109955995140120) (lf 129754989961356) (lf 129754989961356)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 107762072190996) (lf 2056435) (lf 2056435))) (node (node (lf 954848892909928580) (lf 927841589735833654) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277846) (lf 963856087936040988) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555816989) (lf 900819986133090358) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 134151559610406) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 123156241973344) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 819747494782468136) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8265123246295321624660) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1654858) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 7231970451485188653106) (lf 1204359)) (node (lf 1288047087359016974) (lf 7379454313390888255504) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1630279) (lf 900812289283194920) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 8707529810309797806088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294115631236) (lf 819744752043212816) (lf 8707854102468317904964) (lf 900812294115631236)) (node (lf 127555698237606) (lf 92364077334552) (lf 127555698237606) (lf 127555698237606)) (node (lf 12249124504285601153036) (lf 900814488306450476) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315699) (lf 108861046964236) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 107213926858796) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11289920815357093109778) (lf 1008922871206674456) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510330671253) (lf 900822184887795764) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968316) (lf 8707709960891962720276) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10330320810210796666888) (lf 13086851136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 963856087936139292) (lf 32439015923739) (lf 32439015923739)) (node (lf 193522637217884) (lf 1008908577555447866) (lf 193522637217884) (lf 193522637217884)) (node (lf 3227941) (lf 8117477213021594533930) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 129754318340146) (lf 4630618117)) (node (lf 6509830161) (lf 783705505100316688) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 963862685006004264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 120955406614536) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 100066497314840) (lf 120960372670546) (lf 13624500363)) (node (lf 102816082649227) (lf 95661001654296) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101141137) (lf 963864884029259820) (lf 15101141137) (lf 15101141137)) (node (lf 16443547861) (lf 8707691942095406694412) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 5570453523) (lf 5570453523)) (node (lf 7852171315) (lf 6420241642551826022428) (lf 7852171315) (lf 7852171315)) (node (lf 135254360342726) (lf 927851479636181044) (lf 135254360342726) (lf 135254360342726)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 954873085252239432) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 7822347314543632957468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 1008922871206674496) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 111063023042616) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 115461069619256) (lf 10134560903)) (node (lf 1315106070263595012) (lf 79169937997840) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15638012101) (lf 783720896652492844) (lf 15638012101) (lf 15638012101)) (node (lf 130307833233580) (lf 107761266884616) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321394720907) (lf 89620667170844) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315365933) (lf 119852807651352) (lf 7315365933) (lf 7315365933)) (node (lf 120410953392339) (lf 95662612316206) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577798329) (lf 127552744914956) (lf 16577798329) (lf 16577798329))) (node (node (lf 29139004465157) (lf 116553870237748) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512781245968597014) (lf 783712101364776988) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733373595) (lf 1008922871206674484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 1359910) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 113260637323342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 774711502401011752) (lf 12684992669) (lf 12684992669)) (node (lf 860261) (lf 954876376337989708) (lf 860261) (lf 860261)) (node (lf 3506491) (lf 115461874925636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 129754989428796) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 837755296490422296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 1008900880973856812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 9003001974662858768392) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 837761900606865448) (lf 3154255887) (lf 3154255887)) (node (lf 1360147563759878158) (lf 119852807749656) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135158341) (lf 7822347324439237607470) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 1212436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 100066497790006) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558581) (lf 6863008536317934354460) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555767885) (lf 1008906378532192310) (lf 53332555767885) (lf 53332555767885)) (node (lf 3424537) (lf 107763548586026) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 819734300642705424) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 92364077432872) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 7231754255613330292744) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 1720402) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 1933420) (lf 155653)) (node (lf 8117288054694580748428) (lf 6198808649475800924176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 1008898681950601256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 3359103) (lf 7748542345840383574084) (lf 110510650499207)) (node (lf 7046766631) (lf 954848888546885656) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 7600878308063751618604) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 81373255860236) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 900827139132686376) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 954873077803057176) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 837769590141796404) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332141) (lf 6936777493816350752788) (lf 16846332141) (lf 16846332141))) (node (node (lf 12282159251) (lf 927843788759089210) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 837755296893321244) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305051) (lf 900822184887844922) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 127554758180906) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539285) (lf 107764085456946) (lf 1597579)) (node (lf 1269903) (lf 756683909751963664) (lf 1269903) (lf 1269903)) (node (lf 47833655336967) (lf 1008898681950699560) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241481) (lf 8560036922513145774088) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 927831143100301328) (lf 115462009143366) (lf 2885804043)) (node (lf 32438747504683) (lf 92366493253656) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 981879282807078956) (lf 16040714443) (lf 16040714443)) (node (lf 1675403390463279156) (lf 127552744914956) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9731956877) (lf 94568939356204) (lf 9731956877) (lf 9731956877)) (node (lf 837769598262853778) (lf 756690502795198492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 1008908577555300404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056887) (lf 8117450179329202356244) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 116561319460928) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 7600959364060951412764) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304993) (lf 109958679560256) (lf 15101304993) (lf 15101304993)) (node (lf 3211559) (lf 107764085456946) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 123156108116112) (lf 900799095143563280) (lf 123156108116112) (lf 123156108116112)) (node (lf 40136939708425) (lf 8043708250025619996712) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 97865662087176) (lf 15772246187) (lf 15772246187))) (node (node (lf 42332338626565) (lf 10939367448) (lf 129757136912476) (lf 42332338626565)) (node (lf 8633913991695816810658) (lf 954858784151683096) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15034024080) (lf 927836088755142700) (lf 15034024080) (lf 15034024080)) (node (lf 2023667) (lf 9002857861673805905932) (lf 2023667) (lf 2023667))) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 7379472334386467536924) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 113254932774964) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 116561319460940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 1008892085954936860) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 927851479636213832) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 129754720993336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 9003074058645175894072) (lf 11208417415)) (node (lf 100617059377319) (lf 900799095412162576) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7822203208151649861676) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 111059801817096) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 107212853313564) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 100060658843672) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605092909203) (lf 95665028235310) (lf 133605092909203) (lf 133605092909203)) (node (lf 16510681272) (lf 91269397528596) (lf 16510681272) (lf 16510681272))) (node (node (lf 83418980840616371656237060) (lf 123158389325876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 819740897712701468) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 123152819290164) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408145) (lf 7231952430489609371686) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186389) (lf 1008922871206674499) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441222253865304096) (lf 783718699239850024) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 958565) (lf 116555749425228) (lf 958565) (lf 958565)) (node (lf 3440961) (lf 134153572876356) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9518817189505810874372) (lf 3391821) (lf 134155183489116) (lf 9518817189505810874372)) (node (lf 8117414157133615890572) (lf 7379400270195359711248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 819747496258879528) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 6567707497755597504520) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111941) (lf 734172510832263184) (lf 115461874925636) (lf 110512261111941)) (node (lf 7046766601) (lf 85769423388696) (lf 7046766601) (lf 7046766601)) (node (lf 59929625468997) (lf 7379535393577343860780) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 6936723446222775697420) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 954870334661230632) (lf 11745222791) (lf 11745222791)) (node (lf 130853629116558) (lf 116553870311448) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330785989) (lf 927841584031383604) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846266557) (lf 97866467393556) (lf 16846266557) (lf 16846266557))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 7822257242551085383708) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 963872580610555962) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 97867943788586) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490135) (lf 9002902918560800620594) (lf 1089541)) (node (lf 2214830097) (lf 7379472327789397770256) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 7822320299542938452008) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 97865662087176) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 1008895936393117712) (lf 134153707094086) (lf 10403029131)) (node (lf 10994736881380184383498) (lf 900814488306286616) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040714383) (lf 7822320301741961707564) (lf 16040714383) (lf 16040714383)) (node (lf 1675403389523623988) (lf 7231925394598193938444) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10805715085) (lf 954870334929666092) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 756690504405811228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 113254932676660) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 108861583835156) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 119859854393408) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 900805694897848348) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 119852807848000) (lf 942187) (lf 942187)) (node (lf 3424553) (lf 120958225186866) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 8560172056890246201400) (lf 13221666949)) (node (lf 3557138473) (lf 981863889644191760) (lf 3557138473) (lf 3557138473)) (node (lf 1477237857281687560) (lf 954855487496159272) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 62129722662989) (lf 101164197019656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143932933) (lf 756694358065217564) (lf 134156257230956) (lf 42333143932933)) (node (lf 1417261) (lf 102258474123288) (lf 1417261) (lf 1417261)) (node (lf 50033483997203) (lf 963864885774172204) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880279) (lf 8707745985290935238668) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 4496818228) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7895981168451274506268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765561280206010400794) (lf 123151745384500) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3350935) (lf 9003001981259928535060) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569883) (lf 119859854393420) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 774711499179786280) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 1008916274136842312) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 1540156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3506545) (lf 8707746011679214305340) (lf 1122313)) (node (lf 127005875314855) (lf 7822347307946563190800) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 94562295382060) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 115457848393736) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 963859940924637212) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 102258876825624) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929188018558074372242) (lf 927837185984954414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332411) (lf 97866467393556) (lf 8255332411) (lf 8255332411))) (node (node (lf 954848892909928580) (lf 900819991971561526) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 85767007666204) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 981884780365217846) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 107763280150566) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730843) (lf 1008926174237950042) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 8043564134837543878696) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8265096221399022469198) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 6936804531906789441586) (lf 1335429)) (node (lf 221207) (lf 756683905725431824) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 837761893963087912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 7453151213295266594824) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 783715955024183312) (lf 127556503011396) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 819747494782369816) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153092) (lf 8043618180232095678508) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 107213658914856) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 7516815384) (lf 63225610018867) (lf 63225610018867)) (node (lf 117112149942421) (lf 1008906378532012084) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443482301) (lf 101165002326036) (lf 16443482301) (lf 16443482301))) (node (node (lf 18143619751945) (lf 109964249595968) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 85767007764508) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832803997) (lf 900822185156345914) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 8707709972986590625834) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 115460666966066) (lf 4630585349)) (node (lf 4362346521) (lf 8264916043329066860560) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 900812291967615016) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 111059801817096) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 94568939094040) (lf 129755928952906) (lf 13624270987)) (node (lf 102815948431499) (lf 963864884028997656) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101190345) (lf 900814490990870572) (lf 15101190345) (lf 15101190345)) (node (lf 2007269) (lf 7453313345080875483148) (lf 2007269) (lf 2007269))) (node (node (lf 3422724115) (lf 94568939651116) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 8043537106642709839900) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 123151745286196) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023663) (lf 111060607123476) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 13087146048) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486450858) (lf 981870486714155036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 1008919572671742016) (lf 1925349) (lf 1925349)) (node (lf 3260715) (lf 103366441533496) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8117477220718175928376) (lf 4764803079)) (node (lf 1315106070263595048) (lf 7822239221555506102288) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 15638012103) (lf 8265123222106065813544) (lf 15638012103) (lf 15638012103)) (node (lf 13429720636300764741676) (lf 103363220307976) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000834017453136398098442) (lf 85766403686428) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59927477723179) (lf 113254932578328) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222141603906) (lf 837765192095268910) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 8707773006888699510796) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 13086851124) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 783712100559470620) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 1008919572671742004) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 954876381639639118) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 7895981175048344272936) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 8265096218100487585864) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 134153036005436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 8707773033276978577468) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 783712100156669976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 954857684640104492) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 129751499767816) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 783718705078321192) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 5100797976) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 8265042160611307880494) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056427) (lf 108861583835156) (lf 2056427) (lf 2056427))) (node (node (lf 116558702747780) (lf 954863187500105782) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986675685179542) (lf 981870486713958428) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398294605) (lf 7822320307239519846454) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 97867943788586) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 702640708586242064) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 837761893560385576) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 1008922872280514644) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260741) (lf 120959835799626) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 103366038880306) (lf 1335431)) (node (lf 1319067) (lf 756683907336044560) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 92364077531176) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 9002677715489687502856) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 837759150552727568) (lf 9003002007648207601732) (lf 1138699)) (node (lf 127554691580040) (lf 927833887449874456) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 94563100786732) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 111060070252556) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784716) (lf 819749701120606252) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 116555749425176) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 102259682132020) (lf 134705007206549) (lf 134705007206549)) (node (lf 137455329837244) (lf 9002857866071852417044) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10330428900450345598996) (lf 113260637044800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 981870486714056732) (lf 67623924949035) (lf 67623924949035)) (node (lf 193520556802080) (lf 8265096210403906191418) (lf 193520556802080) (lf 193520556802080)) (node (lf 3260709) (lf 129753781469226) (lf 3260709) (lf 3260709)))) (node (node (node (lf 172037) (lf 3375457) (lf 134152364916786) (lf 172037)) (node (lf 6510092321) (lf 7822203192758487072784) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 981877083783921704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 10939269144) (lf 127557442535506) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 95661806960664) (lf 129205167055019) (lf 129205167055019)) (node (lf 15034073288) (lf 981879282807177260) (lf 15034073288) (lf 15034073288)) (node (lf 2023543) (lf 7231970430594467725324) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 95668450885678) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 774704901304713244) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211594469526) (lf 954873077803057204) (lf 118211594469526) (lf 118211594469526)) (node (lf 8657838145) (lf 115458653700116) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 8043735265026314502172) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 116555749425216) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 115461069619256) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 120958627840056) (lf 11208302727)) (node (lf 1368103) (lf 954842291477413904) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 6715398563727063498796) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8117450172732132589576) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 107212853215260) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 123151745187864) (lf 7315234829) (lf 7315234829)) (node (lf 133605092925651) (lf 927837185984856110) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443580601) (lf 129751768203276) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 116561319460916) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 7379481341585722294300) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 116555749425204) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244301) (lf 120957419880486) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 963886881576763476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 783718697629237288) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852630117) (lf 1008919572671742028) (lf 7852630117) (lf 7852630117)) (node (lf 3277117) (lf 1605700) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 134153036005436) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 85766202163224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 94565516607532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723048) (lf 81373255860236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 92369916002344) (lf 5301739535) (lf 5301739535)) (node (lf 1360147563759845390) (lf 123151745286168) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 46734814781461) (lf 8265069182209072152622) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 120956211920916) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 102265520652346) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813353) (lf 819740898383806492) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 100063074943030) (lf 53332555767837) (lf 53332555767837)) (node (lf 3473689) (lf 108863060230186) (lf 3473689) (lf 3473689))) (node (node (lf 121506572181645) (lf 79169132363792) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 927833887449972776) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986798631) (lf 7305541231908302716936) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 120960372670546) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 1998964) (lf 90119)) (node (lf 8117414157133615939732) (lf 6346382602065745772560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943859833552900) (lf 92366493351976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 6124985639985762959368) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 3383707) (lf 111063828348996) (lf 110512261111943)) (node (lf 57727112241161) (lf 963856087935844376) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 7822239236948668891180) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986896947) (lf 8117234002149041668108) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 92369916100648) (lf 13892722831) (lf 13892722831)) (node (lf 96218677297294) (lf 1008916274136809496) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135043605) (lf 100059853537332) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332125) (lf 7231925398996240449556) (lf 16846332125) (lf 16846332125))) (node (node (lf 14429642899) (lf 954865386523361338) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 7379535384781250838556) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 102259682181178) (lf 123709890977949) (lf 123709890977949)) (node (lf 3473693) (lf 129753781469226) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3359063) (lf 9002893911361545863218) (lf 1335443)) (node (lf 1237135) (lf 774698304234946576) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 92366493450280) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241449) (lf 9002758780282980319240) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885902347) (lf 954852740864573456) (lf 120959567364166) (lf 2885902347)) (node (lf 58827831894059) (lf 783720896249823256) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893197967) (lf 1008900880973955116) (lf 13893197967) (lf 13893197967)) (node (lf 1675403390463148084) (lf 129751768203276) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 9731956873) (lf 107213927055404) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620322978) (lf 6862945485923151052828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098995421161226388) (lf 102262098051124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056879) (lf 8707745989688981749780) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 117658683621440) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 7822320292945868685340) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101296800) (lf 113254932774976) (lf 15101296800) (lf 15101296800)) (node (lf 3227943) (lf 108863597101106) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7453367412465659838520) (lf 13221568645)) (node (lf 1368227) (lf 79169937899536) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 927833889731887144) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 9002812823478508863496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 116561319460888) (lf 134155183489116) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 963865983540641816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 8043735273822407524396) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 7453367388276404027404) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 95668451278894) (lf 14161207443) (lf 14161207443)) (node (lf 7852236853) (lf 774704902915325980) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278219) (lf 116553870311476) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 129752305074196) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 117658683621452) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 6420241649148895789096) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 954873077803089992) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 134152767569976) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 7453367414664683094076) (lf 13355901063)) (node (lf 96218610196615) (lf 7822320286348798918672) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 8264925065921484406828) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 8117477194329896861704) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 927831143905607708) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884109) (lf 954863182198259736) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605361344659) (lf 819750794793762862) (lf 133605361344659) (lf 133605361344659)) (node (lf 16376463544) (lf 93468420816916) (lf 16376463544) (lf 16376463544))) (node (node (lf 117108525670547) (lf 10939662388) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 837755296490618908) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020867820241050) (lf 900819985864589366) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3440913) (lf 8560118003799113007142) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 1008922877850550356) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441222253865271328) (lf 7600842277067709333544) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 827461) (lf 1008923970718318668) (lf 827461) (lf 827461)) (node (lf 3473729) (lf 115462009143366) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 129757942218856) (lf 1106053)) (node (lf 270363) (lf 702640711807500304) (lf 270363) (lf 270363)) (node (lf 125908377182341) (lf 7822239234749645635624) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 756694357259911184) (lf 8117513256112264724548) (lf 110512261177481)) (node (lf 10920940896786378440712) (lf 774711497837576216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132458639373) (lf 837764093791649836) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 93467883945996) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 1008898686447255592) (lf 13892706439) (lf 13892706439)) (node (lf 1071952929991475342) (lf 117653516156952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206611) (lf 954863182198259764) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846135485) (lf 8560090972305744085012) (lf 16846135485) (lf 16846135485))) (node (node (lf 963870385950048390) (lf 1008908582051905594) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639145) (lf 8264979100320919928860) (lf 12416639145) (lf 12416639145)) (node (lf 15101305045) (lf 981886979388473402) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 101166478721066) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3539287) (lf 111062620389426) (lf 872488965)) (node (lf 4362346525) (lf 774698305845559312) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 7896107275837910876200) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 89619862257680) (lf 9003002008747719229510) (lf 11476770955)) (node (lf 102816082665643) (lf 94563100622872) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 7896107278036934131756) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007283) (lf 7453286323483111211020) (lf 2007283) (lf 2007283))) (node (node (lf 10805715081) (lf 963864889196724268) (lf 10805715081) (lf 10805715081)) (node (lf 33538930286643) (lf 7600815248872875294748) (lf 33538930286643) (lf 33538930286643)) (node (lf 1540278906820018198) (lf 116553870213172) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1720445434587955310) (lf 8117459186528457113620) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 6107127827) (lf 123156241842240) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109979) (lf 927827290380402716) (lf 138001260109979) (lf 138001260109979)) (node (lf 876611) (lf 123151745384512) (lf 876611) (lf 876611)) (node (lf 3162411) (lf 127555295051826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 8707746009480191049784) (lf 882786900221427845)) (node (lf 3557138437) (lf 1008885487811067920) (lf 3557138437) (lf 3557138437)) (node (lf 13490512069) (lf 8043744278822639026216) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 8560117987306438590472) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 9003074085033454960744) (lf 42334217805837)) (node (lf 4094009387) (lf 4295393304) (lf 4094009387) (lf 4094009387)) (node (lf 63228026216531) (lf 8265123224305089069100) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 108861046964236) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 13086752820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374874) (lf 7516815412) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3482023) (lf 9003074038853966594068) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 123156241842252) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 7379472340983537303592) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 109958679593032) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 120958896275516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 9002893916859104002108) (lf 13745036271623)) (node (lf 100617059360903) (lf 8265096187314162008080) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 900814488306352172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 9002956938666584981512) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479523466) (lf 1008895937198424092) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 102259682131992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206032956583854226) (lf 954858784151830574) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255266907) (lf 101165002326036) (lf 8255266907) (lf 8255266907))) (node (node (lf 116558702747794) (lf 900827140072210486) (lf 116558702747794) (lf 116558702747794)) (node (lf 828762948696850582) (lf 927827290380206108) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 1008906378532094006) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178773) (lf 108862791794726) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 1008926176385433690) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8265105231896812109908) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 134153707094086) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 101167015591986) (lf 1597573)) (node (lf 221199) (lf 6862945479326081286160) (lf 221199) (lf 221199)) (node (lf 8412670170696942895236) (lf 7822257249148155150376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 81372987424776) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 900812293645844612) (lf 89619861766160) (lf 129755526299716) (lf 900812293645844612)) (node (lf 128105521160329) (lf 92363272028184) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052438445024641036) (lf 8264979109117012951084) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 103363488743436) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878437907) (lf 954876376337989656) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319253) (lf 100063074762804) (lf 134704470319253) (lf 134704470319253)) (node (lf 15906611389) (lf 103364025614356) (lf 15906611389) (lf 15906611389))) (node (node (lf 31337759285257) (lf 10939367488) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 927827290380304412) (lf 67624059232307) (lf 67624059232307)) (node (lf 1008927827197329564) (lf 7822320309438543102010) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 120958225186866) (lf 1409392645)) (node (lf 6509830169) (lf 774698308261478416) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 927833887450169384) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 115457848393736) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 95668450738200) (lf 134153975529546) (lf 11476885643)) (node (lf 129205167038635) (lf 1008900880973791256) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181585) (lf 927836086473424940) (lf 13893181585) (lf 13893181585)) (node (lf 2007253) (lf 101164465455116) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 95668450787374) (lf 5570207763) (lf 5570207763)) (node (lf 4094074931) (lf 8264898035527627112476) (lf 4094074931) (lf 4094074931)) (node (lf 118211661586583) (lf 7516717108) (lf 118211661586583) (lf 118211661586583)) (node (lf 16779231470) (lf 8117477200926966628372) (lf 16779231470) (lf 16779231470))) (node (node (lf 12550643867) (lf 109962102145096) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450842) (lf 1008892084881031196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 963886874261880896) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 107764488110136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 8707773031077955321912) (lf 4765048839)) (node (lf 1315106069726691332) (lf 837748699823554576) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 13490512009) (lf 981877085260431400) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 9002857859474782650376) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136196747268) (lf 819744752848519196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 116553870114840) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 95661807009838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896681) (lf 115458116829196) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190542357) (lf 113262784528436) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437233557518980268054) (lf 6715398554930970476572) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 121510733439131) (lf 113257214492724) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 103365233573926) (lf 3227913) (lf 3227913))) (node (node (lf 85835946946058649289785356) (lf 954876383787122766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 8043555127638289121320) (lf 12685107373) (lf 12685107373)) (node (lf 7852597349) (lf 954873079682203720) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 108864805060676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 115461338054716) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 85765396856856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 963864884029063212) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 134149546344456) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 92369915904040) (lf 1140973579) (lf 1140973579)) (node (lf 25841409253391) (lf 113254932676632) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 954858784151928878) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056411) (lf 111060607123476) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1008892084880834588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294557) (lf 954863182198439990) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375385) (lf 101166478721066) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682637) (lf 774698303697911824) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 92363272126504) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 5460866824533992112136) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 129755928952906) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 8560136024794692288562) (lf 1597575)) (node (lf 1319063) (lf 7822176171160722800656) (lf 1319063) (lf 1319063)) (node (lf 56630151028807) (lf 927833887450071080) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257865) (lf 91268592222216) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 89619861864464) (lf 9003056050843736145988) (lf 1812045835)) (node (lf 1044936279962468488) (lf 954855485616750616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1504262753983479822) (lf 927836086473326636) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9224480056519836713138) (lf 115458116829196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784712) (lf 837764099630121004) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 123152819290136) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 954865381221548084) (lf 134704470204565) (lf 134704470204565)) (node (lf 137454792966332) (lf 7453367392674450538516) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10330428896601853558792) (lf 113262784528448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104750433446281242) (lf 1008892084880932892) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585337444088905760) (lf 109956263641152) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3309861) (lf 134151828045866) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 9003056040948131495986) (lf 4630683653)) (node (lf 10805813393) (lf 819734300642934800) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 1008898681950797864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 129751499767816) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 4496818200) (lf 134154512400466) (lf 1155085)) (node (lf 129204361715851) (lf 900815587817930776) (lf 129204361715851) (lf 129204361715851)) (node (lf 13826064528) (lf 1008900880974053420) (lf 13826064528) (lf 13826064528)) (node (lf 7986896951) (lf 7453331359479384997900) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 107214061174830) (lf 10403094675) (lf 10403094675)) (node (lf 4094107701) (lf 6715389547731715719196) (lf 4094107701) (lf 4094107701)) (node (lf 135254360342678) (lf 981894675969933364) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 981894683016511560) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 8265096193911231774748) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 1008923970718318656) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 1507384) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 129754720993336) (lf 13355786375)) (node (lf 30239724216359) (lf 981863889644290064) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 783720897457799212) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 8707745983091911983112) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049483) (lf 900809546141335580) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 7516618776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211795902611) (lf 954858784151732270) (lf 118211795902611) (lf 118211795902611)) (node (lf 16510779624) (lf 134149814779916) (lf 16510779624) (lf 16510779624))) (node (node (lf 83418980840616371656237074) (lf 119859854393396) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 783712102170083356) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1008923970718318644) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 127554489745446) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663780156267462668) (lf 981901277938794580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913452064) (lf 6715398561528040243240) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 963886874261880908) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 120959433146436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 8707854098070271393852) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 900805692213133336) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 819749694476828716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 6936642381429482881036) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 92363473551400) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 7516717080) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 8043735274921919152174) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 127553281785876) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 107214866481210) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 7379517370382741323804) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 7822347328837284118582) (lf 53332555702301) (lf 53332555702301)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730837) (lf 79169937670160) (lf 121508719730837) (lf 121508719730837)) (node (lf 42336097181701) (lf 954855485616848936) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 7453115184498247565320) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 134154512400466) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 127558113624156) (lf 155655)) (node (lf 8117414157133615939724) (lf 702640710196887568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 819747495453573160) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 6272559592575707807752) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 3506559) (lf 8117477227315245695044) (lf 92918464454789)) (node (lf 3825541129) (lf 981870486713761816) (lf 3825541129) (lf 3825541129)) (node (lf 51132458688525) (lf 819749697698054188) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332435) (lf 8707529812508821061644) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 927848736896958504) (lf 11745222795) (lf 11745222795)) (node (lf 130853629149350) (lf 109958679560216) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308438262509879316) (lf 900819985864507444) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846332093) (lf 7305712375291212873748) (lf 16846332093) (lf 16846332093))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 837755297698627612) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853205) (lf 927843783054721082) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3408215) (lf 108863597101106) (lf 1597587)) (node (lf 87971266216078) (lf 6862963493724590800912) (lf 87971266216078) (lf 87971266216078)) (node (lf 98531217785703672605851654) (lf 900812289551695912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638012073) (lf 93467615510536) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033517067) (lf 954870333050617872) (lf 127556637229126) (lf 5033517067)) (node (lf 10994736881380318609451) (lf 94561490010136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 16040714439) (lf 94565516705836) (lf 16040714439) (lf 16040714439)) (node (lf 13724904574675183108148) (lf 134149814779916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520417976457) (lf 927836092177694764) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 756690503600504860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 109955995140148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007735) (lf 9002893894868871446548) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 117660831105088) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 8043681221830785957916) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 116553870311488) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 111062620389426) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 107764488110136) (lf 10000375941)) (node (lf 1400995) (lf 927820693310439440) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8043735271623384268840) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 7231952413996934955016) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 123156241842200) (lf 129757942218856) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 1008901980485435416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 8265096202707324796972) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023639) (lf 107761535320076) (lf 2023639) (lf 2023639))) (node (node (lf 12013756563) (lf 102265520603188) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 7600833263271384809500) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 117653516156980) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293443) (lf 134150351650836) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 117660831105100) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 774711498374479912) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 963880277192048712) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 107764756545596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 107764756545596) (lf 13356032135)) (node (lf 127005338443943) (lf 954842291477512208) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979623499) (lf 819749693805723692) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 8707773004689676255240) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 954852741669879836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 1008906378532012056) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 6936741465019331723284) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 837769597188259894) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 85766202359836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820175514) (lf 100060658925622) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457297) (lf 7231970444888118886438) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186381) (lf 116561319690324) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 7822203205952626606120) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1008926169741606988) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 1622086) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 134155988795496) (lf 1138821)) (node (lf 270359) (lf 7822122127965194256400) (lf 270359) (lf 270359)) (node (lf 1026937276696404162) (lf 8043600163634562908200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 878294295977984016) (lf 9002956971651933814852) (lf 756683911430455428)) (node (lf 101716168335497) (lf 783718697226534936) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 7600896322462261133356) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 6936741460621285212172) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1008913530189774888) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 119852807847960) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 963870381587218484) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443613405) (lf 8707664924895688933396) (lf 16443613405) (lf 16443613405))) (node (node (lf 13745439023113) (lf 102265521045562) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630952) (lf 837755300114546716) (lf 12416630952) (lf 12416630952)) (node (lf 123709890928797) (lf 1008908577555349562) (lf 123709890928797) (lf 123709890928797)) (node (lf 3473695) (lf 7231970447087142141994) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8117477217419641045042) (lf 1409359877)) (node (lf 6509830173) (lf 7822194185559232315408) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986823) (lf 8043681228427855724584) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 103363220307976) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 92369915805720) (lf 8117513259410799607882) (lf 13624254603)) (node (lf 96218878664843) (lf 927836086473162776) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717199) (lf 8043681230626878980140) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662549) (lf 6936804511016068513804) (lf 16443662549) (lf 16443662549))) (node (node (lf 720655664502898824) (lf 981879287706239020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825639475) (lf 7822176177757792567324) (lf 3825639475) (lf 3825639475)) (node (lf 1540295949585891350) (lf 117653516058676) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056439) (lf 8707754996888236507156) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 123158389325888) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 954848888547278876) (lf 138001260044443) (lf 138001260044443)) (node (lf 13060808272824844976194) (lf 7516815424) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3195179) (lf 129754318340146) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 9002893914660080746552) (lf 1543577607)) (node (lf 6778429485) (lf 79172353818640) (lf 6778429485) (lf 6778429485)) (node (lf 128106595147973) (lf 8265105207707556298792) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 9002839845076273135624) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000833945388945089052676) (lf 783715955829489692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 109955995041816) (lf 3020251149) (lf 3020251149)) (node (lf 63227757748243) (lf 981879284283686956) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 111060070252556) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 109964249595956) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 8264916049926136627228) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191309338) (lf 954876376337989684) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3383707) (lf 93469628776486) (lf 3383707) (lf 3383707))) (node (node (lf 51129237020685) (lf 123158389325900) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 774711499985092648) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 7822347338732888768584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 127555966140476) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338247) (lf 3178869) (lf 111063291478076) (lf 40133315338247)) (node (lf 127005875364007) (lf 756690501989793816) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 94563100688428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1076488969238724782) (lf 120955406614536) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774704907278172292) (lf 89620667564060) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 954865381221548056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 900815588086579246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 103364025614356) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558232961156) (lf 100066497495094) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685277862) (lf 954848888547082268) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555817037) (lf 100063074844726) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 9002920926362240368678) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 119857707090010) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 783718701655769128) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 963886876006727764) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 115462277578826) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 9002839868166017318962) (lf 1138823)) (node (lf 188431) (lf 756683906530738192) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 837761897184313384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 8117233999950018412552) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631238) (lf 107212047810576) (lf 134153572876356) (lf 900812294115631238)) (node (lf 101166412513416) (lf 900812289282998296) (lf 101166412513416) (lf 101166412513416)) (node (lf 12249124496039062568972) (lf 837764096207568940) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846315731) (lf 107761535320076) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 94568939159596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158069854226) (lf 981901273039798296) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134705007206597) (lf 102258876825652) (lf 134705007206597) (lf 134705007206597)) (node (lf 137455329968348) (lf 8560136008302017871892) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 84626873552489231146975240) (lf 5100822592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064422427) (lf 954848888547180572) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 954865381221695546) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 107763548586026) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3539291) (lf 127555295051826) (lf 106501)) (node (lf 4362346513) (lf 783705503489703952) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 954855485617045544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 1114120) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 10939170840) (lf 8707854105766852788298) (lf 13624369291)) (node (lf 129204227498123) (lf 94565516541976) (lf 129204227498123) (lf 129204227498123)) (node (lf 15101190289) (lf 954857684640301100) (lf 15101190289) (lf 15101190289)) (node (lf 16443547861) (lf 8117396131735627300876) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570256915) (lf 107214061076526) (lf 5570256915) (lf 5570256915)) (node (lf 3557187605) (lf 756690506821730332) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 109956263641140) (lf 135804116066455) (lf 135804116066455)) (node (lf 8657969249) (lf 8707773011286746021908) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 109956263641155) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486385306) (lf 85769423781916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 981901273039798336) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 108863999754296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9002920936257845018680) (lf 9597689991)) (node (lf 1315106070263562244) (lf 7822257235954015617040) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 128106595147913) (lf 1008898683024703528) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 7453367386077380771848) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098436) (lf 837759151358033948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4094009357) (lf 117653515960344) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020455122562727954) (lf 900815587817979950) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896633) (lf 120955675049996) (lf 16577896633) (lf 16577896633))) (node (node (lf 46732801155093) (lf 116559171977268) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245968695318) (lf 6862972507520915324956) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003542139083) (lf 981901273039798324) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 85837127537679366701088780) (lf 963883580894396494) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 8264916056523206393896) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1008916275210747976) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 111063828348996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 120958896275516) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 819740897712504856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 981879282806980652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662171752) (lf 8707854069482969071624) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 107213658423336) (lf 1140973575) (lf 1140973575)) (node (lf 61026049810471) (lf 116553870213144) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 1008901980485681198) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056379) (lf 115458653700116) (lf 2056379) (lf 2056379))) (node (node (lf 1677910035) (lf 1008906383028650038) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 85769423585308) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 963870381587398710) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408153) (lf 103365502009386) (lf 3408153) (lf 3408153))) (node (node (lf 121508719763613) (lf 79168327057424) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 900812289283096616) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 134153975529546) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 9002857882564526833714) (lf 1204363)) (node (lf 1319055) (lf 8043537100045640073232) (lf 1319055) (lf 1319055)) (node (lf 43435608825863) (lf 954855485616947240) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257833) (lf 6789149491433807593480) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 107212047908880) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 127555698237576) (lf 981877083783626776) (lf 127555698237576) (lf 127555698237576)) (node (lf 1504262753983447054) (lf 954857684640202796) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2007157) (lf 1146892) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971768328) (lf 94568939257900) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 133602945163411) (lf 6346436651858344083484) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653364932) (lf 963872580610506804) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134156258083004) (lf 7748515297854340235284) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10330428900450345598984) (lf 116559171977280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104750433446215706) (lf 85769423683612) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585337444088905760) (lf 954873077803057216) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3326245) (lf 101167015591986) (lf 3326245) (lf 3326245)))) (node (node (node (lf 565253) (lf 3440993) (lf 8707709980683172020280) (lf 565253)) (node (lf 15100813469) (lf 837748699420852240) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 92366493548584) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 134149546344456) (lf 16846250187) (lf 16846250187))) (node (node (lf 42332338626571) (lf 13086752792) (lf 9003002015344788996178) (lf 42332338626571)) (node (lf 129205167022219) (lf 95662612267032) (lf 129205167022219) (lf 129205167022219)) (node (lf 15034073232) (lf 94565516804140) (lf 15034073232) (lf 15034073232)) (node (lf 7986798679) (lf 103363488743436) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 95668450983982) (lf 12013707411) (lf 12013707411)) (node (lf 3825639445) (lf 6862963500321660567580) (lf 3825639445) (lf 3825639445)) (node (lf 135254360244374) (lf 1008916274136809524) (lf 135254360244374) (lf 135254360244374)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 109962102440008) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 954848890426392604) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 119854284357696) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 120958627840056) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 134152767569976) (lf 11208351879)) (node (lf 10847144907794660253702) (lf 1008885487811166224) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012041) (lf 7379481350381815316524) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 9002893888271801679880) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 89620667269148) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059277) (lf 100059853537304) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605361361107) (lf 981880382318608430) (lf 133605361361107) (lf 133605361361107)) (node (lf 135256306679992) (lf 8707854071681992327180) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 83418980840614172431630340) (lf 123156241842228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 7822203199355556839452) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 1008926169741606964) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326221) (lf 129753513033766) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 981901280086278228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441222253865304120) (lf 783718698434543656) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 893029) (lf 981901273039798348) (lf 893029) (lf 893029)) (node (lf 3375425) (lf 127556503011396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 7453376426261984362564) (lf 79791760605869319544422404)) (node (lf 3825541159) (lf 85767007469592) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 7379517379178834346028) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 107213658521640) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 109956263641112) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 8265096203806836424750) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 129752305074196) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 900827140340645946) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558569) (lf 819740899189112860) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 8265096208204882935862) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522841) (lf 1392682) (lf 3522841) (lf 3522841))) (node (node (lf 121508719730829) (lf 954842291477086224) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926090784102505085681668) (lf 963862685005807656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 76974940848136) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 1802332) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p40043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c8f3522195e235941c18c1889d70fdc275521f879a48762bd9216a43708b41e081a703b1423627e908ca43306fc07f82268f1308bc42381d90fd61e2290bc23b240148560d786ef2427131c2a652118dee0eca907c2bb076548360228414a41708bc2bd859ca413016c021808ea17f3d2c84d84fb217d481e397871689d71a6c27552058d9e10c429f4ffd9fc63c0427d8ffc89d7052c275520388c2128421e52018e7616748c183e2a3ff0fd432185cea3fb16fc00e82788f6f1f743db51fb828213b28fcc015003a023a8fbd1f123e547d600c808ea3e7016c13c51f18c1a182439a51ef89f639628f6c3f7028213aa8f5c6f7076947a61fb84eaa3cf2b841bf8af0a3cb17d4029861b00fe216642c875790721d5a88fc2450c0a09d23dfd11f0f7d1d2e07c82fa8d0b17ec34283530b5e09843a58852a3c71bdc1db51e1836a081a8efc64301720b1a8eec5910985476e2eb861aa3b30c1c8ebc66b0cce173a1ffc3e907fd475604f82aaa1271184253843c9da7298c5d080c519513b467689093088a42023d6c2d50f593b462238443214d3b2e75a81951d053b267688ecb1d92120476f4ecb9da23b4c23f8ecaa3a7111c2eb84029da71214768ced31da2122c76251d18e5e1b8a84cc487090642628e7c0a705551eb624785dd0c5e0fa404f803905561eb420247f590721fd23b8c8390ee11dce3ee8772909b122c2468e028e9f183c3a747b182b607623b3c5e70c0a467a0bfc2390e6e198407c83911076210444288690f161efc441876710ce473417d811b023a19e433d82a10bee014404f802d0c5e174c15587b50f6220e443c8747109a1e9400585af04c205fc35e82190e5a068c37383b6a39b198407c82f8a3971cdc2cf51c9a2321e528e3c7c70ed947168cf8734a3871b6439a51c1814e0aa28dfc2af056211ea3e3c87d0f8d427e2f185df213d3d5e1408f56a37b1ab42e751bb829613ba8dcc7530fdd46de0198400a36b0fcc030810f087946ce0578476a36306dc0d98476a35f43f401481b1044d46b63ef91ab910a1efa8d4c2811dc1469e2cf81d7234b20f43c1c8810f05468e33d91a1a23e20328cfc6f30de2173a8cec571197503c631d866e81db03b400780f084ef091413b519b815e11e23a7c2450e9d466631f847908ea008437c85cea32f085408d51958dea162c38e51938352153a8c8c6610cf5463e057847aa31b1be426f8564a317179c8c4c6370cb1461e8c091858b3e460e3f38843908a210a8c0c23b07c945fe0239127005145f637781af0739163e2c785a4a2f7012c20951798c3a1b728bbc6b50e3545d634d814b064d082e34586c50b9d0826104821b041545662d791590ca545ce19d8505026605828b8c38b0706359a8b7c5d904ad45b62fe8055085145ae140916984aa459e03e887f8f2e1d4e43f8752a2cb011c0b45163825203a28b0c13f008e07e40b4515f90be1e623bac825110a1dd28aec28b04a9456e22a8090a2b3216c43e8848a2af140c3545155806e0b6c12c5153874e089a8a8c4010ca6453e3f8885f90f2217a8a5c1f3024e039a3d6d14b0f591d163a288730d514536369818b06e1452e43e87eca293005c0078090a28f1a643808328a28b13f409a8160a287178c1a48258a2831b4c0c5853ca27f08bc10c859d0f16221441d513d82c21dbe3cd88630edd44ee10c883111021e32402c80510fa1d6289cc6d50e6944de024841282e7087c10e830b0e660dca0b6c6f50ac902660b9801102d9025e04c800d012d44be1fa912ea26b1814148836100c609e2899d12702d144c631684850ca544be32180b908f144b637f83b2a257173c337868d0e6944a600187a8a24f04f409d8226a2371f1c43e886e8f43186c88d87a0a24b07ec0fc871ea24719b425850e78492439a3d4c683062d1d2e3a587a8a2431e9c3fec8390ff9443688687aca23f221443247f990fa201239fc73f0ff144763fc911b90fa2152884c3f12211446643e87ac900f1fec40351138c5e444a88bc4851fb94456398871890371d1440d48578bea109a3a1c74310ad442e2f5910a8ff71d0c3fd511390b6194a888c653221f2014886c87d10b51e8e43f87a2a2170fc422c8412a21317c428e8416a20f0fc42268412a20b21e43d85103823e440642090ff90d21d9a87ec185031200a287dc187030600a287cc6f521ef06dc2b250f581f204723a7c06704f11d36330873701f208e42cf883b10821d3c3a6882f0ece219c2a7811b091219e2879c13f064d43c60408087005143be1578308a1db3a3416d8f84a1d7091417e82c09b1b0b6c7534c939b1a0f241de8c93192a15b46484d8da1d636341e18ca30ada32926c6cd8f0ada3632875cc9f21d30f0c6c450e7827e1a441935053843a08841035045a08a41242419052a08b121c2469044a1cb06cc0db847aa0ab439482a848f2089439624484832099438e2479064a1b306d40d990d8a1c307940f88226a1bf087c11182069cc311042238e60a02f09142de831d04f5404e80b901306820cbc80f5017867a405a820c33d2081437619c8fa0a1b715144e55013a02e404a86cc13f005217241945017868a0cd480b5041868a3f12809d0130672410286bc05f00c6089a86ac049082d434e0238170a1a300c401d80371be93b5e76b8edb091a430a76bc48f09163b5a867c23b07c1) (q (ReplayFast.packedGroup 6 0x1272985c2a31eed4c262418fe0a60f1b2c39a530588ca4c0e331849ca6031bec1da86958d2a1cd297fc66305f14bf616a8678a5f7186c97cc7430f2d4bde01c80d4a5eb4bd424684871fad4bd67ee84831fe54bce32082c8a5e31bfc1db52ef8dea160c38e52ed81f219848df52eb855a4a9411191e2a5d343fc420859aa5cf03e408d52e59082214c87f883b235603e433091910e960a1408e52e38e620eda970c63905854b7e2f88414a5bb08ec39d85a09007200c42052db905214c296cc07502394b5e9308678a5ab1684921819e90bb1d0c42e52d380921042951c73925454b46182830b0cce0b1a967c783107a166a966c79f0fed4b2e88085a0a59303e4151811b239a4b1e8d58760a58b160c2d252c38dde11942a752c18562191295fc77d033d4af607e849ea5771c042b451a5845e031491791a51082085487f811aa573038406d8028a56f106c95ac6c1030214c2959c65f24d54ac607d849f088a19ea957c0f9255b0f8c93c811aa5571bec0dc832107714aa633092a2a54f040c952c2ad06114a8e93e92a190da19e294fc82f0f014a760d786ef073d4a6e0ed87858f0a046a94cc1af0a9d4a5e16482eaa52b0b447a75197a32e076a949c60504ed4a462f7840ea51f49e41f1528d836e159a945c65f09394a26307843aa50f1c4429452858bbe0b6c8aa9283a2be194a8d2c22f23494a060e087010acd19f6399853e8cef19f43928676a4ff08bc2cf527d845a49ee39c83e2a4f31da43f3527784761cec1f192758fce210c2d0527389b243e2938c103061149be2c8925ea4db1cec1f151a5a45e46940ed526b81f61272934c8530cf5499e0ed91a50b3d499637a856690db1fa44365263848216923bbc7830eed498692a85a08efb1df43f3525f847e169292ed1e50125496e12d8374a4b3185c32f867aa4af167c92ac84310d5494e4068760a4a319b418452218cc60bea7fed2211ff9493e2f5840e903704748de867a8f0b43fc3c247f390361fca920d22f2477440408e52038f6e1e4a8fbc7491075479602b8059044d474e3a38790a207440c91751c184321cb28dfc11b0cf246f63b5886ca36f005c04751a78bc248ea8ccc8510b5d45e6215853ea2e703ec08e516b820e0c128abc14b0d360ca28a8c3f52405452e2f691bca2870fa48a8474d8ade1d3287ac2452481436622291e4a13309148fb4887845e469a442c03122d5220e2ed91569103092486c487d8912426243dc03323a51d9e122876690f30fa48db48738c624702434c3f5237d215e1f5885690cf00ec8a148638082452a422c3f5233120e601e9172906b1b148bc47eb846e43d2214c3eb085111b61f6846c88030fa4200440587d2101226ac3ef09a9109e1f5842689a70fbc269478b8fd61e2a3f4c7eb0fd11f463f587d08eff1fac3bf476b8fd61daa10cc84504311e1e4228786902b211440a47dd908a20d23b4c8450ed11df6422877c80171f74005479f8fba1e7a3afc7dd0ebd1d1e41c87468ebb20e43ae485390d2219a409c8691025200e43488028f8721a43e147bd90d21ef2410c87b104120a643d8828900321ec4004831910220c240fc881103d202e440880a8fab22043ea47c991021f223ddc8810f75213e442884e8e9322143a4482f910a20ba412c88510492036442880c8fa722143e947cb910a1f2a428c86310e51f6e43187da8eb721e43ad484990fa212239ec87d0e79206643e88188e5b221c396484f91061cb22d7c84f0b5d212e42585ae909321242d7479390a616ba3c8c8510b5d08663c882188f1f1e3c10c478b8f2608623a4c78b0431002e3a4800a8e8f1d1c00547418e82002a39ec73d0015493644287d306760e72925c04b0a32105a237c3ed08dd135e1f784d6a46b0fc491a5249847648aa906c3f1241947ce12291f2a1ab0fc486a51ff848e47fa8fdc3f723f548be11c91caa3031cec8c051cf8c62473a8d8c3f5236146ce1fa91b2a3771a6c8dd518f87ea463a8aac5df22a9163e11f858ea28f09248a3519b87ea466a8b6c3eb22d945ee1f8917aa26f0fc489b50f98b1643e2160c24705810b1612382c48587091c161441587e21052209c3f1082510461f88410882f0fc420b440f87e2103a23ec3f508f911de1fa847688eb0fd423a50f3849243ca273c3f709cd09e6122827884eb091413a427b848a09ea163c247058d43ae05890ea86470924191432784920c9a277c3f709dd13a61fb84e884e70914139443b87e610ea195c24906550c9612483248653092419442c9848e0b2221ec3f3087910e61f98438886b0fcc21a443787e610da23cc3f508f111ee1fa847a89db0fdc27650e587ea43928fec3f3245d477e12391de8b9b17348fe5175849245d2923c049221544d61229134a213012c88451c782660c5c8e38160a48b066c921c83f0ef321ec3bc524184e609e430483088f1b1e3410c47ab90f61eaa415c84510551f3643d87cca47f017c113523d836a080291dc6a7080648e63fa8874a46f183430286dea46b17bc20b5233837e05b2918c05b00ce1182181c7350606089a917c0670c1e10f2916c10b020e00a2905d1a52415100e1f48402a4571cec2ce52298b1a1692913cefb1f9a073475052258e7615ec0aa920b234a486a911c3c12439488691084fd09f23c82910cf3b0a0a422a8f3d22123ce2a5c1c08c08a3cf) (ReplayFast.packedGroup 6 0x42aa7b7c819026a0a2c0158011001a0fbc2628cab2942014402990ab087210ec25084a7095214ac8a08f6f09aa09ec34492a5065640c2a50d4a10e7911b6244846ca9470d6c19354a19b8a02fc03e549f888a215a864cf432192174434090c71db20b6c1a4940710cd52761a4881910de1aa2a4dc62f04aa47248ea5499891e10029e0c6d32781525e2d985b1094210e4a4ac01708f1524e01f8258a22302843168489222211b29cfc3d7273d524601b80311bf1523e00f80ee8fe71fcc202548d84ae09843d18796a91715448fd5489803e03aaa43c7490fbd4cfe116933ea90b04e434484d6a90712043168652a903005c0755437808250daa3fc011003e03a28a7c405229e1942a3ec01f064551ee34086a8a8f3170c192547785b60952898c54508dd21862fa861881ab03544309130900f201c23647b58f6a1d74a0f54758a3a05baa39c68f0b9d51c60fc80eea8df170c164546d8066100c8dc807ca8d70bc4173863905914ff62a884e697e34ff45f85465807e519412b546980a601fa9f3c03b032a0a1c9f35467801a00640b754658f2e518e3a19414a8c34ce412b545f8c922122a2ec325064616f4a2dc01904f5516605682c8a8af07fc1745455813e0342a29c64301720b22a28c031067245ba9b6d36d0c35513e3178848a89b18c4236544b8022105aa24c5bb08f1511e2ec92fb22dd1d360d786ef0e9921fe43f8254a88b03f410c54438f2a1cfc42b54418e8e1e72a1fc60f00ce09ea9f4c19527d150f631b918ea2bf177c12c915f226150ee2f5943988b245eaa1bc091286b005c0745433a67a0762a18c551231d50be02e843aa85b029c318846ea85717c4a1546a38f362144351542b8a2e4352a14c0450825509e2f590d4a84b1d6c068542390ca19eaa10c6910649507e04f80d4a83b146c0fd8098a837007c0b7475b8eb61e62a0cc1fb21a550062f79400a82f11142fa842980a610a23b7c5f12419057e01d815f0ede095aa0ac4410bea476aa09c60308755046021940f8a2a50360a0816ea817341c56783811a4d502612c94078d4e5016428879aa807011422e8412a803011420b53ff8d1e47ea9fed3fd06fe0e0c56653fd95220e045fa53fb8cc219e23e5c7cb0fbd4fe639c92ad846e4ab29fbd2cd04a94fd61238245060d4fce27185408d2b1a6434a50ef805248b487753f1818e08ac0ed53ef8be244da9f6c6b10d72475a9f5c30906160ac413385cea60703f498153e980620a1c2f1834127cf01fc9f2c87f04ad4f8e0e087010ac94f8635a86e0a7bf03fc0808028a7bb49e41f253db87aa478a9ecc6d106e94f5e11c933aa7ab08e42d053d38d8206041ac53d18bca100a9e7ce2d05163f029e6d0fd0a7d4f2e03c8e36a2ff02b4123917ea79302b407753c785b63a4a9e2c0cd1d494f0e80182db1d3d4f060c58540a16f08d40cf41499d9221f4843848f216d05160a48145044d4c2685993091db54efe22d804501294ef625884baa777116c9a94d7782f605f46bb52d5846a4b529dcc00d002e03ba9dbc1b5044d4ed60da83b6a47301d49934367a02e0d9a350d2390d414ece74a82cf1eed4dde0c09376a7630a8c94e445188a2113c14f53af83de449a9d6c39f27520f8a936c2a3077e1bbc0d7926d27570e7c9d4c7d50fc14e9e05687bca6bf4d7c20047bd8c720b123dcc661077e0a8c16e87b90f7a46ac3f282f9042249ea98dc3d726354e9611d926ca5331bbc94c53a385460efc16e87b90f7a46ac3f282f90e4a0f8a9d0c1b523d54e7e2c8823f23c14e7611b91cd0e7246ac3ef83e4a73706a42ba87b0a6e31bbc9b8519784561da43c39196a62308ac39b857b26214406880811aa65b06d499648698cda4944087830b10d20994133843b09614cde39b8239266d4e66085826d06154c86990811aa5974b2c08e51f782fa47dc2d0538ba71606ec191539780a209829cac4bd26f719b49bd5393860a08941ba539180ea067a9c5d17527160c929c7c153045207629c6c3391c7d4e2e34c8564a713010c048436d83060db29c3c81310814e16188917ca7070c441ce5381827e0c8a9bfc18b0a7d4df6916830a8ac70fdc1fa8562a6f7043c1855371854647349b8839ea6f3085c08e53778d820d5a96dc01902d1204696d8810a6eb1e2c40b5373a4a604723ecc7870fb14dc63ea87c0a6df06a42a6536d8e86212a9b5c263060e0c14399822506e54da612e837b1ea54d9e0d5839ca6cb0ab4928c10f24a14d8e3af87f6a6c30aac02887470f694d7e30d87ef8e861fba9aec06b04b6184c14e535b809248d29acc04323ca00a29abd07b1e2a14148335355a3ca023a9a9c04508214d463bc87e307c94d3e305843aa69b1e0c0ed534b827e05ba999c2b326654d26414883ea68f1bcc163534582aa075a9a1c83110794d06039811ca67f0f8c0ed933d8f0e1f9a99dc0fb02354ce69668402a66f197c07d91bea66b09b4999c31b00514cc6421859ea65f06c40d990f0a65b0ab48f1532b81be46ba994c1b1036600a2993c17b033d4c9620c84b0a647050c1b3c367064d4c8687f878ea63f20c4407531d8c2e01dc40d531b836a478a98cc06b08c14c5e2d0924303414bf633080f9107621048d590ff10a6473497e811aa62b1cbc38e53138ca621863af8860a6234b94917530f9d423a5c23f8e9aa61b1d8432f8465101a))) (q (ReplayFast.packedGroup 6 0x4b0e0d792c2aa8b08dc973520184724802aa1c5e52a8552461e6927ca2bb00c48ae4f6f850a3dba9f9c03f29214cb636593f2a41f0f54996487b8dfe483a1f4c3e910f5433e39d90cea74f0b8c9d353ff8a2a4ffaaa1c03f0801531e2eb94c690eb13f443a55418c5e0aa2a9fc55108f554f696882c08867172c2e490fd005210cc29f537f8da64dfaa9dc5ff0c021cd2a01c5eb280554e62f59136aa6f0ab48a75535815a02a418455338b3e4e1c24f553180ca10daa97c221043a080aa96c63b08f954ae31985e70b9d54a614a8096aa4f181c21c55258e66062429f952380c2089aa90c343066a3c2aa8fc3dd235a1d2a815c13322793cc68158339066e3cc2815cf07069240aaa8ec6950651546e0828226aa3308cc0cd5517848a0fcc307919ea0e308b411b823313e541a6834848b090241c2834d069090a4192a8ac57b1e815446a8895131a5a054c57b551382b60554566551194f62d9c0ab8b96aa1f131c2ba8f3caa1b0ef41e08b7496e30ef41e08b70aa17190c05c858b08f54ac632f80fb0fce1f943b4881510a64ac408e55098cca173a880c0f9220248baa83c0fb0cbe127aa82c0b70ab211eaa56c03f2959540e05682c6aa031cc438b54ff8ade48baa7ec65f293953ee0d494f4a9f348549a1859aa9ef08bc0ec54f5845e076aa79c593040521d601d834910e953c62a28487176553be17180eaa9db1a3c27754eb8d22528a89ec03b227a095a78cc1531805135e2a284d71e3147264338873a39221caa74c2ad27b5539e3fe879ca9cb17c486a54e3808202b48b154e1851e47caa30c03f28c1537e05682c49cd313cc23f8e68a9bb0d6c19254db8bde44da881c2392205513e2e9944ea9b30c9c1dc54d7870e066ca6ac77d07c1476e3f791daa9a700b486c54d1803e05a2442c0511109533e0fe94cd827e05a2a65c7f908d9532602191f502dd531e2238878a2bb17648ae54c58bb20952a61c639058d53063188848a30f08ec39d9186a6c74d8c2005375a6ea1272a5fc5d7088e0a2c30d54bd80860a3ca5dc05b012948d60259234a973495433c54858a8a5212a5bc691296b04fc19454938bca524a268c69109a1109e02a85fd084d21d63408874a89716d4a255469a7ca51a2a59cd4b16d615c46a454b18bde492aa57c45b285152b620292cd292552ae2e184eea9531a4419454a7807e4fdc20252ff81fa4bfaa52d4510b3d528639c865f046e527e93483e4a93b1cdc9179451a4aa19eaa03c73907bd49a693487e4a61f050427751bb87ee46ea97ac34904ad4a2631b8474a407017421b514f8e0207041db514585ca03b2898c62d0bba453a864d2f5261d405e73d8ef509063bc27a6c24505313ce603392889e5f0d6c80b832684bf015412f4f298c0a40c278cc0a1090e44c2705c2db10cd16ae19c83491c15135e2d584d69e1f180c21c4e078742477a328c3a106b60c8a269c4d3008a012c70a44d38ca2381c2694ee98dea1582734c5451bbd381e27e868100560d242f18e0710eb45143b8c77110ea1aa2703ce07008a073c7374e07808a381c43382d70e2a38ba712c6390cb1381e2f1834909fa1a04a034e058c6e11e2328c04509a6194471e4df58c8611ea328c5e3069213f4a5244d3808a39d2206c049008a012c2f885ef081610342f584d300dd18661ec82f089a7003c008802b09a613f480245af8142122406844d39e8638542da85b30ba23a0c2d784d30b661744799847905160b6c12a87950e7e126ca4d84a11e55134e7a68f3709a611e43ca849b0e7e526c2508f2e8b5f16bc7a244d38516134ca288f0e8b5f1224316828b05b61356941825480df00ac008800f001a432426a85af1cf601bc7a244d384aa0b5c1678f191dd213461d0832880df16d42d985d10b6237d414582db04aa1e5439f84d300de3ce423c84a10936526c798406f85160b6c12a879910be1e743ae87950ff20fbc050862d091201bc32884d108dd134e14582db04aa1e5c3a1879910be1e541f7868109a6194430c8e048ca318b424488490ca218546e24e05898a3ca421d8dfba2820c9a269c68105160b6c12a879510321cfc23d84790a86126c26b84d3000e14ac21d949f1e5537d62e88df50f2a0a2ca3b4df58ba216cc6fa46198bea11144248dc50c921862236c0a10c5a11b26fac2db051609543ce875d1e1620641f78139290a01bc2a1847b1e6516be2e883ef1c32386c6fa8681294216d42e88339068a0d047058e0f1c1a0c9c194835b07220e847028e070bee18bc90192a489ab16cc2e885b10056003c0068e251cd21a0409a83ef0692529c701949d09aa135c2958543087611ec6fd8dfd0bea18b43a285aea94f39cc1a494a58d025286a0391549cd31744734549b8bea11140298426a54b18bc16a91d4a0630d6c13c4f6f8bee4e5a734c3490516393e340940704ad38967128edc9c5317d4222861a9c4b432c2da85b30ba200ac008800f1ede0b6c71291550f2a1e6440c885f1c523914a42854308f639a431684890ca538a609a91550f3a1dc40b081cd1caa0b6c63983d50651389616d83370686391472a8e4f065238941c883a10506526c7144e4f867e0c9c1ad8e4e9edf04d42e8802b07de0b6c14582550f2a1e743ae8f6f00df0284244873d01a201bc6e24f6f80560a2c2e882550f3a1d5c3ca85b50b623dbc22290b5292e) (q (ReplayFast.packedGroup 6 0x39ba9e6d63727995ad6119822d04762a22b59cafb04522e72b46c6912d1959ae12382eaa127424c303846083bf0f2cb35933d03bd5ac62d9866ead5f056c79156ad845a0f2cb35933d03a9138639887330b921a742708028ad575aac5bb83c11a495aae1e583bd171d5aa63989694ad4f18ec23c56a5820a12eab51c0ab0152089a9f2c2ff06024f928a9d6812c3a454ab50c14707460c8ab4fc061087158ae055962aad3b18f4162569b86224ddab4cc57d186d5a5e05a8226ad2b47c413d569383c203bab48ca8902b62b6ab47c63b23355a36b1a8524ad17111c6ff5689ac9225a2b43c241245158263099608ad0b05d41ba56838afa499ab40c63d05854b4600b810b25a159fe02c818cacfb054c0ab8b80acf705545fe56798afa221ab3bc377052d4e4e123824504924e4ab3ac59322ed59ce1e5939aace30e1c63d558d8c0e5632b37c5ff0c5159b600d8438acd708b41e583e0acd3091414b5667a29e1652b32c5bd0b8619bab31c587231959860ec81d5090e4c0ab2fd65f16760f04634565f87960ef459f565d98f60f2cb2b9248acb70dc41b7818704ed59660de82c4acaf15f465f565589b614f2b29c0991e25594630986dcac9f069c1e287b0ac9b026478a564b885614e2b24c24504920dbab23c63d29bd578e0c595e2ac8b0dd48ab9140abc74814af156438062459c8ae56418c661962a84c6692a1158fe2bd81550b36490e9218198aac341ccab0906aa0bb3c8479584431c293ad682e9047091e3ad2768c3791da1560e0bd823506fa560ab1ec263071a5762b1dc263071a0a72b1cc53d0a72062421c4c7f99320e0463f563787ee0fcc29c563584920fdc34d85ceac67098c0b956318e6658be31386e2ac5b003400b962b83d203bab14d141071d589e37781af0a99589621e8460ac47091c1229568ac43035c5538ab102b629c2b0fc00d04f504460888226a30b08ec1e59184abff14fcaff8538ac3b02c4162561ba5864c7c982561982ae2cbab0bc15702aa2d4ab0ac23502f64912408c0fd03022042ac4c0cd2b11204620d86c11021584e3e683568d731ae4abb56118b164a32974c0c71685045e9748116a48b49142cd560f83160dd2b06c1810a5d5616ac292d0ac175834b058b76ac1b054c0aa8d5aac17055c5df40d7ac16035c59d560b82a60554639560980d60a6a3c4c7890b3d581e5b181551a1958163fe825e9023204424f5603898e14bab00c58d0a51579611a95e4abff061427655fd9e423cac2208f42abf708841ba475382aa54623a0c7530e8157e62b38561037647a28c2c57d230a433aafbc77d2a3157d639b85a0abe705ec0cd55f18e6e1662af7c5830acd3b461e5957a9cc33b4473055ed879e2e7aac4c15303b94f96ac4822680f74f9403d55eb8bea511aaf4c03f0809579e893818cabcb1cdcab385a0abc74dfc215866eabc31cec96a54d58466054c1e594d50339577e0a38226a0ab0e1c1c08c669ccf415475c8eb109023aca701d5df1cce120c70155df8902398aaeec1c1037213b2439c87304a9576e018915d088a014c8b355d983160dcaaebc03f04ad575600c8090aba70f5c38e5455807e515212fc5fd04bd57467a18337206d56a60a395a8ab4b569409755cf90621f82ae6c14509d951569fb95428eb700dca2a875b04a9386e7399095088642a22d5c153032d083e2d58e1b066e39120eec1dd041a077a0d0c03b04a906760d0820f0339572e8be8bd4ab93031c5e755c786921414a5655c5a3fa46d418255c38872042c18255c1ab56019c3369526ab7f06e487855bd870e3012addc06304f156e62f486e0ab6f2a8c6128381182156d692f84beab2f02acacb55b3815e03aaad8d15706e956be5fb8a9702a62ca2ad6c1c1077156ae0338276ab23018cac85585820e5612abbc7312aed39867388e611cb156261119589060956a61d18328ab4f19b425d55a5848212eaad1c7330dc5568600780170129567e02d805906e9567625a866eab3708d42d05599870e2f2aacbc1e701cd56569148098ab2705ec96a516d801a562a3fec7a70ffa45b2ac8c36104f1563e244849cab1b129c0338438ab1702ac0f380eea8db014ca36480390061682ac4c3a7016a4b42ac3c1fd013156160568304ab07054cac0d2450b4155fe20d8530a2d7128c897916aaaf708ecabd557d844a04ba924d2492306433aabdc73b24ea433aabcc85900f955de2c6871690f3014c43c55758cda12faab9c1ff01d955c60a284eeaadf1ccc36e40d782ae2d22069c4a3225d000606b800101a521e60198878aadb115c02e8f0ea373117c04b487980fa46e443c556b81360342ab4c1030609559e42088530ce5559617f866e9d7b3af42408ebaaac72d441e58ca6aac3120c760555f815a03aaaaec21b044604ba8b5c66f22d611e2aadc35d2ab3050c19355578252555602080eaaaa708f410055518946466aaa7c17d25a9553602e8438aa9708f409747a982661ea2aa4c2ff058543be9fa90eea7d7475c9f55317846a4c5a8fbc23523ed4cd61249334aa8f18ec23d51438bba450a219c6cb0865547e11b951ea9f315b4a7c5131890244c2a32c5d728c94f9e19f93e686cf018c1b35239846248e2954c73925514abe11b92aeaa5717fca95510184724402a56c5e5295953ee2b894faa8ef00dca3b54838bba520a982c0fd2609) (ReplayFast.packedGroup 6 0x83493d4163a5fe4c0c40a87c482bb1ce495083de8007058c001815caf9b356c6968a492942353abe5c60308ae18a2a20c63523850946a208250a94b1cdc11794a4af93073c0e98eeeaf7b0fccbde4df185fe37c2be3c57b0ada2e6abe2c50526713e0e75182cf1f0521d62f1887486cf050c1b3526d847649b2ab2c63d2ac95c261189708acab1b2cb2a55ef8dea57bab1ec6c92c794af633192bcaa9318f4aa454778bbe51dab08c6f52c21576636995d8ab57183cad555518c765542996c18526594e861eb93a0a1275cc484957c38716326abaad7552be93d7613f8f5cab831824ae057c1894e549abdfc2831ea55ed6bda871caf7b181c2e757b18cda0fd4bd896a6a48708d492157bb8022006404a4ec19d1e3b02bdcc5ff0bd618a2bdbc55503855ed6a1582f08f5704a4178428d851a1eac3f14e8f85b23a3abd9c63b08e95ec601091d69d1f0b6c1688e8eaf5f004c00d8094af5b4004bd5c2831eb15ea62f38658af4f36e45cb85711b6d5e962f79428af47067cbd0c77d07b937c602d977a819f15dc2be8df08013073c0b08009019d5e7ebcf8f0109fe3bc2bcfc5030a023f8abcec2831ea93b6e8768edaaf3708b4bc354b98e6e52e4af85799820604ba33ac6752e89495e39b92570cf15e1ebc39744aacf1cdcab3859eaec75d8c61255658c1255927b2cf651c595e5e2ec844500a6459abcaca9918360e046054f9ba01a0a2c71e4edb9f360b3c76d57518c0e129c3375245846a491264acc952ea119d64368674af27308c59a83cd17ad5e4660c8bcd079a2ca2bc7d78724f55e367e08fb5088e38b2bc5d6b12c815e2603c819eaf0f21b4ba0544d814e5132bc2cb8f194d5e0e64f8b4907823242919d2331c095e062f79640aeff091c1745339a926179401f93389c3b0a1c70e577da9264b34aa150cd8bc64042711c5d92199387ebbe8e1f051209fc7114e1f9c3e3932bbec2871ecb0a2c1408f64aef7182413b5779a022141477f4e1f8506387abbbc5e30bca3f8a720c6810d063902354c6830d515dd67bf82d120053bde80285051df138ee1448e3a9cd33bd477d8ef11cd23bdaa47c011291d5dce71e977185a2389abb7ce3705023d62bb6cfe71fb6110c71b576b9fce38dc2229000aed338dc80082851eb15d9e2ff97658bce18a2bb1cc1707822cdabb0cf83059a3f3ab7fce3705164002b64c3c12d91549621a95272e965bfc2aa9524a1db0b44876575f85fe5a728b3c03122ce095a256c4ad01e15b2e12496caadff549cba5801909d94a0e16d9282a6271a6cb7f42d58c5e0b5404f931301a15d46ba88b9caebb3ed47db84431c595d5e7f38fdb088240029f4ce371fce40147de8ef900a64fa2b5ad6b52ead5d6e7c182d120195d661688f789ef70b447bd4c8b99162e4464c83c71b055ad616c82cd1f093e4eb5a8f92aeaf3ddc1688fd0aeab1cdca2857538e7249a493e57519b1e0f1c652574d8ae2377a645d74d079a0f04645574d96860efc5c256c9834e4cfab59c7372e994b5e39b823525ad3e4eb6496b29d833b041678f92992f051427447b98c9e1ee25c7cc9716a20efc5c7574f80260084077574d8c9e4b5aba5c7330c0e58e4b5d5749846608b453e4f3d9e7a13e479154f7835215c4a7b57479d3e40047bf85d90eb55d1639c83e4ae873a7c7ed8ff1090651562f29454ae831ce433c573f9ffe3f6c7f88e691ff15cf6af892550ced5cee93a9180ae731cdc96b551582aa545264acc95171a0efc5a746758e7219d2b9bc7390cea5cd6436927a992f0f341e08c96992b0f341e08c94ae671c9c1cf475b859e1d6ab2cd2112cb247aab98c3f307e21182b97c2af01b60baab96c14b0a495cae15683d505d15ca605e82e6ae4f06e4b7383b8ae4b05a429057238e1e1692b8bc1a70ad65c5a3ecc3c522fa1f649cd519587b24652b90cf13066e4052b8fc4431d8d5a0e31d84a308e9200e31e82c9100602c4113421384260e72764c5870e2d21f611c968282933b240a4887d092212348445683818e5a0ab8ed5111e255c6e1e58f14ae33091c173426180aa0982b8bd3f11b595c562c6871a8b0b16149464cfb81f603e467d5713808203a2b88d1371cc1077e0a981deae1f131c79d570d853e0d8414d570b8b1a1c72b84c23304522822b83c23b0b415c1632b85cead975b9c014523fad9648fc13d51858e764612b81d47f22c95c06215937eadff052c27656fd8b061c5ab7dc04101215be622190aa90ff21fc03f56f78282147ab7ad157296e1482b79c013004203a2b78cecd088a3b62b03d67d2c0d50d60069434addf51fc1944e83806e3a0ab76c70f24c55bae38a9262add30f146c156e78286577aadfc1bd2b7d5b9639c83e0adc7161c57c4803816a5b02225c80308955b8601f803b1e415b7e2e085c70cdd5b762b88daaadb73afc83796d98906419ab6bc35b05355b562418f24ada734bc68b8d31242a34b2b68c691064d5aaeb558d351b220f145cf56cf820201a2b66c4e50d3945a6018916890f3120443c56cb80c65aa27b6c05300a23db2b64c23b045e08d453d56c7a12239bc22190a4ad8b3cc410784432d87425c19c9022ad8318f416456bf847a038c09756bda4c612eab5dc607086955f610e957cad7304040c38068ad6316c4b5856b78036005c006826921f601a23e4c7c90fc158de85290c1088a)))) (q (q (ReplayFast.packedGroup 6 0x176ca3d58bf80de631c28b903ab177128421c58b9889a409a037c06f0022105c2f585b30822007cc5c84890fff1ffc81b406fb17662fc03798b908b2113481b803520666314813406fb17201ac0a78647017a493c2079851082201bc81958bfb17e122424898c0b18f124481a58c388b2493ac5dd8bf09121244c6098b9006a40cc16d83ef026a13f481d9851317611348ae98c3204d631616d915d07de04d4c61c0532bb61e5405f873cb18340b478d9034b17f62e42e185b5082e103c007848931761ffe2e9843f089a409c816828b08f21ffcc5ec49b293562ee22c9036b1734eec721501f8d1e3c6e2a884ec9e070ce41a283491e053c4678883370686407a788cf1b066a3c42c5bc26306154dbe263872926dd62d62bd9186a51f08dc1e680c5251d49e693c8118b16708ac06392ecb1630f0493e58af87025e1ac56c2d30ca644348e758ab87024c9aaedc28b2bb562a627880992fb1629e2bf964e906717b432c4813819a4cfa108c4650dde06bc961854f10660844409849cb14b14a4a9f8524b147145cc50c5f1082d627e1d1832ab13b3dd47cf83931f6560de11e8204823f010cc1b41198232084408f481f82f61e2a2cec59d0a12207c41e589b81f64fe29b9c56f08ca153a9a1c0fb26e6541a2a7c59f2686153a88bc481222d4eae1e0927d034e4eaac4cc7270739625e8d09304a6631cdc9985895821e624e34995ccb1230b04b4bc0b12d2d623e13f82811c59387670e8f52b11b1b24371588b8cc21cdca2893d4a5fb1cdc97e93d4b11326644ca8028862f04e418b58878c6e11eac42caf31ace0df469458838c3e18942e755e7abce089ac40c2471db6248a782cf05204a0cdc793587f8bca1764825587da08e416427d8f12b0e361c4840430d848e0c32aefc1832bbe61ee3648370b0f34ca41005877894255b2c3ad127008605bac39c233046e2802408c663102109761bf825d1ea55f26317865283a35f2473d81d11d29393e2f18e4ea8e3011ca385871a15613e4851586f809203a2c36d11905514be62ec828b22ba4be4714586b95462cdc0a98c04b0d356ac0879824a3074f548c19744a3c34e840da91e1040a011c9a5536f8aea4dba94fc57527364a7c90a58678d8e14e2413c831104d61960ab82350335618e35b86af0b9d61863358734b0bf08f40718206a4cf08bc933585d8c0610d2c26c58302d906fe0df984cb0730104c1c585b82a63562582cba91a7e054c58250f78df2173c23885668d1b1a3434790f6b0af070495d84eb30ad61660e098578e020ed20efc38703bd6156301942eb0a71b1c8bc58518be2103ac1fc3f50bda60fac27c04b082d61360dd8028a9a3003ca68533da67a0f82bfcd7f90b9d612e37a8568a577070495d46f98df21bf42e7584980961052c23c0b708f5611630086cb0b9d610e02480af01d1610631a86370ac160fe31b85ceb07b16ec32c583b8a1e47eac1cc0af005160de0a080288357446405282ab03561cf218bc689062d09a600c8269064511be316846eb06b1e54c1a47ff8ffe1cfc3cf983590aa45743278860a69357d49a48530b0671ab43599508b0631b2439a57f18e725fc26fac0b91be960960339824b05f1b1c36f548980225222c16c013004203aac15d0d704f53c161a483391e0960a67638ecd08823b62c13d827144a03345035827818e032459d52e981924ba2c12c60f0871608e367853eb0430ea49a35815b02a0c1ac0fc695064950262f194089e4b3d24792847f1e6d607616f80ec8d271a5c3498734b0371b2c39a86970a8160662f78412b02f041c1845815820e0b1ac09c60504f16046114822b13f9298e5318c2700e62bfac07c68d0d161cd2c06c6f70771602e8c786ff0c860eda910c0fd24410f7e39d83de8eeb05540cd87750a5d602639c83dea6a31b1436185cea37b1ce43f591bd232148e611b838126a248e2c02c38b30095c1632a9704ac8b197c33c53dd846e4f7240dc23701f61ce432f881aab631b4cad848058d92062cb2245af8d8e1b72236c5af100a11b2c03c23700e64f769ee811cb00b01ccaf05261a4c246429c8c23127211df63be9744afff1874bff58038dea1bc439786dd0d6a1accaff8431233d600635a86dca7ab1cdc9ea57ff8c46467abfec6f50e2d5fee11e95530e2a080abfcc02108f55fde35686dcafeb405419c905e8a6b14d4032843aafe71b1c29f44e589ca15a241cc5e110721a0c3b854d5870e5352bf8c66101f24c72bf7c0490bd61052bdfce372002111c7ed4f5daf7e0a247ae57ed8c6e11f2bf5c65f02b95aee21a96bb2fd3182c39a56f9a12e5be473a57e79e720c2c33696baafcb4fd4014922d00b60c2a186c24506195f8e8ef830cafc308dcbc754ed8a5253b429057df846e0f8abeed3dd02355f6e34784e6a1d343a4bed8c73077a3242bedc3c9077e3472874cc9f21d234b277bcef71fb559b62e0966ca51f4a3c08f569f8b7a5a7abecd79f1fba402c2828efa9fb314047ec57bfaf7e3f02bebcfdd088e38e2beacfdd1ff613ec77d548d870e0e04a4657d380961042be8c63f08e9084e3f187df0f9a1f4c1098356af9f1ad4b9dc5930e3d38ce71c84851c6556c60c5937f228256acad853ad8e5e1b72950c72f0e0a1b721efc23b2e7508361df82a30e72198410682f9042208549d6420d8f8246ac3ea87df073e) (q (ReplayFast.packedGroup 6 0x3a6c2a28e9c8ddb43244cc4687883e26bc75084cb819626ac108893d113e03e42b585910b1a236c4d1822b0352046c3b187832689107e4d9889f042224f420f856b2202227c1fb84cb135643e426444cb913e132c2a18211127a26cc44f856b245e20ec8d591cd0542165c4cc85950e9a4c6c4be44cb8b2613264cc80c711b5107e44f8239042224f44d986611e22191cb9c4211936608444d58ee913320fd41fb8587134615ac95d897d1282236c20f89af045e472c153c83d0f06629c4a64211936627544ce899908ca107c26482a70e2a250446d89af0ae208bc32385b70b8a197c39b91cb0cb2084441e897d10160ab4b948498854f250446d81a9083e26bc2b8822f0992191c4ea899d05e616dc2e283e707e20fcc1fa83f71332119484390af214226cc32c865f0e6e0b2cab3821126e6175c2fa897d0d0e1bb415687931f321edc153441f91fe09042d289d5133a23fc4cc80cb1356119420f44c99282236c4ea899d11fe4d044cc80cb135611942bb841d083f16344d184b913320fc41fa899307f2421220ec3f107e60fd47889087214204a425c8e650886264a065c5831dd103061f383f107e60fd41fb8f110b1a160c4d189ab07f2119483f908921063b1420f841d0c92192c26484cb019603048e953419282236c4ea899d135e08bc9a08921133215f44d9865f0c9e495a3d8c3cf0f614d06013801d00460054c4489af1282236c2be822f2e5625f44ea899d0b3620f43c1883b105e4b0c9a05345a68a22fa9a0c9ab1dd2161c98fc9a32c9e25324a0c94124de26ba4a0c9d5133a4c7c4d9865f13321cdc4a0531f8b6e171432c89d5133a266449089b30c9e0fd4b0889ab133211947fa4f1187e20fd40a489989e073c0c788530d81ce3b6a945c231268126f61b1827892ff0fd41fb897f257626f2891c6591db5440e39b81a902a663aa774c3f507ee3ba2867c65f2e71279e7b982cf1d21276e945931f232525064ea899d07ee43e490789ab12fa15bc10848ff93aa12f44f38999128223fc4ea899d1366227c07d862724de5cc446d806b0456276c08e930d1355279e4ea84be928327541fa83f7128226ac37a85610b0612fa4a0c89f04fa25044d989d5133a03ec4f3928b102e1dac08e8231117d279e013801d00460054232988893cb09f48fc49db87ea0fdcb0886f511b615842b58583133226bc063910293ab19b41f983f5021e12c24c3c221043a08124a0c89f117e01cc47f492ba172424427c90c492170fc41fb97d4918b08e4a7c4563836e158a453d3d7258e4bfa11fc23f036a261c2db85c5114e038c4f389c3125619644d1864f077e3f42453c23f114e268c48589411189242e0d182370446242c05e932092170fcc1fa80f901f6242a4a0c3f307ee05ec0be894092eb043c891423f847e256a4a0c9752782276a485c9d52246250211fc56313be17240138015121625d419393a1130e0c44462816f06fa081411f89a313ca0ef486793a9a75245f2485c5c9004e242c19486f7004e00540b798fe9217268c1f983f72782276c0138015118a05bc102821d300a61ec1c6890ab1ff1b2410480270e361c74c7f890b071a6404102821d06e661ec13194a9274e4ed2c80c221036a52a4c3d58ff8e3a191c46289a3070e0fcc1fb93c113b660148f08987077a60c432d815d13cd60160be823d047e229cc0289e4b1fb52a48ab814702d963ee34b84e6b1f361a418458f78dea600427658f5a6f6549c185455b8e6a156cc7758f38e121cd2c78c4a11c0963be34984eca47b0f4c91e58ed9db623c2c75c22f0ae21e22c74c56f0afa15e45dd58e7806e00fc76258e58c161b1ca1754738c820ea41644c1d97be4af460e4c07870e0df4603443187e610c4a3994c6b1c718cc31a873482235a8c08858e18bca4fdac6fcf4706723c2ac6ed1d70b9e18e418458dbac162a2c0ad8adcb1b31b249f058d78c6618e49384d6fa6f65a9c6b758d5857a199c9384d6fa25e0c1a574cae91ade0e041be8d3489bb1374c69c185298d634634784ecb19f1ab435985cea7ef00fc9fb84029adf2b741bc8afc9a2b4dec8974ae99a2a2ba41c38d6e9dab3b5427c8edcb19b182c363843cb197154429258c98a36561ac1ac6393069631e17087bcb18b0284068502f8b8640bac60c10501fe11e2271c3f30862061429e84e30b9d62fea9a80eeb1730bc405682e8b06b530c16180b1061551862f29460afa71b1c37157d1a75a1c62b07c10306151036208840d081d531e363853ca9174e1c9ea547b845e15c42cf52e98c9e15f492b52618c720b8ca81524b8c2e1cdc9304a2b85b20b5c75249f59456492c508807913e9492e03b8075151928ae5e68a2b00e62aaa8edc6d32c1d3ec67d883371e0140de22391db298d1ed63da92a4a05f0ac48ec44cf80a60fbc39f873d099e505a814d2e91455407e286901e8aaf18fc2ab847a9e1337d492884769e0f02cc25284768fff155cbe8406f891e408c248806f0ffe3c2cbe9851920691ffe244902d00de3c2c24890352212116492585190ba216cc2da948b206e116c22c843f1e0e0fac24485f5206640ec72187ff0d020a2c05c9835289e3e2a783c06f09121244c5c8f090bb63c1c70590289e1340bc7848e0b8a325f4a2edd4970942104c006800f289210e2037d8bf00de631c28584f10692382c3cd88512066) (ReplayFast.packedGroup 6 0x7fc2b580cb04220fc4833812913ca1a1a46dc0cb07e20fd486484cd11b6032c06083f107ea1334864870f11fe0d1447448ff87e20fd4376c6ed212d23a63878593004e0054471c8ff12b5030601383f1002a0fdc471890f11c6032c1088027004600540b8849512b623a48b180c092070d141a18f4681830fc41fa84cd219203041e588db8e2a236a471c0cb07e20fd448188e32191240e1088023002a458a471c70f0999236e1f883f52db5133698488db210a122476340cb804e0fc400a83f7099a240c48380cb139e238c389972491c7238c4a98027002a270c0b8815b0af6244e3898f408197241c48188e312a6009c1f8801507ea0fdc48989c302e2056c06587131cd1244e1f883f7122616342904913804e00540b449079206009c1f8801507ee241c487c1690a49241e0138015138605c424a490387b2249247fc16f0929133626683f120ce550c3fb879f0fe2217c1fb907511fe240c83d84f91386164c28f48ff91fe41ec481c3f720ea0fd483783f120ce520c83c870f20ee3ba486d48ff804e005443388f782d23c52266c4cd12a6238c1e580c0910303e407e8897096a25523c8d2e502fd13361088027003a0fc400a83f51102133484294552a8609f43fb879f29260d1419a8343216a40b43c88f3291030844013801d07e200541fb908b28aa550c13e87f70f3e524c1a28335068642f48198f3b0f2322040b791f90a3623da266c8ff12a6172401383e707e20fcc1fa83f7067a0d0c4818f212a423c4c79585e52a860ca419387ed0fea4aec9e0835b0e7e272c4e38ee3099a17f421384690f21240e01380150b2605ba47fc56321b6084400e83f1002a4244a2a954304fa1fdc3cf9493066a0d0c81a8f41110247e447bd85f1249236e24088da8d0f0fc41fa83f720de41d483b85e50d0e07ec9fb84fb1e29236e2478ece916344648e7489f8a4a1c4c29044c989063a7a108c4c91c6e0fc41f9976d113e09f47ed80331fce014c1fb8ff90bca22c47de829727ce3be410893c11376236c802834109f2518246dc3f51fe20fdc7fc85c9004e253c1978fa906520e444bf8545098e3ffc28d89b8842300742df896d04f608441c0837928d122c62648e3707e20fccbb6889f07ea3fc41fb8ff9129e22c446d8fa9066a3f2c1c6896d062225fc2a287131ffd236e2e48027117f0e3419348b1929e0fdc7fc83f11fb6005480284f906720d141a489b91f523f2c77c94cf0a3d227e00e85bf12060a0414582871eb240047de90310db63ea48028339129d13261f883f3087e11842648e3707e23f6c019827d003a16fc14382811f7a3d6444f90311f51227e1fb8ff90d120fc47ed86db200a13e4447c339234d1e4e72c8e63090239ca3a6c5e504a91bb676e848321691a1eb6c8ebe8ce73f6c2408ff089930fcc1f884610c4e1322265c72f0dc113261f983f108c2132406088b1070e23da264c61312260304265888f099208dc8c184b3121d132e48980c10e7212d425c8907121e197ca2897068993241ca50888e84c317f413044998b6e171432c449587e20fdc7fe44938dbe107e3978718872702f4153c64721d90306013801d00460054c4480c1135e0e4c46d82a7004e0fc400a857d092a253420f89a30b2a05c41fc96ae883f124c24c897d07aa107c1f980c1135e0e4c46d822f0afa166c41d880d042224f424a89ab260a267408283f5096226cc39b87310cb61ccc42088530d6a1c6432396510ce5126606089af0726236c117857d0b3612544d5894d035220f43c183c5271e22fa24ac0c1135e0e4c46d822f0afa166c41e878307ea0fdc95d8ee90b0e4c7c4be4493924203044d7839311b608bc108893d1366266433096b2872703044d78211127a0fd4b0889ab13662664330856f0726248432794b887270fcc20f8493133a0fd408284b10e620f64b3a83d9083e038c1088493133a04141f983f509620e4c4be9611135603044d789990ade26cc39b8599107620bc3998027002a0fdc4d19215134e1504110816f2aa50e4e11e80270046171400a931b07260b142c980e302de48f2249c0c1054e10fc24d84ba883b15bcb0d43938046171498d83d7036a617c16242a7883e009c00e8023002a264c25a9889018226bc1fa83f7072626ac95d90f91dd2161c4be88db0ad6268c11782a70b350e4e060899d135e084449e856f260a203441d95f11365030620f84950992032c4d5841f1332084449e83f307ea12dc4d9899d0cc203f42329305101e20344058865083a0e4c46d85770182276c3238721092619cc1fc84411346163485043938992032c4d58999042224f42db80230b8a16449cf8f11059225f432c961b07b20e4a20ec0cb1356266424c841d0ae6163c4d144c9883e26642db85c507e20fcc05e849901c612e409489b3124219644c9864f1c35126606589ab083e266446d8577083a125625c8992883b032c4d5841f1332084449e84b7133a4c14232880f1016126424a864707f210742c689a2883f13244d7841f0046005493780e88993132477489ab083e02f410889b3127a227c013801d00460054880856f3111132620f80bd1366227c108893d0ad6132c88089ae883f227c20f89af0d0e1bb42c884c88ddb0fc41fa86ec872725f42e4802707e20fd4243848d1f2a41941c9832920411a1e20f89af019626ac1fa83f70d0e))) (q (ReplayFast.packedGroup 6 0xcdc49a4f118b8e16e432c8247305a3b6a75fc2471db5398e19b81d49277224c48a824712765ad24a1c247276524ee44989398b72171c32c48f38c8e59aa467c7830fc20f72449c89311e6233a449c9351cc622d44498938916b092412383d52421224e49d8935079608b44a28739116a0f843f3878724363afc4a1893b126a0f2c11689450e7222d41f087e70f0e486c0d396ad038a00942dc80210b8e004c49f80c7091a121c44984b7097211e420981691e393ba637a871a916b24ec1c388b49dab15f490b48f3928a3b5449d873907b23ba444997df0fce1f943b4885311e6091412382e905ce191c05e86772c120462479c93b128a224c39c97df0fca214c122824711e60ba4bce86470ced3ba61ec8ee29dab24ec12482470776484476a89389dc7038cb8c4ed5877a24d2767c2451ea93b161188073032d3afe2be893e9d3b62641ab4e6382a622d272ac2811ca9393647d88f3122223e446583c125513926364838e893f106c4068825093e1cacabf4e4182aa055c5b54e1d9a2a55a24f6c66d2d4d279600586b50e5e5ffc36e49df8c82537a4eac23b139f197c06042838bee1764141861a93971b1430849c79a7e461c69349c3a1ba3f4a344ce411c8a1a2473649bb867250224dcc033228507460e89226936708bc116822b14bd26be116822b113926aeb799718934f065471b49a3a0e20f72060c739293d002e00580c08efb4ac4ba245c580ea4f7224cc2330efa5462011c5e10805002e165849900160b2c01185c52eea0b1c8018fa905b20e847e5499d84724bb24ccc73711c5264e222904292ff15e48c3497d85be6082220ce49088239324b6c443088e4142483c6c1120d258e33098972e8125762bd964e92b749a41f149558e7619842d092550631254e313829c929f03ec965494db11e38724a0c7eb258e1d2a49ec7310e3524de3648372924b411475b4921a012445c7f949198e5e1c6a409c1a90aee0f34409490fa0d241cc835847f20f91d063a0807e921708ccba24907898e583247fd11d1c5123a60a994f691c708d4ac048db887e130a3f9c4450a611f5e2c985268d4f08f407197988b9b0f3cac445c984724bf22dfcf75059e3a4a2dbc2392475158e08198b68a8b584c3eb44958cbe5e3a1fbd33110d50fd6a2a8fb487e712ec26183f1820a12c21f3c41b25790c6639c867a862f06a42329374849f197cab3424d8cc2495a11fd4332fbd0846063910082730a0471540cb845a06a40ec40278d921b8200ec0c5267d00567bf82cf1d3d002e126800b003a005435a895a802b009c00a84f102de0fc41fb80cb1216034627b8fd8803b002c126802707e200541fb851f11c5002e12780c107ee002c16b8037047e179400e84f1092a561c83a84f920f500762b18211003a0fc400a83f301a210fc04a82952ead03461fb85c90b6d002e1fb824f0b92158c12680c10596084401185c507ce0fc42df83f307ea03440059081210a422c84b81390bc61a9c43787c7062e0c641a6839129c20b1c7b58f970bfa5302005c563049a08441f983f70bca00fc005827d052a575c2a287972146518c85d40d1804e0fc400a83f709e212540b581fb1daa3b1a005c3f70b92158c12680c10596084401185c507ce0fc42df83f307ea034484090852116425c09c86a710de21dc3e3831706320d341c894e1058e3dac0058f9681a30fdc2e480d10b6f100c3f687f70f8e16da2e4c6890d0642f22dbc563049a03041658211004617141f385bf07e60fd41fb91a7216a42f48558139062e0c641a6839129c20b1c7b88f9d00170154053800a8ac709342db83f107ee411c82c905f0bca00fc34484f90d4e469c43b879f110209f4068424f8e26093a2a2c0c10596008c1f8801507e6151420185c901d660a22a2c2110b7e1fb43fb87c70f3e0c5c440834d29c25eb2127c0c11f960b643879002849b03041268335049e0cdc19c87f30a8a1c4c01380150b9a3d1a2a2c3370ac6032e1f883f507ee3c842908f331e763d042a284f30195158e1fb85631ff20fc47ed83f107ea03041268335049e0cdc19c87f3002a009c0b481f9219205bc27884050fda2064a428ffe8fe7009c1f8801507ea0fdc833907520f641bc78a816f09e2146c83b847f0fe652122e6c1fd02d116de19785cd04fa08442db85bf0512400444bc45f0c5122062f295d68b9b08fc10883f307ee3fe47f385e528ca575c80087950f8e0c5c1a6834f1eb20a4c2e646878d920dba2e4c21107e20fcc094982881a3084400a843f003a0252060c0c101a2158a060c211018210fc00e8015012204a474f40d184220054060843f003a025413e8091022608fc01c8483014203443ae879d0e99158e1fa8ff0847f0fc47ed41178bca529a065cee913bd030610885c9004e008c1f883f50196030446d8687022e08fc84890b10902430caab82e505c641dc19a903526360ca211fc2110252158c1f883f7047e15bc2bc888113bd08fe00a802301d6158c1f883f724de0f644f68573047e220635a851e822f158c05e891912ba038c44b81170ade23a208bc94f1102084403581168d0f236c05e80c1042201ac2b58687129e246407188971102045e08b88e9a4de258a08bc239022d220607d888112aa275449b468791b603040fd80cb07e20fd4343834312063c8479984810e1e3d12343c8db0182) (q (ReplayFast.packedGroup 6 0x1a1693789ac843308ecb8c82e9017a1a120edc21911ae076c4f448d78432235477741db83b60cdc46842198492091c90881db11ae23441de88d883b708640ed89aa91ab00940098168869f054c44441db8432076c123834f2e320ba4450830d05e6091425b81292dbe0a5c36c88b3b1e6498a1a7c34f043209241239211061a0bcc17486471c9a0864b8c824502520a6a1a7c34f04fa076c12288a102525da2450c5b90b82275a1a7d71904330864124824724220084009834f112224d4479434f83b60d3c25b8927124609241239211123a0c342dc85c70cb24bbc49785772c350d3eba78249048e48447b8897b1142250a10cc96f0432044c0108013125a235407389eb1d1e0d3c48d817b11650d3e4b789db034e24b41868219045603e408982490042091400980e71236248c0638ea91d160d3c4b349db8226008400982cb01ce3a3a496c96f043208ac08982490042091400991db1356039c75f89db13d63a3c496817d11653a3e115830d01f2091c0628e8f274527ae1248247242227aa75fc249048e48440d389eb928624724edc30d01f2092412287490fbe0f741bb868692df044c4d5896e934b27bc4b4496f8492091c908897b0042004c0738f71123d0866089821907820f1c4d5891e843309241239211022625ec4d588a083b7076c12482472422086446c8fef12f5235608989aa8433076c12482472422086446b83bd11a1086612482472422076c1e083cb128d076e10c89a503b623544b48ed512dd076e4d28249048e48440ed88d712f6092412392111daa26020edc1db1d9d27369d291ad05f5076e0ed89a5139a27a418682f505ee0e6418889c506a1273611d822f11b1271639b8964934b08640ed8249048e48441868245131a23b44bb81a713d226b44f8822d0e7219847aa82f506a108664e28247043226b447689f10e725ca44e68249048e48444c696c90ad615fc2bb89e113d61bd48bb4219843227140ed89a5073227a24d2c249048e48444d2421983b60c34122821905ea3d5210cc9c50492091c9088219134b3e5c46b4219849209148ed89db0c8e086475f89a513621cdc8fb88ba9d7f271475f873b2e3202f49334ebf84763dac186421993b6191c0ed830d1d7e08ec10c8f6b91de1984bc7421984760c34124857d13a2198410c839b1f413afe46c857d1329276ebbf89c583b609241239211061a091475f891d119a24c40d3822f138a27a47aa839b05ee0bd44ed891b0432247a4edc311122d271612482472422271210cc249048a1cec9d287e70fbe08644ed884e9e9f15c48c94ebf8492091c90889c52e9e250a47bc0c71245076e7b58249048e484475f830d048e0ba432381db11b226b44d88995045e3e520edc24705d2191c0ed8f99061a091447b8f8904760f0447788cb0cc23d3c13f978691ef3e6412388f683b73e6412381db135a23de47683c11eed076e7b58f991f3a091c47b971905d202f47ec88d9136226540d3822f0afa472c41e878303b63fbe1e289489fb3191c186824504763e241e088ef0cc25e1c09496769f13091c7bb48f79ed609241239211123e22847c480250026245c19b88f69f3b0924123921113563afe75f891e9f333dac12482472422247446b898d1f2f08bc124824724220c3417486471302263c7cac57d04993dae124824724223e547b5897a9f2b091c7ca83c71eed3e561658249048e484475f88d88f7f198439b91cd0f7e19e27b8c3c712853dae1658249048e484475fc8a11eed35be3f383dc92cf521c1ee439f93de259a177c7e510a61f9c3b4830d048e5d041779544854b0e74152839e93df0924122838d0d0d27a61248fa093b71aecb4249d7897218a2342c64725d90bbe32380bd05dd0a96152868491e7039c4a14893817a23ca186c893048a091cab4830c93a700842e3847913a215bc2be89ef2c2223ba4e2c9c513a624741e788d693a70f0c1e288cc938b245c4a383c711a123e61c283bd11f127063239786862f0b2c010824700264c32186c893061a0c5c25f49898ae2485a1a9c39906a30e6c1a88353238125ce1de891692e360341ed49458d760dd249fc0fb27b924d644e889b0782222a48ac65f2f0d23ae119838b01811df611b87390ef9228645088cd07822472450c3bf079a235a24ac237092920de1c59806861b043c336830c862f49bc18b4827acd6620218bc893048a00846b78893048a091c182821f062e16923c5c82724290c5e449962327ea09149bd8247060a03cc10f873327260c5c91482230e6208942b58249048e0ee412288df130222844b784bd034e08ac3c589c50a7e114c22a9769053624123c5c249048e0ee44c089c10b960094295818123d21e2c2b48837242a272218bc247048a224c182821f0b4a16344498245048e0c1410f85a50b06224cb118245048e0c1410f85cb24de1694b79802509da23ac76d966b062e24ba475c5b90b8e091c32c88e78e2a0b9a18bc5b91126588c122937b048e4fd439883050446087c2e597b104920ee493785a50ad61ccc9c9822501e6196c29e88eb062e131c7f7846512e2228c4c188e5030208ac0d3913b24290c5e47388a512e6274c1158181062d23ae4c488eb13d2275c377846513b5224e49a8893122a24ee2e385b90cb23afa49ac893122a24fc4a2864f0b8e16e432c893b04925d3c0fc8eff1f5e) (ReplayFast.packedGroup 6 0xc3407c81db07761ce49fc914b11ed23560ed87fd038a092401080131126252446a898f1dd60ce47d887112381263e0a988ba91270c3407c866103b60eecbf0889327f1039e45a830d0ffa0a9c07c81c50cc2076c1dd80210026039c4c7891f2fc24fe432380c7104d263e3fe82a704560c3407c81db0776031497393f90ec61e0c01081c50026039c0ed83bb0492091cc0681a31cc62522153c1c503b60eec1868021048e004c1ea80e71122227415392a891df076c18683d707b2584444d889124da22a23eac3bb24ed1f060ed83bb061a266c1eb83d912f6247c151816325fe118c3e096110faa4ec44d447fd8ffa27c40ed83bb1362274c90b47fd915a49bc477822b03b60eec186802100261ff40738933018a4b9c87f87e5136223544b283dd067e39ea3fec9d924de23bc0ed83d5131e25944d881a7115a23bc115830d0cc6076c1dd88c9070e268ca8f87e70ed22054a2287eb257a05f40bd807300ea1ff28e0c0e92cd5398e7318e9084a304cc12851bf87b2076a8d7c6610181467e0329522a313188c30e85cea3071cdc93f517f818e465a8b1c1c10e024f8c27583b4a2a71ac426f851ea29703149565143a05a080a89dc0b90c860b12895d43d08f618fc38e511d8cbe193cbc75117821a00a287ec9e522ed43ee10b819ea1ef0f3490b50f1a77204ba877c7130d1e57748f550eda7c2600435a91c31ee254022a7c1a9045e153a86ec2392481436e05694eea18714e49bf86cb064d42c62f7918880d31704302860300d200a2857c6f50e3102ae0559692a14308bc97450898e661b7a843c157070e05f4841d5f707b942061ec82088a27012c0a0851302dd1ff63fe8260a0ff181412285e920fb44e4c0786410b9d225e3028293112d41e630397e8920f448412f478b8f16241a83bc3852309002e00598dca0e7002cc67506f80165c12835c00b26f940be005902e823f002c08f50698016620a833c00b30c541960059838a0b3002cbfc5051801643da37cc00b0df1411e0059844837f002c0df5043801661e281ac00b2fc940ce005932aa05b002c9944fef80165ffa7ecc00b30053e8600593509f3b002cc194f9980165b2a7cbc00b26653e5600595be9f23002c9974f8f80165ada7c4c00b2a113dc6005952a9ed7002c9f64f55801643ba773c00b27bd3b8e00593ea9d9f002c8bf4ec98016475a760c00b26693afe00593589d53002c95c4e9d801647623b3c00b0ecd3a3e00591c49d17002c8a54e4d801646ba105c00b041527ae005919e93d3002c89549e1801643ea4eec00b21f9276e00590f08053002c01445cf8016173a4ebc7e30fbe1f343e98e9c938b44bc78497b3302d26ee0be95e093570914bd6499f8076267634189ba931b08ccbd14985848e00521a8cffd06a2261248ec5b512392576117895c8633198418c498b87aa4baa4c1c2352495260637a8ec892fb08ec8c14973846e5fc247cd3e511f11d3601f874c92df051cc4f4967847661ca4a2c2372e8913960dd84e492871b0cbfb4935815a25f22edc44d0bb524be00582f3061a48b2496c3c52e2d002601a80089253181ca924789845e1e22270c5cb09c124762de968c923708a4b1f41df8466077a47cc63d22a51a161459642819f15fc067439b85165e5a1ccc609247d0bde116967285eb4944ae24219861a251c151891683b7247417a81db1dc624cc10c891f073224c49d287e7108608ec2dc85c70cb2248c8e585790ade24a4497927305ed0e6648e82f503b63b8c1cc82190b7200842e38013096e12e432c892308f2104c487439985ea076c77188f904320c342e580250b72171c12380130b22164c2c58659082e13b41a8839905463b047c88f8f09f607ec773439983b616442b582f51dc6086448f921712610d4618689dd133e2784936892885ef076c2e5802521f2162c0db91e90e3e1454c1b41af835e4dc217ac24706a20ba432382e704320c341228f771eaa0bdc17a88ad113a5e3c0ed823b24de22aa17ac1db05ea08e411b868485eb091410c8f55048e3ddc05e81db05ea0e6439b87390d090e660ed89b10e7649bc4f842f5861a0bd417b8219237e4abc4d84351843227a448e88f9061a09241228247112224cc48f80f90cc208dc39c927b1eee3d543ef839907361d241a8884f02ea251448d491d91f208641868247261523e61248247242223e4496891d043260b44a1492d848e0ba41248247242223e444d8219061a191c4c786612fc225ea47cc30d0492091c908898f12f6260410c81db0b7200842e3801311f226342c884b7097211e44c184132c2241a44b1898a91f30c3412482472422263c4bd86611302076c11e82190b8e08ec90b978f0ad6191c32788f901c6247210cc2190492091c908892d043216e42e382470cb25ad2496c91d12e6247a47cc209040e43940a491090e3d086610c8ee303b523ce2c5985e8e4b08dc3b090ff23561f943a5872507c90e7e1668e8c85df032432791be8433076c93788f3043223e44798249048e4844186889b131e251c11b866107922474177974506f20e7a47cc8f30492091c908830d125a226c4c78947046e19841e488f9123a0bbcba2492d91e608661868247077e0ef44af8895122e25944e2821891e7076c124824724220c344bd889d129226c41e1891f2e320ba405e864724de26b446bc7371339))))) (q (q (q (ReplayFast.packedGroup 6 0x444e8ab92812375443e4c78522a02b0cdc19f9014a20f06f40dc8028a18714dc9a74fa58a2261427a5c49f28453cfe039823107164afc4a24f3d857206f497183089e5317bc0054f278bce5f2a78fc3a122ad3c4629985530aaa399639a919f2f81398e25091fc9c77052c34d94a29bfb1434bed47a986761ea26b6d5c131f256aa5d9c043226527e64fc8bb31e7e13fc78f4bb389e613d479349f99e7a3d2a4f8c22d070e16aa4ecc0fb0cbe4c724e9c3492f8926c6807828b1c7d26be23c84770c7e15924d6c517318526a61438e3a934b08b41e0933d2435268e11683cb119e0bda4cdce651cae12346fe498f8d2655c24bdcfa10dc125e60f0913292ef467c21c4969825246e24b2c63905c20b0c89d9280929f016c1499292924f455401b942491ef16f42da862890c31e5c3a1886091df06a4c7548ed8d02513a472c8d903fa2322471c2db091e515246cc2911e51235600f82c69193003496d48bb93f20de44fd4819a2324a9226bc7f91032135a45cc2d12f9122be1be8d6c915b22b41c4838515e122b654b8387183122ae02181689153181431448a7806e5022354c5e306721aa241cc33b1071220644085e5259a57a2452c84121fe0e4a109c6c106f20c4410983e0914708cc588489d9af20de46a5489badba2e4a049c017012522660be88e2912b08ecbc74893912615ecba64893976615b45d748918b8616d432c488d8bde1962445c00d29012226208840f001a16c421c485b8cda6252413c56f23951ff6360960c8f8b003c8db47c180824d523dad5ab26fd1d6686181850a75153633097368433076c1ec88d081ab035444a80d50a9a252410c873912c9086648b830d01f2076c1dd97df0fbe46ac10c914b11a1086618681db07ae08648e689648a9b03544b281db12920f64468854d12a11ba62488fe08b0b0df41c389a48a9b1ce40ed83bb061a031c957446b8eb2507a234c8bb06f222e2153c6c70dc1039e97d915c81ab03541538249048a2224073868711320df416a40e781aa0a9c00d801308d6223404784690502039a235c37701aa222418688ad0cc22274119846b0a93184c060446b81aa22b40ed83bb113a501c3f18779111208cc4f7889902f60a9c00d80210b8e0914009829b00d602440cb814f02ae054c452888b0b1e22ac477845b31490fb674883391d4d039e124824501cd035618680f9054e035400d824500260fb4035808f0122189c14c837708d6232445d873927b911ae122801b0026035415383ed011e0244313829906ee27bc035830d01f2076c1dd8231023a1d9487f87790fca0f74993896887db0c34122846907da11ac46488af1176198414d8297046e184c1bb80c088d7076c12480250b720914123801308d5151e0ed85b90b8e0f6432c446b89364014038807506720d242f18f731ea23bac0b4816f03f213c474882cf04aa63843ca8fa30e7e109c8838fa487db01cc1f6446984920a921f6c2452ed2184c18688c91176198411b83ec85ab0924bfa42a783b60eec186824705aa1c441538911111a23ec39c92af112602f4c7642a785aa035418682490b7209142e089ab0c2618a436d86d509661a1c153897712f22264b4482390cc20fb61c280c0862f09141f642d581aa076c389871105aa0c5c23496f3104e59ac4668891018e3a84259857d126111a600d8245002602441f6c29b0db60a5a16ac1db07b21c44389925f05aa3c4449942d583b60f640e282d50f821cdc186866103b60eecc168f11104e0fb448f42d583b60f6416a43eda42e5f8424892ae872708e408d434f8e6e19ea153c30d048a4da2152d38d1c55039e7a883391ec103560ed83bb0ffa039c153948b24ee1ff4153899b01ce08e418686612566541c1a7930507265ce418680d508d211ac1f680f9054a48bc86e910129fa20ec01680530ba617d4417865322b2216c37481ab099e1532152c30d01aa08e42b885470a920a949eb90ff108257d2152c3ed04720c3407c87370cc2076c1dd988b2bea253c2e9883b25ca00b402991ab0fa6213c3da82a505f50356235823901f21cdc33091cd114e1f148d588430ed221942cf947b023a4fec33d802d0ba603521c9c0e7054e1ff42e4830c869f0a9c3fe899b2566039c18687370cc20d3c3e2886b239a4fec33d85d30b0a17241c94585890a122488042118afa08421c9d7c9221e50b2153c89d1146039c18687fd0cc2076c1dd9217274a08ecbc787e70fbe1f9440a91ab10a64c0c97f831908c612142e988ef11160a9c2b8889b285a0a8c3fc9112869f210c9ea40e7861a0d3c07c87fd01ce19840ed83bb048e1614472899b07b25f849fc8393124d1f0618680f90cc2076c1dd8247135a23b4bf093f907b2191c05e8edb12611616186834f01f21ff4073866103b60eec2c288d90e725f849fc97df0fce2054959848911bd161618680f90ffa19840ed83bb048e0f643e087392fc24fe4bef8647017a1f9c76d881525661224491434f81ce1ff40ed830d1116228c45583d707b21f0444d8891054608340b186e70dde118c2c288a885ab3c4444840e78ffa039c46a88a31136069c186866103b60eec4d7889d112a5d4c39c92a907c60d3c2e987e70fbe1e1c40a91ab03aa598497f803705a923563fe80e711aa263c115830d01f223dc08d87612356473448f82a312f523de06288f6931f) (q (ReplayFast.packedGroup 6 0x429686090a52bb639ba493c489124d4c1e11a8af2a17f02d41644f5b9c720a047ad508da17e4c1c84689f8afff51cc17557f98e22076ab06d60d2bb15fde0968125044d1b3e36787349f63053c7d857f1adce0c8abf4cfa130015f967d094cf0e061cd2bf0c0b708ed09766428c9f04ba318abe5c00d21ae58acac5871eaf8f435c13b57c581b2037c01457b1a95a3f1abd3d4ad1fb55e8e20d8cb8af3b0e94a8e5797a0823bbe7d9833f1ddd5dfe11683e4aef30e2c1ef57718e621c72bacc05b13955d3665e927719355cc602197bb02d53886143827f1c415ca68f88274a7b354c4ad593d90869443e3da910eae4b2aa403c8bca8f6b1ed48ed50878466421a4c6caad197205f4556898d19355c7e16697199ef2111c7135717863a0e3ab83c1db040e0824021902cae0b5f1cbd3413589ee04d2b79c22101762782b78c01f016e4afab6fc56f0afa2ccab6ec3c716cd5b661df83cd16c95b561db81b923820ecab65c9e10052089c0a3837489cb00a470284e4ad934ccc11356c5837e611a8fcc01f1c0924264d589089c93392436e4c0d983e0e04606496f92de47e295fd1e5257d5ade6d392771bc15abe4498de71bc215d45da4893b1d2224ab4cd693165615e459756938af65a629e7c5770ae2372a629cc530aee2cd24d4c9a9279d5a36c0d98230b9d3e1e75382cf1f0d5a2e7ab8e309b2f49b46cb56899d2e0b3c7bc568583b641cc38c56778d6a105a03dc03100f559d689381450a49273607e89ccace7190416156619a96461c69456518c821cd2b21c2d71d710b6616c82db1d5d58fe60c83df186145b68f38fbca1c73c3c8b689769d7b438c75e56398be2104ab0bc2c126666242b0ad2db305e5aea871c48921c5584e8ed960db04a4dfab04ce73218e0e6c85455f79b96485c6ce55f1888e38f2af4cfcf051638baaf0ce3720020e6c7f34f7b9ef6386cbac84432ee14ece16c9002873f4ecc16b839eabaf28ac74a82db1fa15716363818cab7f2da42be8d3eab5b175c2e98fe090f33edc43c8fb8a19b37848c38da69f5f177c866406f9d2201bc7d755899b3a0f7c6e55581834e1e22ab8ca0300ea2ca25e1cbc31ac5550e3668374aa5718fc25845338a661cd2996d523052d138e4f0838e886710cc271932caa4b1bfc37d9188a8db585c539815b15713cc605784b09e0b3cc4782820f2d8a51b2a91c6053055547e6ff971f1d995426c7186588157011c05550b388fe42caa7ec2ff052d53beb0794e18e661b82a6fd5011d1d446e30198229107446c44154cf9f421b72a60c637096148de91b86df0d9209ea819c0d920655216320948497872c740a98bc2a9731c04ad654a78d8a09ea9acc1f326b1527eb5180eea667005c9995493a46209eaa43d14d1e7152161d482c2a8f71a4c8f45469ac16636c58d4ee788c212ea18dc31b1dcd519686b8272a8c7508cb5181c2a8b708f410154518e16562ca27d1f130555116c6686dca86726bc0a4542da8b60c9aa12c70d0e69507e10f941ea84704ac0918226a83f58742dd982aa8131b3439a53f7860e0c2402f93dea7db2a64595815317f14fae8cf8436a7cb523c8b253dfa3e209e29ebc22f045628829e3c3630e691d668ba8758a76314044fc530793f2141485f48af9a6622bc57d46cfa60e1b3c2e753a39f62637a51eca4113ee0e0451e539f8b860b1a9c9d6f11bfd4e3611a89faa55741cc84443b9a5560ee437f85cea5fb4bf47394ecb9d9637fa743c14523d13a06b6a8f369cff39fc74384811d014df66dd8b1b070236029b9d07908713cb67968f230886385a366c6d10d9a173a9b8c1bf0acd4da6179830d0cd6199c833956ea6b35224075818d2d454d4631f8734a69f15e4b0a5243a486566a9a2d3ef0dc94d06bbc9094a67f1b5c39a533db06a0c1a99ac6390b9d1fbe3f79414a667007c0c6533185fe49fa997c5ef1c494cae9d781ef03c64afa1d3c3a707b54ca61d380b529854c9e38587349acb35941be8af0a3f347e411350c380ca430a6c8c9db1dce02ea3b8cb9f078e36420b0c77102c14c7e0ed8f95076d4c7637885cea61b3e8436f4a0b819a03245054ed99db25a2c763530baaba554a984d12f099926f630689bca5fb06547a252fb8d2a0da4c7185cea5eb47f423052eda87e1182975d84b0b2935ee1c08d7aa5d3089c4f0982aa5cf088c10f8204a5b71cbc36f52cd83ea07a41134ec18206037c0da93a1276e3b0486b89dd23f14b2e36486dca58f2eac1e68da29f330174c1298f4824f1cc40ed8041024e02047ca8f9907694afe0c68226a57744f40039166a57304fc8e052af85fe181493f52ad8642173a93fcfa11d1d49ce25884bea4d301240755267b01e173a92ac5b104f53b0e1a48ec2a49759947b85241ad4603aa91fc13f005148f691e923f13ee056c4f9523f82aa055c503523d93fe29240a98a0ea45b27ac38b52278cbe5d4a6c6cd8d202115960df8564a42b0ad432245618df215828fcc14303193ec61a48fb09ef73dec7f54d0f8bc600ec97a4ad7a78e3f0a2c2cd2f15ae0e0468744698b0a11a28ecc0373189475e36396389fcb0fac1f78fe4a3a7419c4bd51c588363f9a8e0c695064d46de01b899ca2b318fc23e455f8abe1cd28aac62f31591db614683e4875f0ebc16444d79df20cdc7d44135826a073c01a84d70eda0582493c0a1124d) (ReplayFast.packedGroup 6 0x13343f7809708b624542668455237201ac4c682eb05e264fc6f8592f94ce378c6d38dd923e71ce449f4df19be25eb24c6c38f26fe0ddc21f93c3320e3be41a1898c95bf10fcc9747ef9d3e3f6c01c8401a0023f6c7f385e50fde10021bdc389070a0dec56f4915922a47cc7025961b1c23f1acabc43f303547ce8dc8097122a18dccab91b9012e245431b838f0d92654436e49158c8e025c22d91f332c212cc2648c1b187e286c54c8bf9186a08dc1c38914b2c3025c22d864723e6115425f89750992306c61f8a9917f22f8c4b38661070e5e1a8f9d1b92f5a46e406a992d32be16ecc9191f2b2bf17b4745995d8c125f92cadc5bb2fc965662f3994cb2af654437259559a5a2b541c58bfcb2a72c0c69d8153174956e639995b92cdd65462f687110d5a076c8c48f892fc9653e1c4838515e565367d08e8b0dc1632ec658528b2975994c0753518c764d42ca4c711073d61cec3997d8b2170b2cc855947aa223be28acd1592a5a60c2ca2c1530339643e02298a2acef17c4b3b588f9ab2461c69658738aa23ff2acccef71f63643c7d898a732213c0619f83411e012ffeacc8a8c93772ffc6018a9113762fd2a5ecffd09d64e8a456d873115a623c6934ff7a97a3fdc1ba5943b0c256441814f9f8d523e7aca0d56f325537c602d8df1327964fe38393acb27b60c49ef593b8d6a1b9233ac6610ce95e56747932703b53fde021979529993e9e7d383391fed64e60a088aab26f1acc747572d827e5cb2c9ad87906513b163bc8ec4b267190431e933eb26361e4a54592fa786606ac96d56f0dca4eb4c95d831071d405680a8ef8b2530e141c48af6b24f51547ed59259dfa0d2480759238d92638ac88d3a332215a36a8486dc8cfb19f4b465921a0063fc42448e9eb23f2e549818b58b1db4114758554d8cae4c3241cc03f31d907360e688389ae737545818cf11ae6597c6cf544989425124aa6591d843e12c2c8dc94320dd5a9e32b97e48dfb5a9c23c84770dfa4cfa5c0cb81172e2a0c5df965f16bd62068f48ffcaf875a9c2ab8734a8df3f6c74f848f20050cae1d5946f065509be158826eae632ab4be18bce924f49448ef897480033ed474980391f86177404b81132f762b5cc4084f104b2249c3ce8fb90eba00040e297311dda61f428281cf1f8a407c7df5919807e00dc74b59178b7616cc3145915a25e49c2c3bce931f8655b4c3b849b1f722b5c23659138e6a583ca395911a95a267ac87cef727865e9ac86c4bb096237d4c2c9452939f08cc4e7590ba2763b6ac84c9750975641e9e1989eb20b13cc85e456189be1582c0bd56f2c1d303660698171ad20e0c57b590397c6306c61f8a992cbe302abcac23d1d7d45c68b89794aeb3035404797590b9d64068028fdb09fe3ffac7fd327073d4b5e33092d6b1f3179c31485bb2f515106a2097a8b1ef3b2418558ed9d2e00d477858eb8dee51aaa84c5ed2a1160f62d8983c84df09bc2e741359f763a4c7dc8fbf026a3bb2c74d14126261ed28fac01123e9636e29485250b0213ba80ed5ab0c1e0bd278bce9f05ae3f2a481c9031f953c3678b8343066a3c3278bd01d066e3c5a6eecda71bc237744dd8b0ab15f34a46a38d4b13762b42264cff109923f6a241cfb91d26120c7da5855843a0802794d6231e51452e1e6914a8a9f15c42a756d98de2636a005d6230015597e11998aea087076c821477584521dd2a0fd65f07925b629fac2fd283d22e62ef88b8a1df143487751538b0e454a450c8a101a941ae9fa906aa05f16cc81752598e7249627eccfef1fb120e62828838923b170c48e4ee3ac463b8a74ed6231d393cf60838f3ca7a300fc9e8532985c24ca222bc45730a9637e22d97a4ac47588c06a58dd8aa2142c2d9847b003e16d4276548d8116021404680d5005108fe115823e886310c4bf9427f84fe5232c6dc72f31ed633e31b98a4b15f1984c5754d78466535a8f0c3d723c11dd60be8774b18b1cdc33c401d879a007294fc3c5253d510631994409f2f09247cb58b79dca0b3c73d58ad98362a641c38bf88f8307d40f487c0a7674ecc7e558a79dfe0b6c73d548180825204047589faefa3f6a848c029076b06e41da4f21a122425c2818f20b1333bc419b8fa2b0373f6c77c89d32009162629285290b1213ba3d6d0031fb63dfc3d68e9e933f3f8c7d1899f1de1024e0078092a2e345c4c0d538f834e4e3ac4bd89515f634cc1c48c22b12b62541c383851541625656d838b1805623e1c58aceb1130dc4b2489e088071fb4201588395e2054c5c853b185d661e4164508f89ee4ec48475881a95a3ed2c3cc2eb07420bc2c39c8ad17ed618e34d95dd22ad611619a903ab07351ac07f96be883b2be45758afb1576107457a50ad99aa345c6988d33083a34aa44fc3d522ae227a84dd539053d39e684d90ad088639e2c1bc6930a7960d62f894ae915f22bc573d83515b60de4573583587020e1c6894ae1a8160de41c38ae0b0670e046bf582d87aa0b22c11cc3d2af6306a1dac1db076a0edab62d6c5044d30366068a9cb0372bcc1bf8ae2b02f0e2c1bf8ae4b00f06e4a1154d9803e06f4a6c550d97ee2ca4618918518312e365c6950d1a660f146c7550daa1a0f2c6914b8d973a54345c6580583723aa2c01d7170765266e243899aa037548478a833720354ab638f90af0b290ed615a92ad0769))) (q (ReplayFast.packedGroup 6 0x89a80acbbd1b720f046cd4d3d87be329a4b1cd3d1a6e349c66b8d4112c634e27fbcf45066e40e2067c0cf17793d7664f9187198d3c9eb55956717193bbe0ad815714fd0e8e1ae83a3044d06f600f81bd044d39fec8d86072fc937c61a283352049303632a96a6980f1c0ca044a9384426152000c0011be2025a0dfc1bf0ad125a6165981a8f834a547af41b5a7463512000c1b512d20002290c6c92d9506d66f881b4877306e41dc44019d0e3ff2077c0ef2666527a0dac0010082023c60680010f8a010407481b50f82497c047805900ae3acc73f805d126e5fcc8fa806b0dca3d74b6884012a423bba0dac7c5000201040748c07071e39fc36480010082023c02c837500ba5fcc3e291f508b603a43e0852109d6015c7598a93295206d48b1980b2e7d2a4e22d8a930596655a290c5210a5253b488991570e025662759c1f303ce089a745c6c1098e1dd2740d08924e139fe000804100b604a4047436dadce0db26f8c12900012e3eb7380288ee32e3c3b89784981b50d4603c04103c207b49aa4a93a90200024fcd08d13f2140c84749bb8e0647c47454985871e1b92492ca9306f22a5244bd37b097520e60a987888fdf411449298ed08fe3aca05bc389180d020e73f8e810912123c78e40018002007c0078083016e05ba26dd94f1071020e04180010f8a568422f8017277e008426d86e523a2568c80a90992c1e54aa26dc0830002568422f988c816f020c00095a108be64ea041c0010f8a03fc09695a108be005c041838f003e003c01088ab205a089c1b2801f001e60040b7408386ee00043e295a1096a12e422a845f087e005c9df806b071e4dfc364808309b6225c05b898513760d743f786e921925a34897871105cd26ee00f97f7037b0dd40de94a8930b1c3c90440b7825a007c1b097f7243202dc2ca84e92e7d225e1c786c930011fbe26b98ae89b7020c00087c5025a005c010800f20861c4c8a14471a6a211d2041c38f0d920004ad0845f0db900060418001008652ecbdd816f012a017426d88ab0b1e1fbcc8b8471024a04b425d86b500ba538425890e523c91fbe3728f5d0a3a5d5c456963e89b7000404197bb115611c4092812d0086025402c93b702de5ebc1c786c92b3e3fdca5b94b522ae07942da94af0a3d0226893816e810711c422f80830002010c0968125224e2ecc01489ab130a46fc478400180020224a0198350dc910065f889ba81130e3c0009403295e17c496540018002022480a838f000311c444b80890802136c3f784bb000213343748eb52892128c2ab88ad22725d5a000c55f00011fbe2388089112e100426d86c92c92498c37199170bd259bc38294088abf659c7de44db825a0494aef843f08be37c2200c8970112100426686e929921bf2200c47109b61b2444b87ef0abe5eec36d808900d6303425b92032eae1002606c377315e135ca54993106b6658cbd68bce8abf04b4092937f0316450402e97c10abe5fda3f7c8970db611c4044843f096a1bf426687ee939f54fc2e18f1a912f225c26d8ef7181a0e3c44bc8970112273c56f946f0001273e77b88970112136c1bb92cb0c26645c4e78f27099a1ba4a64c557094660c2793d0e11a89273e23c84cd1bc6376458589cf1b4d377611980c0912f022426d847100d6117c22a84b90dca0e3c37283771dee4dfca378ddc8113225c23880892f765ebc09681250d5a1c3c388870329920c9c2d2909909764dec7ce952b322e3c9cbd4990d05cd54ae1c786ad0c8e1b8c7ae86c5307e5d62a64c7030d5a1b24a6486e31ee260c2a64c5ed0db61c3c2d289430e0660c47d8cf890975022644b8471025a0494044808308be12d47028fb1071e3ef42649170981b30347de4fb18d925a3432a86c90e22076ccaf96ca8abf157cc4948979f625ebc44b84cb0dca645ca9d9958912f0e3c7d884710d924b2c2f399172ece5ea444b91c3264e583cc754fb188be64b2000cfb1000152ae6358aa707162f1a7d8cbf910732b441c58d2889b71ad42928529299252acc8b952b09e220e423898a5099a3ec426d85872375136ebdd812d024a044c26d8329064e64d4cb1937f03165cc4113805d2f8261dc1d691c2ab334cfc25186fca9571ad4372952b29925eec2d794ab099a566448e832706be1b72a55c5250a5262942a894aaaa575324bd7952b0bce645cbb38fa10d6a63cc294552b8d6a54aabacd9030906405c19f8bf0aa57532423898cf2c0255bc09284bb0962639436e54c988e2049409680890106117c35a8525028a00a412489ab274623d2904d46f0fdd46e6b7396d0a1c33be476bc34920092b7e7808eed06923f1248ad35108f51fbe74f8fdb20063be4c83833f066e238c56f8fbc8dd33b5c74b86e91fb911c648a87ef299247d4455858f097e025c22a845b237264ec021808f00ae01648fa88ab2992482406a838f0d92567c23886b70d5e3e24bac952b267d11c6bf985f32ade272c25890e10a3e1a6c27784712c69659e19f8ef8a02b51bc8b88fbc9be337c437247ef8fde46e404b89150dca116c21f91f51be337c4c98946f202a641a6f8d46f1be165961c483851551658e76d83a12bad37c67de93c32e61100641c99071df2100419b8adfaf5a0d6c7d447ef922a025c22d87ef071e1b2456f86fd09464d4499f898d8dea11ea3f7c09708aa245422d843f2372) (q (ReplayFast.packedGroup 6 0x422a84bd905212d5abeb658d490ada352a067c893019e5ababc2cb03185601cc53256d19b725b441de931b1b351a5e8a793130d2d5776aee85790af62daaaeecb750afe352a34bc3b307621a5caee575984665cc6330978697835abc2b9857f17815bce62483df183d5b466dc83cb17795b16b628460ad9715e42b98d5ead8b10b425f56a7818e0462a9bd3132a6e455ab49c0c724f15946273966522d944868909643864a5994c0f5121876e5b541119665240509868908260ac7f14948ba8f02ab9f270c1a29844ab7718dcc2355a19ba637146cf91851749422e27a908aab3f18dc25296c4ab3341e42e747759a26357456d8b750d821dd231fc63f233507b60f69240822307d40f48110909b213472e84911bf155ce5f98b2307822fd265cc019197154fe5de80c514d94c0662e92bd1939341600b94c299774c0465d8d049c1f3f0c7da88e31d2500f601e80331c1d52564f58718a8f7573c94c4d05a6023412769c13f2a39282e5058ed2a8170044a3d48bb917628f2814c435086e16eca4a4993b19a1b8a4b6c29d009d11064c9896d0881282e50590289d5f514c1764ae7a4ee2b9a6b2c6c51d5d2b86a058ae11ac94d6607680eb002e4d62a95ca7107022cf244ec89d1b5931fe63f8aaaaa432f5c1ef8bcaa0bf417c59580c5143553b605b8fbca9934d448c74e5b891e396a798c0a91e61418670a85051ce9241e4838426a0975944a814993a096264c7234eb9844a5bca75bc0b3044d3ac67588eb7091a123c8304eb79d72122c75b54bb8dee0f6aa55cbcb24ee2f5aa40c239045e27ca943c715250d4ede5978c1f18925a4c8c34c3b987a306c5958c3b0ae2461a826d6a301d13ac6826904909223ac29aac687016d4a7e49b80b6a08f446c2e79047306d45b634984e6a07f38dc8028fa91fb600cc4ce4cbb856a173a339c6732005169e9bf85a686f717acc2440b786f602da65cc59528f6612a646c5ef22f52fc639c98b2924b4efc93145bf80322492027c04f207d03be5168cb9168a32ec65b8c6f191a08ac94f404f81de16fc2f78bf10dca013c820c6b5081d38d62f793b6809f013c5f886e30dca03bc2df85ef097225bc06a8fa10c7265225f8c0ef0b7e1164c7c44d39bee134c71a45bf81de013c5f8988d0dca1b8c2f6904122da5efc4d489011f4218e48f385bea2db013c0778bf10dca49bc387926301d941062f6896f1c4a65225f8c0ef31f2013c077896f0972035430e85e732b2462c7129923073e16fc38a90c922e125be25c935481df2fc407786e512de4fbc9e1496f81de5efc077988d17e245b2077d3c317e2013c82086e10d921b1c26593b311ee56e4a4082410246498c0ff93b901de64f44b78047129a4e8c4d38a90a0834ecc9e1804f29021c4c9314bf1a082013c37289a9311a2fc4a5580b715ad52ae25c942b24be03b25f8c04f20821b8cad1988d0972118425998cd0e9e003400b801920d603acc858ad7099a45c205bc0b717e141069d994ab009e187431184b901aa2b5c76d84b308b244bc26691710d921b8483e86a513d24104ab28686a957013c25c948181da55cc92f53cba79603340648a0ea7972ebc0628a66a6ab49bc0765209a3e25f1a305d8250c15480eb738326a187430c25851638e0654ec839507d848e41f2820d16329c140e6820903906823f4a8fac66d12ea043cbf149a79f7a269c77c460babb210d4a98860b06e5417e06680c914053c8626598309d5f1b1c21d4e4b87f23c82682d2f10b9d2b2600b80192f6e467a492c0170386435a47ace3d05b637da478d0d72f891aae8c486a58c7a190489c42d985b2590c75745a7ab7614fa1fbc6ab0b4e1a92144c1f927c9013e02791d12b460a1c14493551f790a2602791d12b460a1c7de9831016d013e14382890c26188c30e8fbd009e300c47a8a91180a08d41fb86d51d1e196cbaa43f7899653849aa404f9f7a013c144861d0c460a1c05b86c92c9223c43568e8f20e63dc41fb48f1850e3ef401380b7816e24921fbc63d2ee90e0e197834120750dfe1fb8676809f2ffc1438bd7151a08d41448bd90c3a188c309843f1c96013c36a8bcb17b223c4747865b0181013e5e3905f17960d242f183450e6e25f4a6b804f22d10a1e1438fbc86f70dec1c18acd06fe2b221c1c38b07063412143c2871c6d458e3488ec8a04b435c9494e218daa3a3a144d03f0512458c37286131c4240946018c050ad64824b9e50259c420a242b5902522c63ef4a7084cb23e938868b186e51c420a2412593cb15b6184c2b58add2e7a193c56851639f7a458cad191d113524d547de916313520a242b59203204b2a848128a94a77f17c49dbc517081d458e14485e92cde1c1489c50258792485a710c8ad1f7914ee8a0874f0a7214ec30695ba85133ef481291631c420a1c1448e71252b17a44545163a2c62f1c6018a91180a08d4afa884110a64a54ad191d126ab60c45f85295980a184c33b92098c9e2fe28b1d02522c6568c8e8920330622492901d1d12b4647d6c1880b6a2c717a436a966f0e6a1c0c5ff87072765444e3309738a11f180c31450258996538437290250e2e179c3148601264d42360a383b6a08b5b9c1945025a04a40fe7de8bffa95665945ff5039a0823eca812c6e5322e5ea49d94eaf9d5e0b6c81f455da38245d409f8522895f4d4423c855d095e) (ReplayFast.packedGroup 6 0xf400d829114d235cc1ea88b50caa179c17180db01c2478cab48221044606e475480692d9e5d4493f4d7394d2666425d801b0dee09f4165999b238529a601e8a6907b21a9c071983894d3006c6b98a6905ca58fab7bd6f70a5158fe36d861f30a929a66b9999900360a442f3864709764dec36d86d90c3e6154bca83bb094629a2ad0d327039935ceccc801b007a179c1bb87150e1e1c240ed99a101c254ec36c838d2b7e35cc1bb95bf2b42026477b4d73ac7e143ca6699668d3735cc04c8ffd0d363c0acd0c37705ce12ec1c691c30cda56fcb60800f003e0c8c0b48f02b32f033c7ff59038bc6221273ace7509f239aac01c30d132a237c95489d0807b195400d80d5007a600c37b93a13342470cbb397172311600e261803d07b2035400d82cb0db63fbc38d980303f6606ac01c03d07b2006c06a99991fde1b6c38d82e72a160b2c25f845312ea51ac00b92932bf75dbcba141cda6f60b9ca35999f332d00f600d803d0dee66840e69019aece470a0e6c03d3342006c06a86552312073437b83d505c6600a0e6c03d0dee006c8e184bf0cda035432a918907aa179ccd081cd20320e3a0e6c6db223e4a4c1ad88c903994066366831d2bf647aa01ec4c33342035432a801b0c26191c36d8fef231219fc80c82e50e3615ac1c798311f265c0c32d8f271dee3f1c7e9803d0045406600d84bf01aa3fbc36d86130c8e0ddccd198311f26196c251866d20321c548649902b30b01cc71f5019b062196c1218f9305961c6c173946b0ad6200c007801f1e4e0d74cc29018b3470e3ccd0d999098556fe68c95beb33f3454a29599d961227f457994a11625666e2519742b333189c00d5997816212c2aeed76906b64e8a845d5dd211566564978304b3275574c1548a5a25e0b9a2ccc8a50b311626b3a8588b2d365a4b6d599185ca0eec323871507b229a68648a688a671a4c299598fb15e30fc3308be2b31b34eccb08d9f07962e92c98d2111e063464c98598b9fce400497c8e36b313350c6a68a45092a34a251cca391419661e278809926ad6616278816b26ad660e1209798b303494493884bcb2fb4decb0784bcafab49446fa89748037660400d87111c91006e00d998103b63924c8d870f0e064cfc33496bc8037006c25c846101aa1954cbe40d181a25f52cc0c29b048a3f22cbfd7d509e73fe42798fdaad8b3bdc532401b8036091cb6286390cae5fa2b62c01b048e0ddccbf8fc92d89608eb6d9822b2ff006c2308639048e65f632b8e7e9387091c1339330866b0cd44e1597ba22634d2cbcc29b071a50facbbcfdf051638c2cbacbe7183e312c9ce8a1ca033270c80c597382fa4912b62c29b2ed230ac6138c1912fe30c2a2ed8e11fb5510e1ad945c8037006ca2180e330ee038c17281db2d8a646aadfcd371a4e34fcadf9248b2e34594caed703027604f4a1150ada15a34a2a21c01b06ee6574a2182e503b63f2268ccd191a4e0f045b44fc98caa195c7e4595d8caa195c17281db1cfe1182a86d2512ad212faa21c29b2ed23f3ea868c269f936574c8d4bc19e724504a1f40cf91262f040674e2f9f9e38bc7e4915d00a6510acb7ccdd077a339acb6c3bd164965ae6968d89078a2e5ab4fcd2d2af63562272c6f1127a13942ca4e9da4a2609474e969f060965a680b83470dd9659e83789eb0d396596c708e96b2bf164c840595984f60e3413b59578446087c100536985360e34c1544a9895211824d5d57b1b3d24169b4892f06112406803828b1c7102ce0598e04839b3f2c77c8fa91d3e40140e68fda8037195432b82e70e220f6400d89010dba250ca6786c70026009448491e902e23ff200dc2e70e2a1c4432a86570036240614d8245299d006ec0085af299e1b1400d89ab120224148a890c8b29f1c2cab79830aa6310d49ec96bb2a6210dc2de8061306d65261ae835f306e1cd2c98cd391486349c24a8d40b25b179c4545019a7e64062836d18717e9406699c906d133a4062c86d1170961640ec8183df2f0e37a2495c92b0e69445e08491169ed3638cba887349ecf0d6c34e4e559a522e4c1e28d849ca339540118f670502394272ace551ed1641e1de8b84b08f3e2425e4df1b1c237c4c234c53adbe314ac82cd9d07962e826f8d8e11be1640e6d78ce9222636b2c7dc3df1ac65cc46704a699b9a36745d092a919dd28e65348a59255228e2b5ed6bd097963b68389786a46748cc94451f989ce47a48fc95f897cb198432f8be48d4347c483745e18cc20572011c0230bc21a82c67c5e7211d506e60f8c41143a52846254bf1801e506a495d1f10cdd14cec1d85530a6624aa532cba51b3e37546e28cf117e22992c59c5e30d460962181c553060562be5958c1b2f3630fac52ca491a5a33746ad82372e6161de93784c29a0f2b3c66b8d411a4e597c683585583b6195cc25c9eb0e35611e80c833920d961166998d1319c22b6cb2f8d62b06f089c1d69044b0172efc5cb8a0f092a2ee2bf1c9e106e942765b78d450aee355a81ec6f531f539162f285e30bb242723c5c5730f150cd619a83451c8a0a2c81e4c0998122a5c6198c192cbe2f82bddcd2d1ab65fac6a757b78646607c19296e709565992bd7c019206147b6330979a92571a4c8f644ff89fe24aab65cd570ade351284bc4951bb11d9e38d87670db9422e6ac8b6f0afa351227fd09709fe)))) (q (q (ReplayFast.packedGroup 6 0x2c025910b01aa3a76ab78c0c9c97392c8034e7984ca3d52728c3391f59392e71c92f91fd135ce226927283a73f2c7f88e9f1ffe3fe40e994f08017002c1ff8cbb852a0002534c1ef03c647924e5c8c9271126fe00895d4874b0d7c1d28734932313c4a2e496b811652341579994914322845bb48c188aa130a33ec68306721a8a1ffc67d07fe5d5c3998a688cfb19f41ff843f0caa195c005800112d60a3c4608d73139525ae4a1867d07fe10fc32a86570016191c000828f010e25ac4e581250976646c25880250492076c8df905902d20eec388871531964e8cc018e4b12ad25ae21f8cba8d471a8c12948b3b1d61c6a33ec3ff0cfa10fc25e84a72ead19f606a8c0c87ff19f445983ff2dda55ba1ffc67d1166002c000828f07fe272c460d91b24c61c540ed48b3801600041c6828f11660ffc32388c112d6195c4a18fb092d7191c46089cb3235230618689bf13222304b2f896a840361d410048b38016023433ec0d507fe195432b89432fd2533c7e4991b0e1e1c0c4e58f89097e22cc10d821d0cfa47e4919984d2e7d390e1dd92a89c3b0354a3f90649ae7090425b966d116532eec728a698caa195c36e97f91cfd0ffe65d8d7314d2002c02e97c107fd29a60058001001609f402e96fb097a12845344d73801600046b9800b04fa32ec16584bb02521284ba14d73898632ee22a800a94d30b2cba1408d811a0002532c28f00010ffe02e83ff0e1612dc9b943ff8caa195c0ed83ff24c51b3e02e96fa87ff1c24367804da0f250ba005c00b2eda0ffc532804d001610fc2f384e505c255a4172955d0776044c165864706ee195438887150e160f541ec953b238618a4ba8866f24c609f41c684a324ca29a429480cf1e5a54449249845069239e2534d3f301324e0427890c92a3e5be42f1899d0eb63e2a532c6d903b6002c21f85e709ca013430189eb14ca0b8cab48f6894cb1b6417391c31ed219b418095a48887390c8118443204d22ceb9194ce91432d4c5b38a752cbe2d8a434c10324a256923fbc01b287d013602683ff0db2002c21f82e100d21c2c7b4976c8d3752b477844e5852222a2270c5a5043a5fca21bd1db27b101361ff800b087e0134c67976c839b147cb7b84ee809b0ffc026800b087e191c1bb81cd0db658fc937858d01323bdc48198a487ff5efc005401ba4a2006a085d7e70216043c21b41cd81aa195c32a84bd26f619b408782671dc627acc07871b0d9e160c4344069a4a212f2026c8db0015008ebeb900680373a74c1285b12b85002e005926f0016006c2f384e1004618a4bb386011166006c27080230db6179c45497670016013417183070fed013600d85e709c2008c45484e50c525d9cc6786012a7663cc37b81cd2d79008e00584b900361b6c026943528fe0b94171801b0016138445086550db218747f7871b2e2a008c34d87348047462433f861d0c260ddc928806928360ffccca968b0056008c45acf61050238fa1ffc37720625f34a0c8f0280d3506477b404d8036002c27088a10caa184c165864706ee1b6c8c48fef0cfe01341dd82e10e2a0e3c2d284b33062086c10f924b0cb60c141ad88b500d213c4b0096f72cc605a4944802b21926674cc496c3004666141ff406986ee026403493a32f9922d638a85a50436191c1bb88b52cc64a2486498ae890f3aac2439020916b0ddc034941a809b006c00584e111423fbc30e86d90caa1cd4026869b896619ba026c01b0db2002c27088a11fde0b9c39a82ff2ede002c00d84e111423fbc36d871b0b460b9c36c83772e2a1cd418082af0cda160c32a91890bce184ca0d8099009a3ff42198c9689c3002c32a801b0c8e0a44ccc84e105c60b940ed88b5048255a436d9069071a48a425b92c50d36258a45ac4e105ca0b8cccc801b052209f400582cb0c8e51fc36d963f22ca1634cc696c51ffa4deca9b99308fef191c3fb99712c011fdea3f90d32d89138600d800b09c20904cc184b7025e03fcb7581db28d6492c37b91c289c3666400d829109c2139638584bd26f6470c251999089c3006c36d801b05ce6664148800b0596191c25e937b09c229942c6963e89c364042c18df52bf50c7e10f85a480d36404ac38ef6807b076ca2980b92121002e32a801b0bce00f4034800b07b21a9c07196bf03b6557407f90df28d61c24270400b80160c7c17281db007a006c36d871b127a615437a8fef0c0650f4136c1232779002e034801b0e124064384831f05ca076c01e82e300d2006c00583b32a765c5c837400b8caa002c13685ff2b3909b638491c280171c2438780e101b60b8c2f3810324e24944ab4953b001644d4095826d22a659d4a31426d85ca076c272826d071d0c7e034803d0caa006c2f3955d063e22d41ea86f727b60ab4270d53b19765674314431f80d2006c2f3831f319e5d9c45484bb0db2568218fc03d2aba01a408986550036179c16584b50db61b6430e97950cde588c8c4838f063e6154170956906b609b4270800f003e05a42948fff2746422a270c9ed24ca3ffc06784f109c200ac86494b32d860ffe1ff87f70ebe3e9c8ec83ec863f006c01e80690caa12d430e86d90bce5e543379623231219fcabe838f1f26196c22986db0c26191c1bb856b0e2a3c9ccc38a692d9e543470e8375055e0c7c014802b1ca2608a534d56505cd06e686490cc80d3) (q (ReplayFast.packedGroup 6 0x14cc1dd8715207e47e427f8f8a8a673ba427392891ffa3f4c75d44a980c25b2c14a93ad04fa0a3c042808b071a37c44a1864706ee12a41dd87150a6512a632383770e3615ac25f937b09526114c478d0712fe4e347f44df1928658fc21f80d53002279435a8733085e37c438a851f0a525bdc0e69939031a58440f7959f2b6937c635a84f122ee4f642c991d901da48441cf8df120b26582299c533200a5c8c1a4934b1df114cec8085329e2f026478b8903212140fe8fc9232a057098c9bd50219c120d2471f4f5da74640aa731d021311d14ce6ad8a491a5a5a7c24a84b31a9d12a6ae790f3120510beb9691c080c3018438185ed2d96035431386d70d5a5b22030d6cb0c4e1184030842f0dba1b1c9d689430536398cafc84e72e7d10be36e89190d8e1b144a181cd053665e473182f526524992030d6cb0c4e1b7436386c508c20e3481f8061013207c414d997903ca48c48da95e680c340fcb6586270dba1b1c362846112860e34b1f864706ee3bdc21784b312de164429985a30b06433481393cb00c2480cbe6442f9dee40fc38a856b2d96189c36e86c708c20e34b1f8377097e3d74254842f1e2e03b4a44818d259940fe38a96cb0c4e250c1c6963f09e216342c984bf01da090c25492031e2e40fabddd3a32f753e2e8648f8aa5eb0a4497a57cd9cf63a9c19d8e90a71b08e49c64e4ba912392abcecfab0676402abc1cc7118de316463b961b18d15c8e80283391f515c5ea308fdaa5774aec77856dda8c238c20f6c0ed008e07b2815d4611de240ac7d156cbad965b3eb1f9440ad97000472489430e061b5c2f680d52d931184accd8e32b315b16635918718f15abe1e4978eacdb078c0b4565f9ffa623a368c6d130c11c0631b912f08ea381438094d8964b0f3c1e18b24a927031c53a5071a0e229ea495d8e312552cce5999492ac7f15cc06a963f2cbe179c38896678caa25eab2fd63f0ae603543889480acb31134852563f8ae656ee38880688ae70354add85ed0caa1c0c73f8572ac3f49bc25f4fc9a4de026273fd0731f426182725c04702dd15ceadd86550bda03542b990731f4218743714b33ac3e105a2b9d5bb0e06195438785ed0596191c06a83770016442436d86b50d5a3f249ad84172bf60824007804505420a6cbb4997532a239fc37e838f331e4dfcafc8e4b03a215cc59955fba6b60b9aaf6c45931be0a7aaeac29908be0a5a452d19b11491c963929544a17f0b2485f80b12d91570e69492491a9556ee03480d52b43195432b897aab3b0744541507b934e2b5283ad2f91f8113f683d907509fa3c52aa6c65524fd54de31b927eaa3f3e84371861d23a554365ce856f1735039e2ec80e6a9e3176489e4eb99d7224daa59c6270dc91a8635887030d4141263f794552091520632a954c9c3b50d470e432b816a0caa479c1b711e5512622a9448a8c7588cc7b43b9804a0ee29fac22327e940beb11902e860318f4180523f849248fa99ac2472669039e14280e68f231cdc3c850e38c06438aa28c2e528a13d2e32f8f4a886716d421952af848a4aba760c0d91d8136460438d90a53708ac94d52e9848a4ba297dc2352d65049e12492fa824304840934979843625e2109c3bd042544ae057912aa85f1cc4bce541b9b6236ec8678db8a7b75e5c8799012a117422c2d053d986164cf411191ea85af3f1c16b8e969a7b34f466853bd878a2f229dac3cf283e0f0c5c1416782ce0594014508d864e4234192534fabda329a970c577169d492e0638a2ea3b318e4b2c92e0a2a75f54c2c8926a2172aa41ef8ab4859b0b347c050cd9992330464f865f31d943165178cc1193e3324bc18494a1732c8c5e383c717e53f4ecb4992e9ec33f4c16b8ea69a3f347c7b050978c724b84b0e92032cb142465538c7318f231bc63380d7269d422e11a9480a0cb0c9c192814723c54166a0f8d172dba31aa774c5831dd13aee0768b6f18e634b49e583cd28c23aea818c0c518dd409e5b78c731ab635146968d5710271ce440950238192281a68acd1522750c06180961c9d6f56ec75b9886a0435abcb658d588f1731a463a8c6f18e631dc3c58c66925f24bc76483089fd363ec66a997b1a653cae22984b0885b1b342e78f890c4209ac21686109d8b494425f43b5864e0ed4192453388c212cc21e450f8a1e14ca755d8df08b20a6a683cad11a1234a466c965f1a9928e67a188b39c2a4be479548a78e720f9441b87e3042e3b120d9c5ef22f6657a05dc1b30175228631a912d2daa20d61af98e28ac31584a594767a76a599a2b0c56f0afa2dca034c8350ece0b8417283bb1d56035400585ef0596191c32a83d907aa1c54385840f1f4213c4a6785230c261394a9d862900d2455c99390ed22d60e3433f85612746341c45088a7116615dc66c8a391a5235345688075237922ce6b08d311a222b64b2f8cde914f3a84453900a906b035400585ef0caa40823b3cfe901aa002c2f78655123224f4c2a85bd106a408c209800f11661d9ccbe5023a312533a41ac83529b5408622c94cea00f0e3414d82ff2d513fa600585ef01aa195438494cf31861164b8a84c29f633be480285031ffd35ce6b984c29f4f56a4101425187d6014c1284f8b94ce378c84b8da69a5f11640054d1f86923b825b8cd1f16e234ba796cf41218a13f485c4f2781aa1134c8684be9d57) (ReplayFast.packedGroup 6 0x6094730896327462f061ad92029333664c14d498d80ce1dd4164983d112212dc25c824104fa044c081963b1e520a6cc1292031e0616bc9148e871ffa09a2164c4b90482002ca6d981925225e64173800f0c720b2437b971491635e6414d955d12560d8cc154775add6019a3acc759133232923acc73929ad16fe1ae96a5044d15666938d37159e350469c823322390936c229187159a335411a824c887b4b8463643a796a215fc664439b9dee09a673087592dba51841cd8fd480cf09a409581230536091413e811300ce12e425b9825087a0e341d380df0b1e1044722855904ca5f140a296e71ffa3c147308d3a8ab312e406f84111c8a071425b812b0246044c6eb85591e063bdc73096dd28c24aea2acc1ff24c50e9e9dc85592fa255bc1d34559a7724eb4b4a443d80ce0a6c16584b9096e6094cc5426d91622152033d7d10536019c136840b8b5e3ce2136c26d00ce09a414d838d2ade102c13283a7a4e24eb436e87170d8e07fc1d3948f031a508a205c38d053604ac21e80d92f96102a136c06704d204ac091829b01c2036c16f84bb24a209b485c8145178109b613482df00ce12ec92880e302560a6c1c693ad2ade09b41ea87172d2a513c2ac85be881709ecb5496950b7626341364067853612d420580672889102e205826902561184024958b28464eb4ab78775317e07fc38b4775ae1a513c14d443d87b64ee437b9694881712d4134812b02460a6c12280e101b6361c033860f087a42e44ee8145298d09a6be8840b04d21dd4081954b07b60e844e6d56f24e11dd614d840b288665e4cb1998a84d30a6c175987904d2537480386948817557414d8775071a2734081979904ca552c12083db12e20ea415d82b905fe270c39a85f30d8e2f549e1840a97ab260420395f7097527361c687752aba0a6ccbc89cd04824da430686dc939b4e8c1bb89cd18e23b6cc8594852d2a005cbaf8bd498e331ac1ef8c78939b4e8c1dd825b096a4f0c6358c5918f631e44e68c708eeb1dd465c99791b0f0b2ccc54cb985d60a6c08182b1138626042d785f3080e57dcad24c8f9a6a49246b14bd587e212ea3bac3d905d60b2c14d8c8f071a32e45ea972f3306099415889c308170eec122840b089a16bc085440baafa55741bb840b081a12ecbea86f50e2e5fcc9d1856b0ee9102e20593ad2fe600a438b814d0ad613149d1877594725a7ca8892490ee932e614d90072aca003425a841097ab65e41c683d9191e557414d8cb9048212e486b8bd499730bacabe955d07aa514c9d697f30e2e32e4b4a4c8f8be60bac14d8245071a323c13382b12661323eab783d5287e0bacaae945307e23b9c120812f1c06513a5c4cc8f1b0e2e241df8b949b0f0f1c1e68d86aa1b15f466645898a524b344ee8588a613507c984950d20b163b67ff8e9f0922400ac75d8cb1be9630664d9249197962be9d68716ac4b12d4b1258a5896a1184c1e843cb0c34d44c605579aaf2186ac26d9170b82179cbb38fa131e5612e90b8d28b0932454c8458398be6533a941c5df250651da12ec25d17a146d622c837a9917322c6368b691a4e34e469b91b51a815ffe83c843aafcf37546cf97cd2fcd567ebab84cd1b89380e07f97fe9a333464acf83cb320d33ce67991871b3d37e67018df8a90304bc37480b32191302e387948097c7302c5f14f4b81fa3d2a1d7c6f70e3102d605a87350c820ebaa7cd9051a6d4956948800a935726ac6e94bd5a49e103c92a829a8b8317042dc862897a72f2c5e88bd717a62f245ea823b29f14cb6996829eb0470f2c6394ed1997a31bc6408b451da2326ac01ce61179b2ca46148c3318325e445e691b5184d5fe63828734afcf5fac6e7509f8bca427a9decf032fcd42e612280670051273633089cc964b42e459293bd163d5f9e9089058afc317c4c2443b192e20ec2b58d6b12cdd302e61a8c0b102230e2bebc65f2545323e64e8b470782323abe6cdc51956193c6ea57538dea57e2b96c5e70976462cb2084b0add3076cc2556cb998e49dc64f56c9975249dc5c856a5816a0eac9cf90449baf5b9c6eb55f782165f52adad5650e69567eb748b90a2ab12048aa4c8ba3d6322aab0d76d28265efa859c48b2165375e9019665238133ce6798dd697c32f8461352319cc237225f0cbe1165230cc618923117994f3e2ac97e09b9357dc5d093cf1b91543664483c5168151e600582eaa81b279438c53d9b0021cbc98a851b0e314ed66998c7927630f345ba4ebd9d7a55829c6d55d12e14c269da9058a5c331c463a8c67102231628fccd35230e358a666cccd25c232f22b0c56123f14b0ec3c947927614a26b52812ea4673aa4abe52318cc24282195c2272dce0caa679cba919e636843309752a3f32dd46af85771a9546d6116911c9137165c44d857d2a194336754812ea123259c9c64f3592ce3cd41188a5ea07f08940a691168f931f241ee4fd3856a0ba27c5cbf5242e300a79ac967271a2bea47cc8f91db53aee6448c9d2586328a72ed3091db5395e24584811e6937e672e8e57091237e2042d63f2d96018414a80850d8e5a326f8c6c73001341ea0684fe92df17942ec8fde8eb351847ef4533a6fe1d62254d1d9073d0216b1f808501171b5ca844085ad9609f40308295051e0214045838d1be2250c035963f0c8e0ddc21f93ad095212cc937896f0132))) (q (ReplayFast.packedGroup 6 0xd6c71d813f2d42003486b851f03de05c21f4d0011c6e45743ce87f51fb60fa427897bf2dfe16d466a9005320213e47fc81411e365064ba14cd58b6632e42f6867328de466c250998a99735bfcbdf9926991f1cd41af981e991702149c4487f806221fa505ca0b1d3d2f567d6828b1c55273677e828b1c1126661678e2692c70d8c13a48f1b0ee03b2458cdf705163a8a3accc2f185615d459441d78456031c0eb4437aafa04bc08198908773040487842c9a6f619b49e34269851637e2129d5ab086d086610c8253077209a40ed82c90eb208f4bcc838d116260f44cc475984322324a688253077209a40ed82c9071a22c444890f3116260f41c6955d053647ac13d94c313990b26091812b32e2078489388f1053509a610c825307720e34126896304d260f411e82c8885f442c3ac8d3c8773189436c943b31c6002c32c42698432094c4b1983d07b60e3444890f3077202642d784f1119209f408998a508765c8c13443b9911a012c2f78639077205a2129c42f0c4a187c45b842f0c4e08641268253047a07f492f928884a7086412683bb085e189c312917b0db2534404c88c904a60f6c4c086f7122a470cbe095772eda13346e442538432232404c94d1049a10bc36c862705220bacc8987312f82094c38b858707aa6124b60442fafa210bc10c885983fa62ba03ec07d10b238a2217c219191e08641c68c8b17aa0264cb888c907b61bdc2d7871713021464ab786dd085e1b14b1284bb2ffe0fc46fa938c991f4f6404c4c8b8432232404c8c8b096a323c23098cd3001323e04c93ad0a321c5a645c21932e20a6c1658219119202641c6827d197250fc13d85b122f6398466a4bd5ad0e02623c5cfe90f162b6c1198d32890f57c47f0447f890e123423f8eac93bf1904162498d8b1a1c7a4b4cea7091e3f8a48ec73506c65a52164d799133109360fc997084330864033829106ee189c30f8625071a1b6448e864731c65ba432c856b059212ec9bd89030499251e7618e7c923b019c312861f043222de0ed949490073c0c9de9357204d1a8e8028e3732063d6233fcef71df240141a4971686a33bdcbd3421980ce189c03383510432179c3858591ac82470a10cc35100ce08641dd83770b224a2425d823d07b61bdc38b91c30ad6128c9e1992131811646aae83bb048204bc080859107b61bdc38b858d249e322a2c8c59104050d4603382192aba0eec148861306ee0f641ea83510c8e179c00586550e2a1c2c17089df249e54ecab48011002641bc93f838d0646463432d926327463e4c2b098452ace323a1a8c3d500ce08641dd829106ee59ac175999f04a612ec9bd861f0c4a0e3436c94df1d1e15acb60800f003e277c19193a3099a570a129c2eb07aa55f41209983025e200c70191c28433019c313806704320a4413e837704a6187c31286d92a720eec3098123025612ec9bd867f07ae07fc1a8972d0e163da21a8c5290e2e537ca8086f531260d4233fc4bb26f6044cba78e8f094e5904a808f891dee5ddcbb68bd50ad64e8c48e8cf284a754e41dd8377048212dc87196011319086610c843f1a7225a210cc3d500ce1b641c686250c3e350469c829104fa0ddc16f956905ca038c09597b704a64e8c16595bf0cfe08644a38957116e257c91289488cff12ec84f8e8f1f12129c33f86a32df1094e25d82e5213e038c165811309e214a4a1284a71e0a56fc129879b10a20fdcb7c4d4185ca019c69c909f05220b7cab4861304fa0ddc12084b7071a1b642d281231bae09040899229258a509432d9665125257347fe8f051a5a356c6ee8ad49a73019c17282cb2a7210fc227827d19ab044c7f38e3700a63ebc8b44c8ba45212dc787898c97ab5b747b6916693bf17ac209498d9dee5db4bf34965890a4212409cd4b18f2358c6998b751026357a495c9df274e1c623bad3b11a6515662ac8c6c8c0f367c1e68ba4895b0e6c940440b8bde002a1cdc607095906e6285841680cf0e6cb6b839b131a019c14d81b9112260f4a1641b980ce06e44c6829b073624ac3ba810306ee22448329559064a0c9c5e082ff300e08f42178f1687370e3414d81b9125626343ba806704fa0e6c25a968d0d8e4bd21cdcf03022612ec205943f0735102e2059152925726340dc80670bde22344488e250c6a24acb6b908c9257019c0dc898d111a3c0c1c6892a849b09348fc492b82260a6cc6b943f2bc122c600586550bde076ca67478b846a08ec5664701a7461e2a0dcc067131a1c54380955d28b60a6c0dc83bb0eea1c2c458836306b64c9c7b4892b12e25e0425184b512ca432491848b180ce263444887150e025574a2d829b037222c400b8019318e528c4b847018372019c095829b071a22c4006945083732f54aae81032a960a6c033898d31ae2234b1d87150eea09f41bb889107b6322c25a85290e02499406797d90371322e081954b07b6044c43482ff07424c9c3638f3927465f641344bd585360994033898d31ae2234b1d81030e2a0eec3238377025622449018bd50a525f64bdd4bd5820604ac448920324a219b49949261264e508c9d0948f2b89263603389638536091474e48b1ad5209ec30693268eeb019c3ba898d12c60b24c1e84b70972090414d955d261622c44cc98250c6a0d6c4468e611e06322a4b1c2c91dd2224425b84b90482191c09194db0536) (q (ReplayFast.packedGroup 6 0x281411880c11681254620d8ef29293165c4688a709247184c37148ffaf0e1f9c3b488152b1e046a40dcb511036239653888e501ae239e04c8ef891cb1cccc0048d591fe505a40dca7111a2206c2598b46903729c43138b1f11a212e450280730c26206c5a048d1969e2d041ef88c7870e2cea451d4b3009d2276000804e910318dc41947ef87a64a5a3d5c2c512e11d760fd99708bcb048c4bc94228ad349bcaca452193be1cd226dc4531e1d11f6c6f800a88d33b6ccb188d506450ea61918325003e4e7a1a7c4db31590c867f787188043171c010847c85ab18bc15542b780724d8c97b427f954e2f1c6368c5918f6260c63c41bf871242da05cc001011a021c312841301720d3c190988505a902e613f834f0eba11a4190812d024a04a400086250c3e0a4c0408087052a27bcaec86870a4224dc1108daf2bea20ec3e981bf05d61eac7cb82b7054202e41dd90692c6a0ea42b48d85253a36aa0dfc34f064211a409481bf1db6326a0dfc1bf069e00040468293052a5764190845713de04940408087025a14843438469025202e425d8c9b26f60fc4cb19680869f1d74234832105aa04b40928129000206fc1498613069e22744638b1d0bca1fbc55a82eb0f5622041dd844b158d22761a78321037e37a416a8387069e1d742348321025200040df82930c2622744518cf72c1e196c3f78c78914719843f78cbc913b0b541c3834f0eba11a40968125025200040df82930c260bacb3587ab0776112c67088818102021c1578521115d112eb9a8318869f22743ae846906420b54096812502520004312861f0526020404382950c261cec45189ef0d0e148449b822108960e1cacd883b10821f4c429888111a2239c1a782eb0f563e5c15782a101720adc1dd90692c6a0ea42b48cdf253a334a1a7c34f0cb6583c63048d1864232fc0008295052624dc11089ef024a0204043812d0a421a1c23481290c4a187c17587ab1f2e0a8405c82b7077641a4b1a83a90ad2358494e8d24889704a4046844b160e239c2f28abd0fde55a41578aaa88971cec094806b1626239c2f287ef11a2112c20d88e526f62afa468cac511a22aca472cac1155e23461579568914706fc046861300020a4c16a83210eba12ec9bd88a312aa239244ec32105aa00040df8293052a184caec88d126f6227445188e511cf0c64435884325b923966bd8b12914733941c08abe910328ac93b486d863221b49d247ef8e7228ac4ad475d864206fc37dc6fb114636b237dc23b260d179632d86612c1e2afa13fc27f0df5108e6b18387163910866d68b11070e352a13fc00105260a54aec845706420b540df808d1b9636b45888de51fce3d647ed803f0bca108c210827e8df70c8416a81bf11390c8616a80010c4a187c0df808d09761bec251875d0c6e0c8493f475d825251ba37dc129099a11a637d8001037e023416a81250252189430f8295064211a4bd4972d31ca638a234c2e72a9a1c44a7043218b8e076c4f784692f520f6440842d582520004312861f05260204043829511a2220416a875d068a034c190475d848e1d7473342d59102234400082950c3e18940928129037e02343f787330d921b54c7283f11d6a54dcb9682d5237e20423f7c7ef1cce3ac4251942503b63a3a3f7d8e32f2a5ea425182e70e2a1fba440c6fb00020a54094827d0226220237dc001052a0a4c30f8625010e020446888e5048e0c847ce94e08643091c1f8907d0172190c8ff999f1bea00a47d086fb06425b32472c2470002187c3128081011a5f04c728e8e91a306fc04684ba91033e3444085e51f6922063ad8e92908b1414440481183b60eec4a4895112be3b544684601a9c2553216ac46905a90afe0ed83bb0a9a0c320dfd40300020a5430f86250c020afc0df43a98e620ea434c960f0d0e42fa15fc247057e1d7631c994c857f12dc04696bd024a04a43d58001048244bc12382bf13b60adc1578fa113d21b8215fd1272dce051415f466387020e1c68442bf85961c4c7fe84cd322106fe00086250c0204a471293c30c0200043128e25011a0a5425b861f0cc644bc1239403024a04a412082930102021cb5e875d0b86190431e946330621a940df9617131e0afc7ca80292bce59d47fe84cd196d1d7612386250c3e0a547d0906923a61b843489875099a135c6374663848e475c36386e10d1e1a942e746018002189430f84b72ada500c09482950526021c04686132ad25af4300874d0cc61d7430984b72ad21324331475d8c26118c8c5884501e260c447288110eba3ad2408cc9d1932317463e881119412396bf9818523ae1b1c80f86e08ebb23941c08ab7154a1d7455748e5990e320c62d875d86324684981466399362ab465f8c61196a248c1198663063203044358381102a320498184631d711d361cf87151db5180625b812905d6023447396bc837f160474381be8a1f195c31486010e6a1c0c37044f98bce49fa1a2c60308a662ea08bcfdb007e045c65c804314ca0004bd6874d324e1e7421f97570eba01740488113025a04940949747224e3a7c123956b13b5045e65d8fdb068a045cc9384f1087e5db436d9005320213e47fc850f28ce5f021a2cfdb04fa5dbc36d900519aa0d14a56977d09f210fcbb68ff92b82143a1a2d005068a5c8c4728fca99ab40147ed9901295a0d14b918fcb11b2) (ReplayFast.packedGroup 6 0x130a4ddc9bb2619334eb1f808d2c7e0ffe07183d907fe1c3c66a43ff87b2076c28786570caa06cc1ff930c83670f6466981b32c7e038c69e94b130be637caae4d3d99a606ccb1f80e307b2655ccaf94012d7d334e69e85f10c32334c28890f907b2361c6fa82e89b0f186469e83d91b0e50ac973977101c649bc6b94dab9d925b026c3d1091a7b0f6420f86dd0a1f143c1ec85731a7a35ee0ed861f0c4a52526a0c11b07263cd24b3c96707c934f62b9850f07b2076c69286a505d13496356906899ab437cb5f45738a1e49bc2b9823d01c602e431392888ae70f649378573098506ce0d992908a1f0f6466a8d2501c634f432b800b0ae6143a69ec3d91a4a038c69e926f03b61b5426184bf1fde3e7439a432183b60c8269ecd2507b2038c93781db0e323fbc2614d2587b234942f382f09a7358fc178450facde143a692c3d903b6186432a8fa119aa002c3708cf383b6458a672c57330993356c6192470bd650e4caf41b3a9b606ca669c0e5082d32e6028828110fd286e03a8a1a996b035400880192912450a640cc8129120ca2641c6f72ba532067d3820898b717ac4544b819e4a395c79184851e392d46bec8f5c969f1c5c5028b4d8de61bc48344b4ba74649446398a4919ba355c5a4cd5b035e34725a3d3ff23f61bc438b4b43897215ca563c2990001282e16385bb0c7a3a3a502d2db0e2d251e399893d2a125dc245fd82106021cd23d5c27d000226a23a6c22521850fa69258cb680cf019c2f783e9158e02145a18001051e4e52033c5ef07d22b1c042806701da17b45a487bd0f561d3438a84c311a23ba42c68a0b1dee409c64f83cb128d1eae5a487bd0bce17b41f48ac70bde021403380ed0b6a16cc5a38e4914162d0c4df85a50436281445f87aa940b0e7c5024a0b8bde02144648c8b14152d261f485ef158e02148a48b42968f0fa42f78ac7168b02142614b438bde0fa4563808500ce03b4505c5e70bde5efc5054b41873e29c259fc4f123d213fa303c6072fcd2cee6528dad019a2e721f4c0670bda16d41f487150e122b1c59d812d024a00041478b410bce17b42da9817167e425a5a0c12d024a00040439133263e41149de8fca967f16fc8ec4b3d843239221f4c3e916772b1c2f685e704322c7e1c786c92d190fa656380670bde17b42f385b50c8e04a4096812500022ecc1478529320255bc1c6830b24062e049d181d11a5a356c7218cdc80cf2cf41f48b1f047a17b42f385b916760824101870b16721b94033994096772cf458f85b916762c7c11e85ed0bce2b1c965838f0dba1b1c10c8081024a579a59ec3e9163e17b42f380d9167a51c448c86dc967b179c58f8129154a0fa42f785ed0b7216d42d9852900ce2cf40db81b121ca13b4b9f4b3d81b2037c271c4e328450fa658f85ef0bda179c2dc85b50b6249bc2c5859307d207ec0f4812901be0364a118aa513ba0ddc10c84e72b223ff4bb496f287d32c7c2f785e70b662cf4bfd8b3f02060494b0e874d07d12cfe58f8593167a5fec11e9875025d2cf658f823d0b72088c59c812e9677557459ccf9100012c7e2f78ac7163b0214c3b4ac78bda179c37247bf85461efa562c88b2df5251e6398a2f196e234406389469583168c2944ab3b292480a557c5b50b625ebca514aa5853e013a538c209140b074446848eda2ea4f8c9c543ef87de23b24f4c71f30421c5a09cc1391ea1263e0d4921292f30914c9b495fb06257124adc43f2a4e5db24a4d3bf318616ba2a9c5533125250623288e58ec2203495948d180c229c2466c4652565231e12d960e82c31a0c099816090f705ec1be986480c3018446847cf87160f92030c061167223945a5817d16821f3c50288c710f62d0c03a93910ef643fc3f5487b9682231c3e78a0512922d040308b390f9e281407c87e70fca1da440a8853096655145a38b4516a2197c24e873909124fea40dc17d27211f3e5a8968711ca2d2c0be8b3b01ae0e1c24c4213800238da030c95f12b625043e78a05168223945a588cd0c4e25e41c68b3d1676263c5a8890b0fc61f349bb830f04265a6c9d686dd167e01841dd9087169216342598717168e191c24a406190f61c647d085ef00c1084e4a08b4116a21ce44728b4b12f20e3459e8b3b0466206c99f86e704261bdc59f498f968201ac147937b16a247cc5a349799282256c4af94b30d6a035cb29495f92b625045a083772a561b24b17495b9682231c4728b4b16861f3c5028b4102fa4e443bc87e3129325145a849418f9e281458f8b4111ca2d2c0be8f3f16a11f3e5a0823311ca2d2c5a887cf163e0e2c48587e30ef220ac25c8b42905705f4bc447cf968223945a5817d103612e4b0782631686096c59e952b0d824f4c3e7882b2afe12dc5a348e591ca2d0c466881b0d8e3f6439a48e5928228145a28b51096e2d1c120843f168208cc4a48b3911ca0ddcb06952a91cb1ce41f287e7102a4b144724949896e498c21f86c710361cd44a498252fe614e40c286930aa613b428686e1226a4eb24a4c81b2c1d250603a8b5116821ce44a48b390cc203e44a093dd04b60ddcaec952a92932d040898075087e2524b1e80971c6d25265a8873924722cf2472d3051699127e07d9173093e1d8240dc81b168625245a488e531862d144aac3f91fb525264a48b4f2d0e1ad4a70837711ca184c5388b510cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c33e46998d3260da603c5e920f909be123826e884f17b4603426184c2109a6c9c38d31b12d0e37b859307ae45da508d0730e2d274635a87168b0309042c085a4936b1bd4b7e499581c60f644c5c2f1007a0b9a49ec6e3311a529a3c0c4632bdd1ca607d81a908ca075c3c0880d105e127439491928eb75a5c1624759a0be2344ae48a108df708a4115822d13f515ce10c838e807b1594170803d0ae624f437d81272ade5384c61800a8df7159401e85730e66195c31c82470df65d9c36e46fb9f42533c33ac6e1017208622b9c5650cae18e412397e524fe3e84a9d86030c3a63cc37a96bd1bea0fc22b2c0671c490b8e532937a807b0b8c0008081010e023438885ed0c72091c38787030cea173c83386910d1e48342b28573301e0bfc8ec803d2e7d15ce171808d0bda091c31c867520ce483405c85731c4919d638182e3011a02e48f886752f4a15ca171c2e30c72091c8b142e38bda38942f68639048e0b2c171955d0df60a7c3d5875b0d6a1c3c38183ff081e082c39a80d324ca1d6473084a72ea2660c25d4759915a1d6482448a58206518a3adc6fb0f560a7c38882e32aba18e4387985f168610fc15f8703096a22942b38c530596044cb2c90c88df70b8caae87110bda002c38781b30e061bec2078417168612d40078e050ace665a37dc70322ed19d62f68e248ae7002c56344f98c4e0afc44e9441057f13e415f800b08b20afc27c85732c7e023432b86550cea1c4459e467583b65fa22b9c2bf001613e4b1f808d0cae195420b80130ae60a6c10c84b50e221c0cafd820b2b6915ce27c963f0ae60234b7f4573857e002c32b984f09f230dcb1f83ff16562a6404684b9187a54542a6c70f16790afe27c82bf0c4e13e4b1f808d053e0afe27c82bf2c7e0ffc0468113069e64ec04c83ff0cae19542a68eed03b64fb44dd8f648a9b3f0438882e505c23f143d58e931eea17543ad42bf89f2184cb1f86570caa191c25c86fb0a9a274415f89948a9b1874ca644f989f215342b944f989f2191c6ce800b03662e841168377131619d469b8657082600448bd840f136a1954c9287110e06419c7b58f0d0da247024c5c00b1a6e5e9432b917b0c26262c0348219184e57741c7498b8cae41022b9cd9d01ca2e846e68647045a5e3c95487290cb6197c677898b1b86364c92882a1275515362a6800b01ca53e22a6c1b329f113e67ea8d9d0ae62e8411686131b9a191c27c854d19dd3f562b994f889f336742b98ba1045a184c6e689b50caa191ca7c97370cb6197c27c8dc30c0a4dea33acd9d1b9a19d46774fad8c6619ba7d3c1031dc53e5ea68923e93e308cc1e597a113e11adea6d800a8c471adc31186e49f1b13c4c404f6985e260b41754f67a31a41427b1c62d09124a0a7aec27d00011e5e14285f7006253143cb8743297d3d468518e6b088a42ea79fd8191cc10166b7d943700ae01649664063a86a017c03192cc9e4b452414d4f1d9a6e0e1c57f4ccd91a23334a86919c89e713cc7ff4f1b887e5c4278bc43f2ac13c1698a97711d1d3bce9ad80849dcf1474bf047a19d420b6c80446eb850a1e847b7455387b22d9a18ac6eb062a4d9a299c2410aa6498a275c53309d5140677c85011ffd391ec258d4a917f0124ad940b1816222fa697ca6d242e296a442d87f31c2391c4428f62971304f4b36424f971202341278cd297133c5c1278ec28ee3093c0468b3d0ee2093c1728b8899a7086414f4771824e246436e824f849e34bc1278cd30caa179c093877108b24a1c64ad6f702d2004ca8f47719e0a093e313808d2882013a093c56b0b1a1c242c385930e2a1dc48f88c950c26179c7738f93096a3bcc44897a931ae59047128647024e44b4809824f1026485c8564127824e4192782c5e71e093b9e38491f10e2a076c14894410db241bc005838f0a163d9a64acec332752e260468aa48ee302347738f1a849f32543b8824f17113c6e7798f1728823bcc7618f17811a013a779cef30cae1c54782c1db0caa547a779c08d0016116459e4ee78432023414b4ec3811a2cf275cc1db2dce0ca4559910725c52ace34a8ab29d63568cbf24ead845208b45544ea7a20e478a74ece9d2c322c8a74ec1532cf539f6905895c912b197c44a4e578e261b7a72ac6b50b26148a4b1c72f23e2258a722c35f23810a3603c82330e72185c14687ce9c8739547218b87077a2daa721c3c10796346a71dd1d12b4664f20dcc1b90a16502a713c6352639380e3d58605129937f6149800090c31764145915d088a21826f2c5d905161114029887e9bbb1b2436f486390be5f22049c0412b2e024c431925c85071cfc42a82829baf1ecc3ed83d09b93245400f98ee9b0f526ca73915c81cb03947de4d3da4f22512072c3ff0a1e0f6407284929a07345c94c8d3099ab340c1c08aca81cb0f6466a86ad0d66361c2dd86f3076a4e841ff871d0ad602dc69e926f115e46540d9850f01ca0bb4a8584cd310a198c90b8ad1077a2bb2072c5bb076a02dc0ed80e301ca03740f481f503f616ec25f97d31bfa40fc97482989b0f1acc1ec850f03b6361a69ec6ad0d663b8c08383d903b63b248ca850f1e1234f46c3c20b0dc534f637992c099ab143cc4646198c320ffe1ec81db24de334c1ff8cd50976130c082823d01c63e4404097072aa6164cc3a4cd580020ffe669926f07fe) (q (ReplayFast.packedGroup 6 0x40c113982f2665080611e8f9102520802749d2a907ae3a4a954d60f252e02e4ab7529784320a5a79ec3bb252e43a495483bb1d273cf411e81031d264e84aa596e713b54aa695483cd30454aa646883c916dd4a5e081960f060a00f488a4d0d870e0e046864cfd904e33f4133830d252e299405c808d02063e9c36f86c31dc641bc9a985f2a52f209c67e92971f4e040c3128ee30d860a443705297904e47167d38cd299fb209c67e829b19ce46b61c686db0ae546868b18bae99fb02e4b078fa72add339e081960f23420c124cad8331631209e8d68c63104e26545af4827904e05cc479c3cb19b9209e8d68c6302e62b0c1198d0124f61f9c4218ce719fe33d476a882716be23cc67e4ce782e62b0c1198d0124f61f9442991ad18c633d467397410cbe4972673c1731a021ce4561899516be337404c838702a63c5482483d519cd46b68d691c519fe33d40b98ac30466340488e925d896e33e28e2d27702e546b60b983c919b945e639a86f508e136ee327867692a30c4477546a7a1ae4f7a044c0890086011c0974173861a33b46968173193e1a9c5cb80992a220f3c78a83db0dee25446dd8db90e6e1bdc57b91793062560c6b451799b76196c79bd0a11b4d25466dd82410972369c32784b71b62254436387352d7a4b143b987151b6e119479b49519b62367c6da96bb12a11a9e353926f1b711a9e0b98c9f1a5a1a9c6d38dbb0c9e2bdc11a8597096a506a353c6a70496307a353cdbb1b3e2bdc39b8597047a040c353917900d612ecaa5866d26f649446d3953501be099c132803d0c9e393421d92d31c3545e6aa795931b6a58f46b446a79b3e2bdc1bb837d1ad258f4815860b1b6a47146d841739a5a45e46dc86a71b3e05cc4ca8b9682e72bdc6dd87372b3620fc3bc95831ad246b460f8263071a05ca8d6c07907126512353cdbb1b721cdc57b82351a5a02343538da7172e54442be91cb107a1e0c92e80bd2aba46b4941c3c5271d4976b3c81a3034e46b6a748d889593040cc12801b2c1e63d41568ac92e9545e625b82411b62369c93792c5013254446db89c51e671194799515585f646b485b455b8d8e19b48bc842b12ea06142ad986689ab177c26a4135ae4204d27cfd0031d3e3d8c7f84f3b8e3e52ec38b4e4fa8124702428c26722a90e760d3839c84af38b47e280310bc6393c12b8fbb0f3645d44288f9e9e5b45f41ce81a7177513d6468822d045628a2222c4451e5a3d1c27a8f3aa4975a5cc10523182c22f52912ca491ab634b4c4d8d4ea42731046258c1f31362872908c6e92a1613327bdd63f29b51aae12386aa969333745a48a48995f3dec69d4cad995632b4a878caea41b08c496c520ba0ca48428aad81528c53f4625b91549f8f08ccc5548ff846e197c07d88ff12893a567e88e95091e3f1a8f9cec924e147a657980731835475e11495f2a38f5f5425d51bf87b25cea0b9c17306d9469e8b1964ca34319b4ab294fd01720a621acc7e30fbe1f343e9973306b13e9e35986ad1f4d46761168af2a33702342b9519399360f2c63740098206588c004436d8206588c9b5826306da0abcb0789db29f94636568837915c5198e3319884a2e70b9c174963f2df541ae371862523a539e673c906aa2d70ddc37051678d5a1acc137838ea2c707148b18b0b1dde2b428b1c15302aa351233ac6b50d8e19d42d75155871a5832538d5d714e1454ea9d91f10539412e37b904a8adb31cc63c857b0ada234487c8c76968f1c5c37a8b46a25b122ca56510b9c7e0a941a48ed31c1143c64e886b50dea1bc40e65029894240a20a6c14d0ace5f6a872c6d50c3e638c83950b99e72137485c50c3a9961e52227c5eb0c06113c3144773ad06128c2c184ba8ebf49bc25d41cf80965332004c2ad06120c141328731218660141db4003839e0d243b9875f0f3e002400180731a1d438e59b80c517b1436e7b89088875f0f541d743e9a7960fa446846eb8bee1baa826c0492099430e15682e68a43177c2ec900c86030c0429042c18582412c17f953ca17f43fc42093d4a0e30c9c8ba80191bf6424a548c15b15210fbe2fb83ee8df71becb8490708baf175c9af50bd80a200cc2eb85f7088e55e285dc70523e142de39c977ea12f09f484b50a394ea2c8c0398a06a12f298c03b807913f9424629d901c805f1a0c01791a6a10b17748aa4e678d06471a222cf2d0a0613dc85e408f811a023a03ec44500a601f26e4c5512d0637226fcc6b5281909a6134900090731cdc0d388389963399c6fc81950105317e0ed859513ca1ad40938718955732c45558cb325ae317a83ed13b312259ccb40874d0e69417e19196a12c86050ca8d42fb8cc20bea824c1a7134a1244b5649cfb1ba142c20b800f0022273a0afd95d21a501ee07498b901d9001e0af800700f540ce2c9858b2625409e110821d044a5b9c1ae91e3064537eec698dfa8867170c2194e93847a3a4a753c1db1d4d407e0259474824f1c3c0934dab848e36aa3e7c2330f9d263e2ba898e8d4309143504e458e6639123a6c7330e99401e1c680009e6b3cd42cb909091e70f644794fd5807a436a7bac0b92a5112be39984ae8f2308e43c84e218bd23882450c633114118ee31d916a933715ac4cd4f65b2f20a7a4c9cf0f13253c3611e90329d8363fc76d44338b9610ca749c2451d8124beb11892e8cfb) (ReplayFast.packedGroup 6 0x78c1138175017610bc7a68ebf09765d3437490c9307a2244673442f8776053c1bb842f18e102ee93780b9011a0004040823d2e0e0f6409285c703c6089c49d80bb275e3afc1eb84bb19da3b6c8ef874d158e337413398d520e61b7a676d26f011a12ec0008081017200f43889251246e2b1a05dc5c7047a0004040970703c604949d78ebf07ae0f64046926f051e12ec9bd8cdd007a60f444880bb19cf11cc03385ce99bb023466e45c7a4de339ca2d90812aba02e40008b39048e171c2dc8f4d06ee448c498c93107be247a673d26f0b16164c673808d2a9655749858f072ff60eec38984cd1dee5ada673c593047a49bc94484bb0002021c040904307760f641eb87150e263bdc08596cb05e6337683e8eda998305147fe476f9dce53cc3b749218ff6248264bc5e924cd321622691368d9f11543674c638e22318c0ed8f7098c71c0c89c4c418db61b543579351122a173c83493e30c0a013cccf82ea982b0b6c8ae4965a6b61dc4a6d403980721774a4c4275a4e2334c13a484b896a58fa3fdd0b312ca42523a1cdc9099910a642586610ff61d0c214861b23464af25f3c45f09852efe2c391c696bf02e4bcc9522965f02e4a6d800b052e0b9430281db0bce5534561d4e10c6641ca51dd5df1f1e3aa2479c32328960c92255cc9722da12ac25e4893846e5f721fed63f24a905ce561817319da0e1c66e417399da042c51d8ac304620ff41ee87e70ed2224c4798cf100ea046467a80c702e523ce44984b319f223cc68043fd821628ec561823107fa1f9c4218cdd32de0f241e58c6316be0ffc9378c8319fe15ac91548f3821623cc51d43fda30233fc93783fc938343542304995a1f64f72479c8ff19e919e68cf8f0e87fb23cc5af4173a4de2d7a085c1730cf2042c5618d010716242c3f387e51086214c1fe8cf125ba496492e8cfe91270f7c67f4185830a3aa21fec173021619e4561838b1a02242c3f388430e7208cc25c85a119fd0486231928082170484081810b00025afc33c817307fa19b425b937b24a2096c597838b096a224c6f9828d1ba5224e08180012d7e2cbc1c5803d1f7a0e3c8b39831255a1bd41dd889324910ff6090810b000205cc33c83fd0972040cb5f8b2f17ce26545df8d5b20ee378a4cac67902e60484081810b00025afc25c8b2f071620ac04c830d132a15ac06786f5134e0e3cc1886d10cb6199c4e08a1097cf0e2c04c8df3177a35646f08deb0e72054c1e597eb1e2a41241ea8d9a87fb0ff425d4b2f96322b54541907716150ff608195a5017a5afc1fe8b2f16062b545418b150c2e0f2c9134b2f8e721f3c3f28853165e2f9c69d92591a9d2f9e0ef8b1b8ad6498a1fed2d302065afc04c82cb163637545df8d5b2c16378c1c58079079638347088f1500160ff416f8e19061244c4aa88e12965f2e9492c8bb894572c64c2d8bbc932b19e40b9838b230d249e32f88ea8cf30484085817317ce249c624800102065afccc1815f017a19e45978c4b0e722a7474e8bfd1e2a0e1cb5683d5034e3052493cc3702060004b5f8679165e2a741198c4b0e7215f48e588470fd20f84413c38717f919e659783cb17f904860858173024219e4413892707922ff2493cc49153a08cc625873924ea49ea413c173021619e40908a9d0466312c9378c37165e0f3488e84b7188119e60b981210cf2209c25c89950c9e249c25a882b0e725d14bc387e70cbe210c2d08dea932b05cc33c84b91bc25de458548278cf212e44ca81728cf305cc33c8827132b2c6cbbc8df2904f05cc33c882b104e249e1c2838b15a920ae11d82331631209e0b997450fce210c33c812125ba092c6ac4679824205cc085867915863404678823307165d1425b87e519f2214c92c46798cf20e2c58d88270fca214c25b882a904f52444934679896e209c33c8233045a249e9378a828cf31ce4ba287e510a619e4ba287e510a6496430b8dbb1bb120ae5819259162919e66e7865f2f9a19e2413cb1b1baa08cc49387e30ef2209c4158dee904f12dc4138b1b0466249c3f187791baa01e47e3937f1b01209e0818826924f0f741e6926f177d209ec1282410002013c1c7818b23b64504c318226824305cc0858bd102422f4425c8cc90e722ac43e787e710864b74663412199921ce455887cf0fca214c3f388431956496496e8cc1096e331a085c173061a209c67e810b0242249c4ca866704ce41ca4cac2670dae25e2090c92702421b6c14d475fa34239a21dfc66b0cce41ca090c08d0ede020405c875f0206249c532960f060a63d401e89952eae0eec0468cab079a0efc5158ba51b2a0364090499582062994040808d31ea4dec4ca808d0ede02e4bab4995811a5f9a493cfbd0ebf0ddc686826319cd042e67e882702e60c340858f3d132a12dc3af8e93190a4df4493864f1e1a08cc1c0911d1af93c3654197d7162934366868ae506f22b52642c37719093a4e5858e4d870e35123afc995096e3cf43af81031f7a086405c93531f325d5cbf349959e7a1d7c4ca821914ca225a4cacfbd132a321613194ee932b49dc4ca4927990a0e04558410b82161d7e04682192965042e749810302160c14ac292d131ea00f48ef954b01724d4cacf410b84ca3a4c081875f2a963c34085475f84ca098c749823d020602e40438a651f224aa4726810b8216249c3af52a9847a))) (q (ReplayFast.packedGroup 6 0x455c1ae84452d4649a429396f282c3037c1dd926f05821cc416b864702c207cc0f386a72f5a095c1c78ade84af196c5fa8c03274a1f9442998c51809058606882d701be1c54160873104020f5c0e2838504ae42649ef954921a200647c38f83316e0c8c2ea8503274605844f34257af5a0e3c00080b715be095c7e285031dd90e160e28efb20163a8443a82cf1ff63e048ab9549071e4d547df42d785821cc410080df0776034493795010ad607dc0ff81eb0d4e5eb47c593a31db618f423442c18402037c1eb80d1004a49bcc0f82c105ae1bd437983852f5a02c418393a317ea300c5f98c0124da2f6a058c72f290a02c4185438584020e141c780b715ad0e1606880df07ae009493781f303ce540c762946485af49bc01280d101be0f5c100981f05821c5c39a856b03ee07ac16b860d21ae09e216bc3bb2f5a4e8c7c542c1b03e191c385932727460b04bd6933d1806284c6028bf30f7e2f6a160d7290c1a09e468293f6840308049d1820101be0f5c1dd80d1004a49bc187915721f20b5c2788ffd1e022b7c479835b1e6a00041c283dd0fbe1f4cbb782c0870b2f2cc6197ac85af037c1eb915701a20b5c72a8c9e85af49bc01280d101be0eec1eb830f22ae43e416b8201046e0e143ef87d31caa0b321c2c3dd274a0e145eb42d7945228cc5138a3127524e92166c3d719220eec187915722fa43e466242c1ab962f22102d26f18f225fc637420181a2037c1dd8c6b004a28941008bc700022a9c0398e091c7e38e428183f7280a219a100d26f18f203ae2b5921681bf037c068802524de2ffc07580bd120631ac5128bc718f22a9c8c0807324f103ae06880df17fe49bc104856b036d037e06f80d101d60ddc05b8ddd03c3648cbd440eb81d6037c481926f03c208049ad979f15aa2ff469697791ab108060f0856b1232034406f98e3111a14a20f0c0eb01be07842c98fcd059a2d0c93041e181a20094a4480df120649bc9ad80b303c25f64c4741e18b16224427640b3a6b602ca075c0d101be240c9378209073e3d842b585932a16598499782d7202e1414c4740df81be078438f858b222a5cec06880252a6a522407580490402445438c98ef0de21bdc1948f031ffa31ca100c41f222a5ad4825871883c31c7c2b580d1004a49bc06f80bd1206078449596b483c3289463c8c59220231ea06fd26f01a21c7c2b580de836f240cb6240dfabae240c5ff96c481a30f6428783ff2fa102ce481965e804b034435a81b701a202cc012812301b2037c11e871f224a3acc0f09501024604a410c857306ba2784c1896230dea443a0f0c1b70166481c0f085bd0b6a172ca6f41e1804a04a4071804f004a03640db80df024608f489280d10252334cb3492470b1106de06884f101660094071926f007a60f444881b712ca1dc425d92510a52048c06c80df025208f40fc81e10bca076c97489e10ae64f6c996894d016e095a0dbc6b501a302cc01281230252038c05e823d24de02248f080d126b6224482281b70e22542438185ed03b61b5c10040d1816608f48f080250246022406c80df0252038c068871f2a02079c75981b113ba2784bf88573040a16c42d985b52a063a1c93892e9252e02dc4a693a3088a095a102c0d1004a036406f812301661c7c75980e3047a02240d889e123c25fc405e8417036f4e8cbec8c73021635146ad8d2d0f7234720d8c5b90492105c9d197d912ad034611e80250246022405980df025262840688317036202dc1c78fbc8363172c124824523b61a1c74386db32fe2422068c0b3047a4784012812301b2037c07180d113c2089c75981b1205a251c98a94a92fc609c44bc40d1804a037cc5080e3016608f48f081230112036493786ad040a06dc0d881e7225613b498a82c12d6a10bc5c0890f01a243a2102c6ad0d660094091823d0166038c044812924de0814383839904030804103c04f0c4e2a92100c4bb1f1244e455240b3a4de009409481ff03f6164c06f81db01b2048c96689e1047a038c0f480b304021c1435986ad040e0e6636d838f267e0a6c7648398840f07a40278aa50c4e4cb4ad39138840315cc05dc41f0dc102ce0ed8123025200f4384870f0ece60f444890650ae63c0c86d927125d24cb44a680b7313a2fca012c23d022649bc05981b301760f5c01285930e2a630c389870d03d64eec669954b086e4a240818edb087e4824351402581760f5c1dd80b3036608f493782012a96557421b810101fe080c0128167246a442476d91b519a65bfca5540258402552c08080ff047a557410180b3009648fc05d81b307ae10dc0128547203e3b6cb918916840302cc0d9926f0172637c0008201048e3d3476d83771261080605998df011a02e411e8b390ede62ba05dc23d03b602ec059859331864eec98594b122125f42059c23d24de171c059858b0b2607f4100954b13163c1c08181052512081caeb84cd085f31bc5568cbd1936093e1c383de840f15ac01e88910e121c3cbc58767296a1cd4254978320261b248cd42018b8e02cc0fe81db0b26000409282008177437c1038b392a9502ce05d954b21be0f5c11e83d9086e0eec08285c724de52040598edb2e9902ce937810509760f5c1ec889101661c44b08824f23f613fc0858cb71bbe369c6cb8de08177171c11e926f017202340008081024a5c1c9d783bb07b2) (q (ReplayFast.packedGroup 6 0x415455341f7a28243ca0f5c1e1023e024c2c981330b861bc4365869d03d64c6c5f882c483d745049c041e1823e024c0f281f103f607f42c9858b0ad604cc0588003004a0354c1d8141206613a42e193a1229a0b0c1cf932d2f06010c88b98748127047c2c9858b0ad604cc0588003004a49bc04987150e122244bcb816703c240cc27384ed229a0064b4a95d5098507867fe95ed2521059e6ad81731a8a31cc5248d5901924402049c09301622b7a049c11f03c207dc0f581ff0776009409980b1000649bc10086130126059a100ce571bba1b14c15829883c302c43728d7b0005059e63c8c59144a622c63d411f823e02c4012800324de059c261843f08a21b9422e93e882cf047c058802502662b7c0b381e12fb208048ab90f90fae31cc6ab90e91691080608f80252eee000c13e926f038a236c5a841e1a6360f5c9d38208835f116422d829e823f047c0b3c02501aa000c0588b4e82cb48fcc44411f826602c400181b702ca078c0f7870b035e0a6414f944f023e4c9c0339640823f435c01280d506d6089c084811f02ce43e491a8eb72e7d06be012926f0986179cb20843f02ca07e40db802501aa462c795810d0212059c91a90c909f105960588003123205940d741b7804a587a099c133035f49bc01284c2826704cc0588003035e189c50241af81620394012926f097e159492841658c4e1b7a0b0c58b2a1649444e241338b1602c4001802524de477425f97d51182114c14f40b3887e19fa058c16102660ffc058837724de1b744a186c702ca15ac2c585930e2a139c05981b70aca0e7a0b2c133004a49bc5a280250266058436e80030d8a250c93780b12ade0e3448c83d7303e4e8c7d886c707fe3cd41bb90b12c22059427785231cc505963238cb5043e3ca47f44161800604cc1ff802501aa189430f86d92c823a3a099c003004a035409986250c4e187c36c91dd29bd04ce001838d016255bc36e841f240e1b1c1ec83d703fe162c2c9981f27861c02058c0b10006009406a81332fa2009406a800301622164099cd7b0c4a187c36c81fd29bd037e31285908163009493780b10366012c2f7923522f60594bc090b11e4d02c60128b1c8007000c06f838f0d920344a2086dc80070344001912501be04cc0f781fd2a02058476d838f3062492c1b080b082c3000c09981fd2a02037c000912501a2009406a816109e205941c7983113ca50bc4fa8e3f1c5646dc6fb416182c204cc1dd800101a2009493781af17a2331c64f8a2f274a1f7c3e982cd054a01cc55841af800604cc0fe9207168e13fc8da86dc82c3037c1bb80d118d60814639413381be0ddc001912501a249bcaeb973b035e058409941afa22a000c38c86f71da505869d0871f0b165cec0688003224a575c000802501aa49bc38c91dd06423f6419a8bd2826731ac63c8c6f12fe31ca06fc0d11139024e76d856b004a49bc72391dd08b24842001c0d1113a03440999441000608041c780d10266058410683610db2037c01280d504ae1c347f7924b18b614a4049400384020e3c068813302c208341ad8605069a000406f83d7004a03540e281f703e63ec486894410f423b6c6c698a7245a477c1fb8e670bd621dc7488e2b08fe000a0b0c13301a2080406f8025035e07dc0f981612a021c5c0588eda835f04cc06f86d9035e034410081e104ae492cbba42578e2e1cd40ff88f883c304cc06f802502c35b3c0b041af82660e3c06881e101a2080406f83d7044a5dd4a9e80ad815a4f0a049cedb03fe024c75997d930d232ba0b0c70b203104ce0b080df329e0b5c099800121a20b040d78161069a080406f80d12a021c5c6c698a70162083412b42d7858206bc0b080df07ae0eec068802524de15ac38682d72d0260c216bcf8b097e08349bd42c1835e04cc0b0800101be080476d8715316e3e1c1a690d10692095e06f83d7077649bc0e28bf518062fcc9d287df0fa6095c1608e670a063e2a0d7c13302c20d3410080df07ae03440e297ad041a06bcaa48edb1f0e62dc38a800121a224042818e6713520d6c5ea41af82c25eb40d783630f5506be06880df07ae08040b081332f5a06bc1068025038a509499387351d823ebc3d08d8d314e1bcc16385030f8a434491841af86d2547439a8ec1003e4d1a099c1610402037c1eb80d1004a49bc0f981ff03ce06bc099838505ae1a546404385a1ae1ccc398977b32861eaa16bd26f004a034406f83d7040205840f981ff035e079c16b870b24c23b1490442d7a4de009410080df03fe058406883d703e606bc1068fb1017a0eec38b86f5126a0b5c5a5922485af1b9429483612d4649a2099c20102c20344937802501be0f5c0f981ff035e08341a683bb038a2fd46018bf3274a1f7c3e9825705823ec40998f471dfa1aa443788770f8e1e7c894916e826704cc16b94f1201d0b5e01d8e66858340ec7758fab0bc6140c687913d0f360c543a2425787ae2fcc1dd830f22ae45f487c8c00841b4e8c1ad8ade835f02f41dd97ad04ae540438b86e70dea24d418382c127462b7c780830f156603cc1068a171826309461081af17bd08361068c5518ae305c9368bee841b501c3ef87d3041a4fe450a420d841a45f45f542c197ea2fcc602820d17b5095ebd680bd0776191c1608bf51806284c5f9825704764cf45ed92c918090b069d18adf1e02) (ReplayFast.packedGroup 6 0x1acc00187130e0e1c444e8869121ce5564a10832722ea23b4a6383d50742004400c97ff082a08040b389bf1db62344b10905d19590806bba88d12c4232b482e80b92bf907ee1ea94b7113d07de70f888483eb65fc3af41f3b2c61ba40f98c9b155a0e1c63741f3861e1ba4cb181ec83e31bec0f6c8d1155a31bc64d81530f920d2a0f5d97f04b9079634881e503d60ca20f2c1e503d70044b3b41e587aa0e841c881670e26000c76d86b5203e588477f8e7b1df63b94317849123aa443445c41b788b22a920b3c00302ce0f5407641b3a8aa3f8401884d482cf1a4400196ee826317a4a9d8628815b1c1cc188f9d22b10096179830d1d91000e9378003012602b40988001009e1b6c012804f06ee5bfc9d99520804b02b401280930002013c00186db0262035435686b30dae49bc1eb811f1d925a040008161809e0ddcb7f97752a4105363638e8e826302b40008093009e02b400185ed01260e3cc918658815b04c400180ad0126009406a814d0e0643940c686c92a1105360a68003015a024c01286b51de623c2098c131029b000c05687110e1e437c0b0814d0e660c2400180ad0e1e1c4410481670299063614c829f00b65a520b3c7330e061b5c35a913928ce0a64c189694829b000c05687110e1e058498d814d012649bc0b3868f0d621a340fb41678126000c05687030e6a638c388870f0412058498d814d0bda009406a926f0b9e3dc4304829b28221ad487c81f682c3000c05687110e1e414c10485ed0e06024c01280d502c1053600180ad0bda1c44381870f0126009406a814d0412414c1cf81618c72058434890e7027e4cd421386cd203e17fc30486d12d3a0dcc0428f2482c302b431c80030e221c0c049802501aa4e848ec82c702c21cd47b58bf082c318e42f687330d16214499a414d800602b4049802524de053402395b302c2222ca4481ed044a0634a8485370e6649ca0b0c003029a02b4012809324de011cad981ed2a120d94112873302cd05360988003015a17b4388870f0c8e024c012926f25ce0534b209509110205840b3d48911e212fc0db8f2b1549058679a837706be406c7f4414d8262000c05685ed0e06024c01280d511165904b4a90e5267e0a62098c131000602b4388870f012605342f692e72c820c220a6c0030126009435a8e4a8263000c05685ed0e06009406a93a70c7239fa08fc7070e6902b600186b5015a07940b0811f0126000c012926f190604c4383814d06ee0e34c0f901b144a31ac63c897d18f5053606a86f31a4a4742098c1611906000c359811f0126009406a8735267e44e4c18871d04161b143638299053e607c02d827b026201049ac413183ca058408f80930006009406a8167026240b48a1821f0612477c15e814d206904c60568161012649bc02281b2815b047c09880ad003e005c0018edb2d6a07cc38396a303cf257c39a4131823e024c001802502623b6cb5a8707227255540f0413183d607940b0811f04fa024c001802501aa071416391df0b7616cc2e186f3326658447478e2130623c1414f82990d8e607c87584e703e24f0c0f392bf026207ec77697211f863efc7dd84f703ea356a0fdc27d15d23fe477c84d720063ffc27b81f58c9a44f20f8c1f3278507ae0b08c8283cb058408f8bf103ca07ac0498003004a035435986d7267e320c50587072d6907ae0f294670006047c01281eb27121acc36d933f03e20a6a0f5c00303ca07ac08f81f483ef3ffc7e58c930ad907d614782910d664cfc0f8d517331507ae0f28003023e009406a81eb05361acc36b8e8f08aa18420f5c11f0006009406a86211c410796001811f004a07c40f581e483e3519c06a9389053e0a5c3028e2083d7024c01281eb1c96575a0f5cbf10126000c08f83d70e0e07e40f791391db6078414c90eb224e52320f2c093000605849378c83296e07942898fbd1f523ffc197856c83cb49bc049816120063ffc7ed848b085d058608f80030e0a44e40f287350e26024c01280d524de575c0f0842f0d661b5c7d09831158e016cb4a81610c8a13349fa8d7283cb047c00187050e6a024c01281f51116522489c81e10082257c92041e1a67e0a7a0dbd48d0d9e3cc20d9c6e9085d059e54987132a5d047e08f81b682672b1c4b6411f804a03547ce800282233e7499f409387b20ffc04982e9232a37d2049c3ff07b2000c35a961101264ffc0d982f103f65cfa049c0e507fe0f64001861901ba0ba43568111023e483c9d08c832ab6024a08fc00332661ab43598dab28b24cfc185870525cd0446001802501aa0394c9990730d660ffc85d91f119064bcc4e1916681a319ccc93409381ca1864001802501aa49bc38292cd267e024c7ce811081633bc477a84811dfd024e08684be8007034408f80930162000c09981af1c1504ce0f2811f0b2615ac099802524de07840b341e5823e024c0fe80b12071078608f809303f607f42c58133004a49bc0f081f70402170c0f281eb05860e7a0f2c5c3012604fc08f81e503e204cc058800326360c743ad967f265908060fd81fd0b2652d498d950b0402575c2668c6e84034c6c5f887bc83ef009493793a103d612a4aeb41eb98f231dc5128c69118a31d20f0c1e1023e024c0f281f103f607f42c9856b026602c4001926f03d607dc9d0914d265a61d41129891073e31e4635918703ff)))) (q (q (ReplayFast.packedGroup 6 0x1b2430f86250dc227ac0e7438594fe2e4c39c838d24722dfa1b9ca7f00ea2e4c39c80f9237a4f74309838106d762345bf4369880e48b2186c6670cd60bcc18692aa86cb00f4938435d827e1942195c15502b62b3a194ce1523de39aa190c15502ae2da218ec8f51bee00f44cc4317818e29ea166d0f52f5902ae0018185059a02ac25d866d062e129c0f49971063a02e4bb6976f17c10c760c284bb094e04c40f480b905960c8218bc0ab02620d92055c2cd063a0c5c098812b030a17fc05c84bb0cda0ca4b2380ab04ff08647de40ab84ee4094006958b01565ad4481827e86530b34ac6813103d202e416580e332e20c86bb6981a863b17fcbb28b2f06510c5e098873322d50b3605c813103d206142ff94e106ee0864bb284bb0946129c266976d2b1104c60c281310cca12ea098c0b90e6204c418b85ff20e5022604c823d011107a60c280b92f7207a436d83172f7212ec332831c83d302e4bdc87330655061605c8241059a07a412084b706420d740718185304a0d94b588ac90b490d9605c9296830b0c84a7081e906ba048c25b80e30642090405c82190b8223dcb58818505e60d94893916486cb09041af810b2cea636a1afc4f108010d761908241096e1ccc05c97992d620cae10c86e0864302e40f486db0e6204c4b3485ff096e09042d2832115860cac0918a3b06975db419acae11f790cae2ff80b92f3219bc31e871305d90616bf9957d03120612190c439086a5d2c00c850d069507a612084b70e6202e40f483210db604c42d2833506550d2e78898d0866b559414b432b86521c4cb5a4321a9c20ca488a80b9096e086419096b102065694179966f0652093477b86b902150c8612080b9059b5ee48d682cc83d30ca412084b70bfe02e42d283212a725a3c0f4867319510ca639998e32f5107a6bb6895b12ee07a41dc43219c6e090425b87310e66044caae957d025e3a7c732810330c200b47f3853f1f5a3fc4801848908da5e8c654431d8bfe1ccc835924e86375d54652844b18c90c066689277194d0b5e25184ba859b16944d694e0858f18ec2664205aaa20812161d8670d1e57fa160d1b1135d0af674e8a6f15222a7212ec4610be22702124c049248e628437241cd8a3e1a4c0e6420b8a023f6a02bc0570961081e1788a70840b1cd437c891484033bb41978eea83f70b6c1f641f3800603b20f6c695326907ae56f8fb51f8a211477641d3a786649a0e7c6b30d5a3b24c1841bda62643ba0b3d63f31c65ea4b464161aae6058459383c5182505861e5996c828f1acc0568691028e086c10e816102ce1c1437b94b70652537400f88a525e6508c1768a7082cf059c0a3821b043a5fdca118161015a000c12495d713161b6c35a9933267e0264b108e7f2ea228e20b3c14704360874a118161015a5ad41db82ed296e07920b0c147043a086c05680030d2209243878703007a0edc8ab832931fa323c00f8f892fda508c0e94147815a1a4412481eb02c21c0c01e81672242409c1af88352b32051c1db94b7007a1c3ca11898b1681051e1ad803d0492088c0a39045037a5574b5c8ea90cb106f698f800082c302b434881f3208a46e41ae822707560ba40f6800311a23ab40e08bc106be06f40e78377061e092434f81fb1f1254b4339816083f707cc8dc8691208a1bdcc1841f3824607cc056898a83e7088c0f68003015a1a440f9906523c60d6ca5b86b50db60e34b1097ad164a3c520f9c2250d2207acc99875a83db1a440f580ad05965ad40f682250246658cc4841ed8b7e46e20e7c69103d602b40e782cb2d6a575c024812303da46e20f5c8a502062f020e7c0ad0d22073c0f5955928420cacb4b86f70dae5ed418041eb83d61ad486a41f182a65c6a0f6c35d0492624418d85be83d7073c1ae969706be02b44c583010b7d073e056902700060ba40e78049293d079600186b50415073e00180ad05d21a44832835b039e1ad436d9007071a5884bd6955d1e2a2f2c8f1941e82cf09247c48105156505864688c9b18de0f2c0f640ad8d6a02b20a5c711040202340b38713015a0794b7a81fb00060eec34f808d32c613d40f940ad82c202b410087130e221c1c34882490d66081c0a59831023e4cfc8739421064e45d44768fa10742007c00c864504ba02340b3996303d63c240c641ebb0624fdcc9e81ea82971c4435982490d221c1c3898201015a05840018207087e3e247648205029602646fd997f03e2118412e91fd069a095cbd68bd112de5dccbad86eb0f8107c634895a90e261c4435982490e0e080405681610006081c764814b02da568c1bb820507760c3c34f808d200e059ca1094d932c6551c0a481f0840f189c36d8001040d0976193801922ea5564a63824908c241e42e7907122a219120b0c0ad04021a4438987110e0e17c40f28161064e0044c504161811a498cc18820504ae013c36d816084af1b241c6962e815b1a441ea83290022628434883d5064a1c1cc18869107aa0ca400c801f064a455c8a0871331fa52dc1ec82010e2202b42f49093011a059caa3814903e902b634883d50652007c38998fd064a455ca5b83d92b521c441248f89015a095ca1981f484af1a4419481432b52508c0b3414b8296455c27584ad09d9080634887070e261acc100983104923e24b5e420bac423be2102c6910742134400f8daa8403) (q (ReplayFast.packedGroup 6 0x4944abe8c070636142ca63843b177d0c6e209800f13d10c0630f8459098602ac25d814d064e17ac2098013001a10dc21d83f106020cac2098013169d0c0622c84bb098602ac30f85eb0826003421b843b07e2103c28593bf22760c9c008917b248e184c6bd8d931caa0eec7c991c11db60c0418d93a30cc2316221bc459098617ac33a840e88672d9c5a98b77046e112a20bce3f133a38aa0a6c4590bd6104c009800d082e180cbe0814c882f1b6c21985eb08b2103c209800f064e470c20b89810de611ea219c32708b217ac20781e92aee130a20bc3f32d0e48a4c8e84bc864f10cc21b84590bd6104c00984171ee2103c35a801109964f84c6c80032a763e8499a906f0c6e0c9c1f997152452086c4b8443788b217ac2098013082e3dc40068603029b0534a09443388b217ac2098013082e3dc400792470db2470cc7193271d1e63cc37b86f52f52180cb5e97d528d506560ca905a882f11642f5840f0d6a104c00985bd0b861b0c44886f124fe07a426186e12b765c521d5c4bd0dc24944364969485eb00c403e41b98cb212fc31b8974821b06bc046810d08a62a920dbc003013104360d78109011a013c3138460821306bc446862b307a1594226978131be42c422c816700b606dc0dc84bf1ae6126c4ba822302120434932926932b20bd400197ad0eb23a846fb8e8d1d363a8c74c8c53014e0eaa17ad83d089a42c44ba810d32b23aaa0dcc1b7035e223431a978131be1164c9581e1043106de0d798df036d06be32b8655035e002c22c81b9082e004cbf2956f0e220bd20dcc6b503711026b5c8183830648ca0dcc1af00161164761963e835f19541ff865702ce06e438881af08123254294440988b264ea0d7c1b90e22195cb1f808d08120ffc21f82bf0226212c165816700b602642198459089a105c0d7800f1c0a499421b4433811a5f6456f907a8373059c22881b90c3a61520dcc45108b2076c32a963f037241ca17ac1db086658fc01e808d109655f4afd8461037241bc347994b0d1614f417a4433ac7e00f4046884b01b603849ad825d037241bcca5868b08660bd2228c6570caa076c7584437a14a26a462941b9811a1c0c22241678e1e06e438a8167086e076c0468709007a049cafd84450cae1802222d53b20f2118221bc1b902ce023400584590a991026172955c8373059c046870f0372510459e41b982ce1c3c04688a282cf016cb1f870f00ce15940b386c90d8e102400181b888131b945f388a2837358fc32c86372c821c244488715097e03540428d73296206e4846822325d6102481f405b8c8e12e406a963f00b602142f7800301da15942599641111a60f471387350d8e04cc38a870f296216340dc88a1073e1b2447990c5277a13f2099c0d5307a17bc71387350b4a086c09991770e2225c441a855c826703b42f78417246a00445a08e4512e1016e21b86e500b612e4b1f84370265016e2f684b92c7e10dc38785a50aca590410f8aa50612016c49e4437897258fc22f96cf086b189c027428388be228a02ac435098658fc00180ed087e12fc24d845f08aa5eb421b87591d323a2475180550506215a21bc4c308be0a6221ac4c32c7e254c027442f8bce0a7a074c04901da03a47bd98b888533ce414b44278dea37d220ac04105e11006a568fe287cf588478a41898a7a14e40c484da87af4dfc8a08f1126261ed442d9612877f03e408e925326050ee628593ba8757201ca4d4399881a3d421c2c683007e223a1b9c6d7077e047a195c6d526a2325a190c321065629f21b5c17d2c050d5e0be823100ea127a1aad34d0f1904c65c98a7f02620dcc1ef4131976a29fc5db8b9302620e2c1aa8a0d00e60d5c5d084b3141a2edc39c893f17590d5e5068bb717261ce41c5823312e60a344ec8b5d04b64dec5d6435597261ce453f87cf0fca214c25c8ba124b20e12098cbb514fe2edc5c98b2b06aa12e45d08357061e04c41bb838d12162dac5bf87e3062220a45c3836b17624adc1c2436b94fe2e4c25c824104661b1c25b9263175a197c06086130b5e5a1c4a192c5254243bcaff974b0e6904c625c88df06d62ec436382a72fa6187c31281311d1d0dae25c8ba1176e2e4c53f83990c260dac0be823307021b0448587e30ef220a43f9819e87330d5c1878a7f176e2e4c119839916fe0e0448587e301821f3432d866127a6231c5ae439989722e8453f817d17261ce4343826316ba3d2c1c2c4b717590d5e5c98a7f06ae0dce1c38b6a86af2edc1b984b9174229fc5c9823312161f8c3f387e50ef22054429835716fe3f445d8817d033e01ac1c286132c7612dc5ae83e717590e1606083190cb6158c5ae435794fe2e4c48587e30f9a08cc0bd937706ae2ec439585492fa50dce12084b914fe2e4c1198377071a242c5bf87e302f61f349bb835717621aec39584b724c60304309968712864b1495095ff12521cd21aacb2b176e2ed45c9873914fe2384506837317420e141bb838d12162dfc3f187e70fca05ec3e6881510a60e649bb835706aa17ec35e84b3175a528495995072c8a24fc31696050ba610a21ccca7f176e0e14595838d16fe05ec5b58377172629fc24c8e4106762ebc35a9004870b2cac5db8a0d06e62e843138a7f172662345bf838114fe64ec5d780991c823c4a1b9cb930e7229fc46f838506e62d7491c8b7f311a) (ReplayFast.packedGroup 6 0x179ca7094c112f504f60818105025a000c5d9403f820600ac171803f31be000c0b488c9027a04ecbfb8c8a807f040c01581e52cd60bac01f8003000205a4a6888c9137e041409684da807f040c0f28cbb14ca5eb4165843f08b600fc04c84f1060900fe17882eb07a6514c01f98e71d2e3d8c7f041e58206140c0f2938900062322281c45b323113f60db810289f355bc332866920cd0c1601b996485c3187c710410380763a0a004c10309fa0022081c103060a0eec4c586b705c10c167e5838f16520c14bd680ab2c1d0c165b4820d049a0004cc196c882072ca400088dd0206262ccc183bb2d91040e35b810307760b8617482ad1a31040e00086db06e657a2004c00905220a3c8e2400997220024081837717565d24b7287df0fa623749bd902f060a0a8415682e1170a4a745d384f9136a12ea27cd60f0cd61cc43898a10801313e40048b8517565d24b7287df0fa6262c35b82e905424a745d38bab2e925b943f388430e724bbc2d08ba889fb0eec0048d1889f329f41bb838103d22df227bd1a7026113be39a91d1180e1b82204c409126d13ae13e867e89d3000c098402f867600ba273c3772af5136e8938ecf13b604ba268ca8f257a2a6a256d05f02065fc2254c1a72705127e2458e3c89330cdc704447f841a347a23dc0b9012d015e02e8056812b1e3c3e182f8811f023c04a447589e25f648fd84fe8193031c06488d0887b189c6ee43f18e121c3c3728fbd07e25384c1886e10d86184c01e87152416419457480030e2a1c3c2b58647087a1634b9e88ae887b0264781847a87e31c540ed870f2b410f9ea888f1487630c84ca9430d8262408c468424f81325c720d8d6212ca501860d880608297000c5b3406183ca052c186806118d601ac96e883f0ef23f1c63386c901721b8a030c235000202e47a68081010e01ac1278c9b194e1cdcafa883d0f06000c030857d02a64a0c9218c8902ea441cbfb430d954e2adc55492dd108e1fa400188d1079649f20a5c14b18f2329455a8cd10e7201aca6a8299800623420d8c12903624f0a0f2c00314ca02340a584bb26f604a480381b103ca3cec35986b5295e0a64aeb87a132160f6c94080ce85331ba476841e5824a04b40018bb314ca02340a584bb26f604a4803800106ee06c404080b92542079436e956f0e32359436383db07e244ecc8596f12e4e24c44ed41e58e26575c0f2414b8362000404080b9011a09040a58a6500065a1c9a98099200e04a425b81250b4a4b144a192a124064dcc14c87130d661b5caeb94632bfe406c21e4299896e02641f3912f279e25c4186414b825206c400182990002021c05c8f4d01020f6c88383b112e2052c4da86f7048212dc23a85b30b8647cc6ee818c88eb00040438081220e11d46c881252e4d0ec605c83b10dc90f9e1f380831cba58821f3c1312746458cc538c6e87630234b4393530002021c05c8f4d0102000c14c83db220e04a425b912f2bde11fc12081b10e262b1c0a49565024a624c0fa42998002021c001847f0362023497783b1053237d40949687000606c41f388d12c423c54041919287cf06c4aeb43b18822104c2f8898c853306c4b5a80010102021c753800308fe0a64b43962085333c54789833d20b106c60008081007a021c448800303620ec405c8f4d05321264753847f048204a4092839f208a5bb4b4393bd07cd126601e83db220e5fdc9918970876300040438003036211fcb7583b088ff09040929132876322440d8847f007a0234bd283b12d0e0c3223fc001010200f40438241024a3ae21d8c03d0e1e04a45a0430d80063ba440141b1824a04b4094830d03620234bd2889100062ecc1bb803d250e000c5d980010102021c753839f208a406c638430d8362000405c8299307a00f4000808101720a8c35a8e8104f506c6c1e803d0002020405c81b105320a8c13d830d24e10a8e36495091bb906c601e8891011a5e94001900703620c9404583db14ca55a41bb80991e064ef46388f7726ae05cc1518d1c8363000c04c803d11220004040808724161bdca6c87110e2a06c488389db0762050cbfb447ba0b23f2a234c79127a911763568c6288a317a4314444f95ae3ed4bae8eb52ef9101e89a8fbc83c7078c0f7822687572bcc58989fd31362c221b4d229043a48141d586b506d10eae93788c90d6a48a410e9205097203542c684b300b648b490384070a7e136c2f94369897203542c6805b06d258021b6ca63212e286c54c4327ac165932180c627327507a6b19836c829b0c9c18084590bd6103c0a68413002650a4923861f23a6170c0f4844f07560904931955d16be4efc79043ab88b217ac2098013029a103c30f91d30b8607a4227800d097a114426586e1075660c46b291ff12ea09ea228c4590bd641020f4c4590bd6104c00981e9308d113e0a684590bd650a414b4437818e4fe2195c5a50a46086c82884ee864f053422c85eb081e104c009991706373e849f04301864e11642f58413001e130c25d80ab0602113cc8b83f108f60c6c4c0840e86370c9c22c85eb0826004c007840f2852491c9df8fa518810c0622c84c30156053419385eb0826004c923861f06020bac6038b4f09860baca14957d0976103c2098013001a142ca63843b07e2190c93f430188b2130c30f84bb01560c9c2f58413001a103ca1492470602))) (q (ReplayFast.packedGroup 6 0x15ac5798aad03521ce400e423f82621ad4568809922c608fc78a83cb15e508fe09886b522c60264585812715da0eec38983d50665049e11f8126866727f40988aad01da0314742857b162212cc1d5415993fa049c576800302622c4c588873702b20eec1ea8aad15e64694947856b00d63cec4518135010905660938aed000604c437b8b11087e230c225871b057e15ac55690f715e5049e0018b1316221cdc09881270d6a2b4473e8b0a824f2c44098822f1186049c585857b02b2112c1dd8ad12c9e1e0c3f093a515e505660988127087e0afc55683c709ee04d458587153151049e11f8b1102620e4421f88c313ca056415f8aad078e049c8bb843f057e0f6a093c43f057e2ab4589856b024e46944fe41599186279411f844b13022744587856b15e62b441dd8131047e2c4411783911626480493e83db0fbe0b2c3e98159270a2b8a11fc8c300b608fc199858d13ca1c5a199c05b047e26d45878131097260445688b0b02623bbc3ec80991e8e0ccc4d18af2847f12e44fe8131034e2c4c35a8ad1161602648b183c51e2a1c4c25985a515e62c2410d87392fbe08fc3f38575102a2c3c3c092b288975034956415989d22ab421f82bf15a20ef49d287e70f0e112c1bb87dd0d922c4c461895d16161ad4c0089e51302184c8e18b0f13aa196c37794fb1e9e53dcb9b815908d9112e56880e502622574c6c8b0a85bb2b8c5798b1315a206ccb4d87cb280d09261e680c505b9040e0a6810332760922081c14d08661b94884810308b6113421f81351f7a26a4227844b067e629c459444f9e86429c8638e7100a6177c9f3444ba88e57ac2d490a9250a3b3221dd1631e2510ce0a686e50be250a47de829f069d0caead191d1306209d60d98fbc826b17bc0a6843300b644dc207917b0826004400982750dca568c371988d277e3e9435791c10d8a06ccc1f813484eb10cc2f7805b081e104c009801122f6053413a86b5112260f42d7858d06565af213ac4330bde016c2078413002600340a698df0d6a4b2ca6780692ade08242dd863919a609d4bb597ad184d10ce08484330bde4102219c14d0b5e17bc209800d08665f04009814d32b610ea219c5ef22f60534c6f976b15fe269c1bb95888413359436e41d183a20824098442d96262c2457988951621109e00183da8803128425d93cf0ffe168c8cf937286170c2c1c1c1291c390c8e8a29172861704a4185843f286d0c2e0948001061603b41659713229258fc13e80d0861704a4b89845b22910c16179929282ff05fc91742e3922a05220f6d27b08961f9c3ef87d303da0e0c51b41eda2fe10cc5ab8b55270a2d820d9d8850cc646320b7d7bf2dfe5172007c1ed0096002c02382eb001a003c025804302de07b417181b30562004cc1c830b099a0c140f6430b801e27b421391c283670bc41ea82eb05963da4a3994532d8218ac16484cd123a5efc14d97ad0366442c5fb42e383da0b2c025804706160bc4c6482e2861707b4025800a83db010c0f6829f052e1814023830b05d60bc4009800f06461ccc31e94fd0fde41ac04c4323808607b414b804706160bac19182b1053e18949574323808607b414f82970c0a011c18582eb001a09ec83f802683db010c0f689a9008e0c2c0b78011064623dcc9a4323808e0c2c025804303da26a44a68605001a05bc22881e530264534a09844f115a0034021804b1e2d07b60f6804300965efc19143d3a90e1a1a191c047009605bc18588ad1c1d07b60b795b9008e0c2c0b780430096004400682eb05e207b41918bf703ca1b5408f4323aac25db41538603180d0c2e0b7830b06460d06bb286c508ba1b82191c30b00860a5c30285e700261174300430b8096010cbdf800f0056011c025804305960c2c4d4829f02de2fdc613804b008e0c8c1a0833d0dda1c44b6d43238096010c01580130022003cc7886371c0a621c24d84a312de0d041978255067a1e54717873f064638fc71585ed228e393a191c3230e22403a191d49b0e223fb2185c9a91c5a3ed47e0978d298a51543ca84830e7e63c470298bd1f6d05be001816e85c71ba408b42c98c7a19048e1413982720ce445a416f808e100404c816705d605bc2c38df482df012c02384010132059c266813107a60bac28d856b02de0eec21f82cb00260044007814f07aa27942c682e3061612fc191983105925b02191c04b008e13349c0838f2d8609f4a2a430b8616636419143d38096011c200816705d612d489784cd07a510060258047001e100437490c910963812200c1af07a710fc16580430096011c08b828703a50ece35786aa86c33c7c28f430b83ca627a182c04b0596045a171cd4b1a52291468d873b034e08fa0f2c3832fe905be4c58d38827b0c2c1b0822682771c1c047c6b31cfd017636486251d1d0156200869b00aa52b47f04055a95a219c7eb90c31d2d00fe15a83b2806f00fc01880371bfd00fe09e803f00aa26fc22f993b09f9015609e803f020600ac02a80d5222e05bc0b48a69012200a4047845508be1b94b1886230962503c357847330ce10b4995405580aa040c015816f2f9e05a202ac03f020604f402e8019027e04ecc3d8055137d05c626582e123a1015622a84b31096117c03391d103725a5402a405d805604f401f810302e201748ad417181aa445c0f280030d6a05c20f2c0d50dca) (q (ReplayFast.packedGroup 6 0x187c02e430d861a000cb2b88d0861b31ec924800308a10b9606480c5197d07a6186982703d10926a3681728397076c87e41b9800605b62b581b9049215fc0e58c531892308c1728aa1184605b451080c727ae315c9fc927d042a1f9c3c3844a85cb0f2c601416d954208a462b8c2305ca2f5cbc9927d019a193c3f3878702da068c225cf1903a905b662b927d0fc620a4550816d098a1364627817d0a5e1cac95142e58dea24341ce86570caa45dc7d082e500025574b3190ec83972c6c124857f0396112c50e80c7183e312c6158a9d00ea209c69e444b8492072c2b5857f0aee140c06a84bd0dea1ad41ce922922ee112c24b821b09be1b147b3906f00cd140e6238a1f018e287c6178c5518422a7c03a8d3d06ee0e04c6c8c0e839715dc2bf838b153e311c1148369097231546108c4d0966287c0be8c43018e03ecc4d81cb26410e2e25c86f500b612cc97783bb071628740639212849306e42b58b35049229bc5918503096612e45968a03164e2cdc1c388fe8a0702645378e9d00023854931957089fb026470a424983722cd446582491652100e4f2838a849306e459a856b0b4a087410d8b272d0e280c35a84fd14de232c21f8075012e112c2018b31054e16bc36397f32caa0ddc88d814d21da27aca4b8b37049234f2201c43f0d6a14ac8dd840313a243c40a693ac8807100c72991eb02c1100e8a28403092d13f653788cb0dea16044e891770716451424b80972ae2100e39986c51bfe0afc3ac41b98ad615f4b6f85792d321bd44e88a6f0dea06e4201843f22ee1ad424b86c50d925d944c24497a64e5d9cc00440396522cdc3238235096a433c59641b9966e1cdc3238a6f046a165c50184fd165258fc3ac88d1266e235c5968b210cda043c2818b3102fa4bec845872b107a21049a4880b21fe214c20c81190cee12c4038949b0372118c39f85d10806125a281c4d90a7610ac9f191f489fb165c46d42f98e964d8417c44ad9236085c86e44a9931e1c9c1b542cd84fa0b32236c84d08d9120e25f9701098511ce73a8e5888db380472d8e7681cf17dc07341f985d207e417544559be637aca508db888a30f2c1e488d0889f1ad438c444b8b1a147c291814d191a62ba1c5c58d00b62742195c38b065510f61e284a888771bfc90a442d871a10f20dec50d03790ffe05c8be6850b0a1485e43c7ac4647ca146c38b05190eae0ed8df8807f1bfc01f439d8d6a26020c2c4b903090db6114919c86671ce43e742e785ce2d02169c2d310c50cae11988a6863715dc39442f7870e27c216ec37726a90afe32b954c84eb18e44504249817a266a11fc0470bc908066b697ac83d340c4522413b9192003c7cb41279546288c03a8c32822302ac25e40a7887e5efc444976a803b00745568af31626029c937813129221f9c3c383cd233a049c2c681110e7248a493189fd018a452c10a81d5029e2b0409a814d315d049e00e8aad15e62c2c09d8127162104ee5858111003a2ab45798b1324de04c41e6813b0aea2c3c4da86472fae2c2425b8b13003a2ab45798131079a5f5c58494910fca214c3f087bb0e7227f412493fb0542494455f413b803a2ab45798b1324de04c4a4887e7079a04ec4fe80c5232d04ee9378131048204ec0d492c5161d04ee00e8aad15e62c4c937813129221f9c3c3919d16161ec45684127a43e13a2088c6b515e62c4c00e8aad15a20f24053926f026249f43f38787233a230c585809922c64e6c78a8b0f0e2602b41ed9281297244ec321813a814f2bcc00e8aad15a20f2493b8b10803b0444461834f003a0ffc32b8655024e0c6c0ac401d82220d3c5688af3003a039409883cb02b21ad415380a7161a0f5457698d905b905660988099087500760888a991626007457f861702b2000c35a86db026202648b18f4282b304441a78a991626007457f861715e61ce405383bb07b20f54a03813115da1f9442981590cb619ea0acc01d15fe2bcc5898a99069e0eeca0387e510a6496458487df0fa646741c786c915a2185c39c9831284a1b9c37a839d161e0c3c4d18b0b02b215c458884b724520db410e925b0ed90566bce89a4814f04441a78ad115322c4c00e8aff0c2e0b2c57987390e321c7c85786f70ad62c3c57683bd280e1f9c3ef87e50fba1f4c4299299253a4964053944d0c6220243db9191055104465798b13022203940988ad1079649f40ac89fd233a1ce400e8aff25622c240f48abf205609d20f4c7e510a61f7c8d587e70ed21ce4330874b23224d743f5415995e62c4c0f481b302b2602458841e995e62c4c08880e502622b441e5801d020607a455f823f16225a1c7e88b0b09ee02648b194bd015a080211fc86d0c260caa093c1350015044609388c3071a2b440ac81110b1a1ad4034920713a22d3436e4111803a2bfc5798377162627f43be8b0924de04c485b87e70f0e230c58583fd05ee2c3c37a811113690566937813115e62b441e58ae32d0e090427b809922c60f5457684ad12a1049e5888af301d70ddc1ef401d800604c400e84b9162203ac35a8ad116162bcc1e5921c81d7007425c812715da230c075843f057e0f5422540eb95e6007425c8131155a0f340758647096a10b2075c13115e62ab41e6801d09722c440938aed0dee03ac38b401d824e2bb437b8131162627f411f815900b626d438b83af161e) (ReplayFast.packedGroup 6 0x41a496d41c79af6124a061c73904460e040e387e52fbe05f411b80f90f1e0e5c06141c781f21ce487f87c310a648343f582fb27f60c6432586ea8187088c1c38293038e20943b280c2838f088c39c87791052030c87f87690fca21ac0e397de818708dc07c817d070e0a4c3a480a523560bec40683810e7220dc33082ef241a55143f580c300da0a549cb87a70f4a441415591cf0b5a4acc3a38261026e14b214ac6bf0bfa14c20e3c23701f205f4111838705261d2405291ab05f60e0439c866105de4fec18c82d50f661ebc3ed87a307a23dbc0e38198852708dc330873901f20bbc3b087df10ca5514bef93fb018e375c952422381f21ce441b8661046e2514bc3939d11264f7406087e30fbe192c03a87cd23560bec2fb86eb0c364ddc42a83531031087e1ea91ea83db07b49378da7003a08cc6f18739043e0ddc1f287e30ef207ac09891a1071a475c6ba421f9b4e00740f68d45070e49bc0ac41ed803a369c72681ec8427185c8d741ed87be37820f5c00103da000c0f541ed9b4e30dc00e807314ce378c08583330fca214c0f697ab063107b661b801d00e6299c6f183330fbe46ac08581ed04b6488425a8dd883db30dc6e2821300f200720f5d1a109f903bebc280ef00f201dc4ff40ef943a01d454e40978db65f6202cc4570851015e22f805707fe02e402c925f286d015e02b82cb008202e4a018f751bfa452425e82eb05e2126c9bd83d31ed21a943218ef715be133402a405781722b147ba80570bfe0104a0180b900d6184c6fe9149058e025c33684bc812f5a7404b405781724524aaa80570979025e76d80ee80af02e46fe937b0082500c035861300ae3b6ca3780ee80af37f49bd80b9012e09f48a494031a2a0b144ef8057099a1a949c49831036607aa077c2e5193631848de8a2c80830ffc02d83230172035414a83550682179cc1e979531ca117415382931c4a0c1c02e80031122462c32c80410c2612f42588223043e57bc2d292290ad61c547de839f25e240e419284f518f64c2407781ed18d50d562ff8ac28683117419182950bce02e406a966686470ffc02d83408083010493783fe808301047ea80b9286a0c8c0764341a8060d0400598f8864f133461342cf9f063b641679718824f2a8c0938c4b00062cdc0aa836b1446026419390e301da39ea193c32707aa13445518c25180a0e1c1aa4327984a000c59b8aa3024e30141e5832686ab309455181271896000c59b815506d6288c1188c172ec6233c90d41cb8cce53843359066824f049c62b8c2503960b940018b37079a4e941b487e68397049c62b8c250e760dac51181cb07760f641ea8355166d072e093836b0716072c261438b8d6a049c62b85930b0e2cdc62a81a9166e30fc2b5836b14462444612873b21ee21f45ec83bb2ec61bdc38c8ce500d2302a1b4c36b144630fc0dc917e86ab305c0d3887d187d049e26885030b1a0dac26f8127184a288c5518231187e13c4063838b06d212cc62a8c51188a06a40be80fb09b20d5226fc00109be140e2c78b3689bf0dac61f8a23038a031c700970330d6385a26cc3cb18090dae61284d906d63ef226cd5bd15450f5e1eb838e86d70dac62884df09b209042d28c3f2d0e30cc625894912a913661bb84d886d70ddc551817d06d61f8c3bc9519180a61ac0ab8c4b0b1e136226fc3770972136662b918709a306e461f436b954605f42688823105a08cc1ee83e523020eec3918c5709725a1c9378c33187e312c59b81b907f205541b5850918aa1a7c77444d195461fa43bf918118ae5a1c9378c4b0ea62cda257c6c30d39125e0a69000810b04340424403abae540cb5a43d3937e4e2453488aa80af44ecb4e80568287177c7114065821a633c01e801b083201945518c2517de08cc0a184b70482182c6228c1101fa4af440b881f03465f4c9f54143807a043400d8065184a2a8cad58c570e76566c41f8829028656dc7de414395460434c6784192bb231440be85310d761b8a032c10d000200f400d95ab0832191c201849711f612bc61187372b3620ec4068c1d020a53b449b83d3043a01940a144978c8e00f4086801b092d050e0a190cc895f0434c6784b72fa6585438196ba892f106420182332b56125c25b8be50c1602dcbc344978806125c1198bed0cc26254bc3449784664b7488983df2e7220fc1c0872b10522f7449b95d902ea14c45f44403951e2a54330974110d6210c40a84d1096e007455081b90476472a086c10d095e100c24b92ca895f02342b98497811604240054403821204340059440861b2bf45cf81531a69078e0f188c885cb0b946658ab7053207141868ca718f61144843430d861a2adcb388ca6861b332418684032d0e28d2201c299197e2adc1728ccb1266125c2018cb2892f01d440d877b21fe5a9a186c30d19a10b9655b800305ca31ea1d3c21724750b961728cd111a2329c1c3965c85cb234411482e52d0e0da46538a3519660e1c22883dd00ea1f9c17b876926f10b96468822919920b94643837d2ac60c9c65383db07ba268c36386f70fce333c39a88150b060704af784a30cb6498c2318cc324d628d2172d563064e062c3698099199223440a98ca707b60e1c37b89a30e6a333c2c181c12bde4f8c24b8a3511a232fc07682e5074e3a1224bc241243212ba186cab718f6329c1c3830c8897))))) (q (q (q (ReplayFast.packedGroup 6 0xc5d986b50d661ab404692df00c2000cb358ee313160bac1ea87070e26514c9b8814903ea0514c6841d182920742183d4c91d090446251811085fb002c14f42fbb2aa64a454e8387183d059e0b384c28593002cb5a82c908050bbe0398bce850f03a4178420595be45840f241d383a62d9c53a838116c5074e06e8a7b06f229da06ec38706fa2dea029c45908be10fc36d80530daa1874313804f035e0a1c0e982eb099a034c27740d1af861332029c0530db6116422f843f0bd21b5430e8627009e06bc06e80e301aa081402782cb050e0342029c45908be114c21f86db0c4e013c16581af050e3f9c8018e3728ba014c2ef887f09e2057c4d34195832a39ba162d69102aa055c5ba42b98d5a00947474291a2fe35ba13cc00f2265091696295fe847f17a48474019847e179c05d82912526006488f8aaf05de17ac2da850f11920ae4ad88f8d010908fe2da85b3048a46240314097967e13fc0a097d880c7025c92884bb0176018c11f809724a20d8c0888309284a0c7a04bc0bb047e0d8c179806305be0bfca1280bb05222abc2f585e70a1e0b2c23d93f304f20b1404b42798132003c0b484dd21e1025e14880970a5203bc20b423f81760a441c741e380be078a05dc0bb1f79070e90386e08177009c05d413da2223fc205dc625016d018e31280630bce02ea031c5e705e21c7c174850f29c616cc177945905fa0bccc5c841f222a17ac2da8605048a0ddc89a8aaf00c609e411f8f0305f651fc09e85a3097e130c2298f2b0b4e3e34c75856b311d04f688a813d03861bd4c9542fb8bce0bc42f5812b1d520514b3a82f79ffa042a11fc23f2e05018e9cc857300c50bbe30283d50bce1bdc2d996848573253c0a682b9052256acbb642b98572189437086c9223d0ae64a7843f048a18140a682cb0c52139413e8d7b07aa5384153805d303e3ce4221867d2df1075620383708143000c1338a6d0142366c5de9015031235646dc98b10fce1e1c0d38a6d046e07540a98b18835b3e7408f40a184ce36e439c8a6d046e02840b9866101f206b466382ef03d906b66ac826714da36e439c8b19070e259c3ef91ab014205cc8e682a12da206b45de809902a60f5478a41ad84ce29b46dc8739163235641c389670fbe46ac0508173239a0a8498d40a19ab236e405083c90796331c9078bbc81430bdc1338db90e7229b458c8d59070e259c3f388150fbe08dc4f1830702fa0ae422a8deb0cbe23fc24a989b01f624fca83849d084a174c050802d106e1d2471488550ff21cf40d6846e857319b492882f70d920bec06a82ad05721cd4a9291d130420e3400095e918910c1e58c82fb1bda5c0418342f79b722c646ac838705f60bdc6f6831d055a331c1e48310863b0bec17b8ded163236e46ac83872da20c462ad830784ce36e439c8a6d12ce1f9c40a84551bd6125407d893f2a0e174c41b88d485ef2c646bf817b04ce36e439c8a6d1ab20e1c4b387e30f9a0bec9bb93d304b60c1c5de82f700d601cc624862705350c1e18793a085f7099c6dc8a6d05f605cc6ac80f91ba61ce458c83870b890bee1338db9059e331c6ac8b1914da374c1c380751a7a000ca9f42cfa6ca13020dfc073037d0b1e9f881ec855708acb4983dc8527002c7de42758472566c1d3924284cf000c04c94691df1098604c94691e25062606381ec8267069c1c3822d079605ec18889d707c21c8439185450879037e36381890a661cd2045c2352ea90216165899f27464ce2033c3a525710056133937a801700540054013a5024a341ed400b8016019c261400b80260434042845d0116002c23e98510d420a6a045c08b010b004c10c847d00c101a62fb85d680cf01a4205806680d301a432c926f010a09d49848fca80d302140d786b7131601a422e8013010a06bc35b800b13164a44bd2829b0d4201a2042c013010a06bc00597a52b761c4410c40858e2a498c38880150cb218dc38a926f112245141ed9281010a4a4423a90c903d9021632c86370e2a1c4493783db2502389438596410026037c2d781330399004e009808500d2004c04286b507f9021604298f9163d05761458efc810b016c00984c3002b04240424013821a0054205800b0826004c0ae810d252212ec0a684f91819057612085a5021a00540058e35309a392209ac6f72611005609a810d007a0aac00a839f052504d6086803d04c20aac00a829306ca04d44b1815c858b14a4bec810a84c30984319810d007a223409a829300290986001810d04c10a563d48bd4826b0214c7c9689073e1c540008135059e049c4588901091a373209ac2ab007a000443482ab007a0ddc00a8293073e1c54c7c8f8300020c74ad5828b02690576bc09326826b00f41cf83bb0002191c0ae8c19059e58dc0dc8134802b0aacc7c803d06ee191cab497ad024e005414a415d8bc205745f284b72af62fb2155c00304c10a565468bcb2eb22f12149d92d0002557401e8647307a21a4be382772b5609040068f3f1555098601e83770c8e4ee4a20829504c20b9446882932ad25eb45e291ed17950a56a20983d2772048ca6d8001007a0ddc1dd8715049a1c4438597d9052a5eb415584b7250e4eda155d37330050a5612d827721ea11fc928801b1cc21562130d4412772536c1308293937a5a32130c03d2ec20004bd68fcb2e3e5e42111c6f30de2) (q (ReplayFast.packedGroup 6 0x4ccc90c40bb84fa0ddc00e8dc7136e33bc6e18d9d1b9a08cc485866101fa5e1c3f187e70182174c3e68815071a127495e8d711a6e18b42fa937706264db205ac029014e08640318241097212dc36b85a5016a1cd405d850d2e96619a05dd94b1252091205ac2190482169436d92a0814f018c12084b9096e029c05a818523860e3cad8937f04a60eb433c40b5897209042d280a70b5e58a428683d6814f12dc12080a700c648a49629650803f55749f540178ffe4f3c23b96831e0e089c00b801f03cd029eb4382410b4a002c1bb8009097212dc01480a7021607b413380b5017606140a691c30ffe133205dc0bb0732398205dd2a12d7502d65818dcf1b3e242c3f38815258a4c146e840a78482002401480a701fe04ba053c00b00c6002425c84b70052029c30986db322e0534c2e847308f2133400e80b500f261c461a841b187102d600e80b5184d029e12085a50016018c00484b9096e00a40538e490dae1bf405d832700163984068953117c502ee01484b90012018c0058fc9065209a4145801d00f202d66778d9d1b9a198447540a789726144724406380120904014979880bb12e4492403384de583a004c03300ba12e400485c1014e036c07084e3014e12e402e8009048200cc00581850db21b6c2d2991700c650941744063816a583c03192ae814f12e400482410b4a053425b8029014e5db433c962d1e1d029e02e8009030a00cc25c8241029a23dc36d8123096e49bcb4380df02be029c1af8caa814f12e4019805d00121b6c0a6824124de23dc0c28377024612dc06f815f06be181a004c03306ee02f425c8029014e5dac93780091756368c6e68b07045202ec17292c707ba5a1c3f38dd50f0e05542bf81dc81775a1c16584b90052029cbb58009160e49bc5d5815f01b23752004c029097200cc053976b025249bcbd6825b00160ddc25b8009003a2bc45808a7d216e1f7c8d5968724424b4c0af8b03157a02ec19080b0801304a4bd6825b0052029cbb5803306ee12e425b812d02622e8c5c8865f066608ccbc387df0c9e46ac468922100122d6a096c1290052029cbb58033001612e40968f9b2d0e057cbe68155139904b6b4382cb02525eb412d8029014e5dac0198377097212dc0af80d90216373c6cf80fd22a904a601480a72ed600cc005805d0972049c54b8c272006193c00196871652057c61580d982aa28e2053c4b7097202f402e98252f5a04a4071802901b25a1c05340d9824e30645948a97184e1ce40dc80d8825349bc25b84b9304a5eb402e8029179a4ee421c85b1226e5efa019c05d097212dc01480330c8e000c09487ab025a5dac4c98065277104b60938c19165230a432f88ad2f3504a601984b900ba0904c2685a481b3077c5fb403389720364309934500ba12dc0148113025238b47da8033050a60947a94033805212dc25c805d01b2184c0948fb71f86174c71681131f6a00cc3d5807c825304a4bb5988d23cd04a6be98125a3a25aea06cd00101b2017425c84b70052053409281292eda00a425b84b900ba04942e0818523ce60c444e84cb252a1022094c4b9096e00a40898fc31f725d747da85dd090204a400e8dc31b3a249c6e64125b0ba08fc15340d980ba12e425b80292aa202bc31f847926a260c42d999170d8e40a478d91e71f8102ee25b95513229017625c84b70052049484d812d030a01742b1997d304a0d2a02ec029024a0a5c096818500520494b3486050176003402e827a817704b4312812d0c0a02ec0c28029024a59a40918241027a0364974962b0b4904f6302948f2772527c4f581e6825b00a4092829e825338b47da88791f85049625b84b90052086436d80bb053660949f7800b024609041c685a5237250743898e6120364ecc63640bb805202ec10c86db053612dc25c9825017600a410c93ef0db6038c1658123048209e47308a39064205ba05dc029053e12e40948b2f0c0a12dc0c28029213659a40918241025a02ec174813d0b66049209ec60501c2036c64b945905e639e4132967503ea042a05dc60504820b7c96292630e1a46cc3898645017649fa096c123048212e40948b2f0c0a12dc0c280292cd2038406d92a725d207048d9843b192e0eba094c029052d049671088b6817301d413a408d8f2a18bcc3640878f4e4e5a040c1d506dd018607c90dc805300a4094806100160632030c14901721b9202acb9d02a634ca014c125025a000c00080611766091c0a48081010e015417982af00520514046852505ed02360968125048e0004043808100c201541578029028a000c5d9808d029202e49a992290a4608245df4055843e04940968003000204a401e80611766091c0a48087011a514c09e814522ae276cb4b831100aa133477b81b480ab0b2c27896010976126c26693a300a90c462099353077216c491495010a6a0fca09ec21f28a604940968003000204a401e806117660b2c0468149010e02e4188841326a617442da9229208a12ec24d86e527460ddc74f813d0f150c4629283099ffa13340f6421f80c2091c0008081010e04940968f95043e0acc5c741f5848e00a426d8cc0831b0bac03041498d5a049409681490e2200040438081007a3a9c82280b900163d34359818d0d0e648c4dd418d8d661ab40a4803d078e000438180b9001606320a4c12d024a04a400080870102) (ReplayFast.packedGroup 6 0x3f400480031f261ad404c8055019a22bc04580dd021a04043648f150c9e047c32d978e819b03f400186b500aa03342288387242e3b542bc8a82819b03f400480030d6a026402a803d000e00a40668b7711a229d432792fc819b000c40883770d6a026476a857d07760f349848135019a1c743b390553062073c0699647196103f600186b500aa002400e81ed026203f41c38421243e31ba07ec00302621ad40f6805500120564c5a81470dae352c06e89a309ee379c383871307b6047c00980e381a652e206ec4512769033655390f714e9023e04c8f1301170b14515407d80063cea02ac00900fa2bec00180551b82329401e8dad0c9e3bfc004807d194a37046d6864f00062cec01e93e51d4901f603e801d011606dc045807d15522bf43278737007a000c0a78acd155229ec9f283cf0afa033476f88ef2dc5022e03e8aa915fa193c566803d000e0024014808b00063e4c53d90a10afa197c07e8af5096a121cc41408b95522bf4327803d1dfd01f603e808b1a5201f40018b6718d634d411a803d000e0024014864f214215f49f28fe11c7a197c07e92fd088e038c695408b80fa000c5b38c6b1a6a00f4694864f278901f6001803d00fa15ac79d808f0d921ad404c9511025a047c32d8125011608d4b5981310af60372096c71d026a3c5203ec125011e022c11a803d239620fc41d88212356203409683bb026a0f0c1e781db0e32113cc188b970d3e3e740e795110a122e5403e8b59323e421497f412d846a0494047808b1ffe04b435a871301320f9a096c6c925961b8430997550cb660c4a1286f70591049611a81251b7e000c9a78b9f11d215c49674125807a0e7413340dd8d6a000c133810b172e198479b408f8052023c2b986b500060264ca3408f811e022c11a812500060df406e8ae91ad257d42bd883d0f0617340d9408f811600f41ce8fbd00060df406e8ae91ad60f3c881408b85ca1cdc0458c7d2b060a62045c2e5046a1b24afa883f107620f441091ab101a1e0c0458c5d0cc25d54309808f025a0e345e597ad1306096c64c9221096a3272096c6df0d6a0496001824e811f184c62e891f06ee000c1c486df11a21a7c35a86b30d5a054c64f857b0a12257464486f7024a3e2464e930125fe4c0c1369414811700a4045837717fe58ec2b1826312a602aa045c2e50052023c64c812d0cb602ac045963b0c2e2f2a096c08f19320b9411a95f510761f4c39b856330625c9437a86f7262e328c6448337068645f2047c2e5046a57d441d882f0d9200f425a8c9d1936197cbaa8613011e60c48bc86f50dee03fc75d408f923e1cc4333808f0db904961be983118f9044e1c39184821b31e41c38ab48203002421140e3896a271a06cc4a10201022621f84011cc1019671c849f1c6100f600583f101b200f4032845d0bce022400385290a3e2244c1e8939231619d4111930f00265ba206cc065001600a4b34803d021a02ac30f82be80cb00f42f3810d001600a42e098cf115204940328409016d0196086803d319e001c014800b2eba043401e80ab06ca179c4549765319e1704014800b0c8e10247018c08807b04340058009005204bc01e80e3053e1eac032812d1f9d0196097802900160a7c3d5800701b20194730403d800e00a409e803d2f7e036608688ac807b00f40868029022621a406c4113827a04b409782cb011213c400580070052044c0fb40d9827a04b4097810d0016002406c8145024e2a5c61895af0e6e3c4c44c800f11925334616914d04e5051600587aa825b04bc01e810d0016001c0148441040204b209ec02905f904be097829281b3043406c412f8052002c08680072f7e0a8c570412d8016001c014806508810226005802901120a7c0058089005259a40968171001600a4b34861f085e04b493f863706ca043400483f3306250fc14b412d821a002c05595a28113002c01e810d0c8e0024014804f0976041492880892d7e3e4c0968f1304c2093cb988248825b001c17d88ad12aa0d3a094ce4100390496014800b009d0406003867281ff001c3fd40fd8c9e0dfa06fcdcb051a084c12d937b19ed036611e800900524a22068c0ab211102ee0e59270816b42d47b18edc80fb444c8678cea800f001c226810d029a00a408980b5218e39cc85496090bb24be4018824b00f902d6003814d089a00a408985df2dfe38dc80082f51fcd029e00e806382a604c202ec2571665007e36382c2800f001c35a9850800f001c0a693ad2ade00a410c992a800f00a40a6829f02263ef44d484330dca06e49df8ee730a239bc8608f4109e217640ca833f000d002600480292aba090425c84b7003e19e40a6976d00c5007e02e8063003e12e425b80292fa60494730405d803e017437240638972007c0318d9d1e3a3ef2031c0630972007c00484b7005202d405d80d1014e0a74ad2805f1279029e22e80a70dc1034612091e70b4a6134c4640bb803e3ef205ac4b9003e002425b80292b4a04044c980b51d6a2b5c7168fb7029a41d205ac009096e00a425c95a5020255f4031801f016a13340a6805d246e0a7c49b91e6816b44bcc85986105d61b2463f40a78d922b8200fc4b90052029c10c86db0012090425b80b524c64efc05d801f1cc102ee25b84b900c6029c0148219016a02ec0049263277e002c120838d0dae1334238935108f2))) (q (ReplayFast.packedGroup 6 0x59240568f9d01b60ba4ab2929e80f302dc399965b0c120b72031c05d00c61b24a76406380aa039401086b5013200f4003811f0e6a0ba437986f70e0a018cb07907f0dc5018ea2c945303a1017601080292cd2017437182e10c4e02aa02ec05500521cbc8a98021000e1acc35a86c91f4e1b54363829d00ba3ce47308334804300841bb807931b2018a03cc021016e0ddca59803d001212ec57081b3000e00a406c976c80c700f403180030109018e0108377004e018c0108377296602da031c0630e1a0eec010800301320ddc00480d130622b9cca3406380420ddc01e81c28043015401e8007001200a4031802100f2000c04c808f07760f5403e85730d9202ec38b86f5019e492406695111e923c8c5c0848f060d02ee02a83d50776026425a80090ad6509492480cd05ae5444058408f800601e401e808580124ab203cc055007a46fc02a803d075e021401084b500c6023c03c8b911b3a360c6d18d19310615f40694079810a0024031803d00f200740988e4301ba15acbfe889a80f3023c0428063007a038403c80e3219501e6047808500123e4c0108063007a001c01480e101c603f403c859b061a054c41f883b100220bc06f84630176032c30b8219164d03f60048f93007a2bf453d8aeb073a1cdc8e583c5034e2be441e86ef0f06153c24494f481c700247c9803d01c62bf453d8aeb073a1cdc8e583c5034e2be441d87890dde4932071c0091f2600f42cd883b0fa601e41a3815306762e0c8be839d173501e60048f930b3620f43c1883f0ef249140ce817d00f2038c9418b990cea2c9a071cd8b0cea304a070c39d1135037e5c1839d25322e6a05dc4b5020a118c2409001089202ac992408f810a00247c984f1004212d40318055059600f40038d271a522b344a58b671a2e34d42be8737239620fc41d8843100220bc1ce8d311a06589c3778467011e02ec1fb80df10e2185432e885f0e5a5794a4185f9089102ee0318085004234a45b3857d00123e4c69a91cb107620bc01e84b51a4e2b341ce8d0308c6001c01480cb017608642408bf500f2397a06fc3f70d02466205dc03d2195023e1fd864b21290216042803d07761c7c2b5918700c502160318055000e49242b585292dee003c0b4407daaf6093a010c055007a021489782e9010a44bc0318055000e00a404780210ae61b248bc955128f100861dd805507b20f540669249225e00f4127839d004202ec03e40cd8012007406e8130811f021401e856b2a02481c8bc4085801212ec047806300aa00f41d78085003a03341dd83d9026203742b5857b0ae21c5c0f686f51392279206ed1871c8e36bc41c8d8481a71cdcac040cd803a076c38f83ab0e3215ac0f58fd92cc2461c6d4815732e5021601e8055001212ec21f8063000e000c07f84cd230e65c40589511010a0eaa065d063209e120482b408f805209fa03ec46300123e4c02a803d236611dc17694d107763c4c92490ad083a0c340a995f5270e647a031c0cb011e00240018055007a00746d68d4b1bd204c4031890b07963c4c3f394d111921e1c03e871f240e0f546cc81331af2003c0b240cb811e00240018f930052032c25a8ddb1b5a37a432f80c10c262cf2065c0290432023c00480031f2600746d68de9187a037c25d4063803a018c6a5408f8006015401e8007001200a404780cb029e03347de83af171a034c06e84bb160a02ac2538e6081bb00f40048055075e2e340699115000e10fc042c89f09e20154003808481b7061c0c140d3805215cc01e86c9073a001c00480d30a52509462f40d380520864c958573000e034c386852881a7002425d810507e61b2402a803d000e076c75e812b01c2036c55990b92fc50336065814f011e001cc6580cb029e023c02a803d000e00a46fa96831f7a0864c9585290e1a0ba2065cfbd011e000c02a803d000e002401485730d920e741d78b8d0196033438b98312d0602c43ae84cc816300f400380b0819b0e743868529049a534417140cb807a001c38f87191e2a1d74a6885571d79023e02a803d0006002495683d50116026400380fd1dfe36e46ac82671b362ef439c904880fb15ac6a5801d026205640a980cb0b0e379a02ac0d3011e015401e80cd00fa461a066c08f007a033403ec56b00f9033600180d300aa033400e80091bd2242c3f387871a9632f41e4808f007a001c09881530196379c1ce80991dee07b2069c08f00aa00f4004837700063cec2b580d3242e22bcc4b842d13de3774068844a81a70eec09a8718819b023c01e80070012033406e80e301a603f600198a901161654c3980b081a703740668055001220ac6638d5904ce034c08540e3836e0376066808f00aa00f400380090052000c06e80e30a5214942c3881301fa15cc08084cd1d2a4e8cb4183a507b50406014808f0ae6048c09593a312060e8c8ab40fd819a00f400480291e262f0c7e189a70c9e2ad2071c00900aa033400180dd007a001c9f28e9500064f9401e800707b61bdc75a800300123e4c066808f00aa00f401482190ae664ac965839d0cb6184c40980c105ca092c09340cd87be0152047c05500121ad40018f9301fa0334047918712fe15f4133810b11a22dbc069c64f0cc25aba047c0cd01fa000c35a809900aa00f40038009011603740478f15028e1b5c38983db023e2e040719682819b) (q (ReplayFast.packedGroup 6 0x8c07681cb001600cc0179003000b0bcc05e820101da0b2ccb8802304fa039ca2a98e109163bdc00287131f0100164b796e104aa1e5488c9455091618bc1548005014a028c4898e37019645a2073c96f2dc23de47188ef11fbe0954317879522320aa400280a501461a14065c87f0326063c99040a99e5e510a03ec27d01da0b2c0e5800b1fc26384185934129d60a6a019c02306160a6c9768031871a008a017c28f12d5008e000997101da0b2c0e5802f006200cc011976b00161484b7082550f3a1fd433f807d08c253ac5948a3917ee056c9e89898804700bc076803132e200cc01180010402072c0ee80cb015226f480e860f2b561d3cac8867f21221434c6885550526168c18140cb80025efa054c2cb00fb002c2908fdb00fa382477087971df901f6c7084f11d3a38dc65c8f588067002c0188521005e008c2b5997101da0b2c1008049314600cc03e80a9087e4b4c2858ef903421e548028f5920063dfc80083ef1ff102a61dd8377089a309c0b28b2904560a4460c407dab56113400d403380460abc00580310a4200bc000997101da0b2c0ee803321aa16c477c803b03421e743ab8e3700fa09dcac8953504c6168c132407daed63a74065403380620004bb582af0152008c02498a3040a00bc2b5997101da0b2c10081dd06ee163401980e304864084c9292512ef6039c68f4031829a0004018976d005e65c403e40cb9eda01fa018c02f01da0b2ccb88023006201f636d867e80633be436d900500163f6c21f95c7080219ca017c023000265c40768201039607740178031055e05b40658e09235201f40ae416d936222d403ec07d02d9032e05482cb10ce1e543e380cb00fa5dbc0b6c5eb00924a4c46c9535125e1cc425740cbaf5a0b341a6835b052900c60ee80ed059665c40008023005e38dc005828b01960d44c0d8673087e1004bb6402f8db65bfa011c00132e203b4165820103ba00bc011820500621ad4a724031801600c4070828b092d03867198e3c8063002c7d780311c7238f4704902100760382018c00b1f5e0a2c0188281019605b477f80e11df505b67d781ad01c23e044808f5b1fe605b480541ada0223e147cd8ff51ebe05b618291c881c309643cc885f22be5f247be40238416002c07099772d16184c36d88d90a52032c01181ec81c33ffc105800b20065bfcbb7912d0db60834c0940cb8196649446c93a2805f65c407682cb0402002c7ff816d20063be47bf862f00761352011c92100ca008c8088fe120123bfc0b689d31f360d1470d4023afb200bc0118efb225a3bc2017cfe30916402a011c0e11fba3eac01796c7068a008a070c16d09163d5ccbb8fa330260d3407040d581aa06b20b3c0d50571001e00381668567001c45d4287800e0a1a03dc00700f50abe003986e8547001c4e540a1800e028214ec007059d0a6600383d28527001c241428d800e1302142c007117d03a600380e883d3001c0f4427f81aa0dca0e7c0d5039d09e600384f484eb001c2554273800e4892137c0d5169d03be00380ee84db001c1f44269800e1bea132c0072ae9098e003904c84c30354aa14253800e428a126c0071a5d092e06a8eb0848f03547824245800e3502121c0071ae50906003980a847f0354823423d800e28f211ac0072479089e003955e844703544f2421f800e26ca10cc0d50861084e06a9068840b001cc214201800e60720fbc0d51fdd07d606a8fd883e703547d041eb81aa5ef20f3c0072e110776003943483b703549e641d581aa3e220e8c0072291072e003947e8387035474741c181aa27aa076c00701d906d60038242833b001c4ff4195800e29220c6c007147d061e0038a40830b001c5214183800e29320bcc00713ed0246003809082ef001c50b4171800e28920b7c007145105a60038a5482cb001c50c415f800e29aa0acc007141d05260038a52828f001c52d4145800e295a0a1c00714c104f60038a46826b001c527412f800e2882096c007148904ae0038a068253001c5004125800e2942091c0071411043600389f28217001c4fd4105800e297a080c00714b103fe0038a2c81fb001c52540e5800e2972071c007097d035600380d481c31a0c44187a881bf081481c40dd825207b206dc007286d0366c20883281a7001c25e40bbaeae02ea068ce7b1dfa3bfc77a95ad2221033e0039388819b1fc442f9482819722d48108349235102ee1d88ef8816f02641d88f148163001c26140abaa220772047cd0d15ee35a41be8d2c8117001c0f94085816e4744c18407d8a16509a031c0c72675017611683c107c501563888cf2807b178c0a14033a0da300a014d2c305d60acca3e402182ee05e43a34009a0c23962003c05d0042015435986ad0066008400186b5013200f43898063007a008402e86d7023e1c4c1dd80030d6a026436d8377000e0024014839b1cc2118410589aa807b017401086d700aa00f4003802903b601f49a89073010a1c7437a86f729923aba042c7052ff211143b9407d8042000c35a809900ba051c1bb800900fa15ac04280b11e2a1654c2c8e42810b022c8c3951080fb008400186b50132018e01e8007041624840f640339f4e0f1c0128033071d0176004805501ca3e4c01086b500c61ccc32d805d04c2093c49180c080bb008435686b300c60094399805d00aa00f401480b700f2) (ReplayFast.packedGroup 6 0x196c001808101e604247c980a1242e0934a45821100c21cdca4e918324ae46946d892b32a0e174c972862d1c522174329410981e6020435a86ad0d660094133817303aa04240a38db1045603e4092811b25361d840d381a9101a36246db92b30b060482092c6b50212051c0c480f2821303cc04086b50d5a1acc012826702e60754001822d24fa1f9c3ef8787235604240af92ff0542026411a8f1503b2486c05681a3301a0512084c0f301021ad4133927d0fce06248cb40f381021ad435686b304ce07540018159172e2ee412082370e720f8cc4d87e7102a4acc24481ec81031ad435686b304ce075402e8003010205645cb8bb903da23fc1c38a8281871e442cf408187761ad435686b3004a099c0b981d500b2017400183cb079e65ac4d081471b62030c04080a08187051c97781ed01e636da02ec01b0d6a1ab4359800316de0654696805d07760f341e08c731a3a03bc0ea80591a9e099c38e856b01864bbc0f68d5701e7250403140efb0621cd4b6a82b503e5030e6ac8959032a00940b9826701031e448c1405d8d6a34b40018b6f00ba356476a81ec80bb1ad40018b6f03da34b4133927d0fce1da456a8195018e5a9c1398075096634ea00dc6b500061bdc37a801b16de065468e8d2d04ce1ce402e87e70f0e42741e081a7058d006e04087d30fbe1bdc38386b5000609a400d826701e649ea040c6b303821bcc37a86f70e0e1c14373872f0d6a000c09281090132006c0798f150282030c796830f0662057407786db010103be04c8f15046a3ecc2d2821d071a401c13082bd1ca6183c03980ef04ba56720aed67d15c9049637b87070d6a000c092801b8132006a092c0030d6a1acc0e086f50dee1c1c373872f01e6139c04c8f1502823cb406181252c0e2b920a0caef02a62e2a092c30f06620dbc040826b04e238ea084cdb9177a02640f88b1881e70ef41e58b8a818710f49c28bba80bf000c93b83df0186042402f813081870ef41e5838714f1017e96e883b23560f7c93b800300be042405b80f316e2074c0e78b532d56030c8e64109800649dc02f8b7101e6042405b41158af603cc93b873b014a031c72141098af61cec0be81551236029408a81c923ed03ce09592230319017e1ef837724ee000c11d86c700be1cd432d96ab2eaa184cbe9405fa5ba210487f83df06ee49dc001859703ea346402f812b036a29d40e9920d229a062c079869880bf1cec911818d00be2b2a05bca7524462b2a02ecb6f00ba3472022c045016d018e115806280cf019c76940ff80160bb2073c00b05e100662f4801881b3000ccb840cf925a0412065c5c908d102de02484d2816708a42d540a9a3d20402051c173257a36c202fc1550171016e85f839280b3001c02d80a30016015415386e10d8a5d9402c8057052e179c0f986370d864cd436494e109966604b4a805f0962034a051c0a900ab01ec02a80030166232406780a281671c4402a870f0bda38940458b4080ab19542f6800b00aa092a03dc05b000d01062db93d4800f010400380b100160c02020c07b0082001c35885ed0016000c388870f307a4cd4076839f05ce2ffc28a8fbf01b23332020c07b001602a4020804e8153002c37240a5910e026e10a8598800f02c403d80070212000c04d84f33202082c0a080a3008605aa051c00b08ba2a9204dc00300f6022c1368e9e811b08f4159838706fa049203ec3791f7901ee0d780b080771b1c0ed40338d8e5fcc0fa82210e2e159c1614031ab461b8c9fb82b103e500be0dc8c1a8047007417780fe802b0054002926f0b1a072c0768583075e445438c98ef2a3a1bcc8c7800501b64b4c0e590d31ffa07b40118f0315aa065403a8792804702dc5d28d3b078a365200ad26f01b60054382926f03ba5ffca1586db1cc249bccb8858d076203b416586db1471005600a86f70db60014005800300f607740e580ed082a5cac011829b0152247414d972b2ee25aa487791408047002c00a8005000603b47e9972b0dee008c1c7800b005e4bbcb8598e8805f578c0584023802a1bdcc954015800a002c045801531720ba497996c1267d006ea88996b1e29005600d808b071e1b5c35986ad02ce3b8c2dd8015044a0864069401b8006072c0c586db298e5b640e740058006072c10080ed059665c4011802f01b600141579539226e026c14d85b5294600c4bb5801b1ec900c6a9c829b04b64fbc77c827d017a0ddc9d1803b0036335c69387250309001601780db004609f4cb880ed0596002c04680a3014a01f451c80051fc2403471e8feb1fee63846f2815516d10016018808d005e036c01180a30066001414d81dd04f65aa4306811e80fb00bc01180a301b6023414d99710396077403e8005015100ce01180a300650296017802301b6023414d820100621fda051c08d005e036cbdf408db2e203b401780db00460b2c0ee800b0db60234bb6827d213e5b8412a879d0fea3bdc1a28fdb0ce61012046c0230db600cecb884ea805f008c13e9971005e00cc36d80b280670534017c03303ba072c10080ed32e2008c10282af013600bc185829b01523be407682cb055e026c13e844d007738dc01d84d71f5209447f3402f84fa0b2c00582f3005e028c0528e091dca3bf4046915c814b148401d82550f2a4464aa08f7e81473e1477f8ff50a4200ec4394033887e)))) (q (q (ReplayFast.packedGroup 6 0x37fc9a98ec680630e740f6402580361c5c0fb8a04803f006c012800b083e007c6bd86dc804b007c00d8059038d007e00d80590e324eb40fb801f131a02c200fc01b00b21c6437b84cb275a07dc1bb80030132000c9278ef704ce240c5b781951a5a2ff468e8d3b00ee1ce41e082ab251e5ec200dc6b50d66006c019803100aa009438e82470dea07dc301801f207a13cc1bd97ef040d009601886db0daa00fc35686b30d6a000c0568707023e54ec01280612cb65ca402e894d00bd018601886270d6600cc00d86b50006103c04c820a80bf0af403c8f1280631acc018870700aa0174019801b0d6a082c86a8206806300fc02a80330d661ad438e805f0062018413e829f05361b5c99f91f121aa03540788f9e80c300fc02e86b500065bfc15e8ef8806300cc01f80550e3a1acc0e7827f053e00c4552405f8d6a000c04c80330416006a01fc03300361ad40018099306a082a019c0330e263f2a019c0030d6a026401f80330036055c77c4033807e000c019810d0796042a019c03f0d5a1acc01981d50036017c2c1801d00c20f2c0ad808080c31ab4359802503aa1c4c2b5801b000629cc5408a872c364c142328a79101e058c0de88310542482c8f181a30a96131c8a08a8480bf1ab43598033004a075432d856b0006017c5448a8b14e62a0411c859b0e6e0184880988b01f254cc972802d21b2174cb9c405f807e0f2c57e822b007e0f141e783cb0d5a1acc01980250e2615ac03e403f8d5a1acc019802503aa196c2b5801b000600fc53a817915ba2ae4569822b01f2017c56d8737293a018488093112e7254cc2e994d280bf05e42c1801d15b2018c9299304807f1ab43598033004a0754389856b000600fc0958b7716a62db4118805f16ea160c0988b732c3611945b283bf02c6094c03a82a116d2095c905405f800604ac46987050e26006c065805f16cd00fe00186b501321ab4359803303aa006c0aa803f01c604f42c1812d2f663ccc07e403f8452006c0aa86ad0d6600cc01281d50ad601a42c1809501f200fc6a88d430352031c3c281d6807f1acc356803303aa009400d81550b06025405180f904521ccc38287130ad61a7c0528d49016e4a2c08d920d0142031469b962f04ae00fc1bb8e8b010902de0d4822902aa1d943b088291042203441787490a0e541c2548175098a10642a08d46814b0c6c03187610ec646ac3c191cd03ae0a840d181a7076e3482051cd551a9a0c6c6b0406984521ab43598033004a15ac0348d6319c6166c07c884121fe34d4122811d23f21cec0e48191227d01a635986ad0066075400d80030d6a009432d87130d3e01a413e822902aa15ac0518737294a495c25680a50b3a02e406280c7137216a481b40a3845205542b58d5319c233ec3ba8d33171a028c3b087df103a2194aa2811d241a5d142849741039200e40c880cd26e9028e8d5880d104a20bc8e69507054210648a786972416357c9e084a91ab901a635986ad00360554012865b0ad61a7c0348c03065634ca034c22902aa166c39b94a5095a20ec052859d017201c403991ab018e2f6c034874a814330045fd831b17f1025666f8cdb06363362042cd111a120c6c685403f8b0600cc39987130d5a1acc35a80031a8e390c63795ff037a07ac6fd803e81032bd4085801d06362be203ecafb02162aec45e8aeb0e6e030a019c6b50e0a1cd4363871300fa1acc0f998310d5a482c32198572fb603bc02e8033267e1c3c00d80030102074c2c28085079a07fa042cd312a225c3a040c0ed05b206c203ec05d00661c1439a86bb22724cfcc18870f0036000ca10807d171a3ef40e9808d2d561cdc9ea883b01023d147a18f0b022a19c468b8395109d02060aa80b72a2501f638287350d8e00cc001805d267e60c4387871300361ad42c197db00fa4c2499f8081050e61f2040d139267e0784042407d9c86160c2b5806b2d563ef40e9808d2d4e1d8487f882f0fca5b4cc588cd480bb1ad40db40338d661c1499f98310e26000c0198451077a0f2c077807d16f100ce38287350d8a4cfcc1887130d5a1acc35a800300660ed404c824f2a220cb478540338d661c1439a81f30d8e4cfcc18871300361ab435a80032612482c15086430576615c01983cf03a6093a019c8d118ba05bc13c8c7d1942328c07c818103521e3404a883126dd006e35a801b00664cfcc18805d1a1a3ef202ec01b00664cfcc1886b50006023c12740338d6a1ab4359800303aa0094040856b014201740a38b971b622bdc0798761101a028c20c80331b3e0d5c2708db480671ad435686b304ce01740a381d51b6200940018b97010215ac0798761101a4acc23180a30832016400d803303da57e42bb8db681e7051c03181ec80bb1ad400180810ad6028413486b30d5a075402c801b0e3a02b41dd802504ce05cc399805d0e720f8c3ef91ab01e605640af819d24424bfc12d82a10b4a086c10e980d06ea0514099814881e71ad4040856b0d661ab402c801b0e3a0eec133802502e603e4079843703d903ce35986ad03aa016400d80810ad61c741dd86b504ce000c5dc8241313612440f640a180b2006c040856b0e3a1ad405087d50d6a1ab4359826701421cdc040856b03aa016400181472e0a36c4a4592b32a0e118c20c97530066544457b80b91b3d020635a86ad0d660094133817303aa) (q (ReplayFast.packedGroup 6 0x3dcc1008e9080d7000c165806b0132006c009406b80d63c4c036832f067a3bac0568f1480db2b7c035c00b059601b403598a680db000c022804680d34944146406184b6225a026c23307ca1f8c3bc89948093128c0249682808b03640018045013101262c180e2808b002c28e851b008a1ba428e8116808b002c9e1402b80c200ac0248497009a12247f89005139e176c7f28ff91fce1a0402282db00d101164e78e37008a116ca5780b10b66168ca8291e5012101a62fa85d3182a2184a2f8794809b01240a680691d3d00ae024814d00d23a7c02498a3005617c428b840f321e053403484970ba6191c244844d27865bfc71b804d1fe23f9ca3b8649139e0fac2fa95db0f2a21247fc80bf099d01a6a15806c80930534800806900da17c46428fe700d201b4024963908b6191c03782cb154a089c00296b480df191c034806d009258e422d98a10a2201bc07080bd1ffe576c6f288611b0e121411888e5267501be0578285040a0b04165849b1b0e38da034c0691d3d01b63728005000603a2035c2cb011501a62488ffe80cf0bc40018903008f0264009d0e100d2000c076801f002613c405880390ad6146402382833275011e058843f000e400c0238969099a5a0c03396c3070a01ba023c007200601ac02381fa80d70ddc1dd98c080d3000c2c680591e75004e2c386f500265c54003871e80270164034801300d6109c1c884f105121eb2035c5870a264f8c21340138b0e004c81c800b0e3d004e37a85870026381cb91406995be002c4c0406180b2400a02ec0031719011e02395d70596658c21340478006011c165828927925ad202dc01b315d01561dd801e809b38dc4308fe68073006c0304035803655ba000c00124de00d46ce800100aa07b403d858d00b900d600481008003000402d8ce91b5a36bc39b8101016208e42d08841108e43fc3138069042a0474035963b020200746d680b11b5e1cdc11c85a1108243fc000884700d2085408e806d048a027401680351b5220fc3e6882904fa016c4cb8d67256a1ff420c81370e8e1e9c12f93d306ee040c03840359b5a04046d787370472168441f8779006a07b4000801d00b633a46d680e3093640ac6b3887b009900d605880010c4e37c2000c0771b5a040400e8daf087e02a411c8007132e57d4020883f1082085c07b80f50ef243fc0cf819902320ddc0818001006a39cc0278e5900720b2c2ee87ed056e054439e4077820200246ce406981c602c402d8ce9093640ac21f827d00d236a40808dad047236bcafa883f10521f4402d8d67256a241c0d993d280e3189c98c40698efe007402d8ce91b5a36bc39b8101047201a4363821701f63694038963d1ace02c4c29842b0c4e592c110821d12ea06cc7de9593033601ac0a7803708c2054c4e78131040600144c34071803a36b46d7873701524b548b8818b30a602c2034c76b0202207c9458d672c7a306a02dcdaf020236b44cb801d0cc203e411c95f500821724889988b00b620ec423806d00e246ac8e6874b0c5e027c0348065835601942354069903e1d247b780210f4d019607c81a7034a0be2031c62f013e00b403f87410ea21d5488c884905a60c5416a406180f6007c38b81f7327d017e00d86e480ab04c401b815b09e2239a01bc055009a126c02c801b136a00da02ec22313a10136695804d096601560a5801f077634d46998737030e34a42be80c7013621f2026c1870012349a01bc1871a6234d46948d2b119a203441d94ff1a66205c3b5926f00c62d9a004c009087e02c2004c00304d200cc0058009003626d401b92292aee163410e92070e2e3cec36e86f10de600fe109838f00aa05340e64037887e000c00f801b013200dc9a9924f0822007400286dd001a00446b28e4527264e8ca494037887e000c04c800b003626d41bb80372fb23ff400a85a304ea00743638742806f000c00f83bb15062bdc00e82910afe15dc58b4033887e006c02c84cb0e2e00fc00d86e10d861b24372805909961c5ca7082a7087e000c04c82690ad6002400f83bb003a493c0198a8315ee023c148403380363ff47c693fd22da06ecaf780b0801310fc001801f003601d40198059009a00dc26586e50e2e015c004803f8b1a02c2004c099249e3b2c0048188806f10fc02c8075003600dc058803f0b4a481ca808717043a1b7437886f3029a015c1098065071e015404b90f103d9015600f83d5047e0064402403f803e10fc0018075006602c41bb83bb0b1a026477c95110556458a01bc43f016200cc21f8003003e013402c801b1e7600dc062856b06ee01d40f383bb0b1a04648cb87630fce1e0c1ee80aa806f01d402c843f0162034c2c6849b0132035c70a805703a24d4cafe944901a100ce02c8075087e000c0f3801f0776006c09880b1009a00dc79d80c90b1a046401990ff0fca00fa026c00501b665c44d34037887e02c4001813100b2006c01b809905461634903846d029a1b7201bc01f07aa0b2c02c801b087e02c44da80d3000604c402a805d0dba1b949d6956f240e323c2c6916d006e4d4c02680ba806f10fc344805f081a00dc10798b31cd9017e04484cc80bb006c4da813103ce007c1dd814d00ae1334b008009109a118c01f8b8b28f62eea02ac01f003616bc363814d00ae13340328111284900fe133927b172d00ce21f84f107f2) (ReplayFast.packedGroup 6 0x19a010c00d12060042006c00d08b60082012ce51201d00360098f5d004210fc0068043004e011401298e109e2561c6834025804a003401380452d860042013c02500223ef41978fa8804b008421f80131eba0034021899126950036010843f00263d747ed98e1001a5152010c0210532135c0084021815a0a6400ed0e10021003677c84fb00f619cca37850100da3fe2003d7ad000300740068007002200040018387004204c461e8c3b316a00c2010c001070e049c39c81b90042077c08980c7025d008600091871669007602a8001001a2a8490b81b90039006e0fc889c802b015c008855f002a006c06f4015886a003c31380130c3a01ec21f814d05e22e2400a81ef03fa63b42d280e3069e01bc1fa97c71299005603d82eb027602641d981e4801300f412a4001801a007c0018f930776002400380130002050c0b781232bea0f5441e801102d21e0c4ae8147073a03944748014800300340018f9300120084013802b000215bc012402b804e150c006801f00063e4c1dd80090042004c10a82170002226c0154027801a000c7c98009000e0084013802d1b7e2be40398040805b006c37a80010e2e15ac012c59b108243fc08e80250235009e00680031f26002400380210026085c10a801f0776006c01386f500021c5c2b5802b8b3620fc41e87790f064fc44688a7b037e154a013cdbf15f21cdc03992d507120042012c073062d00260068105004a00246d040258022009400698971f7900960068afb06ee003408280251b6603ec013821f1b820084039815325160e3c9a1876508321de49bf819702fa36f2012c00d312e04140108afb00e63ef41c780270022004c652801f07aa363cb8080391b7a033c0be8024804f00340098ca501262e72012c77701650086010800d184500860108003164d00860128021038a0582012c0210776165c003802700560ba2010c003004e00942cb800705d20084015c027059623f40bb8127055a2f7c017817e804f004c5e5402587aa000c010cc13024e05dc39b8b27034e21f40004017816a432a00ac00d02520074001810d0216015476a4011801a005400b81950022001c001812b003e0e741dd80fd131200da00bc021006e005c0088007003e024c1ce83bb0ac24802010c037002e0054008801f01260eec5b79201002a0044003857d0ae200c46ab4017806e004407580170ad600840038076802f004c0b8801700210086008801317fe0f7a00ac0030042004401b8015002e04aa010c0110af213a400ac011045e00542bd91cb108e1fa40109181006d00861bb80110af600dc00f801b07761b8490086c90119005e02a9200802b00dc008873b026a08e42d088470fd21cec09a80552fbd004600880b1006e060c11b8d630e7201541f187e71a9600541bb8007003e0f645ba917f0ad6009200ac01318f2005c6b18183006e1ce44a2801519c200844498215042e03ec6a9937b24a24d94815825b0542348c689805d06b100860c18d4b018e000c5ba4015804e060c6b18037128a1f9442987df0fa646ac3f38769046e004c63c801704fa005421f8fbd12c2198407c87eb273a0c643a59545005a0a8404f862f0ba617dc02880bd01fe00ac03180330e9205ec010808680671d2c028809f005a0192015c183018e0f645ba4027800e400a00bc1831ac6300c01b873915b601cc0264015806e34fc6b180171806185c0c180150e7208dc4b9876d00c2338200bc011002a3ef46b18183006e1ce44a28d3d127e4f7405e8d53042a085c07c8ce1053a4dec034902b1a46096c07382a11a260eec1ac4015830634fc03a8ada8023004c63c400d80b6168c2b4801b001a0054370400d802a004402d800d029a160c01f872f0e6644e47fe82a722d90056006814d00221b6c77b4011802a003402d8059002200fc0f6814d003e1b6400294250092020a00ac011007e3c4c047801b004d00460088017002a00fc7de86e10d92023a00ac00d00a6005200bc00d029a006c77b4011801a1b6c1bb801508a612cc937803f046a51a402d806b029a184c2c185a304d2544406088ff0cb6198412480111ffa353c58a8153177100468b6989331de041c008803a802b00fc93783b1046a016c02c8017002a00ca00bc03f24de016c035800d00ae053402c84cd08025db41d8400d80b6160c01f926f002e3be41d8802b2776103c206841130a216d4006801109da08247a8402b807e005c9378ef90762016c035805900be005406985830b46132402484a53126016c2c1803f24de006c2008df51ffa60a4a3c826c802f017c1bb805b24de006c36e801f0b5e1b241dd801700d604c41b6801d1aee420c0004017805600fc02d8583006a006c2d7916d003e00142d184b3002e0164184405b803e016402d803f1f9249bc00298ed01ba3be202dc05b029a006c502405b80b63ef401f801b054e09bc03882fa80ef006c137405b9f9200fe00d858d00b249bc79d80590b1a1c5c37886f32a02481c4c085a5043a1b8401f805a80e31c5c81e89f880df003c336810f26f6449c86b8f5480db15440579431070650f432194572aad01ae2c680dc8027004c00182cb03d2000c16580ed1d3d004e02c806b00060b2c036801328d2400c32780a680db01ac036833f00060b2c1a18fb3001603b4aeb406d80d6053c00180ad0e223fdc16d82d1066e))) (q (ReplayFast.packedGroup 4 0x1e87086db000600340078bd505161262002c011000a3ef41978006800b00140228009002100160088005001f000c9d186db2ba1002e00180248013000cb914005800a00440018009008a573a004c027000b00140048045001e184c005801104fa000c006900307da5b0cbdf88e2801f00140048045001a004400383391c7e00240098011000e0ce497c8045001609f485585db002d0026008800309ad001e7d480038012000c0a6800f000e0082007c003029a1b940048003029a001e003838e8013007c001814d001a0a7c00780ad000a0022007c003029a003414f829b06b6012c09f835d2696241400d400980060534006829f00220a6c1ad800b04fa004c86880090f2a44640148427001e0e4400e402980060534006829f05360d6c005802905d661e415894dd0b6a270a00ed0031dae3b949528e7a801f0e841d44003803e000c015800f003900ae09d801c803743cc2de938104f60d9c0f1400f801e439c0238010801f0034015800f06b65dbc000400f80560074006804f02760074006804f001e4d2c02c81fd003600841b0402b800600746c98098800f0d6c0034021801a00044d48e03002b17a400a8628803b02b400e400d801a0044010802b008a3ef419e8fca80570034013c0111f960d0c77c4021801a0044010805901b2) (q (ReplayFast.packedGroup 2 0xc00680170026400c0048011000e011406c800b07da0a940a696c3091e008a005c00f002d002600b8003001a004400380452b9e0a94004828b001644d430280d9000a1b6400c81e304ed006630282eb05fe00640e14017800a000200ac6050029003e0228003001a2f544d8833900210026001800d0271) (ReplayFast.packedGroup 0 0x1640028001001200440038005000600344a6801503c9002602f8007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40043 : (runProg 6 (evenMask 217) (s40043,get4 s40043 0) p40043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h76 h82 h88 h90 h96 h102 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s40043 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u1 Z4 1)⟩,⟨Z718,(R Z4747 u76 76),Z718,Z718⟩,⟨Z1735,(R Z5230 u90 90),Z1735,Z1735⟩,⟨(R u113 Z2622 113),Z6727,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z173,Z3875,(R (R Z7736 u44 44) u108 108),Z173⟩,⟨(R u18 Z973 18),(R Z4913 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1930,(R Z5343 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2920 49),Z6893,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4214,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1171,(R Z5013 u76 76),Z1171,Z1171⟩,⟨Z2154,(R Z5491 u120 120),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5120,Z1400,Z1400⟩,⟨Z2375,(R Z5635 u120 120),Z2375,Z2375⟩,⟨Z3451,(R (R Z7407 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z7589,(R u65 Z29 65)⟩,⟨(R u79 Z747 79),Z4780,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1773,(R Z5263 u96 96),Z1773,Z1773⟩,⟨Z2683,(R (R Z6774 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z201 1),(R Z4014 u102 102),Z7772,(R u1 Z201 1)⟩,⟨Z1023,(R Z4933 u76 76),Z1023,Z1023⟩,⟨(R u104 Z2004 104),(R Z5367 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2986 u60 60) u62 62),(R (R Z6955 u24 24) u88 88),(R (R Z2986 u60 60) u62 62),(R (R Z2986 u60 60) u62 62)⟩⟩,⟨⟨Z380,(R Z4272 u96 96),Z380,Z380⟩,⟨Z1280,Z5058,Z1280,Z1280⟩,⟨(R Z2184 u108 108),(R Z5527 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4527 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1478,(R Z5148 u102 102),Z1478,Z1478⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),(R Z5713 u96 96),(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,⟨Z3498,(R (R Z7490 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,Z7642,(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R (R Z4815 u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,Z5285,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6812,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z256,(R Z4082 u76 76),(R (R Z7843 u44 44) u108 108),Z256⟩,⟨Z1070,(R Z4958 u76 76),Z1070,Z1070⟩,⟨(R (R u104 Z2081 104) u120 120),Z5390,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u63 Z3037 63),Z6990,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4344,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1303 18),(R Z5077 u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2241 u111 111),(R (R Z5548 u90 90) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3319,(R (R Z7163 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),(R Z4594 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,(R (R Z7509 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,Z7683,(R u65 Z127 65)⟩,⟨(R Z941 u17 17),(R (R Z4856 u96 96) u120 120),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1868 u108 108),(R Z5318 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z6851 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z285,(R Z4155 u102 102),Z285,Z285⟩,⟨Z1111,(R Z4981 u76 76),Z1111,Z1111⟩,⟨Z2119,(R Z5427 u90 90),Z2119,Z2119⟩,⟨(R (R u124 (R Z3120 u108 108) 124) u128 128),(R (R Z7054 u24 24) u88 88),(R (R u124 (R Z3120 u108 108) 124) u128 128),(R (R u124 (R Z3120 u108 108) 124) u128 128)⟩⟩,⟨⟨Z484,(R Z4407 u90 90),Z484,Z484⟩,⟨Z1375,Z5097,Z1375,Z1375⟩,⟨(R Z2342 u111 111),(R (R Z5578 u90 90) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3392,(R (R Z7319 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z702,Z4658,Z702,Z702⟩,⟨(R Z1629 u31 31),Z5212,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2549 49),(R Z5798 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,(R (R Z7529 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R (R Z7562 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z722,(R Z4757 u96 96),Z722,Z722⟩,⟨Z1753,Z5237,Z1753,Z1753⟩,⟨(R u113 Z2633 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z180,(R Z3974 u76 76),Z7746,Z180⟩,⟨(R u18 Z985 18),(R Z4917 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1934,(R Z5352 u96 96),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4226,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5021 u76 76) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2162 u44 44),(R (R Z5512 u90 90) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3211 126),Z7099,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,Z5130,Z1408,Z1408⟩,⟨Z2381,(R Z5656 u96 96),Z2381,Z2381⟩,⟨Z3458,Z7412,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7601,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R Z4788 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,Z5269,Z1789,Z1789⟩,⟨(R Z2696 u120 120),Z6792,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,(R (R Z7789 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R Z1046 u17 17),(R (R Z4941 u76 76) u96 96),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2010 104),(R Z5373 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2990 u62 62),Z6960,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u104 Z392 104),Z4286,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1286 u90 90),Z5063,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2188 u108 108),(R (R (R Z5533 u90 90) u96 96) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3238 63),Z7137,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4534 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,Z5153,Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R (R Z5719 u96 96) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3506,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7648,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4819 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5294,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2756,Z6820,Z2756,Z2756⟩⟩,⟨⟨Z263,(R (R Z4110 u76 76) u120 120),(R (R Z7847 u44 44) u108 108),Z263⟩,⟨Z1075,(R (R Z4966 u76 76) u90 90),Z1075,Z1075⟩,⟨Z2089,(R Z5400 u120 120),Z2089,Z2089⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6997,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4378 u90 90) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1308 18),Z5081,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2304,(R (R Z5554 u90 90) u102 102),Z2304,Z2304⟩,⟨Z3327,Z7168,Z3327,Z3327⟩⟩,⟨⟨Z679,(R Z4602 u102 102),Z679,Z679⟩,⟨Z1511,Z5196,Z1511,Z1511⟩,⟨(R u113 Z2537 113),(R Z5756 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3564,(R (R Z7513 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7693,Z139⟩,⟨Z951,(R (R Z4873 u102 102) u120 120),Z951,Z951⟩,⟨Z1885,(R Z5328 u90 90),Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6862,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4164,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4988 u76 76) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2131,(R (R Z5455 u96 96) u102 102),Z2131,Z2131⟩,⟨(R u63 Z3136 63),Z7080,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4426 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z5105 u90 90),Z1382,Z1382⟩,⟨(R Z2347 u111 111),(R Z5601 u96 96),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3397,Z7352,Z3397,Z3397⟩⟩,⟨⟨Z706,(R Z4682 u120 120),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3619,(R (R Z7535 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7566 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z728 15),Z4768,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),(R Z5244 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,Z6738,Z2645,Z2645⟩⟩,⟨⟨(R Z189 u76 76),Z3986,(R (R Z7759 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1005,(R (R Z4923 u76 76) u90 90),Z1005,Z1005⟩,⟨Z1944,Z5356,Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R Z4242 u120 120),Z349,Z349⟩,⟨Z1236,(R (R Z5025 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2170,(R Z5516 u90 90),Z2170,Z2170⟩,⟨(R u126 Z3221 126),Z7106,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z573,(R Z4514 u96 96),Z573,Z573⟩,⟨Z1447,(R Z5138 u96 96),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R (R Z5660 u96 96) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3465,Z7438,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3735,Z7611,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z763 15),Z4794,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,Z5273,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4056 u76 76),(R (R Z7808 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1053,(R Z4945 u76 76),Z1053,Z1053⟩,⟨(R Z2029 u111 111),Z5378,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u126 Z2997 126),Z6972,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z406,Z4298,Z406,Z406⟩,⟨Z1291,Z5067,Z1291,Z1291⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5537 u90 90) u96 96),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4542 u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u95 95),(R Z5159 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),(R Z5725 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,(R (R Z7500 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7657,(R u1 Z91 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z4827 u96 96),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1848,(R Z5300 u120 120),Z1848,Z1848⟩,⟨Z2776,Z6829,Z2776,Z2776⟩⟩,⟨⟨Z270,(R Z4134 u90 90),Z270,Z270⟩,⟨(R u18 Z1083 18),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2102,(R Z5412 u120 120),Z2102,Z2102⟩,⟨(R u127 Z3062 127),Z7012,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z460,(R (R Z4386 u90 90) u102 102),Z460,Z460⟩,⟨Z1355,(R Z5085 u120 120),Z1355,Z1355⟩,⟨Z2326,(R Z5561 u90 90),Z2326,Z2326⟩,⟨Z3351,(R (R Z7307 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z690,(R (R Z4610 u102 102) u120 120),Z690,Z690⟩,⟨(R Z1525 u62 62),Z5201,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨Z2541,Z5769,Z2541,Z2541⟩,⟨Z3579,(R (R Z7520 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3845,Z7708,Z152⟩,⟨Z963,(R Z4905 u76 76),Z963,Z963⟩,⟨Z1911,(R Z5332 u90 90),Z1911,Z1911⟩,⟨Z2860,(R (R Z6875 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z299 u102 102),Z4190,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5002 u76 76) u96 96),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2136,Z5466,Z2136,Z2136⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7085 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4438,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1390 u95 95),(R Z5109 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2352,(R Z5608 u102 102),Z2352,Z2352⟩,⟨Z3418,(R (R Z7391 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z710,(R Z4710 u120 120),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5222 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z5843,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3635,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7578,(R u65 Z25 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4774,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1765,(R Z5258 u96 96),Z1765,Z1765⟩,⟨Z2670,Z6746,Z2670,Z2670⟩⟩,⟨⟨(R Z193 u76 76),Z3998,Z7764,(R Z193 u76 76)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4928 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1948 u40 40),(R Z5363 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4260 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u17 17),(R Z5038 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2180,(R Z5522 u90 90),Z2180,Z2180⟩,⟨(R (R u126 Z3225 126) u128 128),Z7126,(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4520 u96 96) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1464,(R Z5142 u96 96),Z1464,Z1464⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R Z5676 u102 102),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,⟨Z3491,Z7464,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7625 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4804 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R Z5279 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u76 76),(R (R Z7833 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1063,(R (R Z4952 u76 76) u90 90),Z1063,Z1063⟩,⟨(R u104 Z2074 104),(R Z5384 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3008 126),Z6980,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1297 18),Z5073,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5543 u90 90),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4564,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1499 u95 95),Z5165,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5734 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3527,(R (R Z7504 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7673 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4850 u96 96) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z1856 104),(R Z5313 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6843 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z275,(R Z4146 u96 96),Z275,Z275⟩,⟨(R u18 Z1094 18),(R (R Z4974 u76 76) u90 90),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2110,(R (R Z5422 u90 90) u102 102),Z2110,Z2110⟩,⟨(R u124 Z3106 124),(R (R Z7028 u44 44) u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z476,(R Z4395 u90 90),Z476,Z476⟩,⟨(R Z1366 u31 31),(R Z5091 u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2330,(R Z5568 u90 90),Z2330,Z2330⟩,⟨Z3372,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z694,(R Z4638 u120 120),Z694,Z694⟩,⟨(R u126 Z1546 126),(R Z5205 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5789 u102 102),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3595,(R (R Z7525 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R (R Z7725 u44 44) u108 108),Z161⟩,⟨Z967,(R Z4909 u76 76),Z967,Z967⟩,⟨(R Z1920 u102 102),(R Z5336 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6880,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4206,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5007 u76 76) u96 96),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2144,Z5481,Z2144,Z2144⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4458 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1395,Z5115,Z1395,Z1395⟩,⟨Z2359,(R Z5621 u102 102),Z2359,Z2359⟩,⟨Z3434,(R (R Z7401 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z714,(R Z4738 u76 76),Z714,Z714⟩,⟨Z1723,(R (R Z5226 u90 90) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2608 49),Z6721,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3642,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u1 Z5 1)⟩,⟨Z719,Z4751,Z719,Z719⟩,⟨Z1736,(R Z5231 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2623 113),Z6729,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z174,Z3880,Z7742,Z174⟩,⟨(R u18 Z974 18),(R Z4914 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1931,Z5344,Z1931,Z1931⟩,⟨(R u49 Z2921 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4216,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1174,(R Z5014 u76 76),Z1174,Z1174⟩,⟨Z2155,(R Z5509 u90 90),Z2155,Z2155⟩,⟨(R u126 Z3208 126),Z7096,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4482,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R Z5127 u96 96),Z1402,Z1402⟩,⟨(R u126 Z2377 126),(R Z5653 u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R (R Z7408 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R (R Z7592 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z4781 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1774,(R Z5264 u96 96),Z1774,Z1774⟩,⟨(R u124 Z2687 124),Z6776,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4018,(R (R Z7782 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1025,(R (R Z4934 u76 76) u120 120),Z1025,Z1025⟩,⟨(R u104 Z2006 104),(R Z5368 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2987 u60 60) u62 62),(R (R Z6956 u24 24) u88 88),(R (R Z2987 u60 60) u62 62),(R (R Z2987 u60 60) u62 62)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4278 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1282 u90 90),(R Z5059 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),(R Z5528 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3233 63),Z7133,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z4528 u96 96),Z618,Z618⟩,⟨Z1479,Z5149,Z1479,Z1479⟩,⟨(R u104 Z2495 104),(R (R Z5714 u96 96) u120 120),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3500,(R (R Z7491 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7643,(R u65 Z63 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4816 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1822,Z5287,Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z260,(R (R Z4086 u76 76) u102 102),(R (R Z7844 u44 44) u108 108),Z260⟩,⟨Z1071,(R Z4959 u76 76),Z1071,Z1071⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5394 u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6991,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1305 18),Z5078,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2295,(R (R Z5551 u90 90) u102 102),Z2295,Z2295⟩,⟨Z3320,(R (R Z7164 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4596 u102 102),Z669,Z669⟩,⟨Z1505,(R Z5187 u120 120),Z1505,Z1505⟩,⟨(R u113 Z2534 113),(R Z5753 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,(R (R Z7510 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7687,(R u65 Z128 65)⟩,⟨Z948,(R Z4859 u102 102),Z948,Z948⟩,⟨Z1871,Z5320,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z6858 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,(R Z4156 u102 102),Z287,Z287⟩,⟨Z1112,(R (R Z4982 u76 76) u102 102),Z1112,Z1112⟩,⟨Z2125,(R (R Z5428 u90 90) u120 120),Z2125,Z2125⟩,⟨(R (R u124 (R Z3122 u108 108) 124) u128 128),(R (R Z7063 u44 44) u108 108),(R (R u124 (R Z3122 u108 108) 124) u128 128),(R (R u124 (R Z3122 u108 108) 124) u128 128)⟩⟩,⟨⟨Z485,(R Z4408 u90 90),Z485,Z485⟩,⟨Z1376,(R Z5102 u90 90),Z1376,Z1376⟩,⟨(R Z2343 u111 111),(R (R Z5581 u90 90) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3393,Z7333,Z3393,Z3393⟩⟩,⟨⟨Z703,Z4659,Z703,Z703⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5213 u102 102),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5799 u102 102) u120 120),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3616,(R (R Z7530 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3672,(R (R Z7563 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨Z723,Z4758,Z723,Z723⟩,⟨Z1754,(R Z5238 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2634 113),Z6735,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z183,Z3978,(R (R Z7754 u44 44) u108 108),Z183⟩,⟨(R u18 Z986 18),(R (R Z4918 u76 76) u120 120),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1941,Z5353,Z1941,Z1941⟩,⟨(R u113 Z2940 113),Z6921,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4228,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5022 u76 76) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2167,(R Z5513 u90 90),Z2167,Z2167⟩,⟨(R u126 Z3212 126),(R (R Z7102 u44 44) u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,Z5131,Z1411,Z1411⟩,⟨(R u126 Z2384 126),(R Z5657 u96 96),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3460,(R (R Z7418 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7604,Z35⟩,⟨(R u15 Z760 15),Z4789,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,Z5270,Z1796,Z1796⟩,⟨Z2700,(R (R Z6793 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z4034,(R (R Z7790 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R Z1048 u17 17),(R Z4942 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2013 104),Z5375,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2991 u60 60) u62 62),Z6961,(R (R Z2991 u60 60) u62 62),(R (R Z2991 u60 60) u62 62)⟩⟩,⟨⟨(R u104 Z394 104),Z4288,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1287,(R Z5064 u102 102),Z1287,Z1287⟩,⟨Z2189,(R (R Z5534 u90 90) u96 96),Z2189,Z2189⟩,⟨(R u63 Z3241 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4536 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5154 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R (R Z5720 u96 96) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3510,(R (R Z7497 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7649,(R u65 Z70 65)⟩,⟨(R u18 Z875 18),(R Z4821 u90 90),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5295 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2765,(R (R Z6824 u44 44) u108 108),Z2765,Z2765⟩⟩,⟨⟨Z265,Z4122,(R (R Z7848 u44 44) u108 108),Z265⟩,⟨Z1076,(R (R Z4967 u76 76) u90 90),Z1076,Z1076⟩,⟨Z2090,(R Z5405 u120 120),Z2090,Z2090⟩,⟨(R u127 Z3056 127),Z6999,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4379 u90 90) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1311,Z5082,Z1311,Z1311⟩,⟨(R Z2317 u47 47),(R (R Z5555 u90 90) u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3328,Z7169,Z3328,Z3328⟩⟩,⟨⟨Z681,(R Z4604 u102 102),Z681,Z681⟩,⟨Z1512,(R Z5197 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2538 113),(R Z5757 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z7695,Z141⟩,⟨Z952,Z4876,Z952,Z952⟩,⟨Z1886,(R (R Z5329 u90 90) u96 96),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z6869 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4166,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4991 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2133,(R Z5456 u96 96),Z2133,Z2133⟩,⟨(R u63 Z3137 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4430,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1387,(R (R Z5106 u90 90) u102 102),Z1387,Z1387⟩,⟨Z2348,(R Z5603 u96 96),Z2348,Z2348⟩,⟨Z3399,(R (R Z7357 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z707,Z4694,Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5217,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z5819,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3620,(R (R Z7537 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7567,(R u65 Z22 65)⟩,⟨(R u15 Z731 15),(R Z4770 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z5247 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,Z6740,Z2647,Z2647⟩⟩,⟨⟨Z190,Z3990,(R (R Z7760 u44 44) u108 108),Z190⟩,⟨Z1006,(R Z4924 u76 76),Z1006,Z1006⟩,⟨(R Z1945 u40 40),Z5358,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2952 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R Z4244 u120 120),Z353,Z353⟩,⟨Z1239,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1239,Z1239⟩,⟨Z2171,(R Z5517 u90 90),Z2171,Z2171⟩,⟨(R u126 Z3222 126),(R (R Z7113 u44 44) u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z576,(R Z4516 u96 96),Z576,Z576⟩,⟨Z1452,(R (R Z5139 u96 96) u102 102),Z1452,Z1452⟩,⟨(R u126 Z2393 126),(R Z5663 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3467,Z7442,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7618 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4795,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,(R Z5274 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4058 u76 76),(R (R Z7810 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1057,(R Z4946 u76 76),Z1057,Z1057⟩,⟨(R u104 Z2061 104),(R Z5379 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u124 Z3002 124) 126),Z6974,(R u126 (R u124 Z3002 124) 126),(R u126 (R u124 Z3002 124) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4302 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1292,Z5068,Z1292,Z1292⟩,⟨Z2229,(R (R Z5538 u90 90) u96 96),Z2229,Z2229⟩,⟨(R u127 Z3257 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4544 u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u95 95),(R Z5160 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5728 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3522,(R (R Z7501 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7663,(R u1 Z92 1)⟩,⟨(R u18 (R Z886 u17 17) 18),Z4831,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u104 Z1850 104),Z5303,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2778 u62 62),(R (R Z6834 u44 44) u108 108),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z271,(R Z4135 u90 90),Z271,Z271⟩,⟨Z1085,(R (R Z4971 u76 76) u90 90),Z1085,Z1085⟩,⟨Z2104,(R Z5419 u90 90),Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z7014,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R (R Z4388 u90 90) u102 102),Z471,Z471⟩,⟨Z1356,(R Z5088 u90 90),Z1356,Z1356⟩,⟨Z2327,(R Z5562 u90 90),Z2327,Z2327⟩,⟨Z3352,(R (R Z7308 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z691,Z4622,Z691,Z691⟩,⟨Z1534,Z5202,Z1534,Z1534⟩,⟨(R u49 Z2542 49),Z5770,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3589,(R (R Z7521 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z7710,Z158⟩,⟨Z964,(R Z4906 u76 76),Z964,Z964⟩,⟨Z1913,(R Z5333 u90 90),Z1913,Z1913⟩,⟨(R Z2880 u40 40),(R (R Z6876 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨Z1129,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1129,Z1129⟩,⟨Z2141,Z5469,Z2141,Z2141⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4442,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1392 u95 95),(R Z5110 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2353,Z5610,Z2353,Z2353⟩,⟨Z3420,(R (R Z7398 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z711,(R Z4733 u76 76),Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5223 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R Z5847 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3637,(R (R Z7542 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R (R Z7583 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R Z4775 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R (R Z5259 u96 96) u102 102),Z1770,Z1770⟩,⟨(R Z2671 u60 60),Z6747,(R Z2671 u60 60),(R Z2671 u60 60)⟩⟩,⟨⟨Z194,Z4002,Z7765,Z194⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4929 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,(R (R Z5364 u96 96) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4262,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,(R (R Z5039 u76 76) u120 120),Z1273,Z1273⟩,⟨Z2181,(R (R Z5523 u90 90) u102 102),Z2181,Z2181⟩,⟨(R (R u126 Z3226 126) u128 128),Z7127,(R (R u126 Z3226 126) u128 128),(R (R u126 Z3226 126) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4522 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1465,(R Z5143 u96 96),Z1465,Z1465⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),Z5689,(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,⟨Z3493,(R (R Z7481 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3758,(R (R Z7626 u44 44) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z768 15),Z4806,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,(R Z5280 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,(R (R Z4078 u76 76) u96 96),(R (R Z7834 u44 44) u108 108),Z244⟩,⟨Z1064,(R (R Z4955 u76 76) u96 96),Z1064,Z1064⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5385 u102 102),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3018,Z6982,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,(R Z5074 u90 90),Z1298,Z1298⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5544 u90 90),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3274 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z5735 u96 96) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,(R (R Z7506 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R (R Z7678 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z917,(R Z4852 u96 96),Z917,Z917⟩,⟨(R u104 Z1857 104),Z5314,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6844,Z2806,Z2806⟩⟩,⟨⟨Z276,(R Z4148 u96 96),Z276,Z276⟩,⟨(R u18 Z1095 18),(R (R Z4975 u76 76) u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2112,(R Z5423 u90 90),Z2112,Z2112⟩,⟨(R u124 Z3112 124),(R (R Z7029 u44 44) u108 108),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z478,(R Z4396 u90 90),Z478,Z478⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨Z2338,(R (R Z5569 u90 90) u120 120),Z2338,Z2338⟩,⟨Z3375,(R (R Z7316 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z695,Z4652,Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5208 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z5792 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3602,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z162,Z3861,(R (R Z7726 u44 44) u108 108),Z162⟩,⟨Z969,(R (R Z4910 u76 76) u96 96),Z969,Z969⟩,⟨(R Z1922 u102 102),(R (R Z5337 u90 90) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6887 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4210 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5008 u76 76) u96 96),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2145,Z5484,Z2145,Z2145⟩,⟨(R u127 Z3163 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4470 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1396,(R Z5116 u96 96),Z1396,Z1396⟩,⟨Z2361,(R (R Z5622 u102 102) u120 120),Z2361,Z2361⟩,⟨Z3436,(R (R Z7402 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z715,(R (R Z4740 u76 76) u96 96),Z715,Z715⟩,⟨Z1724,(R Z5227 u90 90),Z1724,Z1724⟩,⟨(R u49 Z2609 49),Z6722,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3644,(R (R Z7553 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u1 Z8 1)⟩,⟨Z720,Z4752,Z720,Z720⟩,⟨Z1737,(R (R Z5232 u90 90) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2624 113),Z6732,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z177,Z3881,(R (R Z7743 u44 44) u108 108),Z177⟩,⟨Z980,(R Z4915 u76 76),Z980,Z980⟩,⟨Z1932,Z5345,Z1932,Z1932⟩,⟨(R u49 Z2927 49),Z6897,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4218 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5017 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2156,(R (R Z5510 u90 90) u96 96),Z2156,Z2156⟩,⟨(R u126 Z3209 126),Z7097,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4486,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,Z5128,Z1405,Z1405⟩,⟨Z2378,(R (R Z5654 u96 96) u102 102),Z2378,Z2378⟩,⟨Z3455,(R (R Z7409 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7596,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4785 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5265 u96 96) u120 120),Z1783,Z1783⟩,⟨(R u124 Z2688 124),Z6778,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u1 Z211 1),Z4022,(R (R Z7787 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1038,(R Z4937 u76 76),Z1038,Z1038⟩,⟨(R u104 Z2007 104),(R Z5369 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2988 u60 60) u62 62),(R (R Z6957 u24 24) u88 88),(R (R Z2988 u60 60) u62 62),(R (R Z2988 u60 60) u62 62)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4280 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1283 u90 90),Z5061,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2186 u108 108),(R (R Z5529 u90 90) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3234 63),Z7135,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4530 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,Z5150,Z1480,Z1480⟩,⟨(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R Z5717 u96 96) u102 102),(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R (R Z2503 u108 108) u111 111) u128 128)⟩,⟨Z3501,(R (R Z7492 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7644,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4817 u90 90) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R Z5289 u120 120),Z1828,Z1828⟩,⟨Z2750,Z6817,Z2750,Z2750⟩⟩,⟨⟨Z261,(R Z4096 u76 76),(R (R Z7845 u44 44) u108 108),Z261⟩,⟨Z1072,(R Z4960 u76 76),Z1072,Z1072⟩,⟨Z2083,Z5398,Z2083,Z2083⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6993,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4358 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z1306 18),(R Z5079 u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2300,(R (R Z5552 u90 90) u102 102),Z2300,Z2300⟩,⟨Z3324,(R (R Z7165 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4598 u102 102),Z671,Z671⟩,⟨Z1506,Z5193,Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z5754 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R (R Z7511 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z7689,(R u65 Z129 65)⟩,⟨Z949,Z4861,Z949,Z949⟩,⟨Z1873,Z5323,Z1873,Z1873⟩,⟨(R u127 Z2846 127),Z6859,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,Z4158,Z290,Z290⟩,⟨Z1122,(R Z4984 u76 76),Z1122,Z1122⟩,⟨Z2128,(R Z5434 u102 102),Z2128,Z2128⟩,⟨(R (R u124 (R Z3123 u108 108) 124) u128 128),(R (R Z7068 u24 24) u88 88),(R (R u124 (R Z3123 u108 108) 124) u128 128),(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩⟩,⟨⟨Z492,(R (R Z4410 u90 90) u120 120),Z492,Z492⟩,⟨Z1377,(R Z5103 u90 90),Z1377,Z1377⟩,⟨(R Z2344 u111 111),(R Z5598 u96 96),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3394,Z7340,Z3394,Z3394⟩⟩,⟨⟨Z704,Z4660,Z704,Z704⟩,⟨(R (R Z1631 u24 24) u31 31),Z5214,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5803 u102 102),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3617,(R (R Z7533 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z7564 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),(R Z4759 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1758,Z5240,Z1758,Z1758⟩,⟨(R u113 Z2635 113),Z6736,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z186,Z3982,Z7755,Z186⟩,⟨(R Z995 u24 24),(R Z4921 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1942,(R Z5354 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4238,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1181 u95 95),(R (R Z5023 u76 76) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2168,(R Z5514 u90 90),Z2168,Z2168⟩,⟨(R u126 Z3213 126),Z7104,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4498,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1429 124),Z5134,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u126 Z2386 126),(R Z5658 u96 96),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3462,(R (R Z7429 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R (R Z7607 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R Z4790 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,Z5271,Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4038 u120 120),Z7793,(R u65 Z226 65)⟩,⟨Z1051,(R (R Z4943 u76 76) u102 102),Z1051,Z1051⟩,⟨Z2015,Z5376,Z2015,Z2015⟩,⟨(R u126 (R u124 Z2992 124) 126),Z6963,(R u126 (R u124 Z2992 124) 126),(R u126 (R u124 Z2992 124) 126)⟩⟩,⟨⟨(R u104 Z397 104),Z4290,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1289,Z5065,Z1289,Z1289⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z5535 u90 90) u96 96),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7141,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4538 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1492,(R Z5157 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2519 49),(R (R Z5721 u96 96) u102 102),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3517,(R (R Z7498 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,Z7650,(R Z87 u82 82)⟩,⟨(R u18 Z881 18),(R Z4822 u90 90),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u104 Z1845 104),Z5298,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2766,Z6826,Z2766,Z2766⟩⟩,⟨⟨Z267,Z4126,Z7852,Z267⟩,⟨(R u18 Z1081 18),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2095,Z5408,Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R (R Z4380 u90 90) u96 96),Z455,Z455⟩,⟨Z1341,Z5083,Z1341,Z1341⟩,⟨(R Z2318 u47 47),(R (R (R Z5556 u90 90) u102 102) u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3335,Z7172,Z3335,Z3335⟩⟩,⟨⟨Z688,(R Z4606 u102 102),Z688,Z688⟩,⟨Z1514,Z5198,Z1514,Z1514⟩,⟨(R u113 Z2539 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,(R (R Z7518 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3832,Z7696,Z146⟩,⟨Z960,Z4885,Z960,Z960⟩,⟨Z1894,(R Z5330 u90 90),Z1894,Z1894⟩,⟨(R u127 Z2852 127),Z6873,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4174,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1126 u88 88),(R (R Z4993 u76 76) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2134,(R Z5457 u96 96),Z2134,Z2134⟩,⟨(R u63 Z3138 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4432,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1388 u95 95),(R Z5107 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,(R Z5604 u96 96),Z2349,Z2349⟩,⟨Z3412,(R (R Z7365 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5218,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z5839,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3632,(R (R Z7538 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7573 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),Z4772,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1762,Z5251,Z1762,Z1762⟩,⟨Z2653,(R (R Z6743 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R Z191 u76 76),(R Z3994 u90 90),(R (R Z7761 u44 44) u108 108),(R Z191 u76 76)⟩,⟨Z1016,(R (R Z4926 u76 76) u96 96),Z1016,Z1016⟩,⟨(R Z1946 u40 40),Z5359,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z4254,Z354,Z354⟩,⟨Z1254,(R Z5029 u76 76),Z1254,Z1254⟩,⟨Z2172,(R (R Z5518 u90 90) u120 120),Z2172,Z2172⟩,⟨(R u126 Z3223 126),(R (R Z7123 u44 44) u108 108),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z579,(R (R Z4518 u96 96) u102 102),Z579,Z579⟩,⟨Z1454,(R Z5140 u96 96),Z1454,Z1454⟩,⟨(R Z2396 u102 102),Z5665,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3488,Z7445,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R Z7623 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R Z4796 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,(R Z5277 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R (R Z7811 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1058,(R Z4948 u76 76),Z1058,Z1058⟩,⟨(R u104 Z2063 104),(R Z5382 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u126 (R u124 Z3003 124) 126),(R (R Z6977 u44 44) u108 108),(R u126 (R u124 Z3003 124) 126),(R u126 (R u124 Z3003 124) 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4314 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1293 18),Z5069,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2230,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2230,Z2230⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z7148,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4554 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u95 95),(R Z5161 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),(R Z5732 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R (R Z7502 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7665,(R u1 Z104 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4838 u96 96),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u104 Z1851 104),(R Z5304 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2788 126),Z6838,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z272,Z4138,Z272,Z272⟩,⟨Z1086,(R (R Z4972 u76 76) u90 90),Z1086,Z1086⟩,⟨Z2107,(R (R Z5420 u90 90) u96 96),Z2107,Z2107⟩,⟨(R u124 Z3099 124),(R (R Z7022 u44 44) u108 108),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z472,(R Z4392 u90 90),Z472,Z472⟩,⟨(R Z1362 u31 31),Z5089,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2328,(R (R Z5563 u90 90) u120 120),Z2328,Z2328⟩,⟨Z3353,(R (R Z7309 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z692,Z4624,Z692,Z692⟩,⟨(R u126 Z1535 126),Z5203,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2543 49),(R Z5771 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3591,(R (R Z7522 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3848,(R (R Z7718 u44 44) u108 108),Z159⟩,⟨Z965,(R (R Z4907 u76 76) u90 90),Z965,Z965⟩,⟨(R Z1918 u102 102),(R Z5334 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),(R (R Z6877 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4198 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1141,(R (R Z5004 u76 76) u96 96),Z1141,Z1141⟩,⟨Z2142,(R Z5474 u102 102),Z2142,Z2142⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7087 u24 24) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R Z1393 u95 95),(R Z5111 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2355,(R Z5618 u102 102),Z2355,Z2355⟩,⟨Z3432,(R (R Z7399 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z712,(R Z4735 u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5224 u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6713,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R (R Z7544 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,Z7585,(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4777,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1771,(R Z5260 u96 96),Z1771,Z1771⟩,⟨(R u124 Z2681 124),(R (R Z6765 u24 24) u88 88),(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4006 u96 96),Z7767,(R u1 Z199 1)⟩,⟨(R Z1021 u88 88),(R Z4930 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5365 u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2961,(R (R Z6953 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4266,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,(R (R Z5051 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2182,(R Z5525 u90 90),Z2182,Z2182⟩,⟨(R (R u126 Z3227 126) u128 128),Z7129,(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4524 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1470 u31 31),(R Z5144 u96 96),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z5708 u96 96) u102 102),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3495,(R (R Z7482 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7631,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z4813 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z5281 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,(R (R Z4079 u76 76) u96 96),(R (R Z7836 u44 44) u108 108),Z247⟩,⟨Z1065,(R Z4956 u76 76),Z1065,Z1065⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5386 u102 102),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u63 Z3031 63),Z6984,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4328 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1299 18),Z5075,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5546 u90 90),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4572,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,Z5174,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z5739 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7680 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z922,(R Z4854 u96 96),Z922,Z922⟩,⟨Z1860,(R Z5316 u96 96),Z1860,Z1860⟩,⟨(R u63 Z2811 63),Z6846,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z281,Z4150,Z281,Z281⟩,⟨(R Z1100 u24 24),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2113,(R Z5424 u90 90),Z2113,Z2113⟩,⟨(R (R u124 (R Z3118 u108 108) 124) u128 128),(R (R Z7030 u44 44) u108 108),(R (R u124 (R Z3118 u108 108) 124) u128 128),(R (R u124 (R Z3118 u108 108) 124) u128 128)⟩⟩,⟨⟨Z482,(R Z4404 u90 90),Z482,Z482⟩,⟨Z1370,(R Z5093 u102 102),Z1370,Z1370⟩,⟨Z2339,(R Z5573 u90 90),Z2339,Z2339⟩,⟨Z3378,(R (R Z7317 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z696,Z4654,Z696,Z696⟩,⟨(R (R Z1627 u24 24) u31 31),Z5209,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2547 49),(R Z5796 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R Z7527 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z7728,Z164⟩,⟨Z970,(R Z4911 u76 76),Z970,Z970⟩,⟨Z1923,(R Z5341 u96 96),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),Z6890,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4211 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1167,Z1167⟩,⟨Z2146,Z5489,Z2146,Z2146⟩,⟨(R u127 Z3164 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4472 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,Z5117,Z1397,Z1397⟩,⟨Z2363,Z5625,Z2363,Z2363⟩,⟨Z3437,(R (R Z7403 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z716,(R (R Z4742 u76 76) u102 102),Z716,Z716⟩,⟨Z1725,(R Z5228 u90 90),Z1725,Z1725⟩,⟨(R u49 Z2610 49),Z6723,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3649,(R (R Z7556 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R (R Z7561 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z721,(R Z4754 u90 90),Z721,Z721⟩,⟨Z1752,(R Z5236 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2632 113),Z6733,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z179,Z3885,Z7744,Z179⟩,⟨(R u18 Z984 18),(R Z4916 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1933,(R Z5349 u120 120),Z1933,Z1933⟩,⟨(R u49 Z2929 49),Z6899,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4224,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5018 u76 76) u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2159 u44 44),(R Z5511 u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3210 126),Z7098,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4488,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R Z5129 u102 102),Z1406,Z1406⟩,⟨(R u126 Z2380 126),(R Z5655 u96 96),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R (R Z7410 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R (R Z7600 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4787,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1788,(R Z5268 u102 102),Z1788,Z1788⟩,⟨(R u124 Z2693 124),(R (R Z6779 u24 24) u88 88),(R u124 Z2693 124),(R u124 Z2693 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4024,(R (R Z7788 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R Z1045 u17 17),(R (R Z4938 u76 76) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u104 Z2009 104),(R (R Z5370 u96 96) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2989 u60 60),(R (R Z6958 u24 24) u88 88),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z390,Z4282,Z390,Z390⟩,⟨(R Z1285 u90 90),(R Z5062 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2187,(R (R Z5532 u90 90) u96 96),Z2187,Z2187⟩,⟨(R u63 Z3237 63),Z7136,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,Z5152,Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R (R Z5718 u96 96) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R (R Z7493 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z7647 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4818 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z5293,Z1834,Z1834⟩,⟨Z2753,Z6819,Z2753,Z2753⟩⟩,⟨⟨Z262,(R Z4106 u76 76),(R (R Z7846 u44 44) u108 108),Z262⟩,⟨Z1074,(R Z4962 u76 76),Z1074,Z1074⟩,⟨Z2084,Z5399,Z2084,Z2084⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4374 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨Z2303,(R (R Z5553 u90 90) u102 102),Z2303,Z2303⟩,⟨Z3325,(R (R Z7166 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z677,(R Z4600 u102 102),Z677,Z677⟩,⟨Z1508,(R Z5194 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z5755 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,(R (R Z7512 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R Z7692 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z950,(R Z4869 u102 102),Z950,Z950⟩,⟨Z1879,(R Z5327 u90 90),Z1879,Z1879⟩,⟨(R u127 Z2847 127),Z6861,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z294,Z4162,Z294,Z294⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4987 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨Z3124,Z7071,Z3124,Z3124⟩⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨Z1381,(R (R Z5104 u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2345 u111 111),(R (R Z5599 u96 96) u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3395,Z7343,Z3395,Z3395⟩⟩,⟨⟨Z705,(R Z4664 u120 120),Z705,Z705⟩,⟨Z1659,Z5215,Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R Z5807 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3618,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R (R Z7565 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z727 15),Z4761,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1759 u102 102),Z5242,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2636 113),Z6737,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3984,Z7758,(R Z188 u76 76)⟩,⟨Z1004,(R Z4922 u76 76),Z1004,Z1004⟩,⟨Z1943,Z5355,Z1943,Z1943⟩,⟨(R u113 Z2946 113),Z6935,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4240,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R (R Z5024 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2169,(R Z5515 u90 90),Z2169,Z2169⟩,⟨(R u126 Z3220 126),Z7105,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z567,(R Z4502 u120 120),Z567,Z567⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5135 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R Z5659 u96 96),Z2387,Z2387⟩,⟨Z3464,Z7434,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7608,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4792,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1798,Z5272,Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4054 u76 76),Z7804,(R u65 Z227 65)⟩,⟨Z1052,(R Z4944 u76 76),Z1052,Z1052⟩,⟨Z2019,Z5377,Z2019,Z2019⟩,⟨(R u124 Z2994 124),Z6971,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4294,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u18 Z1290 18),Z5066,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z5536 u90 90) u96 96),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3253 127),Z7143,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4540 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R Z5158 u102 102),Z1493,Z1493⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3519,(R (R Z7499 u24 24) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,Z7651,(R u1 Z90 1)⟩,⟨(R u18 Z882 18),(R (R Z4823 u90 90) u120 120),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1847,Z5299,Z1847,Z1847⟩,⟨Z2769,Z6828,Z2769,Z2769⟩⟩,⟨⟨Z269,Z4130,Z269,Z269⟩,⟨(R u18 Z1082 18),(R (R Z4969 u76 76) u90 90),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2099,(R Z5409 u120 120),Z2099,Z2099⟩,⟨(R u127 Z3061 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4384 u90 90),Z459,Z459⟩,⟨Z1343,Z5084,Z1343,Z1343⟩,⟨(R Z2319 u47 47),(R Z5559 u90 90),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3341,(R (R Z7293 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4608 u102 102),Z689,Z689⟩,⟨Z1517,(R Z5199 u102 102),Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z5761,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R Z7519 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z148,Z3842,(R (R Z7707 u44 44) u108 108),Z148⟩,⟨Z961,(R Z4904 u76 76),Z961,Z961⟩,⟨Z1896,(R (R Z5331 u90 90) u102 102),Z1896,Z1896⟩,⟨(R Z2855 u120 120),(R (R Z6874 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4178 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1127 u82 82),(R Z4995 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2135,(R Z5464 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4434 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),(R Z5108 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2350,(R (R Z5605 u96 96) u120 120),Z2350,Z2350⟩,⟨Z3417,Z7376,Z3417,Z3417⟩⟩,⟨⟨Z709,(R Z4698 u120 120),Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5219 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5840 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3633,(R (R Z7540 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,Z7577,(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R Z4773 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u102 102),(R Z5255 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,Z6744,Z2666,Z2666⟩⟩,⟨⟨(R Z192 u76 76),(R Z3996 u90 90),(R (R Z7762 u44 44) u108 108),(R Z192 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4927 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1947 u40 40),(R Z5360 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4258 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1259 u17 17),(R Z5037 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2179,(R (R Z5521 u90 90) u96 96),Z2179,Z2179⟩,⟨(R (R u126 Z3224 126) u128 128),Z7125,(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨Z586,(R (R Z4519 u96 96) u102 102),Z586,Z586⟩,⟨Z1455,(R Z5141 u96 96),Z1455,Z1455⟩,⟨Z2454,(R Z5673 u102 102),Z2454,Z2454⟩,⟨Z3489,(R (R Z7448 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3741,(R (R Z7624 u44 44) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z766 15),(R Z4799 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5278 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4066 u76 76) u90 90),Z7813,(R u65 Z238 65)⟩,⟨Z1059,(R (R Z4949 u76 76) u120 120),Z1059,Z1059⟩,⟨(R u104 Z2065 104),(R Z5383 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u124 Z3005 124),Z6978,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4316 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1296 18),(R Z5070 u120 120),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2235,(R (R Z5542 u90 90) u102 102),Z2235,Z2235⟩,⟨(R u63 Z3272 63),Z7150,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4555 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u95 95),(R (R Z5162 u102 102) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),(R Z5733 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R (R Z7503 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7666,(R u65 Z115 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4842,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1854,(R Z5307 u120 120),Z1854,Z1854⟩,⟨(R u126 Z2797 126),Z6840,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z273,Z4142,Z273,Z273⟩,⟨(R u18 Z1093 18),(R (R Z4973 u76 76) u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2108,(R Z5421 u90 90),Z2108,Z2108⟩,⟨(R u124 Z3101 124),(R (R Z7027 u44 44) u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z475,(R Z4394 u90 90),Z475,Z475⟩,⟨(R Z1364 u31 31),Z5090,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2329,(R Z5567 u90 90),Z2329,Z2329⟩,⟨Z3357,(R (R Z7310 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z693,Z4626,Z693,Z693⟩,⟨(R u126 Z1536 126),Z5204,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2544 49),(R Z5783 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,(R (R Z7523 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z160,Z3849,(R (R Z7723 u44 44) u108 108),Z160⟩,⟨Z966,(R Z4908 u76 76),Z966,Z966⟩,⟨(R Z1919 u102 102),(R Z5335 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6879,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4200 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1142,(R (R Z5005 u76 76) u96 96),Z1142,Z1142⟩,⟨Z2143,(R Z5477 u102 102),Z2143,Z2143⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7089 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4454,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R (R Z5112 u90 90) u120 120),Z1394,Z1394⟩,⟨Z2357,(R Z5619 u102 102),Z2357,Z2357⟩,⟨Z3433,(R (R Z7400 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z713,(R (R Z4737 u76 76) u90 90),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5225 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R (R Z7545 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,Z7587,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4779,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1772,(R Z5261 u96 96),Z1772,Z1772⟩,⟨(R u124 Z2682 124),Z6767,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4008 u96 96),Z7768,(R u1 Z200 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4932 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5366 u96 96),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2965,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4270 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1277,Z5057,Z1277,Z1277⟩,⟨(R Z2183 u108 108),(R Z5526 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u126 Z3229 126) u128 128),Z7131,(R (R u126 Z3229 126) u128 128),(R (R u126 Z3229 126) u128 128)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4526 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1471 u31 31),(R (R Z5145 u96 96) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2478 u40 40) u47 47),(R Z5710 u96 96),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3496,(R (R Z7489 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3760,Z7641,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z788 79),(R Z4814 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,(R (R Z5282 u102 102) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z251,(R (R Z4080 u76 76) u96 96),Z7839,Z251⟩,⟨Z1069,(R (R Z4957 u76 76) u102 102),Z1069,Z1069⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5387 u102 102) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u63 Z3035 63),(R (R Z6987 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4334 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u18 Z1302 18),Z5076,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5547 u90 90),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4578 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R Z5175 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2532 113),(R (R Z5744 u96 96) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R (R Z7508 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7681 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z940 u17 17),(R Z4855 u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 Z1863 104),Z5317,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),Z6847,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,(R Z4154 u102 102),Z284,Z284⟩,⟨Z1110,(R (R Z4980 u76 76) u96 96),Z1110,Z1110⟩,⟨Z2115,(R Z5426 u90 90),Z2115,Z2115⟩,⟨(R (R u124 Z3119 124) u128 128),Z7032,(R (R u124 Z3119 124) u128 128),(R (R u124 Z3119 124) u128 128)⟩⟩,⟨⟨Z483,(R Z4406 u90 90),Z483,Z483⟩,⟨Z1371,Z5095,Z1371,Z1371⟩,⟨Z2340,(R Z5577 u90 90),Z2340,Z2340⟩,⟨Z3380,(R (R Z7318 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z697,Z4656,Z697,Z697⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5211 u96 96),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5797 u102 102),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3614,(R (R Z7528 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,Z3868,Z7733,Z165⟩,⟨(R u18 Z972 18),(R (R Z4912 u76 76) u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1929,Z5342,Z1929,Z1929⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4212 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,(R (R Z5012 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2153,Z5490,Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4476,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1399,(R Z5118 u102 102),Z1399,Z1399⟩,⟨Z2366,Z5634,Z2366,Z2366⟩,⟨Z3439,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z717,(R Z4744 u76 76),Z717,Z717⟩,⟨Z1734,(R Z5229 u90 90),Z1734,Z1734⟩,⟨(R u113 Z2621 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3651,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40043 ok40043)
