import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122606686879756) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 1044909887320719368) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 936852082760745020) (lf 1761367) (lf 1761367)) (lf 3522881)) (node (node (lf 9887580933094851559428) (lf 1044957720237375526) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 7969741118750436147220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 141302345441489) (lf 3219847)) (node (node (lf 5704425491) (lf 909834889686761540) (lf 5704425491) (lf 5704425491)) (node (lf 11806208975238511067168) (lf 846767993437683750) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8255332403) (lf 8043744272225569259548)) (node (node (lf 221207) (lf 1098993770618060882) (lf 221207) (lf 221207)) (node (lf 5436465169) (lf 936857579513495600) (lf 5436465169) (lf 5436465169)) (lf 1958079) (lf 123157785346106))) (node (node (node (lf 4630585349) (lf 111063492804620) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 909820588183601164) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1777753) (lf 972885277826285636) (lf 1777753) (lf 1777753)) (lf 3244363)) (node (node (lf 13892722831) (lf 105015977410608) (lf 13892722831) (lf 13892722831)) (node (lf 4362543145) (lf 7305739396888977145876) (lf 4362543145) (lf 4362543145)) (lf 7852597349) (lf 7084333429808762830864)) (node (node (lf 5838659603) (lf 1098986074036666436) (lf 5838659603) (lf 5838659603)) (node (lf 47834057990151) (lf 828755793683021866) (lf 47834057990151) (lf 47834057990151)) (lf 16443654356) (lf 7600923341861002149928)) (node (node (lf 1826959) (lf 846751500762972168) (lf 1826959) (lf 1826959)) (node (lf 133605361361107) (lf 134148203970608) (lf 133605361361107) (lf 133605361361107)) (lf 3244301) (lf 119861129461846))) (node (node (node (lf 4765048839) (lf 1004393986301149204) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 101161244229644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626206978123) (lf 8560235117180634153034) (lf 67626206978123) (lf 67626206978123)) (lf 3490135)) (node (node (lf 44533509398537) (lf 122610042732592) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393267) (lf 7748515297854340235284) (lf 138001394393267) (lf 138001394393267)) (lf 16577781959) (lf 113259361976336)) (node (node (lf 10330573028833030750228) (lf 945866978798223434) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 58829979639883) (lf 1044928579018391594) (lf 58829979639883) (lf 58829979639883)) (lf 7852466233) (lf 7822284274044454305838)) (node (node (lf 15100813457) (lf 9002677715489687502856) (lf 15100813457) (lf 15100813457)) (node (lf 51132995625029) (lf 9002893914660080746552) (lf 51132995625029) (lf 51132995625029)) (lf 3473695) (lf 860268901815189512))) (node (node (node (lf 756683911430455428) (lf 945860935041040404) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 972891874627551244) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 9002984000946279481426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162467)) (node (node (lf 5570224147) (lf 936853738202202168) (lf 5570224147) (lf 5570224147)) (node (lf 12953559197) (lf 7969930269934786052116) (lf 12953559197) (lf 12953559197)) (lf 909391) (lf 105563585773596)) (node (node (lf 51129237069837) (lf 972891881539829840) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535523139655) (lf 891816085010481200) (lf 44535523139655) (lf 44535523139655)) (lf 974959) (lf 123158187999296)) (node (node (lf 127005338443943) (lf 7969822176946659196936) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311307530437) (lf 7969939296925250109496) (lf 119311307530437) (lf 119311307530437)) (lf 3359023) (lf 936853734980976648)))) (node (node (node (node (lf 155659) (lf 6375735308) (lf 155659) (lf 155659)) (node (lf 3825541129) (lf 828743699054886924) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215052822) (lf 9002983988851651575868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227973)) (node (node (lf 1206980094170578948) (lf 882798991828877354) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107859607) (lf 828743699055116308) (lf 101717107859607) (lf 101717107859607)) (lf 1153045214564909216) (lf 3383707)) (node (node (lf 117108525670547) (lf 936856481008582724) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231151800) (lf 1044926379994775590) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443662547) (lf 95668786282536)) (node (node (lf 1319067) (lf 122610042765400) (lf 1319067) (lf 1319067)) (node (lf 14027448465) (lf 972888576092618800) (lf 14027448465) (lf 14027448465)) (lf 3162371) (lf 117660629778496))) (node (node (node (lf 172037) (lf 114355585286156) (lf 172037) (lf 172037)) (node (lf 1342130966965346314) (lf 103358119936012) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 729175) (lf 9003056050843736145988) (lf 729175) (lf 729175)) (lf 3359055)) (node (node (lf 13892706439) (lf 108864469516336) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 7969822183543728963604) (lf 105565532897448) (lf 105565532897448)) (lf 958565) (lf 8264925050528321617936)) (node (node (lf 12282159239) (lf 909835982755938374) (lf 12282159239) (lf 12282159239)) (node (lf 1468229559387742214) (lf 7231952432688632627242) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 974903) (lf 119858042454056)) (node (node (lf 4362346525) (lf 936823494652559368) (lf 4362346525) (lf 4362346525)) (node (lf 120410953375891) (lf 7231970454783723536440) (lf 120410953375891) (lf 120410953375891)) (lf 3522833) (lf 8265105228598277226574))) (node (node (node (lf 13355786375) (lf 860288693830090772) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 936852081955274764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126021967331868874) (lf 1044946171204436042) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178845)) (node (node (lf 114909770817673) (lf 134148203995184) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150620029098) (lf 7453376399873705295892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1908841) (lf 123154966773776)) (node (node (lf 10537361555) (lf 972888576562495562) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188947978) (lf 972875381952888880) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 2056315) (lf 116559910174766)) (node (node (lf 19596607528) (lf 8560036922513145774088) (lf 19596607528) (lf 19596607528)) (node (lf 46734814781461) (lf 891813887463702584) (lf 46734814781461) (lf 46734814781461)) (lf 3195173) (lf 860280996443275272))) (node (node (node (lf 92368641532038) (lf 972858889748545556) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816619585683) (lf 972892974139195404) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 1044953867785830488) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 10134659219) (lf 122607895281720) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 7969939277134040809492) (lf 516155) (lf 516155)) (lf 16040911023) (lf 123155772080156)) (node (node (lf 51131384569877) (lf 114355585384528) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858300615) (lf 972880879511109680) (lf 114912858300615) (lf 114912858300615)) (lf 2105595) (lf 1785946)) (node (node (lf 127005875364007) (lf 846751502910849032) (lf 127005875364007) (lf 127005875364007)) (node (lf 117112149942421) (lf 8560262128882793775160) (lf 117112149942421) (lf 117112149942421)) (lf 3408183) (lf 972882532000006152)))) (node (node (node (node (lf 1204357) (lf 101161445556236) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 909808493555515404) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311441649815) (lf 7748569367438147846212) (lf 119311441649815) (lf 119311441649815)) (lf 3162439)) (node (node (lf 3154255887) (lf 936853737262678058) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 936830091722620948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 876645) (lf 3539327)) (node (node (lf 116558702747794) (lf 1004418178778546244) (lf 116558702747794) (lf 116558702747794)) (node (lf 178127595274309) (lf 7969822193439333613606) (lf 178127595274309) (lf 178127595274309)) (lf 16846315731) (lf 1376296)) (node (node (lf 1826977) (lf 1099000919121363032) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 114355383959600) (lf 1728595) (lf 1728595)) (lf 3285391) (lf 8265105220901695832128))) (node (node (node (lf 13221568645) (lf 118760074313740) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726474) (lf 6174408716) (lf 102266259726474) (lf 102266259726474)) (node (lf 123159866687700) (lf 9002947965552190685254) (lf 123159866687700) (lf 123159866687700)) (lf 3244369)) (node (node (lf 26939175854093) (lf 114354578513968) (lf 26939175854093) (lf 26939175854093)) (node (lf 105565532897448) (lf 7231970434992514236436) (lf 105565532897448) (lf 105565532897448)) (lf 7047274535) (lf 1179664)) (node (node (lf 1543675913) (lf 1004417079401119814) (lf 1543675913) (lf 1543675913)) (node (lf 127007486173319) (lf 7674728333653995716650) (lf 127007486173319) (lf 127007486173319)) (lf 16577781975) (lf 102266258800686)) (node (node (lf 794657) (lf 1044909887320064008) (lf 794657) (lf 794657)) (node (lf 1089988771796639890) (lf 8560136028093227171896) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3293461) (lf 8265123246295321624660))) (node (node (node (lf 13355901063) (lf 1004411578487455764) (lf 13355901063) (lf 13355901063)) (node (lf 3288719401) (lf 972886377069330444) (lf 3288719401) (lf 3288719401)) (node (lf 6510321755) (lf 9002956978249003581520) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 114359947894926) (lf 936853737799548978) (lf 114359947894926) (lf 114359947894926)) (node (lf 1548349) (lf 9002902902068126203924) (lf 1548349) (lf 1548349)) (lf 15638249640) (lf 92369446043676)) (node (node (lf 12550627475) (lf 1044946177043005514) (lf 12550627475) (lf 12550627475)) (node (lf 14698504331) (lf 909828284765110320) (lf 14698504331) (lf 14698504331)) (lf 16846315707) (lf 1490998)) (node (node (lf 1368103) (lf 882780298319101960) (lf 1368103) (lf 1368103)) (node (lf 51133264076821) (lf 7969903268128231079992) (lf 51133264076821) (lf 51133264076821)) (lf 3326245) (lf 860288693024784392))) (node (node (node (lf 5033271307) (lf 1044916484390510612) (lf 5033271307) (lf 5033271307)) (node (lf 102266796662930) (lf 1098997064119549964) (lf 102266796662930) (lf 102266796662930)) (lf 1827031) (lf 3506545)) (node (node (lf 12013723795) (lf 882810542942093372) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 972858889547218964) (lf 1564859) (lf 1564859)) (lf 7449944113) (lf 113260167282716)) (node (node (lf 103914654638229) (lf 1044957723055947856) (lf 103914654638229) (lf 103914654638229)) (node (lf 8781650092566125297862) (lf 891820483057057840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105535) (lf 117661971955796)) (node (node (lf 1035927981128999046) (lf 8560172030501967134728) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134704738771093) (lf 7674728343549600366652) (lf 134704738771093) (lf 134704738771093)) (lf 3391803) (lf 74773166784520)))) (node (node (node (node (lf 80273610948740) (lf 122608700391436) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160329) (lf 81370034634764) (lf 128105521160329) (lf 128105521160329)) (node (lf 8191327264458147414166) (lf 9002947964452679057476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293511)) (node (node (lf 5301985295) (lf 1044940128319766570) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 1098959680723877908) (lf 4362543159) (lf 4362543159)) (lf 942187) (lf 6420223621556246741008)) (node (node (lf 1237015) (lf 107758515617860) (lf 1237015) (lf 1237015)) (node (lf 1459221260487139332) (lf 7969903258232626429990) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 2007157) (lf 100066832859176)) (node (node (lf 1826971) (lf 134155384815708) (lf 1826971) (lf 1826971)) (node (lf 12470512453668838203410) (lf 1098993765584617520) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 3211529) (lf 123159127523406))) (node (node (node (lf 2617319431) (lf 127556167467020) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 909828284765110284) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034163412) (lf 7969930299621600002122) (lf 15034163412) (lf 15034163412)) (lf 3277139)) (node (node (lf 44531361882121) (lf 122609640030256) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924949019) (lf 7969840197942238478356) (lf 67623924949019) (lf 67623924949019)) (lf 15638257863) (lf 105562780467216)) (node (node (lf 5972860937) (lf 1044943978019749958) (lf 5972860937) (lf 5972860937)) (node (lf 126457663250566) (lf 8560199070791429079082) (lf 126457663250566) (lf 126457663250566)) (lf 7986913337) (lf 119858445107246)) (node (node (lf 10805813393) (lf 6936642379230459625480) (lf 10805813393) (lf 10805813393)) (node (lf 51133264076883) (lf 7748515317645549535288) (lf 51133264076883) (lf 51133264076883)) (lf 3522841) (lf 107764958093380))) (node (node (node (lf 2751602697) (lf 936830091722743828) (lf 2751602697) (lf 2751602697)) (node (lf 4362477609) (lf 972888576092618764) (lf 4362477609) (lf 4362477609)) (node (lf 6241869853) (lf 1044949469739319376) (lf 6241869853) (lf 6241869853)) (lf 3473761)) (node (node (lf 1543675923) (lf 1004410481391730744) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 909808494763917332) (lf 4362575901) (lf 4362575901)) (lf 8255266891) (lf 8264898035527627112476)) (node (node (lf 14698373275) (lf 1099000918181838922) (lf 14698373275) (lf 14698373275)) (node (lf 1663173) (lf 101161244229680) (lf 1663173) (lf 1663173)) (lf 7852499005) (lf 1523770)) (node (node (lf 10847144907794660253702) (lf 1044909887320358920) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 64327672045637) (lf 7969930289725995352120) (lf 64327672045637) (lf 64327672045637)) (lf 3162411) (lf 891817738707189768))) (node (node (node (lf 11476787339) (lf 860288695038050342) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322962) (lf 747678905225494548) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 12986944728738600517712) (lf 3449251)) (node (node (lf 14161436819) (lf 972882535489667132) (lf 14161436819) (lf 14161436819)) (node (lf 35738222010417) (lf 1098959680724238356) (lf 35738222010417) (lf 35738222010417)) (lf 1657385142991847472) (lf 7896134290838605381660)) (node (node (lf 103364831715482) (lf 1004421478253002834) (lf 103364831715482) (lf 103364831715482)) (node (lf 8781650092016033906830) (lf 972885277557686320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056383) (lf 105565330604086)) (node (node (lf 3825541159) (lf 936823495458422792) (lf 3825541159) (lf 3825541159)) (node (lf 1098997070630109332) (lf 9002893916859104002108) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3408193) (lf 1098983321566609416))))) (node (node (node (node (node (lf 90117) (lf 105014769303564) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 1098953083654471688) (lf 3825606697) (lf 3825606697)) (node (lf 48934106587207) (lf 8560226102284798001212) (lf 48934106587207) (lf 48934106587207)) (lf 3547567)) (node (node (lf 9887580933094851559428) (lf 105014769352746) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 9002758786880050085908) (lf 101717107957927) (lf 101717107957927)) (lf 123709622460577) (lf 3391869)) (node (node (lf 46731190509587) (lf 909834883244310596) (lf 46731190509587) (lf 46731190509587)) (node (lf 141300197728441) (lf 882796790993518630) (lf 141300197728441) (lf 141300197728441)) (lf 7718199347) (lf 8265105201110486532124)) (node (node (lf 188431) (lf 1099000918718709842) (lf 188431) (lf 188431)) (node (lf 6510223377) (lf 972886377069330480) (lf 6510223377) (lf 6510223377)) (lf 9445859000902036996286) (lf 8265105217603160948794))) (node (node (node (lf 1409392645) (lf 111057050353676) (lf 1409392645) (lf 1409392645)) (node (lf 127555698237576) (lf 936842186350477324) (lf 127555698237576) (lf 127555698237576)) (node (lf 5973401685) (lf 8560262135479863541828) (lf 5973401685) (lf 5973401685)) (lf 3260747)) (node (node (lf 11745222795) (lf 107764957872176) (lf 11745222795) (lf 11745222795)) (node (lf 532537) (lf 7453313349478921994260) (lf 532537) (lf 532537)) (lf 7047258181) (lf 95667175669776)) (node (node (lf 5838921751) (lf 1098986069003329604) (lf 5838921751) (lf 5838921751)) (node (lf 1468229559387799623) (lf 882798990016774186) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16443654356) (lf 113260972589096)) (node (node (lf 8191210140627507527822) (lf 882780298318807048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410819158163) (lf 1099005860212703280) (lf 120410819158163) (lf 120410819158163)) (lf 3293453) (lf 123159664394326))) (node (node (node (lf 9597689991) (lf 105013292957716) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 1044936275599491084) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 9002956974950468698186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3539287)) (node (node (lf 82209907429036952849072140) (lf 12818546736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816351084699) (lf 7969876226739257507860) (lf 102816351084699) (lf 102816351084699)) (lf 16577781927) (lf 116557896908816)) (node (node (lf 10330573028833030750216) (lf 1004418179181199434) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1486246157188972619) (lf 828760191729549360) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7047159865) (lf 7896071250339426730030)) (node (node (lf 15101075617) (lf 747672308155727880) (lf 15101075617) (lf 15101075617)) (node (lf 64327672045651) (lf 7453376419664914595896) (lf 64327672045651) (lf 64327672045651)) (lf 3490079) (lf 666607518017028104))) (node (node (node (lf 79174032212100) (lf 945837291984273428) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284424723) (lf 114355383959564) (lf 32439284424723) (lf 32439284424723)) (node (lf 1826911) (lf 1044950569250947154) (lf 1826911) (lf 1826911)) (lf 3309923)) (node (node (lf 3422773267) (lf 936849883938816056) (lf 3422773267) (lf 3422773267)) (node (lf 105565801365660) (lf 936830092528189460) (lf 105565801365660) (lf 105565801365660)) (lf 909359) (lf 1277980)) (node (node (lf 51129505521677) (lf 972891875097378896) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535523106831) (lf 909830483788398640) (lf 44535523106831) (lf 44535523106831)) (lf 974943) (lf 1687630)) (node (node (lf 100616656707719) (lf 8560117987306438590472) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704738771155) (lf 945857082992246840) (lf 134704738771155) (lf 134704738771155)) (lf 3244337) (lf 936823495659749384)))) (node (node (node (node (lf 1161938600137375748) (lf 105015306240012) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046897705) (lf 846758097832804364) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748167) (lf 1044938474623041596) (lf 119311441748167) (lf 119311441748167)) (lf 3260741)) (node (node (lf 1206980094371930116) (lf 1004410480452206634) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135802102669479) (lf 846758097833033748) (lf 135802102669479) (lf 135802102669479)) (lf 1153045214564843680) (lf 3441023)) (node (node (lf 117108525670533) (lf 1004417079266902084) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231151776) (lf 1098969576328527910) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16443662515) (lf 100066832859176)) (node (node (lf 1319063) (lf 1044953867785855064) (lf 1319063) (lf 1319063)) (node (lf 123709085573265) (lf 1098989367538040880) (lf 123709085573265) (lf 123709085573265)) (lf 3187075) (lf 123158187999296))) (node (node (node (lf 4630683653) (lf 122609505796108) (lf 4630683653) (lf 4630683653)) (node (lf 12550791339) (lf 107756703318028) (lf 12550791339) (lf 12550791339)) (node (lf 729173) (lf 7969903275824812474438) (lf 729173) (lf 729173)) (lf 3457359)) (node (node (lf 13892968591) (lf 108858027065392) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897448) (lf 828743701471100948) (lf 105565532897448) (lf 105565532897448)) (lf 827461) (lf 100065222246416)) (node (node (lf 14429642887) (lf 1004413780866187334) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504854511622) (lf 7453313361573549899818) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7986667575) (lf 123156577386536)) (node (node (lf 6509830173) (lf 945830694041518088) (lf 6509830173) (lf 6509830173)) (node (lf 133605092909203) (lf 7674692312553558081592) (lf 133605092909203) (lf 133605092909203)) (lf 3178773) (lf 8265123242996786741326))) (node (node (node (lf 11208351879) (lf 882810540257738772) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 936856480001851404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999919527894007962) (lf 1098989367538188362) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244381)) (node (node (lf 87970662170760) (lf 882810542271004722) (lf 87970662170760) (lf 87970662170760)) (node (lf 9224227824150620029082) (lf 7674737328758622568468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 860201) (lf 7896134284241535614992)) (node (node (lf 10537361547) (lf 1004421477716131914) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694858) (lf 846777889042399280) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1007707) (lf 123156980039726)) (node (node (lf 160535408869380) (lf 7453250292487068925960) (lf 160535408869380) (lf 160535408869380)) (node (lf 64327135158293) (lf 9002902921859335503928) (lf 64327135158293) (lf 64327135158293)) (lf 3227941) (lf 105012487651336))) (node (node (node (lf 92368641532036) (lf 1004421474092253204) (lf 92368641532036) (lf 92368641532036)) (node (lf 133603213631667) (lf 1044950569250865164) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 1098997064119582808) (lf 778319) (lf 778319)) (lf 3375473)) (node (node (lf 10403094675) (lf 1044940129259290680) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 945837291782946836) (lf 516151) (lf 516151)) (lf 16040714415) (lf 7084369465202851627036)) (node (node (lf 51131384569869) (lf 122609505894480) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405666967751) (lf 103360267518000) (lf 131405666967751) (lf 131405666967751)) (lf 2105591) (lf 1835104)) (node (node (lf 819750800968704134) (lf 9002857859474782650376) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134704470319253) (lf 9002983986652628320312) (lf 134704470319253) (lf 134704470319253)) (lf 3424567) (lf 972852292678778888)))) (node (node (node (node (lf 1138823) (lf 103360468844556) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 936830091722391564) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116164807) (lf 7969930296323065118788) (lf 135804116164807) (lf 135804116164807)) (lf 3211591)) (node (node (lf 5301739535) (lf 1004418177033715754) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 945837291111579668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942181) (lf 6198808649475800924176)) (node (node (lf 116558232961156) (lf 972885278027612228) (lf 116558232961156) (lf 116558232961156)) (node (lf 178126521409540) (lf 8560118003799113007142) (lf 178126521409540) (lf 178126521409540)) (lf 16846315699) (lf 113260972589096)) (node (node (lf 1269911) (lf 127556167467100) (lf 1269911) (lf 1269911)) (node (lf 12470512453668972429395) (lf 1044949469739221040) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3318163) (lf 116562057658446))) (node (node (node (lf 13221666949) (lf 118753631862796) (lf 13221666949) (lf 13221666949)) (node (lf 1548459) (lf 846777889042399244) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 9002956972751445442630) (lf 123159866687700) (lf 123159866687700)) (lf 3162451)) (node (node (lf 44531361898509) (lf 114362027737136) (lf 44531361898509) (lf 44531361898509)) (node (lf 12886417576) (lf 7305757411287486660628) (lf 12886417576) (lf 12886417576)) (lf 6912794663) (lf 116557896908816)) (node (node (lf 2214764553) (lf 1004421477447696454) (lf 2214764553) (lf 2214764553)) (node (lf 127008023044231) (lf 7453376411968333201450) (lf 127008023044231) (lf 127008023044231)) (lf 16577781943) (lf 105564793733166)) (node (node (lf 4362346513) (lf 1098953083653816328) (lf 4362346513) (lf 4362346513)) (node (lf 1089990970819895442) (lf 9002857885863061717048) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3326229) (lf 8265123247394833252438))) (node (node (node (lf 13356032135) (lf 909808493555867668) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 1098987168514752524) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 972891874896052304) (lf 53332555816989) (lf 53332555816989)) (lf 3375457)) (node (node (lf 936836693155233928) (lf 122607492628530) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 7674755343157132083220) (lf 35738222026781) (lf 35738222026781)) (lf 15638249640) (lf 7084306414808068325404)) (node (node (lf 14698111123) (lf 1044946171204460618) (lf 14698111123) (lf 14698111123)) (node (lf 119860593516682) (lf 936849882931986480) (lf 119860593516682) (lf 119860593516682)) (lf 16846119099) (lf 116560447045686)) (node (node (lf 30239724199943) (lf 936823494652854280) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327403610181) (lf 909828285973217336) (lf 64327403610181) (lf 64327403610181)) (lf 3162407) (lf 882810539452432392))) (node (node (node (lf 2885804043) (lf 1044957719029415956) (lf 2885804043) (lf 2885804043)) (node (lf 133053390700723) (lf 127550328897548) (lf 133053390700723) (lf 133053390700723)) (lf 1827023) (lf 3539313)) (node (node (lf 14161207443) (lf 882808887433527356) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 8560262109091584475156) (lf 1564855) (lf 1564855)) (lf 7047094321) (lf 117658213859356)) (node (node (lf 846764701413228692) (lf 1098992666073096272) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8191291231262545068174) (lf 909834881834975280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056439) (lf 123159530176596)) (node (node (lf 1035927981531652230) (lf 909801897694150664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134704470204565) (lf 7969876248729490063420) (lf 134704470204565) (lf 134704470204565)) (lf 3522875) (lf 122604674056200)))) (node (node (node (node (lf 872488965) (lf 108864469516300) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 1044916484389896204) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798002144061571222) (lf 7969939303522319876164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3342663)) (node (node (lf 9731956875) (lf 105015306240048) (lf 9731956875) (lf 9731956875)) (node (lf 4362543159) (lf 7969795161945964691476) (lf 4362543159) (lf 4362543159)) (lf 1594336947366314084) (lf 92368640737296)) (node (node (lf 450583) (lf 122608700588100) (lf 450583) (lf 450583)) (node (lf 14295801989) (lf 9002920926362240368678) (lf 14295801989) (lf 14295801989)) (lf 958549) (lf 7084387486198430908456)) (node (node (lf 1237135) (lf 1099005867393450088) (lf 1237135) (lf 1237135)) (node (lf 120410953392339) (lf 1044953867785797680) (lf 120410953392339) (lf 120410953392339)) (lf 3293449) (lf 117661971955796))) (node (node (node (lf 4764803079) (lf 127550328922124) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 936849882931986444) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794139) (lf 936859779342139466) (lf 1794139) (lf 1794139)) (lf 3342675)) (node (node (lf 26940249612301) (lf 118753161895984) (lf 26940249612301) (lf 26940249612301)) (node (lf 94905178124558541550600218) (lf 8560136008302017871892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638257831) (lf 7822284257551779889168)) (node (node (lf 5973155861) (lf 1044957722384859206) (lf 5973155861) (lf 5973155861)) (node (lf 126458200121478) (lf 9002920928561263624234) (lf 126458200121478) (lf 126458200121478)) (lf 7986815033) (lf 123156980039726)) (node (node (lf 12953329821) (lf 7453151213295266594824) (lf 12953329821) (lf 12953329821)) (node (lf 48933972369477) (lf 7969876246530466807864) (lf 48933972369477) (lf 48933972369477)) (lf 3490077) (lf 127558314950719))) (node (node (node (lf 9740061023700435124228) (lf 936853735786283028) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670225) (lf 111056849027084) (lf 3288670225) (lf 3288670225)) (node (lf 6510321749) (lf 1098992666073071696) (lf 6510321749) (lf 6510321749)) (lf 3490145)) (node (node (lf 1812111379) (lf 891817741928415288) (lf 1812111379) (lf 1812111379)) (node (lf 12953559227) (lf 8560199058696801173524) (lf 12953559227) (lf 12953559227)) (lf 7181262891) (lf 95667980976156)) (node (node (lf 8043618171440365453450) (lf 945870283775557712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712325) (lf 1044936275599491120) (lf 1712325) (lf 1712325)) (lf 208915397509180) (lf 1572928)) (node (node (lf 10847144912192706764806) (lf 6936804508817045258248) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132995510293) (lf 936849883737489464) (lf 51132995510293) (lf 51132995510293)) (lf 3195179) (lf 1004411577682149384))) (node (node (node (lf 11476885643) (lf 936839988334166054) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 6936723450620822208532) (lf 1499191) (lf 1499191)) (lf 12986944728738600517664) (lf 3506553)) (node (node (lf 7748434236364146507923) (lf 1044940129527726140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96716463925156082222497824) (lf 9003056024455457079316) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1990771) (lf 8043708243428550230044)) (node (node (lf 103364630364308) (lf 115455097012306) (lf 103364630364308) (lf 103364630364308)) (node (lf 1712209) (lf 107758314094640) (lf 1712209) (lf 1712209)) (lf 2023663) (lf 123157516910646)) (node (node (lf 2751782921) (lf 8560226073697495678984) (lf 2751782921) (lf 2751782921)) (node (lf 9002984002601856041108) (lf 7674755365147364638780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440961) (lf 81370235961356))))) (node (node (node (node (node (lf 155653) (lf 93464864047116) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 747678904554258444) (lf 3288670217) (lf 3288670217)) (node (lf 103367511432038939215151174) (lf 9002947960054632546364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178821)) (node (node (lf 1206973497100812292) (lf 1004400584847409194) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957911) (lf 7453250299084138692628) (lf 101717107957911) (lf 101717107957911)) (lf 1153045214564909264) (lf 3416479)) (node (node (lf 5704491029) (lf 1004413780731969604) (lf 5704491029) (lf 5704491029)) (node (lf 141300197728417) (lf 936839987327270950) (lf 141300197728417) (lf 141300197728417)) (lf 16577896691) (lf 8265123215508996046876)) (node (node (lf 778263) (lf 118760074346584) (lf 778263) (lf 778263)) (node (lf 1513262256791076880) (lf 1098987168514752560) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 17248821441) (lf 113262583201856))) (node (node (node (lf 106501) (lf 122609103093772) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1098971775351734284) (lf 1400875) (lf 1400875)) (node (lf 6510288983) (lf 9002983993249698086980) (lf 6510288983) (lf 6510288983)) (lf 3293515)) (node (node (lf 13892706443) (lf 107758515421232) (lf 13892706443) (lf 13892706443)) (node (lf 466985) (lf 7674674278363839266836) (lf 466985) (lf 466985)) (lf 860261) (lf 7822203192758487072784)) (node (node (lf 12282159251) (lf 1099000917779185732) (lf 12282159251) (lf 12282159251)) (node (lf 1468220762757849094) (lf 909820588183650346) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2007252) (lf 116559507521576)) (node (node (lf 270365) (lf 891787497707765768) (lf 270365) (lf 270365)) (node (lf 133604958691475) (lf 7231970451485188653106) (lf 133604958691475) (lf 133604958691475)) (lf 3326221) (lf 123159932829786))) (node (node (node (lf 10134560903) (lf 122605479002132) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 1098979471933243404) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 972888576361168970) (lf 138003407855819) (lf 138003407855819)) (lf 3440987)) (node (node (lf 82209907429036952849072136) (lf 6376095792) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260109995) (lf 882786896999645204) (lf 138001260109995) (lf 138001260109995)) (lf 15503777959) (lf 117657408552976)) (node (node (lf 3959660571) (lf 972888576092618815) (lf 3959660571) (lf 3959660571)) (node (lf 1486237360290619402) (lf 882803388063301680) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1693418338862694456) (lf 8265006131814288850990)) (node (node (lf 1008911880453062800) (lf 6789149491433807593480) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132995624981) (lf 7674737348549831868472) (lf 51132995624981) (lf 51132995624981)) (lf 3522847) (lf 1004384089891045384))) (node (node (node (lf 756683911430455428) (lf 1004418175557320724) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1378164161762451474) (lf 1044949469739221004) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 794719) (lf 1098993765584699474) (lf 794719) (lf 794719)) (lf 3342691)) (node (node (lf 5570256915) (lf 1004418177973239864) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 8560226080294565445652) (lf 1564735) (lf 1564735)) (lf 7449731119) (lf 116558702215196)) (node (node (lf 33537050976269) (lf 1004421478118785104) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644900102929465358) (lf 936852081955274800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 909407) (lf 1736788)) (node (node (lf 127005875314855) (lf 7231970428395444469768) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311307530389) (lf 9002956965054864048184) (lf 119311307530389) (lf 119311307530389)) (lf 3162419) (lf 945860934235734024)))) (node (node (node (node (lf 1106053) (lf 97862910623756) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 882786895388639244) (lf 7046766601) (lf 7046766601)) (node (lf 119311441748119) (lf 9003056046445689634876) (lf 119311441748119) (lf 119311441748119)) (lf 3293509)) (node (node (lf 1171471) (lf 891817740988891178) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 882786895388868628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9445746397715736690848) (lf 3473791)) (node (node (lf 85771907383428) (lf 945863686705791044) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231119008) (lf 7453313359374526644262) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880275) (lf 102265856147496)) (node (node (lf 1319055) (lf 1044957723592818776) (lf 1319055) (lf 1319055)) (node (lf 15101206673) (lf 945870276460675120) (lf 15101206673) (lf 15101206673)) (lf 3219847) (lf 7896134310629814681664))) (node (node (node (lf 565253) (lf 115455096930316) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 114354578391052) (lf 11745452171) (lf 11745452171)) (node (lf 794713) (lf 9002920943954426413126) (lf 794713) (lf 794713)) (lf 3178833)) (node (node (lf 1187857) (lf 122608834625584) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 8560117993903508357140) (lf 12886417590) (lf 12886417590)) (lf 1892455) (lf 102264245534736)) (node (node (lf 14429905047) (lf 936857586962661446) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 828755796099006506) (lf 127008023109831) (lf 127008023109831)) (lf 16577880279) (lf 8265123222106065813544)) (node (node (lf 270353) (lf 972852292208394248) (lf 270353) (lf 270353)) (node (lf 1089990970954121427) (lf 7969840217733447778360) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3227925) (lf 8043744303011894837332))) (node (node (node (lf 13355835527) (lf 882786897200971796) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 972885277557686284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1126021967331868826) (lf 9003056054142271029322) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277149)) (node (node (lf 936836693155233928) (lf 1004410480989077554) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150619963546) (lf 7969885233938512265236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1908966) (lf 8043708236831480463376)) (node (node (lf 12550643867) (lf 111057050501194) (lf 12550643867) (lf 12550643867)) (node (lf 14698537163) (lf 882806686598234160) (lf 14698537163) (lf 14698537163)) (lf 1007675) (lf 8265105211006091182126)) (node (node (lf 160535408869380) (lf 828737101985349640) (lf 160535408869380) (lf 160535408869380)) (node (lf 51133264076869) (lf 7674755362948341383224) (lf 51133264076869) (lf 51133264076869)) (lf 3260709) (lf 74773166424072))) (node (node (node (lf 1138699) (lf 81370236551188) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 1098993765584617484) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843423) (lf 9003056061838852423768) (lf 1843423) (lf 1843423)) (lf 3457393)) (node (node (lf 12013707411) (lf 1044957721445335096) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 8560235087493820203028) (lf 516143) (lf 516143)) (lf 131407076245678) (lf 105563585773596)) (node (node (lf 85837127663781805736280084) (lf 1044949475577888848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405532717255) (lf 1044938474622779440) (lf 131405532717255) (lf 131405532717255)) (lf 2105583) (lf 116562057658446)) (node (node (lf 1035927981531660455) (lf 7674728314962298044424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 134704738771141) (lf 1044936275599786040) (lf 134704738771141) (lf 134704738771141)) (lf 3506487) (lf 1004421473286946824)))) (node (node (node (node (lf 1204359) (lf 107764957872140) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 945837291111350284) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211661586583) (lf 936856480807256132) (lf 118211661586583) (lf 118211661586583)) (lf 3227975)) (node (node (lf 5301723147) (lf 972882534281707562) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 972858889278455828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876647) (lf 85771570872336)) (node (node (lf 954848892909928580) (lf 1004421477313478724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 178127595151364) (lf 9002857875967457067046) (lf 178127595151364) (lf 178127595151364)) (lf 16309182643) (lf 116559507521576)) (node (node (lf 1269903) (lf 127550328922204) (lf 1269903) (lf 1269903)) (node (lf 12470404365078758055954) (lf 1098992666072973360) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 3326211) (lf 117661569302606))) (node (node (node (lf 107762072748165) (lf 122610042732556) (lf 107762072748165) (lf 107762072748165)) (node (lf 1540266) (lf 882806686598234124) (lf 1540266) (lf 1540266)) (node (lf 14564376788) (lf 972886377337913414) (lf 14564376788) (lf 14564376788)) (lf 3195219)) (node (node (lf 18143082815497) (lf 114355585286192) (lf 18143082815497) (lf 18143082815497)) (node (lf 1531963) (lf 7453331363877431509012) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 123154966773776)) (node (node (lf 5972959253) (lf 108858027245638) (lf 5972959253) (lf 5972959253)) (node (lf 126458200178887) (lf 7674755355251759988778) (lf 126458200178887) (lf 126458200178887)) (lf 16577650871) (lf 1425454)) (node (node (lf 6509830161) (lf 666607514862911496) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113170) (lf 7453367412465659838520) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3424537) (lf 122605479125012))) (node (node (node (lf 7305658333200028598407) (lf 909808494965243924) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 936859778536783884) (lf 4362477615) (lf 4362477615)) (node (lf 6241869909) (lf 8560262142076933308496) (lf 6241869909) (lf 6241869909)) (lf 3408225)) (node (node (lf 114359947894920) (lf 1044957721042681906) (lf 114359947894920) (lf 114359947894920)) (node (lf 4362575931) (lf 7748542319452104507412) (lf 4362575931) (lf 4362575931)) (lf 1908904) (lf 92369446043676)) (node (node (lf 12550627467) (lf 1044957722653294666) (lf 12550627467) (lf 12550627467)) (node (lf 14027415749) (lf 945857082320945200) (lf 14027415749) (lf 14027415749)) (lf 138004951417018) (lf 119858981978166)) (node (node (lf 10846928735012546469894) (lf 972852292208689160) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933972254741) (lf 9002920936257845018680) (lf 48933972254741) (lf 48933972254741)) (lf 3211559) (lf 882780300131205128))) (node (node (node (lf 5033385995) (lf 1098983322371915796) (lf 5033385995) (lf 5033385995)) (node (lf 133053122240658) (lf 134148203970572) (lf 133053122240658) (lf 133053122240658)) (lf 1843297) (lf 3252619)) (node (node (lf 12013756563) (lf 1004410481660166204) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 9002983966861419020308) (lf 1564847) (lf 1564847)) (lf 202317522337872) (lf 119857237147676)) (node (node (lf 87971467575444) (lf 972892981051457618) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092566125297806) (lf 936856480001851440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056431) (lf 123159932829786)) (node (node (lf 1384489) (lf 9002920909869565952008) (lf 1384489) (lf 1384489)) (node (lf 1098997070630109380) (lf 882808887232200764) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3350935) (lf 1044940126038065160)))) (node (node (node (node (lf 1409359877) (lf 108858027065356) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237606) (lf 1098959680723648524) (lf 127555698237606) (lf 127555698237606)) (node (lf 9076798002144061472918) (lf 945863680062013508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162443)) (node (node (lf 9731956871) (lf 101159298072624) (lf 9731956871) (lf 9731956871)) (node (lf 3825655849) (lf 6936804515414115024916) (lf 3825655849) (lf 3825655849)) (lf 1990887) (lf 7084306408210998558736)) (node (node (lf 712727) (lf 1044942878508122180) (lf 712727) (lf 712727)) (node (lf 14228693124) (lf 7969930279830390702118) (lf 14228693124) (lf 14228693124)) (lf 16443654356) (lf 102265856147496)) (node (node (lf 1564823) (lf 666607512983797768) (lf 1564823) (lf 1564823)) (node (lf 133605092925651) (lf 1098997064119550000) (lf 133605092925651) (lf 133605092925651)) (lf 3178765) (lf 119860995244116))) (node (node (node (lf 2617368583) (lf 127558314950668) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 945857082320945164) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133398278219) (lf 9002947967751213940810) (lf 51133398278219) (lf 51133398278219)) (lf 3424599)) (node (node (lf 44532435656717) (lf 118760074313776) (lf 44532435656717) (lf 44532435656717)) (node (lf 103916399648939) (lf 9002857866071852417044) (lf 103916399648939) (lf 103916399648939)) (lf 16040911047) (lf 7896071233846752313360)) (node (node (lf 5973155849) (lf 936859785985917002) (lf 5973155849) (lf 5973155849)) (node (lf 1035945575865442438) (lf 7969930282029413957674) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7852597337) (lf 7084369475098456277038)) (node (node (lf 15100813469) (lf 7674512142180183867400) (lf 15100813469) (lf 15100813469)) (node (lf 64327403610195) (lf 882806688208945208) (lf 64327403610195) (lf 64327403610195)) (lf 3359007) (lf 105012487356424))) (node (node (node (lf 92918464454791) (lf 936830092729516052) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362477585) (lf 1098989367538040844) (lf 4362477585) (lf 4362477585)) (node (lf 6510321693) (lf 9003056057440805912656) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 3422724115) (lf 909828284765167672) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187741) (lf 9002920916466635718676) (lf 106115557187741) (lf 106115557187741)) (lf 13355992209000575352874) (lf 100066027552796)) (node (node (lf 1286173) (lf 945870277333106768) (lf 1286173) (lf 1286173)) (node (lf 13960298692) (lf 1098979471933243440) (lf 13960298692) (lf 13960298692)) (lf 208915397312572) (lf 116561118134336)) (node (node (lf 100617059377319) (lf 7231952413996934955016) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045589) (lf 8560226100085774745656) (lf 64327672045589) (lf 64327672045589)) (lf 3309867) (lf 909832137216704520))) (node (node (node (lf 13624500363) (lf 1004421475300212774) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 7453232284685629177876) (lf 31339772796967) (lf 31339772796967)) (lf 12986944728738600452128) (lf 3539321)) (node (node (lf 1220629) (lf 891820491177246788) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779568160) (lf 7453250308979743342630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852679251) (lf 8043735265026314502172)) (node (node (lf 103364831715476) (lf 122609640112210) (lf 103364831715476) (lf 103364831715476)) (node (lf 6510223439) (lf 1044942872669356080) (lf 6510223439) (lf 6510223439)) (lf 2023615) (lf 8043708257722201391158)) (node (node (lf 7046766631) (lf 972852292477452296) (lf 7046766631) (lf 7046766631)) (node (lf 1098995421161226388) (lf 7748569363040101335100) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473729) (lf 122605478772748))))) (node (node (node (node (node (lf 155655) (lf 12818186252) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 81367081844748) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151126) (lf 8560262131081817030716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195205)) (node (node (lf 1206980094371930122) (lf 882810541734133802) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669491) (lf 7969759133148945661972) (lf 135802102669491) (lf 135802102669491)) (lf 1013431976446263456) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 936856480001851455) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 869299194305118368) (lf 972868784883105830) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846332147) (lf 7084333443002902364200)) (node (node (lf 86441664369572614215221262) (lf 118753631895640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101206735) (lf 936859778536783920) (lf 15101206735) (lf 15101206735)) (lf 17248813248) (lf 116561118134336))) (node (node (node (lf 4630618117) (lf 114362027737100) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966160039946) (lf 101158828245004) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6510288983) (lf 1098986069003305028) (lf 6510288983) (lf 6510288983)) (lf 3342667)) (node (node (lf 11745222791) (lf 122608700391472) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 7748461254658811691028) (lf 106115288719529) (lf 106115288719529)) (lf 7852564549) (lf 7895990169053459496976)) (node (node (lf 14429642899) (lf 909835989198389318) (lf 14429642899) (lf 14429642899)) (node (lf 1468229558850871302) (lf 936842186350526506) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 974935) (lf 117659019165736)) (node (node (lf 2214830097) (lf 909801896485683208) (lf 2214830097) (lf 2214830097)) (node (lf 133605361377491) (lf 7969939293626715226162) (lf 133605361377491) (lf 133605361377491)) (lf 3457297) (lf 8043744299713359953998))) (node (node (node (lf 11208302727) (lf 1004400583371014164) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 882808885621522444) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855771) (lf 9002983996548232970314) (lf 138003407855771) (lf 138003407855771)) (lf 3539291)) (node (node (lf 114908697059465) (lf 127556167467056) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010609527555859234970) (lf 9002893894868871446548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9076870068535266164902) (lf 119856431841296)) (node (node (lf 6107144219) (lf 972888583004946506) (lf 6107144219) (lf 6107144219)) (node (lf 1486246156383641610) (lf 936846584397054000) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 1693418338057388088) (lf 113261375242286)) (node (node (lf 19596115972) (lf 7674593206973476683784) (lf 19596115972) (lf 19596115972)) (node (lf 64327135158341) (lf 7748524324844804292664) (lf 64327135158341) (lf 64327135158341)) (lf 3178789) (lf 1004393985495842824))) (node (node (node (lf 92368171745412) (lf 972882532805312532) (lf 92368171745412) (lf 92368171745412)) (node (lf 1378164162030886930) (lf 1098992666072973324) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 778331) (lf 9003056058540317540434) (lf 778331) (lf 778331)) (lf 3457387)) (node (node (lf 5570453523) (lf 1004421476508172344) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 9002947938064399990804) (lf 532543) (lf 532543)) (lf 16040911055) (lf 119857237147676)) (node (node (lf 51129237020685) (lf 114362027835472) (lf 51129237020685) (lf 51129237020685)) (node (lf 100949364644900102929432590) (lf 945859281344233520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 14093861976347205419070) (lf 1753174)) (node (node (lf 100617059360903) (lf 7674692286165279014920) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704470319301) (lf 972878680756518968) (lf 134704470319301) (lf 134704470319301)) (lf 3195187) (lf 1004418174752014344)))) (node (node (node (node (lf 1138821) (lf 105015708942348) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 891794094777597964) (lf 57728186064937) (lf 57728186064937)) (node (lf 135804250415303) (lf 7674737355146901635140) (lf 135804250415303) (lf 135804250415303)) (lf 3342661)) (node (node (lf 1140973579) (lf 1004413778987139114) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 891794094777827348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 843877) (lf 3506559)) (node (node (lf 954848892909928580) (lf 945863680263340100) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 7674674288259443916838) (lf 1613893) (lf 1613893)) (lf 16577880243) (lf 105564391079976)) (node (node (lf 1564833) (lf 1098997069152944216) (lf 1564833) (lf 1564833)) (node (lf 123159329751184) (lf 972891874627551280) (lf 123159329751184) (lf 123159329751184)) (lf 3260675) (lf 8043708263219759530048))) (node (node (node (lf 10000343173) (lf 122609640030220) (lf 10000343173) (lf 10000343173)) (node (lf 12550758539) (lf 118753161773068) (lf 12550758539) (lf 12550758539)) (node (lf 123709622509781) (lf 7969930297422576746566) (lf 123709622509781) (lf 123709622509781)) (lf 3211601)) (node (node (lf 9346855575561) (lf 111063492804656) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416630952) (lf 9002839851673342902292) (lf 12416630952) (lf 12416630952)) (lf 7047274567) (lf 105562780467216)) (node (node (lf 963870385950048390) (lf 936857580520210502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 7453367404769078444074) (lf 118211393151111) (lf 118211393151111)) (lf 16577880247) (lf 100067235512366)) (node (node (lf 532513) (lf 74772964802568) (lf 532513) (lf 532513)) (node (lf 981902380739747986) (lf 846777891189915704) (lf 981902380739747986) (lf 981902380739747986)) (lf 3277077) (lf 8265105231896812109908))) (node (node (node (lf 11208417415) (lf 1004410478975811604) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 107758314094604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1126021967331803290) (lf 7969939310119389642832) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293533)) (node (node (lf 114358941237384) (lf 1004413779524010034) (lf 114358941237384) (lf 114358941237384)) (node (lf 9224227823600260169882) (lf 8560181044298291658772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638249640) (lf 8265105194513416765456)) (node (node (lf 14698127515) (lf 122609103241290) (lf 14698127515) (lf 14698127515)) (node (lf 13893197963) (lf 891813885987192880) (lf 13893197963) (lf 13893197963)) (lf 16846315739) (lf 105565330604086)) (node (node (lf 19596607492) (lf 846751500763267080) (lf 19596607492) (lf 19596607492)) (node (lf 64327672078421) (lf 7748542339243313807416) (lf 64327672078421) (lf 64327672078421)) (lf 3309861) (lf 860285394489851912))) (node (node (node (lf 2885787659) (lf 122605479362580) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 118753430536204) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 1099005860212703324) (lf 1827035) (lf 1827035)) (lf 3482023)) (node (node (lf 14161191059) (lf 1098983324787834936) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 9002956945263654748180) (lf 1581247) (lf 1581247)) (lf 7449944145) (lf 8265006121918684200988)) (node (node (lf 103914386186389) (lf 1044949469739343952) (lf 103914386186389) (lf 103914386186389)) (node (lf 113813078204559) (lf 1098981670956531760) (lf 113813078204559) (lf 113813078204559)) (lf 2105567) (lf 123159127523406)) (node (node (lf 1035923583082487942) (lf 7969876220142187741192) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119311307415701) (lf 1098979471933538360) (lf 119311307415701) (lf 119311307415701)) (lf 3522871) (lf 105012488011784)))) (node (node (node (node (lf 1204363) (lf 107758515421196) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 972858889278226444) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571270) (lf 8560226106682844512324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260743)) (node (node (lf 5301723143) (lf 122606955757610) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 81370034864148) (lf 1515577) (lf 1515577)) (lf 942183) (lf 85771570872336)) (node (node (lf 116558702747780) (lf 107764958068804) (lf 116558702747780) (lf 116558702747780)) (node (lf 1459221260487139332) (lf 7674728331454972461094) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 9224480056519836713138) (lf 123156577386536)) (node (node (lf 1564827) (lf 127558314950748) (lf 1564827) (lf 1564827)) (node (lf 12470512451469814947858) (lf 115454895603760) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3178761) (lf 119860592590926))) (node (node (node (lf 1105927) (lf 6376095756) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 891813885987192844) (lf 1433647) (lf 1433647)) (node (lf 15034163414) (lf 1098987168514932806) (lf 15034163414) (lf 15034163414)) (lf 3227987)) (node (node (lf 26939175837705) (lf 115455096930352) (lf 26939175837705) (lf 26939175837705)) (node (lf 33539064487979) (lf 7674692292762348781588) (lf 33539064487979) (lf 33539064487979)) (lf 16577798375) (lf 7084369458605781860368)) (node (node (lf 3825377289) (lf 122608834805830) (lf 3825377289) (lf 3825377289)) (node (lf 117661570228358) (lf 7969903260431649685546) (lf 117661570228358) (lf 117661570228358)) (lf 7986913385) (lf 116559910174766)) (node (node (lf 6510092321) (lf 6789068426640514777096) (lf 6510092321) (lf 6510092321)) (node (lf 1744981) (lf 7674728341350577111096) (lf 1744981) (lf 1744981)) (lf 3490073) (lf 12818571312))) (node (node (node (lf 1122313) (lf 1004413777510744084) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 945866977925742604) (lf 3288719377) (lf 3288719377)) (node (lf 51133398294557) (lf 9002983999846767853648) (lf 51133398294557) (lf 51133398294557)) (lf 3440993)) (node (node (lf 1204243) (lf 882806688410271800) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 7969903248337021779988) (lf 4094124061) (lf 4094124061)) (lf 7449960523) (lf 8043537106642709839900)) (node (node (lf 14698111115) (lf 1098989367538212938) (lf 14698111115) (lf 14698111115)) (node (lf 1712331) (lf 972878680487821360) (lf 1712331) (lf 1712331)) (lf 8255348829) (lf 123157516910646)) (node (node (lf 10847144912193109426215) (lf 74772965097480) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 64327403610133) (lf 7748569360841078079544) (lf 64327403610133) (lf 64327403610133)) (lf 3309863) (lf 1004410478170505224))) (node (node (node (lf 5033517067) (lf 1099000914557960212) (lf 5033517067) (lf 5033517067)) (node (lf 133053390676114) (lf 1099005860212703244) (lf 133053390676114) (lf 133053390676114)) (lf 53332555800657) (lf 3424633)) (node (node (lf 14161240211) (lf 936853738470637628) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1044916484390486036) (lf 1581121) (lf 1581121)) (lf 202317522141232) (lf 123155772080156)) (node (node (lf 846764701413228692) (lf 972892974609006674) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8781650092566125265038) (lf 945863679390810160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056415) (lf 102266795671606)) (node (node (lf 3288670247) (lf 7969930263337716285448) (lf 3288670247) (lf 3288670247)) (node (lf 972894631594852500) (lf 8560172059089269456956) (lf 972894631594852500) (lf 972894631594852500)) (lf 3375425) (lf 1044957718224109576)))) (node (node (node (node (lf 73733) (lf 122608834625548) (lf 73733) (lf 73733)) (node (lf 127554691580040) (lf 828753594659684364) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798001593970114710) (lf 9002956971651933814852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195211)) (node (node (lf 11745239183) (lf 105015708942384) (lf 11745239183) (lf 11745239183)) (node (lf 466999) (lf 7231952420594004721684) (lf 466999) (lf 466999)) (lf 1982694) (lf 92368640737296)) (node (node (lf 3691175955) (lf 1044957722250641476) (lf 3691175955) (lf 3691175955)) (node (lf 1630279) (lf 8560226090190170095654) (lf 1630279) (lf 1630279)) (lf 2007282) (lf 105564391079976)) (node (node (lf 1564815) (lf 828737101985054728) (lf 1564815) (lf 1564815)) (node (lf 118211795902611) (lf 127550328897584) (lf 118211795902611) (lf 118211795902611)) (lf 3195149) (lf 123159530176596))) (node (node (node (lf 4764917767) (lf 134148203995148) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 972878680487821324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278171) (lf 7969939306820854759498) (lf 51133398278171) (lf 51133398278171)) (lf 3473751)) (node (node (lf 44533509398541) (lf 118753631862832) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916399648923) (lf 7674728321559367811092) (lf 103916399648923) (lf 103916399648923)) (lf 16040911015) (lf 8265006115321614434320)) (node (node (lf 10330573015638220111880) (lf 936859779543466058) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1663051) (lf 8560226092389193351210) (lf 1663051) (lf 1663051)) (lf 7852597305) (lf 105564793733166)) (node (node (lf 12953329809) (lf 666607517815701512) (lf 12953329809) (lf 12953329809)) (node (lf 48933972369429) (lf 8560172056890246201400) (lf 48933972369429) (lf 48933972369429)) (lf 3440927) (lf 74773166129160))) (node (node (node (lf 92918464454789) (lf 1004417076045676564) (lf 92918464454789) (lf 92918464454789)) (node (lf 11215908654132681310224) (lf 945870276460675084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820701) (lf 972892974407680082) (lf 6241820701) (lf 6241820701)) (lf 3539297)) (node (node (lf 5570207763) (lf 909828286174543928) (lf 5570207763) (lf 5570207763)) (node (lf 12685107357) (lf 7748569341049868779540) (lf 12685107357) (lf 12685107357)) (lf 1957999) (lf 102265050841116)) (node (node (lf 51129237069845) (lf 972891874627551295) (lf 51129237069845) (lf 51129237069845)) (node (lf 1695823) (lf 882808885621522480) (lf 1695823) (lf 1695823)) (lf 1007711) (lf 119859653066816)) (node (node (lf 96218610196615) (lf 7674674271766769500168) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135043605) (lf 9002947957855609290808) (lf 64327135043605) (lf 64327135043605)) (lf 3326251) (lf 909801897895477256))) (node (node (node (lf 909820593553129611) (lf 122606687322150) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407855638) (lf 7674593213570546450452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12986944728738332016672) (lf 3187075)) (node (node (lf 1946329107) (lf 891820484734795844) (lf 1946329107) (lf 1946329107)) (node (lf 11806208975238779502624) (lf 828753594659766310) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7852679219) (lf 8265096193911231774748)) (node (node (lf 778273) (lf 1044957723190165586) (lf 778273) (lf 778273)) (node (lf 53331750412305) (lf 1098986069003108400) (lf 53331750412305) (lf 53331750412305)) (lf 1958111) (lf 105565599039546)) (node (node (lf 31339370061863) (lf 8560262102494514708488) (lf 31339370061863) (lf 31339370061863)) (node (lf 1098997070629994644) (lf 7969930291925018607676) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3506497) (lf 91265840758796))))))
set_option maxRecDepth 524288 in
private def p21921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f2696c4bb03dd34ae25c83709a530e6c2244d2782b2154c2274cf383520bfa673c09f191d3326663847c997b19b427c46738bea19ca656c1c1071a122a64dc67108fd31d62db85fe8ce3196c3384c7189d6323a350c42f06751a4625c84d28d1f1644305468d8aba19563348654861b0bbc186468b80220ec2344c5df0b891a1e02180450345061e0c386648b53030c27b85a90ce51a1622e847a8d0717cc32f468181f2145413b467f85ea33ca33cc02319350bb61738cc884830bb412042c985ea0b2233ac25b0d4119be2368ce68bcb136c2f24111831e044232ec02b197919462528cac86030b9c180447d88ca11f2140c2eb0501180e1738c7085fb0b9c17e42fb85ce0bea300c02b18e90d9623583648b7f180c2df45f58c0618022f9c6030be517be30185ee8b73180c2dc45a98c0616a20c3c65d030d16ee32e85ba8b6f19742db400b8bea002a2e8c5f50ba116962fa85a48c9f194432745a38ca2168a26ec66f09b919b6337866c8c5719bc315463d8cf218f2334c6850d0517c634285f08cc31a2433045958d121652314c6890c511936334864c8c9719d432546318cea18c2310c6750c41178e33a85e28b4319d42d0462f8d0218ba24dc67f0935162633f85888c6719fc31945678d1a159a333c6910acd199634785668cc71a2c2b346618d0e159a26ec66709b9126e330849a8b8b199424d45c38cc6126a0c3c5c3030d17062e081868b7f17140c345bd8b7e061a2cac5bd030d002e2ca800a8b1f163c00545898b12002a15dc2e90575110e2338442880b11a4202440788d2101a204c46908110d9e235836688f3119423c4d25836e11ea186c1c30619335e2628cd699db136c6764d23837e338a66ec51519b9092e17a824a86f311cc1bc444988de11221b9c47306e50dc6239837086ef11cc1bb428f85e60a3a149c2f305250a561798294859f0bc416742c785e20b1a20fc471083d1076238841c883711c420d428d85e60a32148c2f30521105e2388416883311c420c430985de0c22183c2ef060d1136237844c889711bc225444f88de113a243c46d090d12162368484891711b424545cd88e21732654c2f3195134860a08d1f8cae16d633c85b4849b07ac0f884bf0499347601583169a37127428f46418cba19022f5c6790bd5346602984c506791c6605380a3003111ee232847a85432a5c5b5816514610a7614e82a105321c6214ec779053a1c7a68bc3cb183911fe232847e9a2b00c418e4d118cae19de33c8676937f34444df816902d626724dfc9bf02ca26ba689c4bb099d34464dc89a102ce27a2687caf9184e0f246324d0b8a2a342a686c14b02e5342e07c83b085970bc416545df8bea177a684c0ef0765341e6818d04886711c423684329a0b011c0f843ad88de11c41d64d03898612fc2c142c984560b22680c0ef0761166e328859a99ff00bc0334cfd89720ce267dca5314ba0d845334613897607b22f0c6130bc109060488240859b0bc41664cf9829a05e267bc1b901a1093e17a824e99eb0bbc0dd830699e7092c678c4e9093d08a60378228861b16141864cef99de273405c8a2699df02fc060899e8e9f0a7c151874e99db01dc1144ceb8a4a14241fb460d8ca218322d8c6510b6116ce2fa85b28aef06f42bb8569070e122a674c49d0aa932262628c8899cf16141c6848a99cb16140e1830a847f138c1768257012208fa671c09f01a133860df830a99bf11cc238833c891b161424645e580ee089a06ac67f0bc9033e06a818d019d1a8612882590d41123623681c30919337607c83b484ff0bac13f4cdb8b32181a662c2e719893366010831499af0a0c6444cd58bee334e34485e099a32c140fd89d2999f0bbc1864ccd837e03521bac47301560dd2665c09f019d332623281b7198a11f4663c5ff0cb7197432d4cc5836e0c02244c46d0911330e23782f10aa6160a660c51501f209d265fc09f02fb06fc065417b82f606240be4cbd87be03740834cbb894a073265cc4b300820ca265bc1cb196b016c659c5c90b331a042cc4cb182ba0432657c58b0c0932b610381ca995702b403145938b9e164c3068314995314d409682908c3b187433f8604994f00940e74ca582ce0222651c013001e018a18cc4a700560f7c18c4ca18796037c0834c9f8952073a2e6c535025a106a2d7c1070b9a19a42d74c9d8c3a19fc2ce4c9b82ce022a64cc1430a8e045e2db865d0cf504460c6818b049e15ec149406b822e0044088406980d600340344c97809e07c264acc910219324e24f84ed0a0e160a648c0eb01d2068a1bac4eb06e9323e17a824c8cd711cc27583788c7311cc1ba46198ca21862309c6890cd5184633f861c8b17162c30845d98cfe17622c6c58d0c3d16462c886388b1b163430945e78c4219d431b45d58baa1a042f345dd8c4a17722edc5db03b1092617a82488c4b164c31245db8baa1a042ed4c8d87de0c722e9c67f0ba5045607783e50229169e33785a68257049c0958018991704a4092801886170bbc1854c8980a607c217fc2e705fd321e02e805f00312ee664383b9079a2ee2643cbbb07822f82642c0ed1907142c13a4c818316064c0bc4c7f831a06540bc4c7d85060ab263dc49d04d607ca63cc0ed003131de025804f034515be2b7856902b2113263ac3d5062531ce00f8029004a2672638c1b705f9) (ReplayFast.packedGroup 6 0x1f3c09e886684f321e447082f305ea184c18c84a90fa212ac10b87e5097607cc00a80370b8e04dc13c87d30b120d643de80710fb91f4617982f50c2608540fa82170fa21fbc6598db886330bcc43c82f50c26085c47087e503ea0c640e647e58052007c3e043198632238443c82f305ea12ec0f9800d0c26085410b85cf0c1a1f943e887c10ff200a418a87d30f9e04ec3f448db8a120ec23e7c3ed063909e606e80df04f21f3a3f7c2f305ea184c00f81f5042a37f446d431985e621e417a861303ea0c6400f81cd06321f962e7859b05e621e417a8613003e07d410a8dfd1c3e236a18cc8e110f20bcc17a84bb03e6003430981f5042e1f0401481cd0b8e173c31985b10c1a0c643e98e23063a0edc1f087e50fde13f406f8ca108b20e62470c2f310f20bd430981f5042e23bc25488e1191a1f4c713c02d0b25323600f88e111de12a443c82f305ea12ec0f980370c2607d40e685cf0b36183402d8cd9114602dc40a48e191de12a443c82f305ea12ec0f98037001a184c0fa8215191a388c00f835b039a173c2cd805b11c204f445e80c112c1238644f80c111c1388e179887905ea184c10b87e9042a15043e848ef85e621e417a8613042e085425d81f3001a388c646801511de389c3fc813d131d389e00a800d1c4d23be4778e2787e6044a712c2f105ea3852711ce2310f20bcc17a84bb03e60054006861303ea085c3e988a3003e071c2e785a30fa604340ae8815016e38740434e2389560bcc43c82f50c2600b40fa85929c4317440e6427985e20bcc6f682790a16260270fc2f305de1d3a70ec06f00e2221c706890099b7008418b8cdb00b53856118823499db00b40fa84ab0b251a2626d868919d9236e46d889f101e00ec70a4e1b894a12ac48e463f8bd616f2315c62b0c7d386608b81408bc3095c6c985e104811d0612e82570e81385e0f980470445373e6e7875a9c2b02dc02d48eb84263712154c1f505e60bbc70a82a911d53856103820d0f95384e17882f305ea09cc138849d002a07ca490c2f105e624846f288ca9c2301bc0424e0f9bfa0bcc17a84ad095e07cc02387d89c1b0bc417a807d80fa08c2705c01f1975189626d83468bdb18942f6495b86c2259c21e895a90b7259c0b3885a9c1302dc05c88b29c0f07cc24e82789c0b10b43d94e038b22185a700c429085a1b3a6ffc83909e6201a6fec2f305ea37ee262805303e537e60388dee864712bc1914df7881637d6024833a9be701dc26d83489be301c40444def8b9e168c044473d853e1cf26f6c2f105e603e428a82789bd700cc6464de9838e379e6ef80849bcb142c1394de380de02226f0c0170225377e2d085ca8b27164c0e64ddd8a12148236fc6e105aa1b7a6edc2f31bb30bbc1564dd7895e00ec1944dd5881634026e9c40b09720cea6e8c50301ce0e5a6e7c2550e69373607781129b970fb468a487985e60bbc156874f10f137261f98dc780660c72684c5091a11371617982f51b87011c0f54d9389c6364a6d4c4291b5137060c6819502e536fe3ad82d50eb136f66de879907021b226dec38306fa1b026ddc6e305ae1d626aac5131aa915762a6855c991f006438c8c8e9b7300a40e34db7849e078424f4db58ad610726d9c1b902f136c60ac8553089936be04d809d003136b629982949b570b841854da9823a149c2034da789560c5a6d2cda5041a08145ad4da5939a081c4f145618cae196433b866d0a8e158427a45ef8bde197a0a4c29f02910a0614f811b0a520a026d1c4290f45366e096841e9a3f06c468f41438362050a0a4c11b1b3503de0a4817281e703dc07981a29b4300c40334d9f8736105a6cec00f0026019a6cdc1b1085a347a6ccc4eb01560dda669c171192117e62f885f88b83142c290423f836608fc66985f7060115be2b4856e818717040614d978736106a6cac03903b536062758d809b27095c27b4d91805e018a6c7c2df19f136360a4810902e9362e07682709b1304b420e4d87876a0ff26c2c51f07f9079e12781df03ce0aba6c1c719049d3606055824e9aff142c28f4d7d805e018c6bdc015021935e61a68d788a57048c29581869af315a42b6844f1aef065431c4d75854e333c2b5856d1a8535ce2da85bc991f08b46474d71832a113a6a1c1dd049e066c149456f82b2350c2b74d6f898a014c19d4d4785b6351a6b6c22b18e302ac6384d6b8b4a183a6b2c02f1ac935a601786870031359e6048ab907be2fca32ac65508f535961f9831c9ac703b40894d5d845e35726b0c9fb03fa271a6afc5850386122a6a4cd3b062d351e6a4822b061606240c68d469a6715d46994d5d84d200626adc1490296321a15dc145057535660a4814b00310aee16b82ba8b83169c2e04d578a5a160a6aac50f0b05354e0dd8cf89aa315b4127465b8bfe189632d847e8b8718942e14d4f8092018a6a6c5890b8e073a2d4c09109c616a26a5c45d08f9352611585690ada0b340ca8d329a8f34cc2ba82cc9a8b051415dc54d0575350e66082ca8cd319a42fc4c9b993613da68fc47f1a3e050a6a0c4ab1a7f00b469ec311039a34ee2e8860e9a73017c0674c7585fa31d40a1436799160a4a04cc09906cd34de0ee874e9a6b15440a8826f059d33ce271825519e534ce1158c8e99e733cc339c67309ed034e0e080a101a534c6134828c9a5f027c67b468d8d1a)) (q (ReplayFast.packedGroup 6 0x5d40b3835512e2033405c8696824720f43fb803d123e06440cc846f132e048c21983e107de25fc4398175087a059c37a41478b22163a091c98d11a204e421e8873112225fa06ac99b08da11c41db80d510e60f5c43c40d5876e266c2368471112225fc1de8878807b266c01e83b70c0100f6016803c812b34442a3403d933600f404a84a7062e183c2d2899708de11cc21e845912aa0d4c41e806d011100f604a899b094e0c5c30280d50c1e1eec238846308de25fc66e88d5007a21cc41c8849131900f627f85b30cba03740d281470a02099c132845908860b5c08d86450c8e17ac2f985bf050200f46a240959336129c18b860f0b66181406a87bb08e211bc450897f19ba235427f899711a220e4439865d01ba06940af826508ba11b4238846308de11cc3d987ab024636a404a863d0b7920e61f2883891a32634236847108de10a470248a19336129c18b86050c6613f41c988d108662282468c391061e231e41383f48c030f7c1e3860110e5230e1d78011063922ce1f383ac915f11c423988209153371c43948a188da11bc3d8889b884a263244cc46d08de1094382489187d220e2446c3e11a29180641c897e812f182c3004095812a025c2c4466989c2024c0c345fd84ba17f22adc6690ab5220e14a82ac8f23333c3c84879886226322fec4e103660e042fe830089f319c427c45fd997a17f243ac04700cd2186413885b906a21262368471108710b46d1483988e211bc41c43ad8a120eb241cc0ef075d209e2368471086d207e40f8d191001208602483369037128c1038d3e8dfb114437e45018a021534133480f87ce3452405c04103b1201e05f8084900712641cc47f981060d141bf846083e312740f847f582ca16bc0e747ef80e202123f2c4af00760c9a3f0c4b11b291f7614182748fb30e5c20084348f9314d46cd47c1804a007c4d147bd845e0554163468f8d1e0c5a3dcc1f70395184e0168da684f3000444a82391179075e13c85c7039a124c24782650baa075a13cc5d301aa09e2155c0e70555166e2558593805a073a24bc4ab05cb00b403942ab8a060e62039cd49039d00f6039803d00150aa621e839884f3075c24b826484c3174c0ec40e384c2038c25584a91241038e15482790b2637b407183c907be0b944c040e3855634fc071800085570bcc17782ab005a07d469e45939bda21841728875078e210c016800103ee34f2172c2f105e63792154c2791096000445181f7005237b448681cb0b9e16c42e3863301be0aa41e584fd19420e6422c891685530984490427985e20bcc6c540e383ee07e444f400190f2384c00040af80e210f41a4400181c602bc15484a504f200042c988ca8003038c1ad800084f302bc012880a800302bc43c82790552129417280010c360ca62e881c885cb0aa417284a50396171c2e786110b46183418a84f311460d6440386131c210b9615484a510f237f41728057003e072c2e385cf0b16166c2d183290f7222a43ec881a8f7312bc01d805b07020c9a194c01f10f237f4496803b00b622cc05b882685cb02bc43c82f105e60bd419488d10fc20b944484329815e0aa419484f311350ca6709887885cb08c402380171c0d09e670988d081c70aa443c81f5040e08343f240af815e09e41ad80e31bfe209a071c19f015e0d6c1ac87bd0552129443c8dfd032e038c6e28047006207d40e585c70b9e18442d182e500fe0064194806f1c22378c309892d127a216c26d80ef0692256c1a3461380de21e46fe80bf11521f7445743298552220c279889085cb02bc1ad87bd05e20bd4119823100da021404482e5017e230c0b588a081c702bc1ad87bd0552129417882f50c26083470481cb0b9e168c708808501c601b411842e592ce05ac47b40e38f7a0aa425288791bfa200c44687c9112200ec10680b9196d02be3de82a9094a21e46fe82e50fde015c10681cb0b8e173c2c5859b0c1a33643dc88fd102a1f042578e1d0652016c0d6811d0b1202bc07180e70b7e190c6d447ef8f7a0aa425281cf0f7a0aa425285cf0c1a0c542e785a310f220543e98e1d008e021404480ad122e059c6c8884a8fcb37143e547dd89b60d841a347bd803e009415484a510f2000430d85d10392082c3de4001804a00b440a88790552007c7078025000237f41ad83591036209c3ee88208f7b1ef4475880e8fbb0d8419342a9855209e40128838855321e41548dc503ea09e40e3883904f21f7444c806f004a231c2e385cf0c22168c3068085011202fc4b6835b06ae386c48e895113260c5c26d845706911f7643c82f5055209e46e281f505e208cc11888fb00da20e401281c70b9e168c044816b13250aa613c87f510720aa424887dc855309e441c87f5003e0aa43f2889909b625441ac891d039e34ec66c47e5803e09e417882f5046201b44638205016e379c0e547dd84f221e46fe89390076123c70d835b06b225b44a8836100e2163419342a984f220e43fa801f0fba072c10482a88fbb09e443c8dfd1272171c2e786110c1a336448e835b06b225b44a8836100e20d1a3ecc8791bfa1f6444680b71c1a021403889268fa3167430883468f831f4c01d88fc8c271f2c27987e08b1b16341a3431984ae097439f427991c221e417982f5097607cc006861303ea085410b87e5063212ac25481c704f2212c3e0884910ea) (q (ReplayFast.packedGroup 6 0x11c423787a108a61e8a320c433116616b4264882f007e1904023803102761804472464182721f9a2f9c47108de100c1dc87ac8553037c1544433904e1324219803f10b5177e2018dd08867177c2198827109217ca31ec04700c517ce251802b062e183c2e888c1024220d2062c25b0189177e41389150bbe17cc09c87d68be7177c413847108de17cc4888509076a00442d68047122a04ec46c86018426019a2f9c441104e245420184710ecd177e264803f103116be01485af0399170e37e86fe8b7310f440180ae8b5b16b4413887c8b5b13242d6803f100116b643f80fd08da11c40c8819908de16b43d087a308a605d437945ad88da109c3b544b18de6109437b4433876e10cc25845a18fca14de30c85ce89630edc25883ad0a6e26641eb89888a6f0f741e88990896312c41e883c512f112c64be83bf131111062648441104e12c429b81390be512c645784c90b4202b425888ad0242173c2d1803f0cf224da2d0c8af0b4224c42368473071d168645784f3115914de23884730fb634643e34503841a382a258c47108e6207a220c03f10c110160238da0868300fc3fe4321805a0c5201fc025007a129401f860f062a0d0201fc46f007e11cc1a9801700da003c19080250b4a02240ae810d10890d0601f8359114e0c86012803d094a00fc23784730242173c2d1860d06ae0d641a9831500da201c48541d982ba02220b1c0ed02190486012865081ab0d8406a411f896200e410081d8816b06dc1808cc71a4901866b58314807f00f423881910332118c239806102c621bc42b87b502ea21dc03884a10a06213c01383d9062e181430785d30c2216942d084210b7200fc1a484d709b204844288d19115e21043e28039016a08042c481db023e14dc29f85ad0281048643b886f109e0f642508027062e18143088071032206640ba8421007e0d2426c84d7068a11c423783410f420f642508027062e181419081210b110d0643b886f109e0f64237839107fa1e72090c1210f6a118c29384070c7a198a01fc5b907b2128401383170c0a162c3da847108c611bc21e844110ca337442384ff0a6e126c26b83410cca19042e18405080e00fc19345c388da11c423987a908a61be22dcc47108e612c425788411a3221422d0c8770b4200f2281c877007a140c2d0c53d10d5140e2818865087a0d6c0d0819108de217c2d08851115e18043e245a188de11cc1b087968a0711c423783e11185058e28180610b4216e4448803d02c6170c29e8979087a06840c8846f08e61e5c2ef8933115e1fb41ad89650c03033405c86c68bbf0d841ad89648b8711b42378991130610f43d2847108de10943d045b9807a256429e894b02c70fbc21940b5804e058c05a80828b5b16e4333413f9ae604fa2d0c8270b41051e2e180ae81cf08a407381468b43018401e85a1124a14f448a45a180c2140c01e84a3004e168418b86050c1e162c2e885df0a7e14f447385ad03fa32ea2d6c03d0be621f44a585ad0fda1f941b089650c02084446046018076128c2368473071e02b466d45f388e211cc43e8d191265177e42489908b5b00bc10988748b430f641e689908a07018401e89990b4225f441c85028b4301842d085ad0722231a2d6c03d13320fbc28145a1933200f421985038a7a2622030c0610a4913de33884f68a03117c22e87b080c300f41db806110ae14041f3884f0946009c18b860f0ba21944422450190de0edc43285011afe211a280c2290c7618dc2e88621015e124401281cb040e21121cbc4a5194d08a621e82aa80c300f41db83f307d60fc4030850100de16844c4897d129e246c26d84a3004e0c5c302860f0bb218cc114859311a6039c28183970016126c2018037095a337c49b45a1807a0edc1f983eb07e20184280806f0b42250c4a589050946009c18b86050c1e18cc2d684990bbe35fc46745df87d6250c1f8894b076e11c423980e7072e002c2018037066e24aa2d6c6330bb201bc1148593119e039c28183970016126c2018037095a337c49545a189b61684488843d015e189c31185df0b220aac466859304530ad411445a189b6128c01383170c0a183c30885d1015e194445c45938a16163e07682768a03222c4478893112e128c013843d062e181431982ab1afe2212039c16b0111018601e8233076e0fcc1f583f108e206440cc846f02f2018448a8911120a246c47a843d02d622643804061804a129418b84a50c1e17442c9403d807a247c255883d004e01841db80728887003c00b8cb08247182c189403d80c200f41f3897f07da26341f9887302721fdc457893b0806265c2388191033220f40ba81670de50186030891f1152018448f8433131a04e468a87f680c300f41d6897f00c20f044cb40d5808212cc193406188da11c4218879b11361e7a01ec03d123e035441e812308862634468806106b22552030c99700e222bc49d803108e211bc21e897f19ba224446a887301ba008c0b3813b020e23b42d585ad0b12168401b804101062204056821300c1110e41e846d08e206440cc846f08620f841f7899712fe21cc0ba816706b22554132c43d0de9057e237847306c210f437d4123807a247c091895504ca057c21942658246255401e891f131a0d543fb883d034211b4238819112e2033405c8e0082bf1fdc4cb883d034206440cc83ef10e6) (ReplayFast.packedGroup 6 0x2c7a35ec5150d79329e0378de8991b102c21846ef835e1bba46cc43911b210da377c1b10ddd31d657583c71589268e4d1878a93f71d145bc49c7883a210a4d6cb57173614fc5ce49a386fa1e124cdc42d0f15265e21c839f086d0fee07c83fa8f8b08ac0a682df05991a0e3e2868305751aee21086ba932728ec05b89de8e8f1a043e441db8082076a1bfc37f0e8d1a1621686849323062c24448e984ae1d2a35dc8e910850a261118289043d1a9635286ba931b2f7429e8bde93072f6462b853f18a91a9612a86a4916706dc23f40958a4e109404a46bd81f20eca355c2a30d5d0a6e14d86aa86330c6435e47458956389a3a1c04111651ade151829f0d6d04163b281050dc51afe34085cc8d7b1d1435c46a78e861af435346a98d7e1aa23a1c2570e851afe12e86be8e8709743a146bd84aa1af23a2c2550d451afe12b87448d531aa412a86be930310b4215879e8e9b10b4214874c92ff03bc1fa497983160a4a49ec9f7127a2f6243fc87f04ae1cd2447c88f12e31cd412b86b092db0a8c3ad48fb804a285a447c88f11f5249e6ad81748abb11742ae48fb8ada23ec41e8dce91f70a5c49380570ada373c47d876b085a021c3a84967845e01fa440c15511010e2e0e080a1071603424b2c29104260a5203dc07b0461249e49380ce8403174c100495b81420dca4acc09d00a9255600f8cb692a30e7c20d494f8ed611443b4494b885610a43cd494384ee220a49ec13715c124ee3808842908b062c42249318cb624c2493c389124d1bbe0d286ee924f13b44828926927309543a44937859608c2493c4bf043d15fe2c085750afe15b44934933859e0b8a498c2550e7524b6026833892570e3406749279a0607ca492c3f707fe2486284851e923f06e43da8174922b062c48a48d3854610ac0a0488b83160a42397c29f0e5d04160d2842b020a146c44545ff840a271a2ddc49d09d9050608281af05b2117c17e85fb0bfe16d42dd81409117046c29488d28b7b222c2de4917819e03443da8d8d02ea00bc6d7491583360342488c439083524361ce841a92170ce43e4416d87420d34224414182da050225ac4b5099d241625a84cc91f70a9c41e48f789ce127a320c12d11ee1f2208bc1170c8123de28a829491eb145424f48ef854e35d40ee811091db081c5f448eb86f6357a474c12b0839233620e88cd082d239e0c9841e90f3047443c46558a361c522aec6550ab9235621b88d50871239610381f71391238606f85ae91b30f8420f48d587361f22469ce190a89234609682948cf7077410e45b780920dca043c11b0292050c27985b70cf6021a467c189089923060d888c0919b049c1d948c78236347a461c207118509fe08d827e918708144fd46039992180a204c527081117b60d88281085a17b2460c4f508fd213e427821e917310e41cd8436916712cc19548ad803e140c01d8cb4915304b414948a7805a0732450c0310c79098613085c691370054031480b8966202a430c0f510c106a60d482d905f922660e0838d01a1225e01288911c21224e01280031123377c0e5488f8ada32b20c0c39b1b6105b60c0816c85d30ba40a2854d10bd222e2f5827e910b0f7c24b480790d6014c403488182a2321a43fc29f0d5521f61c6843690f306bc63a4877808a107a439c159059d21ae02981ee90cb357c6de4861857e09da2cbc59700b5217e294811b030d216e02380450529215e0d8842d08fd21462eb86191971196e0db865a909f07741564849871a10e2423cd2108fd21160cd80ca9083349466386028cb7196c301483d837e333a41ac0f30769025604a847e8117168c3f740878a52151a001c08b0006021a417c04919f920ae04f824889eb196433684f4904f0914276482580e2039a40fc189032a032a0b9c1b902e520660248338900f13ac333480386d6199a400c107001202223fec1b90195079e6788db6814f029c0f345a984ae16a2120c1b304811fde03780728feb009c18a47f3804a1fd22f0c4e30bc11fb66e28d068fcf12d424f47e1804a072a3edc02903990aa61e282a88faf128c68e47cb804e0c5a11fc25d047d0c8625583208cc7085c68941298252198a100c2010fc11f0601687c08f8f0f946ea47c58356352a337c1bf0cdd17ce1c385f28f770fac68447b58312065406847b189463362172c4ab07b60b923d7c2031b491eb625383168f5700bc08947018a6a362237fc4b5096e160a37ec5890b8e071a37dc1bb1b5509fe294827e8df3053c22646f3837a121a363c03100c519e602883368ce3064c0c581748ccf12f419c4665809a068a331c1e305250bee17d865f8cbe02e40608a2e8cbf26b405f89d485f72e3c4fb80b714c1090612982fb19aa090232ec1b9013a068a328c00103f607dc3e546479aaa09da322c4730142068a320c1af0281180632586368be70d342d6cd79091606240c6844f0aea18e20e1c1c30b0a1222220c389086702841a0c1bf01a1057e32f85f5198900fe220819103321324413843311660d0441a8979007e03f40ba84c9007e26240b3846f02be0d54132894a82bf25940af835912950d062198dc909920d0421985f30b5a1904023803102761804474464182721fca2f9c4410866132432083b9080611b4238819103321914379817501fa0fcc01f85f30f5e10f423b882506aa20aa322c40308da)))) (q (q (ReplayFast.packedGroup 6 0x121a28dc37b01a615ac242436f88c6034c1bd836f090a121c2b5818b08d6119c23487a10f2e0e7420e8301865a127a069c0d308ce11943d2851b0c0e0dec2b180d30b5a0c041db8c8c8b5b146c303837b0a9d158e1b883730aea35c22a7c449089615d46bb45478972107a28dc46b08ca034c3b7430181a6119c232877501a611ac232876f06f6181c180851b0c720dc40ca840b0895146e30383010aea34a406984650f3d0c0623484650f46034e0698e290c0e0dec2d68e2701a70c8428d80d2830b153c24f40d3809a1084217837b1abe158c235817f06f61e4c3c382a30a8e061433e80570bea0c0406080d30d85181e234846b0c0e0d343ca860708ca11ac1a6876f0c0e0d34235842f0f26146c19046079c52118c217836f8642119c1b7452d81420dda250c905099a12e41bb446388ce11943d243af88ce1e920c2c56302fe061464c436f8a361e7219ec4b70a5a127a188c0311a9d033601983e90639013630a837b06ba187c30a83210942013419e83110c0a162c19184f311560c842798809094213cc70c80b90f9a128418886050c66386c45b87b701990cf630a8e2c819b0124233846308d211942058df7104212741a6836f0f660ed407980111c1d013630389190786243c1ee884d01de205c1db846b08d211941bd8e13070a18b42c5832311fe102c3e383af093a0d346fb86cb0f520704066804d0679181e250846b08ca0f641ef883710da009c18a86050c0e162c31783230c620e1449a802f009232aa30fc6150642187c29e864b9c46244a31ac3cf1231187e30a8321094238d448988331c3202fc45f46158642119c2328e3506b21854419898712923824311861f0b22193431788050fd634541db84611c36059c4bb83e910d118561908615076e192c31686110f36382441b83dd0c691e6e1db894d07ba371c42a464b8c2a0edc68a83210c620f7431a88050f8518d66e387fa8c6320dc40287f08c2b0c843258d150c2a386c31a86370c5e188431888051c121f7a318c46b08ca218c3df46159a2a11ac2348465102620b43df879b103a0c8c30a863110c70e1406088089027345423488131c1225043ef88050c5a162c6eb879b1251204e68a86230c3e193431788050fe23454233846508c2059c3e1cdc70f85201623584651c65192e233846507de0f8432586371c3620b44bd894110c638240b386230c9a1182325c46708ca18843258e37106e208c3fd84611c5605a44028233102538de325862108ce1194704894d1c0e21523cdc40b0f3538d629e83209c6702e41c24e31804e382430e83149c5f0f6424b4e2d89e62292715c46b08ce01dc26d834a9c43388430d4e2988ce11a43d04e2788d611a43ca4e0988d6119c7044e2387b2261a70dc46708d213f41c94e1988d611941c286090621384e05f88a49c1f0704031432388d611a41914e0b84161f6a704c071068918060b388c90c021182703c16708c12326233846901be0e52190c32112ae381c316846b08ca0e14464883e9c0f11ac2338611068a01c441f4e0588d611943cc48c9817e23226ffc03b06490c86190835912450c8646484ab08d6119419086070c5e0e1412d8e269bdb0f0424b47b989561ee2301c51b0a4a31b22dec1b70c05036606d80d901ba16f2029c0531bd931de63b81f29bfb01643584ded898a0ce26f2c5310839378e6aa82729bab146c3b2450d8a2214342c146098c6218226dbc5070a0a160a0b6c54f02d936ae29384290a8d36a60e08585199d369e12e83008813047421484089a3b06d41c1847e998b0a8c6624741837205d2352c7410d49201e68e820b100d366e26085829b2b1bfc2664d8b9a1213526c4c5850df51c1e18e835c8d331c1c12e82550d311c1e38382570d3935d61c38d989ae7006438c8047049d2c4e0fb82031625358635883810ec5352e0d982fe9a93377c6f14d45989a31bc21e8c669a7f1334290c49d0a4100fe01f83709a7b2dd45c883db1521342610d8cd589761332664c49d09992a5e6848cd5199124b624e892c89ef13dc5bd8ba107be2a5a69dc065008601241bb4d1d9a3a2d6a692c335007f0cec0268638807b00fc01e46fd83f600e437e490d842a135238dc16702d62a2a369c6d305ae1c6a36cc4590db11906296890c84ff0a7c13f44e58a6a190204cc4e5013122a629a88a890d713144354b0980521bf243bc04910ed201e0fc8b08897f12fc4034d21883e10da68ec1fd15fd34660e0848a974726b42a0854317453446008801500cd342666483d307aa2a62683c49716e932ce659825104b21cfa1b6c4bd06da206266fc1930899020e0b381070012020a27bc4f715320f6454644f787ba0f6c5bf447989ee11e265bc09f019507b625f81ec84232d5c5f4821113c123964728cb68ce70a8c38f44f58ce60c0223ec4f508f9209e25f882686d712f41b584ec85ff19cc17f462580ee189266dc3bf07a23192575c3d7079e0ef457548e5840a23924e1c2091385166e2cd8d3b0641272666f8cdb041607e44e44cdb99b6278a66fc209041a07ec58941ef897e07ba66dc1fd1389336625484ab16fd33565ce83df152933265bf8b7907ae2a3265bccc9196e2762664c20d03f62c2265ec20b13b132de10681fd138532d624b8b7c99671c2412a871e884b1cac2128726963f2c7c6b04cb1885a1caa58fc20d03f6) (q (ReplayFast.packedGroup 6 0x160a114c02d09561a3c11447df840607e458347d38956229a3e6c5d303b51f0e01280711a991eee30880ae83b712cc0ed47b78b02201a062c1ad00b203123c6c57b04951d1e2a6868c8dbf317c61083c718d519ae055866a8bdf06c434285ef04fd17e616c86de835317e40d444bf9ade36044104099813201243a380691ade322404c8053097e335c3c644bf897e014c6b78c89025a026417a87b70c8a06fc65488af18e21d2c1c58d110f76161c32347bb85ea0b142c385828f6f014c1c487b48ccf3604333824e8f4310b43b5479b8712014a3c6c5f50712348a3a3cd810cce093c04f80688133026403446a384a21a8a387c50d07651b2e12b8708813332cc22080988c53053470a40998e8e0c7c365870f08ea32c40d8847f0ca618a438480990e451dbe20583fc8e97130429a8df48e8f32cc435876f0e56094443587470e961dbe1778d11009222bc2c28ce5061a0e2c16d88210cce0abc323837e8e8f1c2426a886b0e630acc2c0471b82aa259a387c37d0e451bf66098c5707be2b82346c45d03561a3237cc0491b411bae24c83928d97094439a46af8596385233ec67d0d5e096c387467d84b2097434d464b95c202fc50b463f840e301a31ac37f01f303e42e6463185c233d2316c1c101a118ae6b3862b15620f4c55e462b87aa0f5c5fc461f958e0f3c56244ff80560c52133c4ff04cd16061038b128af302fc01280711bd115c63408ca8880f027c12743658a4e10a408e838109c2024c1b2862b080d0dfe29a88d086df00bc023821700cd0b9608d863f04fd095614c825509e909e63a38ca884cb315410c8bd8839f0834456417799d6147a040c1cf000e05dc47c800105e2063c0cb82ef01020b8c45e81f71062009417280390fd235940ba408182ee23e4119889504ca073c0038581033e15c40c782f5131e12a424482790e760d641ad88310c722584037837f010109e60bb88f9046609e2132c17711f20bc4177815d05c505de132886705a20bc40c7819705de26140bb81690dbd09964c281cf000e0dbc1f982d10af2063c0cb85230a1225d42268359106205e44a3816b04c90dbe4c78559130901ce038807285cb0004119889506de22f20e7c831039e08cc44a802d00020bc417782e302ba22f46a487b8839f23e441889850c3e00b42558579032e073c6f682e50b9e25d443385a30f761fdc2278e0d1129187e4c7849707b2261201ec03d1b6d11c62388d5689a7127426946158d060dec06842ff84ba0e0417f4607813e22622fac12d0a6a32a414a85db83ba0aca0a9c1530746112a2b1c21709f32414127444385b6339215bc0530e01098e0fc81fb1399094e4e18afe844f095c2718d1d070613e20ecc35306b9000e6b5800283af12ac2528bbe810300940e78ddf0101018601380610005045e08e81171b55074e1b4882e81c702dc042408b804a022c2e7400783b2228c17882f5000e158c1188815004a005c00081f7038e171c2e785a304c6232c071844303a5075600b800f0219074e01282f505e2158c03e8df11201038e17a82f10ac601f4480807105a200040c782f305de212c686816501ba02042c4825303a61baa003c1d905e20bd4071888700fa2404118881500e220540128017114600040fb82631196089c0e381d70b8e001c2e981d484c70bc41798270844f205445182f105ea1cc400081f7004a071c13186fd0fa6089c0568ca2844f172c2f185cf0b46097c169808081c70bc417a80e311960adc39841d9914623c40ec82330002205470e8025044e010447e85d9897213320ecc8a311e2247440a80250242173c2d188151c3a0bc417781d905c5089e44380010ac607dc1134563800208e4443447399221eaa1d6c71b140e05a451441a1880632e20c8c19112360eb424b41918ac606840c8837b01a211b42398dbc8b5b0d8420187948ac70d6c4b5455f842e10121d6c46d076e157c4cc83ad12fa0eec21c89888abf0f4c1ef83c7131221bc41c897c86df08e41b7455b81be0f2c247c4fd07310dbe037822786de124424785db044d0dbe0e582610b8e12542ec822684c309840e543219a3a331c6d340d385ea13a42c1404d864201341b780d308d611a4217879485fb14241f3851c809b034c23584670f2e0dec1b7848d01a611ac17e855f0312156c026839b0f26234c3c2455f86f6121c1b742fd86f6034c235836f0de61bc2026c37b06de1234069804d0a32157c235817f08d21e3416c82a305f9156e22685690909055e0ab85ac86df3814069c0d306de0dec6bc42fd8ab60bf22a7c1bf060d146e0e08486875f0fb421c436f875e118c28d83af06de11941bd834d0a9e0e6c3cf451b8a360ebe1bd83af090a10bc1b784670be61e721d7c5f31c510e9e28385090df10dbe1db832082b305642a982ca8643149402640d388ce1da2026c37b01a60e9c242804d06f6034c1b783a70c2a15ac2b18607064211ac1d78792809b0dec069836f074e18542b585630c0e0134190846b063a003401984870316107467e85f50f25158e2b18d968c2b11ac23487950c0f0e9c2f9836e8beb262c1eb88708b5b054c00c43af8c960f4c31a43a788d611943cc836f01a60dec1d7851b074e0c0447b83770336379424f451b88d211943d143af86de0d341bd854f06df11941d7846908ce1e8428d80d306f60dbc20d85638316) (ReplayFast.packedGroup 6 0x9f42eb84d503ea20bc1ac85ad14322b6405f861986c21b022d6c6c512ba12444c58a15142e18642d6498b817e009444887ee8d8b284456b8ad5017e11dc20186c913861b124aec3610c96285450b88fb8b5a1f4623b89c30f31192e05f80710fa21fba15ec27d051a175c26a8031105e2b3410b8219057a123e1868487090a06342b6824f06310af64178b1484fb20bc407827d159a1504568427d901e175c26a821703ea123c57a8af1150212a402084b30c96285c47d895d0396098444985c70b9e08dc0b585d30b462ae40ed87ef04fa2b5c54d82bd00f9123e68a880f07220a342eb84d51316123c05f85411439123e40782190a822be423b86c9061a2c4418c428d89aa07d468a882f015a0a34509800515c2123c1c8880f13171504529448f9a2a07d40568a13000a245420c8ae10a36210a002c025076e0fb41f08ae715c62b7c2548893039611642e385cf0c66168c002848e8f0b04ac20c428d9a2a1e1401883e709aa2454146874f037e35fc4c5428d842e08646bf828c92bb285c44b8a868f0b1e1426a80ad042e07d44178359095225745088ad9112e224c542816b04662ad24aec4a90392173c2d187ef140a283c2e385d312b91fbe01287ee8f0b02b426a81f5105e2b441ac8a1d15ba00941b08071010a16742d186110b9e0d1c24881ca8baf135410b8219105e3454018878506b607d45898a9314f20fbc2eb8b0715fe150458545d787d20fbc0fa85d70a362a3c5a481db170615045c24b498a3609f45d18b4901da20d40864ba38c32210a547cb5716b211dc6d18619867a105a2ebc5d70c322e8c5478b57169e06845aa4ba3973a2e140d08b98951f174c2e38541095207340128a2e94f307d45498a79151e2a2454c84a9053e076c2e985c703912a4e3e783f307ce2a5453c8a8f15122a4c201829f10a12c560318843008a1062589cb5315220fbc58947858f0a135458a8deb06b62a4258ac2191a2a0d6c5a98a9116272e3c1f9854117292c460188063194600544828d728f0b2c443c28dbc923b0a8c3c5478586f6135410c882f1a2a00c42468487090a270c0318ca3031215ac2b48129123a0fa422683530d6e2d5c5a78b550b5a2d4235bc6b705460e043c2491d952a2a2435b838112392c461bd84d5043200c46f58a891b7a357c03184cd096e04a43a74ac196ae07dc5884abd96a607dc5874a5398a20fa4573444794ba29c42d68a528333111c0cc45ab830a113a083c0df02ce008c2dc85ab020d281e3408d2719b927de0ab835100fd05560aa801893d71d8c1be876a931703443da80fb1b5d0d5602087c280cb12d4018898b06aa0e241bc80a900c92736102874481c7006c07149c3890e12140c58db49333049407d498f90ae331c662498b8a5a34ea09fc2eb023604fa027c04f0096068a161c2c3034526266ad8178930f00bc4b0477b853e1dea4c2c985130e2bbc1ec8ac0930f0f041e18ac6930b31d457c497d834635644b041918af61304434833880a3064402848d38322234a489c191122525ee0c88de28e1f064438740d38322034a239c19108e5191e0c8864692ef06446ca450d832214324bac1911b6d25ce0c88c768cbb064432e46ff83221bfa4b7c1911aa925ae0c88cd281e706440794969832235a2343c1910d0d259e0c88d028fdb06443f649638322324a4b0c1911929245e0c88c908b0706442c141a38322068a3d7c29704121ebc65e48358372245a236c1910a1a20d2002c009000a02120c8c46d0321125624a834692bb0a7c0ed494f808e085c69643979bce0e5a4a3c3bb1a8124fe41084c6926b00346bd483985f21b822dcc6110c6616e2373c83908ba1144373492f880606847018dd08f9b1f342e3446f805e0432236c46d08de253a36bc4510dad24a6004848e823b04743fb426584ca27da48ec4290f29246e10e806890f310a443c466587361062028c0510cc90e861d083f4922735a40ba490b837224266ac8174920302a400c48ff80920ef247ec3eb1bb90e6606f839880ab12ec25c8055003123e608d87f691e309e402988a888f7152c22886610ca611ea471c42f0912062c6cb485190a2076a469c4bd1b350e961d2850b01f5204e3da807e8483138c120455d889a07620ccc197033106ae0d5855c810f0a7c04343b9879e0ee22fcc05d102508a61e0822885ef0bdc2fc4321804e0c4a01ec0010079098e0fb8262836f06dc19047b9805a1ee2437c39d10dd212e0a8884a91a3009464f48cb894a382a42ec04d10b922d602688b4917f013448447e3809a1f8a45ec04d12dd22de026896890f7013443d48b3809a238a414c04d105122be026893e915b01344ae48ab809a25ca453c04d125d228e026896290bf0bac42f40838046020a043c42d010d225614b8ba2910f0094653486f893a242a342c3d719b506960d2868490d3028431c48678ada063466742ff83660bfa431cb1503f627aa425c269059d211e2058d6e90731bdc22c87a490631dcc1c186b2877b00c403243b987a60ef460e43ad879e0f341dc8c1e85430eb41504699949230040b38ab68ceb19d434c481585b21b92409c1df12b120261bc838e84a7098c1294807835e369a402c25d09e9057e0af88b28fef06c442347f1911e0dc23f5c43707e91fa60dc8cb685ff138417f468f8e8a2d3223ec1ab06fa138423e41998332))) (q (ReplayFast.packedGroup 6 0x2f5c51d8bcd020e2f6a2a9c55310e51b06263849e8a7325d428f4013802614e235bc44b0aa9192e6548d6e833f14341d8418f869e18e2065c18f033e032a2b8c5710b9918ee2b982c105290cde2998582857b004c15e405180a20cda30bc71f0cb61caa304c4211275179e1ed89848bbf26141ef8d0e8bb7154424f42bd801a0af2238c4710a62127a2ebc51f07fd16e63a985ed0ee5105620a81a2825f145c079839d025d16de673856d107916b607983b08af30f7c1ee8c208acf0f541eb83d1184d14ce299852f8a5e127a2afc157089d155e32d87788a73005c09744dd86b6033a26cc0fb0e3100f601e851e89af32a421b449b990e36bc03f436386c6126c6068541180d126e29f8543181111de23b8a4889271dbc21c448f932e348223bcc0117f62adc0838bfc888f0c1c184843f831a35421b1cbb3176214f45d643298652292219fc56905950ca605f80b713cd0c4e0e8800112de127a172c1d10002068c6458972857b00546b9428d88ee0f341c28609062509f62ed82ac847b0edc21c862a847709bc24f41c98b761f9a0e3c0430b6d061621b813591521d3a072c18f033e0342070c1850891036602280e48047008c2d885a3100102be2d185cf1b71001626a80e101b207d40578005105e0d641ad813b038e345426684b70269071e5308c5318720586011816700e2051e6f781c6826b00c41f08437083e21dc072c91500c503661ad80af052e157c018830d099a12dc06c8ca306ce1d3a06cc297061a245406c874e81c302bc14b855f006203840318dbd008a0c3406c86b681c30d6c05782970abe245406c89eb061a1d3a06cc293016712dc26640af815e02c610c84d4815f02bc0fa84d4815f0d640578005016200a405e85cf0b4603841ad8bdb147601c465240b1815e157c0028d15076e20bc05880b317a62d4405e85cf0b62168c51c80bf010502f625487da816701341db84a9005207342e385cf0ba616c42d180e50af22d6457f889d0106059c0ed80b3017a03642d740e58b16035450f40b197862d3c2bc8a36815f157c1ac80051a2a0edc4178031015e02c43e783e706b62c3c5e28bcd17b62f645eb8041005210f420180df072a18ec0058071147502c61ad8bde815f20bc68a803101622d3c5ae8b5116b21f3c1f38b57015e2d52058c04d000a34541db882f006203945ea8bc3161a23745e987cf07ce2f445e784030162037c0d0885106c6185c2c883950bbe10fc09a82e481cb001468a83b7105e00c407287cf07ce051c5e38bc9146e00a406f8071017e02142dc859c828f0d840c38a3f147a02bc52040e5979608ec52240b186f60392002c82f1a2a00c426a8219042e175c00280b106b6051c1ac81c915462aac55787cf02c107261f783f307d22fac5e58be517aa02bc5f74147954a0fcc5ef40b1800a135410c81f51a2a0edc41784c900ae02c41ac80e106b62a945e283ef07d212a41328bdb17ae100c27e843d072618ec2e887e1147503861ad8bcc8163001426a8217043207d44178d15016203841ac8aa281c30fbc1f48147039203841ac8bce83930d645e1414786b22f42070c4a906b22c3451c80251c420682058c0050bae135410c81f50952262c520837b000a175c26a8217043220bc68a80b101c205841f48bc7028e2f82072c47701c905861bd8aa91542051e23b836101cb1e6428d848e81c337ac1f08aa6816313540fa85d70952262c0028219016237ac50440b189aa07d42eb84a91316001410c882f146e28fc057c36106f623ea002c0e51a2a00141f483f307de175c26a821703ea0edc417835b01c202bc0588541185d02c6058854114c102c6254802500e207342e385cf0c22168c70487ef011202c405d81470a82313a0a3c4a9004a07342e386330ba613f42a08b1d12be314c40581db087a05842ab823d0a560e4a057c3b714a6316c62b8a67186210f42018025015d038619f80e1028e262c05f818709221fbc1b0859d18661eec61b414794e229d45368cfb0fa2111a070c3b70952262c2a08a5114de29a41b0843d028e189c31d80e0828f12a419440e59a2a00141f7882f01ca07240a383590a8230aa0e4c0e51a2a00141f7835906b6150461c414781ca12a468a800507d20fbc2eb84d5042e07d402683590a82311461f89451632072452c40e59a2a00141f9882f01ca0d6461640e59a2a00141f483f301ca0d6462140e59a2a00141f983ef01ca0d6462340e59a2a00141f984d5042e07d41ac8a5d163600940d0861b0ba2071a002c35b0bae13540fa8d1504fa0fb41f0800506b203945778ad50952262c50a40e5905e34541db84d503ea085c2eb827d07da00141ac885d028e03945648add14fa214c50884a9039313f402084b3017e00940e4888704c214e42e3823d0aae159c26e849a81cb10f40728ad1143a08ee1b081879316124432540e58952262c0e48a0f0b8e0d84072414795f2286456c84a913150396308863301c324a41a2400584fa175c26a821703ea20bc5658a7f008212cc002835915a5001668a83e115be0fb457384fd09522b8c42c885d142600943e1814704c2001407280e109ae136429c823b0176061a13ec4d503ea34541db827d057a0a345708adf08062b8c1ac8a1315a6009421e80af8926072c2e386110c661bac0574493887a124424980af0bce0e4a146c28d057a) (q (ReplayFast.packedGroup 6 0x1e8437c415b80061774034887d0bba108415780690a6a0264217812d11aa0acc1778003138a34446ce82970a6a0dec030875302b6351c1c481a50dce11f20d2c2510ac21cec0d286da8ea70b840bd473190c227122eec2af0a6a0264380800309aa01a456a83b700c21772390c71702921c2a387cd4115611be65f4881b177514d66ce8534849b0934415465d8ee6231c3a9419983321c3a29ac535000601a4424800309aa01a41c680610f422e6a29ac4d50cba00c443a8535055e1edc030870b053e2d6a29ac0030cba344437c84d500d214d40308b9b071a182232ec3b709aa0a3665a806189961c42005cd4116bd000e030806909aa0a340058d23015a1974001859b182e292c60a84a5040e224c44b816b166228bc5f8465d80062a4a146c67305190c561018744851b1354146800305661c82146c67300060acc5a94003800601861ac800a800713540018ad900c1075e177846f0376244c67a4061851a000c0348341013621bc41e856900161ed4186835311721572001c67300c201a448a87b501ca21bc32e80ad1596075c2798bbf14862fb45568003062901863398069122a1ed4072886f015a19745448b4d16b6289c5ac816700c1000e0b38002851b0a343988ad9886601a2398cad9051b2b7c398806915be0d7c056886f0ce62d5c5a68b59005a0a3256fc0690a3627aa437c2b310de2b7c6af843890df01a41598d11157a00c43da82ef037e1a1c48a86451b3a002c56f866f055e10dc4378ae311aa0762571c33900a636b41a9818104ed2b7e03482b305de24543da81bf0c8a2b6624689ea945f0b6c03e45bb8b7625d2489c16f1225219e34d83830e2d1fb613682948e6302646cc8cb2816b1dac05a875a89a306ac368400b801601a46888abd00620d72202c37310ce0dc2005c00b0e6201a425a84d109761012398c00b06ba00c443a87310e211976688865d00d11c865db8bdd040e1d122c6cd05049a1fb41158ce8801719cc005835d0df201a44ad80311a2236bc316858d13d62d4a32eccff0cba11ba389c8211bea139c43445e596ea2e544428a90801701a428d800a88fb1b44389847d0e2d10162038cb2811703bc237400b80d202b4005809912b60d74032840513d631545308c3901160482202c4050bca0d7206ac7451825002e034835d0df20194018895b080a17945c78a2f17062e24583802500e2010406a87210c362af406b800a880b10141ae472185661c821fdc0ed07f51a8e35186cb8d961a6a351c25b0d45179637c80650bca32c415787b6959700b4565433785e60cda56bcc0114c605945714535806236bc645853495ab0e344214ad398462bcc1ef8c6c959b36746888d7319652b2e012802914192b260a6807a958700941304ac195220f745ca48038092200a4d6c57b13592af66d7834095730f0463043a18742127a1cbc071072d26b62ba8516925f2c145c08b47125e2e3244ac895135a2d6c29e8b5c91db080c4764aa791ee0dda54dccf1049d2a4e2cd8b74888b11141ae4673854a19ca547c4cb16b516366888d9d05621be4018858d1b5e14d644c853480ef2d4c57f8b4f164201dc5a8472196ae2e6c5c78b891706082c1b082a30e4109366e280471b86027c1264a87871221a2540cb55144e2d445ac89c315110d9e299836694ff2cf44438a608acf166c2b345e58df218222eec4971845109e2f285dd1be50476213811c90f30a8c43c48138136204a12ac1af04a915e61eb8578822f0a8c08b406580ca0012092c1251a61259e0e889668a5711a42954603876e180a12ac4e304a910a612e8d4a80c3128c03041178852045a30fc3e31bb908ee65481e911e905460a8823a8acf29fc2b3861e94ff308461283dd158529f65bc8a95110a2e7253ccac1146d29c66a08c1284c7142c1314a6f90b6257a50acb61142a2d92534cc8b052129665b282071805179e1e285e7183d21be21b886f0871294e6a08bba93b735045de49c78842271a3c0cb4b040a276a07ac0f5034516f6507872b0b7a1c7a36ac6d505b21c7a30bc29d0c2d05063cf878b02821bda0d4c6f70f1606a43c04a51910201ea3c0c6f705761e0211dc23b05950e9629283a50a3d09be11782cb04de321a51fcdfb043d28e6095841a93fb31a461a81cf13f9177e68785df1a2e2612369c6e305b21d6a17bc2f70da51c3e079870e946f1d145dd49c58192031c0d1447188e2160a0d5c2d70355098e28480fa84a7094c1318205040627120fccabd040607e250fc1b10129286624b8bf291b30b0432347df8fbe2b0229ac4370a6a23621cbc025072d259e0008966942f07ec5804a1586c22d8a507c72b08ba1b52502c17902f600bc6ac49e982ae112a4f3c9e9041a302a4e1c3c5020d25ce0c9807f1915257e1798c8b0032068c07a82948f5f1ebc6d2495d9a4e0eca429ccad086d049e093885284532d345a88b59168608a45aa41f9960a07e45a9494587da14922c6cc8b056101de26d807706c2163406a493b800a1a4403249298e3e057c39542b7856e0dfa161c2f3025a0b0c65448fb99521d3a46ecdaf0ff92276299829090e710b43b948598a660a52429c39f0831214624f8d351b5d20062ed82ce8fb700d46d747d1871a146a07cc0f919511f0e25c8de48f7715441674779932e03ea3b7cbb70a7e3062375c57d033a271c04046c5954a) (ReplayFast.packedGroup 6 0xe84210823302e60edc0fa80cf06f60a5c63e86d30fda002c49881590e810e8601e85df058608cc1d08173903e1f240b943a18b0e00f42ef82c3109e0edc10f81f5019608cc15686d303ca002c447853907421dc2376c4210cb61bb2161c439007a087c2ef80cf103e02b4119829713020e240298db313fa050422d82c31431177e2ef82b28e131c7c34f823f0e11177e4188319007a08cc0fa821f10820edc00588491b7e1b4c117817b19020ab463e810b03c6177a424c03d046620c418c81f510820edc005821f1b7e1b4c492822f0216042415681e30031210621c883103ea0c644c089fa9063213c159481b871e0d5c335420d96fa08344e847b7843e1eda40acd4116f109763ad825d0d610b4e3ac875b05a61b8a404cd6f0b9a37ea2d0cb6d139e2d842d085028e831bb43c5471d8e820b8a01ec23505a21c74067837b007a108414b876b0cb61d6a3f6c75b0dce21043b541ef9a822dea054c37306e202a40f747eb8e8a2dfa3e0cc7100a619fc49682488f1b350451540e79a8227445a28b7116e62ddc3e0803b01cd1dde24f8c7d05660b8c0aa85db006a0f9428b471d807a108414b86b10eb606dc3b546a982aa087a2a9c7210ef114466bf84ec823b1aa408e86a689db216415644d9849206540cd84d885131e343bb403d807a0a2220ac195031a05d2209c1d100010bb618c8a9710621052144c2b303ea14940d1c981082500f601e892482ab0ab414181e303ca0b8c24f88011a6a055201ec2350566087c0e88001052e161c1568c7d05120a2c0f281dd05da05c4084810b02de068c052871d09da00f41fa8511093d0bb611a82e30aa60bb440f880085db1bbc35886e706320bb432f88430c82127a15fc193057e0a523e4c109021623723dbc8e50b791e764618b93041a274a3c4c3571a4e1dfe37387798e8a2dea390cb9f041a275a089c7210226322c07682948eef19fc124819b0fda1c6217fc7630d620bfc3ad473f892e2fda28ac8630a29057e0af83df0e7d13d643581eb03da012c1bc4479990a33041fb432f82f631fc085832f12f90bb6176873f0f16266c23c42ed85da13d2197c43707ca0cbc20f47718da61b9c33c447989c611e238ec71d0b05029605289008eaf012c1bb473b82be13d627a873a8e6f0e1c2dd41b38e6a1ac40d9875a8e6315f420d4721801e378238ec96709d91c566a085af15611bb637681ab0efd1c3e03f812a882b1acc3ae8737036706cc27a44139baa1a4a0cfc75d131e1dca0ccc1990af6104c0cf419986d6067c0cc84148e171cd43ad82550ea11c163b0875704aa1cea37ccd4117e11ba625584a9094a30a2372c8e7089514563a28bf885ab0b5428a450d8a1a340233cc9e7077335045fa43ad875a0ee222ec77308ba1b921d6c3ad0dd20f6433c46e9875a2ae4612445188a21e72361c72500b21b0a238c56b08e11b7e2e6884287731b7c1dc8c270776319222fc45b08be1ba227ac4e309e91b5e0a7844a8dab1154382469d86ae2022238c5730af611c2349c745184907f653d8ab103fa1d122bec5730af615f423846798786306a2cdc59b13e119761718cc30dcd16f636a85bc812b196c04a87888c2f279405b8a4686530ca405f80c1134118565148b650172273a218c32d0861180e16285548bcf27bc05b8a4c8b03086c2c045df887200646ac81090ef10b6634e82d90d2517760cd89728baf117436b45b79a822d322c6c7170da21a0c386458184a61c4229ac9df02722a9228ac69f0e3e0bfc391421180a60842261cd4117510cd6677899316a50a4e2998292842322a419a867909820a4a105c2110416130a272c533051d134669386bc898708244ff447d8b9a322420b84190986325a1efc4e319350e7647b837082b7056c5fa870f02ce291a17bc0dd01be2e9a16ac71f05aa1c720a6c14d067502d637380b4858720543c3402382ce008a0ebc71b0031056e0ad8a4f02d228320adc16b02ca2b120a6cce911a503d6418865c81e30a9414f870a80cf03c407a400380060d6c03382ef02b600bc29a8099000601a46ce8d1110ea031c06481d712d211bc089816f029a3394185856b055e29bc2c9858f0d0213943f5406780060d6c26a800300d20e340ad802f00ce3444089406782b600bc29a806705860f9421b88770af62b32161c15b005e019c02283b70ce60acc29a80990df22b342bd89c682b7000c1ad800300d20e340ad42518bbe26141ee85e682b7056c21c8251000613540ad853506f6015c4c082af11da1c82128c15b0a4a056c29a80990e02210c26a825111da0184301871484a314d400184d502b60264380837b052e210c0308af3184631b41ef8773143e1dc2126c70d09a21c5a0d2c75b04b21c420adc06900060e340d2815b00061354034853501320dec02b8437049a0bbc2a782c304a2370c2c0872084a301a42a782db0c62000c06480c70a6a015c12885b6858732a409687c90a2a1cc2126c5351966161c0018535013201a40ad81a5086e0b0c21084d506f60934115839d0b02185c168817b05ed0e76682858d093a22e46c242c38192031c1798ca9025a1f241618515138a218411a42c3858609e20d2c00300d20e3426a815b0a6a069442188ed0e21069629a809902b601a40d2883d0ad6105c1ce85d684a308943b586e30c2a021c3bb41a58a6a13540ad83b70ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x7d468d85151baa0edc0c14095800e24ac003803d012a08cc266849d0386147c48689050496133425c849d09aa07d416883190fd6375407383f5055a1c041da85f305fd025601e84cd093a147c01e8007121a33940e4831907a602520e4c03d000e24144868ce51b020e0c125410b85c607241564079885e361a003c03d000e042c0be8ccd06f601e204ec2e11b6501e640f82ef108a06fc322809d19fa01e408f8439067a107c4cb83e50fb5047e3e184cc80f310dc26a8297054e01e44218552821700f426a8007007a0854065c6b10196031617080c50469032e0d5811e818b1bec0dd856d18fe093c0b9407989aa14946ea81f5130210e4349403586521852003c03d00f2161c00380cb019e211448684cd12ee0d5c24e84b9096e256421c8437083e22e44cb83e50aaa00d46d781d6800f00f403c8587021603141db84d5121a133448281f5097212dc00386ff041a0a1416f8ce911aa0ab2142c5870cba1de2106c1f5076e002c11a8dbf0da60b1464088828393176c15f826b059d042e01e80c5076e135448684cd063207d424e84b91b0219fc115881b1b7a08cc6df86f8818b10e403c4095939e285c106407980f2135401e4079807a117c03c80cf06f610b4119803d042a20ac42282d103ea132414b84cd097212dc3e189c713f624c43c581b1012901e601e8215085a08cc23f8587055a0bcc29980c505be01e41ff83f502e2042c340837f052a066c2ee8c8b069e0d440e4846c80f30ab42c381f5052e01e434082850e620ad203cc1f506fe0bb4421807913f5031617180c5058209ac3f38336818b07d41bf8843018a1ac223fc905049510b621680cb019e211440f837b1b6600f410a858712ee133448285730972101c0fa8297138e27ec36989310eb5117e68d84cc885b10b401e81f5055a133418c84b90c1227ea216c03d042a360411a838384560cbe6df82fe856b0c6442189fa83070ad4358414382d205ac50940e792fe0ffa003c0070ca2350203cc88f0d4a039c1d680810a1900f601e807902860e346664143807a01e467282db046636240a186b10e22018402c859a828723ac153821f03a21b8c35887510eb206b42f082eb0a52046c2a681450e6a31c40c18762820b04143a84079807a01e417082db05a2050c66682af86f60a2a0a1c03d00f20b840d5814285171dac37187470eb106d636887170e8e1c320c1c46b0cd103164fd87450bcd01e601e80c502fa06546668db319c215a41ab844f0dce027c0cd80790e220abc4f38dbb05960a0c472407999c215a422786e7054e33842b580ad00f209f466089c7083e10dc4fe414985161daa062c03d05de060c37d81bb0ad60e0c0628dbd0d62197c21c8c81065d031617781bb0df615ac1c181b502920a5c0da80c50d3e132c42b842d0ac106d637d856b03760bbc14b82a707061dac0da86b0870710844c0884302f631fc640810b12fa271c3208333093d06d637d856d036a11fc32c866d0ea2117c6c985ed01fa1cd40e882679b82093a0c1c1ab030505260a486c883571ac41c1876a830700f40a1c2970d62047c0a482af018a10844c088430c1232c40968641093e131447240c5836a1c4423f86570cb216d42d380590286060c06241498e560164265825b13b1047e14b82a701ff1dac3d081b508fe117c32b86590ea21b8c33b866d0ac214a40a485ed0bde06ac07f85451b26047c2ea82668aa7249407e876b08bf23e43a842b5856a002a22ec45f08b9108e38c8248856b1d1430b428b8bda1d4203cccbf19c215a411a817d103e01e449b427d854e28fa0aacb9114c602dc4fc40e78d4e108c352403d807a24ac159803d04fa087c073803504660552073c27d043e00f41458831063223f429283f110120fc41db855311fa087c0fa851f1a360ab463e84fb03c60ad40de810b1b1a1bcc00c835700da039a15acc7d03ea08cc17182b51002062424383570e8a2c8c5be8b7116e612942578688851700f4495828b0565090614b81d10d621d6c1208734851709f4119803d043e0a2c01a8155855a05540f181bd12110a2e13e821f10620c6411982d1007a0a5c2c682ad18fa0794145849f0bbe0f943bb85170aee0bfa2efc1b306f61bcc24382e303121eea0d9c319036516360fa82d59baa1faa13ec03d125609f414b821f046a239411282d50e110f4e3698dbf037a363a16acd81046a239411582d484fb0acc13e803d046a06a449581f506321b4c3a28b5e87432d7c5b7800b110a0edc0358a8a85870edc035862a841b2d7c5b7800b07a62da20d4c1bd02e705e467c807a82bf18ac3b2414196ee2dfc1e18b7a807b057c01e82330bbe05040b983b70586033c1bd8297196616f424b820c82bf00f411985df028205cc067837b044a0a5c1158dbf03521bb401e82970466177c0a081730586033c1bd87b7045636fc2de83b7108a0e841c480530cf21b9c3328842828300f42ef881f046636cc31f84210b1a0b0c2ef80cf06f60a5c3778cb302be050231fc58d058600f42ef80cf108a207c11982971b6632cc1bd87b70b7a21ac1ab85530dce349c2d58dbf1bca210c1d0458d858600f42ef80cf06f608cc11282970fd208ac31f84210b1a36fc0d489e70cb6116c3c3463f807a08ac2ef87e90586033c1bd8233044a16346df8981074318fc5b442c3807a177c161821f109e) (ReplayFast.packedGroup 6 0x24408280810426044c153801305c20b6c168837b0cde0a2a009c2ef018e032402e82350616019c2b585690ada294416584c701a6271424f80170026320428b812f08de36ec206815e820b001c04881130102041409f82ad034e032449341a785e60b4406380c903ea0a5c0b78473138a046409683b7071a0dec02b8609086e20544988d1f0f1504fe0828007012203244c4410582260dec08282d10eb61b8c6798734820b001c0488113046a2944082406780ce08d2082c6d30209019e09f80171c4a019a09fcc87045e09c2082c057055a0bcc4e2812d0eb621e43b340918366099c3a980070366328c153837b022607d402b829704d209dc16882db0dc60abc0e186b10eb21d44082873508421de40d38145070e10bc71380910b52059c09f427799ca1e2470a4269822625c2133c00703020204017810d1b221bec6c480430ada1a720d9c29702260dec0d9424782e205bc34341998902161a089c0070426044c119882b0492010c6c8818d032a023412584df1b0205d40cc82a71a8e1b8c11ec6b10ec61d643a881a708d60ba20ccc0070426044c119824b049206344158195008636440ba84e9093e15ec0854113800e084c0408235045a08ac08981991a5e091c2b686fb0479091e15e8d9104cd08f61098d81065d0666109819900be101c48a809f0c5a348c643857b1b7e0d444e3848f047a28620ccc2131b020cbc02b8297054e33940c7c7a106d9044e0038235045608b410981990ada063c02f805d0192321c6708112831f084c6c0818e8333084c6c08407031f0e3c672832e8303004444d414d9a822dc2089c0170af608d4123895f0559034e185833f1c29032e0528376813b11bc17180eb01d218ec1674081800e063c00380810092032c04e80d3022610bc290838b0671044e00380d30822000c109805f08720fc408987b51afe0e9455e84ec82270534003409d800e020400182130196101c02f80d3081e104404e842f0cde22646d7809b071a1ed41568295022609a438e8e14813b020400380cb01a61044205840f0006084c02f843903321ed413b81bf068210cc062809b0aba07642b4818106160b4404e436d8ed61d444f588c684ef001c001805f04260ab414a883502c60ff20ccc0490192031c1fe81991bb225f2069c43707162082065c0070102012406980cb1a361a8429240cb81a6001c0408003042610dc20880cb0a2103fe1538297035603fa069c00700920204031802f0022000c0fa827706da10bc16a8007010201240318011005e09dc207841106da0dfc0698d5f06310dfe00182130f823604119822b1032339424e894286db0204003804900c60044017849304ed0ade6a08b7484ef10dc21a88211bea17cc24e8d868347061c56e40d3800e02040018213052e0dec06981a3082209dc1c3832d093e142c288837f018a03fe07f86b084ef0e3c40c842f0a41034e1ab800700920204031802f0006084c0d1840f08160ff4128843909020e1c40c80d30b1a0a5c3528d89054e0412069c49d0f82199c069822b032a1ada0d1c437070e2082040c081000e063e1b6880306b903d611684228103001c07a80490006017c040818f01b2147c68d85250c820cea0c7c081000e03d40a6c3891a36206204ec9eb0515020607a80070006084c203808100be03643da80e5013a12340e0862d055a014404d8635190d027607287b50006017c06c809d029a06fc1a0843300a2026c40c8c87098225420a6c04900060ab42c3874b12ca160c1fd864711b2357411a409d81ca1ed4001805f01b202740df83410866014404d8819190e130420d83a903b1027602f82ad0b0e1d2c4b28583013a173422286bc813b01243898821069a056c134814c8103001c1c683891042001c06380c90006017c024808107fe0fd40cc808b055a356c04e4081800e000c0fa89810102063c239875308ba2bc46358c210af235020ccc2f3025a25f20c7c2ad0b0e1734079819882b70064052818e81eb001c02480f500c600bc0bb40f5800e000c0ad804900ae0a5c031802f04ee0a9c1ff848d034603d213bc0070092018c01782ad04ee0ffc18c8a970ec909de25f87c104561afc2fa41fd8e9a095c70041a3952e10ac37e84f315a503d643980f480170c64369800a82b7068c003804900c600440178357070e070c40c8821093a249415682b70b9a257413b40dd9b7e1cfc3a284a503fa2e940ad80dd0e29068e00380490006018c0fa802f02ee24940d14351855a058c4b24337897a37d2194c09f0426017c02e882b055a08b44af42ed894a1fca162c1511c290146322805085830c0c2c342bf8db61b8412a86dc856b16ec28f42858f8237ea106c43711721b920ebc3d91a81060e24b8a8c822f2414486824a812b0fd407383b4807b0ff42178a06800f001c495803d000e02540c181d7037a363c6c484c905660ab40fa82150a661334482849d1a36092c18c87eb0eb637542178d8d04ee0a5433880fd022d075e11981a918fe243427c4183807a025400384c9030608cc48684d5099a24140fa824b1a36075c177858505b60a9c4bb86e30a9233a42f9820d085e1ac43a887630e6a1d9c3ac81a709c60bac04981450a55083614b810483af0c643f5875b1baa0edc217878d0ef21b8c0b38117822e1d9a0e4cce9066d060e0038ce5007a243426a84cd07a6)) (q (ReplayFast.packedGroup 6 0x25bc3018582858b132c49442c183ee17fa15ec4dd000d0abe0b7841e84df081c13740fb833603ec05242a1802e0e7c51c429183ba3602144cb8b174210f45cc428787b20f045cc4035945a2e1c548803517210a0e3a28a9e84ef1194234846b0f5109be1028a0084d30d6c003415592ce07ca0a8c01702a208c2060c16f083501fe0aa80c100fd099e5cb83c71741049e0938bfe847b08f422d84550ee9037633580dc84ab0b746a9424984de0b32121c05f09350906233847a847708ec454423f8b86116c36a423d88a21dca10ac5dd0525077e0c9819b0e1d06ce29981b2839306fc0b581691411051e0128146838b35640bc408181022b5a0dfca9d175e059c51940c1818202fc4d741b38bba0a420d3c13b027a26f20c7c745178105c639d873307be1d820b7c56b0af905364c1814d1319057e3d78d1304a505362a0854318b9050e3b78c16827f15ac4c8412f8f7a36fc1b1412795c2313c06f8a6105da315208ec63906e6139c19d411789a21a02089c75f0eaa095439c410b808e0ef2084cbff180614f460240eb94522a2c5b18b6b13862d9a062cc890cd613d2054cac11721004e00982b280ab0dd443580a8806b270c5c6401380260b4400380c506b60d6401a84cd120a12e41b882fe806b087c0188063038e0bfa009c055000e004c150817b06b60d6401a803100c6071c075403586b61b4c01a86968123029447b863880ab001c1568533018a0d6400980910466042416f8671052a1a0436b810b043e133402a849d037a21840ba410b80620a2418c4109855a0b8c084811706310426299821f0062018c42d8289009209ac44786c08123001c1ad8359021200c40318235038e0242084c00706b60d6408484cd046a127425c839d0123024417f4109818a087a075c2a1021203ac074410996ca03ae34b83810de103a65ca8559172103761b88373009615fa062c0c505a20ab40ee8240818b004c14b817b046a089406282a1055a077436d8695047e1b82062c2ad03ba0c62058c4a502ce2382051c029004a284a040c1430d3101fe4eb80b91461013e5788c6b0796317a009c2b3000e0d64009803306b637ac066804f00fe1b5c37982df00ab0ab426689050b0e0722027c0070026371c10a8033043208d403f8109190231fc266804f093a0154117858e80ff0854086816301d2013e1568dad0999004e0098233000e0d6c1ac803301fa0a5c06680dd07de0204084816f02e21bcc03f821f018a013c04e80b080ff328c6c8896900921baa027c1d1018a0004069804f1b7a006403f819b0146106408e4081846635f43544013800e00cc1ad80cd0026358c1f7835902c63204379808118fa087c6c881c7009236f420c8b81171e2e3420187668103058c07681f501fa0a5c040821f1946364401b81c7009236f420c811d046e35cc2bd86bb185e2c7462b8a61095212cc5614081852e031414187dd01a6106413885131b7a1f1408e40138026001c1ad8359006603741f78080813b1b7c1564081813a084c6be8d910de6071c0248dbd010102761db821f018a02c404e80eb021a31fc37983731b7903ae00b80eb024e210c24282ad0ad2077435740dd9b8e001a009c00706b60d64066803301fa0a5c06e821f1a2a0fbc6be8ca31b22060406c8c7f0de6071c0248419002636f408e40dd846a00cc07e82971b8e0fbc06280d3104e03740848c810de610646de811d01ff077c64740dd846a0a5c0868017024e037424282ad0ad207740f282c481bb074400080fd038a36f448b82430239034e6cc87f0818b014c1ba8808816b323c0f940b193aa2e6c5c182fb039d02065c78081125d02764e98b8117222d1c5c38a2d171a007c01d882481032e545c883c31719019e50a85a0802735cc4d681e68017121421f8486800f001c05880070006001c109801300160bbc28f80810882019c1198303105616ea033c00b0026020433781bf000e017c28f8507042603146bf8ce1046a15b4203806704de034c00b8abd06f636ec1454081800e002c109801305de0314153808105a208cc18182db013a357c07f409d8a3e14e426f82af0dc60e1c39b8249011a08f2040c0070016084c0628ce501fd002e0058013000e084c15685110a3e0bcc299818b0336245419488990712161c2dd400b8026001c1098081001608cc28f85111a361414338810a812336fc11583188017004c0038213010205ec0fa8d7f0a4a147c1db850700160b2406e40819b2201142884013813a0a9c00380910026020402b8297016a0c0c2198cad031d02d602b8ce519c215b4296818e813b0244009809d123e04bc04e8233000e024402f80130226084c04082e3122a1ed40728297055a18ec42582cf1b5e0a1c31682c10c12160c4478a7d11aa02d204ec00701220174009809d19ee026c02f8c79122a084c15689651b5a14ba04ec091025e08cc003805f0426058c04e82ac825f001c048805f0026044c1098081025e33dc6ad809b1b5e370470a80ed059615cc2ba85510d8104be0fa86d30742044c6e7410592721e1a048c0130226001c048810505c235f44b885e51abe06aa082c09105de004c0898007020a06ec0bd8ca3030218a44b4410599ca35f40d589710bc9024608980070dd2084c0fa8081055a09ec18c82d5076e05343c68d41160600943e681ca80cf294411a4013800e) (q (ReplayFast.packedGroup 6 0x36bc4b2889901b20e242c38962859f117c15e811f044608cc2a780cf06f6207c4958db30ce616f2099c8f710d1036e0ea8c78811b0204258403984f6139c1b884b9098a087c13d84e706e212e426288e509ce18e40c68371065a00e42438424807309ec273863903b602341b8832d0972131418f88a317362a545c488bb160e275401480390e4e04cc09884090c8616fc03a80db0b12171c281427b89ce21a41b883310d8e12e42628207800e04d20edc4e710d20dd435184e706e20cc443481db098a12e410f80630062001a0edc4e710d20dc426284b9123608820e9cd81098a36620d1c685009d01960328a99040a081c0d1406583a60d6c03240b98c4a3274167406595ce076c03289c1099a12e4568803b09aa07d41ac8a1d15ba01c400d80b90616165a0edca9915f60d6c2798ae683a71d1456341a39382019457d408983ea000a032c00300ca2b1c10c8a99062a2aba032c08915ce01b4002806506be07d454c835903462872044c08906b62b1a044c06d09aa07d410b821915322a0c55787b90b8e174c0448ad11016076c11b827b10fd022626a8a99042e2a0c3dc85cf0c1a168c2e38611095600b40e9882f15ba0d7c50e80710f960d14044845715f10cbe0b78436865332a418988a8864f0fc4292430b8c22162c01d8361092a0c9a095c12b055d0c0e03689c5082604d2035c3ef00d50bb61f78d1482b305646df42df857a088a167c0251c210b2669982c8850f19ec4828d4284a735bc6cc82de833b11c420b413d823e12ec1294121827a04840ce819715f904f615e812182422ce40ce8cd515f9048609e8a851656048459782cf050e0fb409d8b36859f048459782cf1a2a272a167cb2b027a04dc542413d96560484597813d139601b459c8d1507e60a1e29f8b3a827b2cac0908b2f1bd604f459b4121850e033c51084ab0fea183c2e8806d02410a1e14389cb058333b40014287850e2ccc25580ad00762c94102895482432ce40908b24850f06743cd8afc833b0b041438b2f033a2c92160c0cf13960b041ad8b2e8583007c01c80ad03f6016c2cc85c90f722c92143cb2506b62cd403684f31671099e6898580841300cc1f78d6283ef12a400f82090399067e3f283651bad032e00289051a9e00bc0c080ca815f02bc3f7419d83ee1d12032c8ff00c9065e1098002830b059c09241738a9a0b5c346415b85461d720abc673059d05060a0828704cd04d610e8002824b00946fc87e0823f07d400187ae823b0edc1d883ac821f356c0014105805e000c081c63d043903ce1608cd081af000c06740d187ca373204ac033000d01de320811c80db000c02e805f1992025406b801700da1f9c0ad406d81ae026c04a80d10372000c02f8017157a01b40798077042e08640fa80ad105e04144c08439021e055c6098a61163a30bc57084ab1a82224c02081031611041604a800300be035c00b8abd01e601dc10c81f5076e041448a811f1086055c5384105876e035c04d809501a206e448a800300be005c55e80f300ee085c10c81f5086e22a408288b90e9e1b9c4ed40f3800a028425040d780ee1e84079800300be017400c8125012a036406b8077042e08640fa84cd120a08cc09a84b7097214b42a78437000a161c661835302ae304c5308b1d185e30e4255835482af268c1518a36824b000c10c8217024a025402f80d900ee132402b8235099a241409a82db097214b421b874f13d60992079c0950006017c06c805d003201dc0fa80ad01e608c42668905097214b409a843713d629fa09ac4cd020a265c3e14105899a0cf42a340f39992000c10b809f1535025626684b706ae000c0638563071220bc00280c906f6332403b821700be086426480f3012a260421c85230dd604d446685ad075a041410a8196820b08cc2a78105033d04d606480c70006017402f8157089e112c2b485ad107a04d204ac0f306ae000c0638563071200141bd8077042e017402f8219099205cc10a8185012a10840cbc72f09c623043bd4095999202540ef811e830b27dc0a9801882e7000c0638563071220bc00280c900ee017c10c823302e6153c0ce807701e6000c10b8219030903ce26684b706ae000c0638563071220bc00280c9199201dc10c81f501e608cc0b98197076e276c37383b7041a367c4218a52833b1bac4b08924832f260421c852300d60672079c4cd096e0d5c1c4882f000a032406380770006017c10c81f5032e0c0c0c981df0486210c21b80f317760bb46a04303800601dc1c4882f06ae133425b8197000a03240638cc900ba017c10c81f5015a27144e38d590a3e25840ce8439076e35045e08d4109522ca444b8a34833b2fac5dd88851551065e0cb819d0dd6123c12141d9969a2d640eb8b5c80ef0e34316809b071620bc00281d90006086410b805d00be0064316809b122a0e2c415830d099a0d9c25b8303083e0ea41a9874f1b9e01da181c62d01360e2c3da81c106060d740e08353090e0e8c21a4303891615a42ae41d980060bfc10b805f04320e2c00281c119c60e2c00b823306ce3854245856f03b10bfe02f8daf0c59025628f809485e735045bf42ed97722ef45f183bb17cd0ba61cd88e3091215cc46742df9bf61d5c0f942dd865a107207dc19501f50b5639284550e510b3e0b881af836206bc3b041cf9726274c0e78b80859b) (ReplayFast.packedGroup 6 0x237c01384a7062e07cc307420783ce081c40b82110d2207d46a04211840e205c40e846b08d2135426681f5095a12ec3ff80410656186c2e887d2840f079c40b8007102220ec0f4c1d7041e35020f3c1d503ae079c40b83b712320f741e1884d03d2243a0f9c5d10952080c3f041e981de22fc1ab890300e2382431385a501c61eac3ea41e787b222dc41b8357129a382431385d111a1076e657832283af075445a835b118a38bc45241d591560d6c4918357107e255c2558e3083a711ac2348dfe839300b42358469040a00ec0e58537064901be03780710241044e3a289dc809f013c0898aeb00c906e6450821c836b1ac43b185fd0eb5013e089804f00ca0f0c574415182a2091a0cec151033901460a88050834f054415a41a382a227120ccc1510a71065e0a88986832b05444bd417d82a225aa0b7c3e31a7d05966cb839b19bd058e269851c81eb08fc22c8500802f069c49e400f801e005c07a40ff81fe360a05fc1651b7d016e0fa800311c9016603680ce8037016402d8a8b00b2282c05f8abb02c6006c1bd80cf1b7a0d7c1ac8ab503b6133c0fa818682c7282c545835b06b224ec0028ab7156a07d407440bf80b22a2c1ad84f3156d016e1ad8ab6803701645458ce506b6006c0e08ce31b9d006e02c8359156a282c545835b156e02fc00d89b90d8e01240e386191565006e02c8a0b06b22ad40388a8b06b62adc05f8ce508ea006c071859d0b3e166431783850d720c2c1af84f304b22acc55d805b006e33f2074c35f030d01660038a9d15620c545454035945a2a445c884a900b2183c3e58b7506b200d407483e102722e3a074ca910a320c7468a8a2d06b200340088b910152274c5c3803500e2016431380e9093213ec1a4843b076503a6254851901d22d940b184db04662c9a0b1c6270b8a0d1c1a484ad06be10ec19c83b31992058a02cc5b30b4a17440418059017905a627e83cb01be1f620b2c22b058e06541644163972612bc5c041578a7e01920a8c15102ad057e10c893a82af387c6ed889e82a30bd41778dce825f102c46d412d82de28e2089c1a30d0a0f741e28c60822305a40b28a7481ef0df442b40eb80aa36f2073c53105b9030621782e8813b108404e40b583ea057a046c27d044501f621787d080f70844380406b846a0006000806b0fa10006035808d0002033c422838906b60d5c134807b04221c0444e8a0707ea0eb43b2407b8466000406782690a9e207c6d9835706b60e241bd806b011a01ec006807d05be086c25d81f30456055a03dc54f103e36cc03d807d81d60a741158d27057e1c140898cb308a62d6203dc54f103e36cc42281f505be086c25d8053104e16ac03d85f90e1501ee0f980b50456039c6df823d05860ee2000c23300d60234036800300be017403d838906b609a406480c7040e28142a781d1104e161c000807d12c208b203ec2330a9e01b4001805f0cf607941898a51025e0b9203dc00300ba017c036823300d602343da891500f614cc4b28d5d0d0217340608007040e19ec0a68d6f00fa256c4f540c19a2a36cc0b183f880f72454001806d046601ac046807b026a081c68a82ad00be01b455e8ce10882348c2b585690ada0a8449f815080f7065c0018d39008e01b40a689eb014201ec2bf8dfb0a5901ee0e981e7048a323c12983ab018101ae03d809f113201ac03d8ccb06b6001c035807b196e08ac07b8421025a04440f481dd099e047c126412d80d601ec04f817d045608cc1bd80f7037e03ae6df81b5053a1e02035c07b00da000c035835b000e19ec119854f025901ae036807b01ee03ac2b6824509d608cc115820713d633841ac8d15111a01ac1db8dbf08ed03ae001805f00f6027c07b824f032e08cc075835900d60722075c07b0006027c127819703ba08cc115854f03ea03aa0abcdbf051503ae0468dbf0e9e03aa096c0c900f6027c17a80f7130e08b2072c2c516b501ee03d823301ca000c49580d706f6153c210815681d72ebc5d481d7176501ee072823301ee03ac0dc823100f607540df854f06060664116812d10a506e607280eb0466153c07b82f1045e06fc528805f018e03241818987191608b2075c0cf00da039409a8d39122a1ed411980f701d611bc0ea816304620b2c2b9856914d234640dc40eb819e01b4072813500ba34e448a82330a9e03dc11681e5113a127c6ae88f50a2601f4075422d8e9e049c37141c9819e153c434835d0e0e27ac44683b7006a020423b88390d890396003835b01ae34e41ac80cf00ba22344f480f7046601ac48a80e5039215cc2b4857519c232b443482cd13d6259404082be8393001c1ad80cf01ae017444680f7046601ac69c87b506b203ac16582491aba127c156827b1abe27ac04086e281d7035c07280cf0462005c17f8abd065e161c6df8583111e03aa0dfcd090445055e6598156837337ec247419198f6127c0f28274824f07240df8a4102ca2aaa07bc233024e027c17a81b90ffa08b40018c87122e03da093cac9046636ca046c08d063e141c28f408d859e000c02e806d0466081c1ac8d1506b6372c6e4880f076e039448a88350fa20234389819108350236036895b033a27ac0468126863f147c11982cf0006084c2a781d100020c7c30382450b0e25d218fc5050a16127411982cf0006084c2a781d10002017402f815103e6)))) (q (q (ReplayFast.packedGroup 6 0x61c0f481fb81e633543ce41e983d20c9c54841e9971a07a469f8b9283d312940fd88e0830f02240c382b703d234f40c3c88d011207a46e58187172107a60178327172a0bb45ba81e9078e03445c641e980060bb40f441fb81fa03bc5c841f396ea2e341e48d0683d307d415b41e7972618345ba87b113a5005e49e80170a69076e34e837681d7016c075879c83af153c223887e83ab071c36341d396ae074c1ad8a3703ea23b468987de83a72d5c5ec81d309e62fa20e9c1d313c207545dd800506b205d20eac1d313c2198c1878a7883a7074c5f480571b15074e0e98bd909e62d5a0e9c35b0992015c1058a36822704e408941c996ae2d344a38b5481df03bc5164193948228f40978a44830f2e345ca812f152102960188181014905d64828d2b099905be25a8370814b001405284a081d305d4552835b01d205bc4db4175941205d407489b682eb05d45568a8903262a7c10283591546061c1b085d9154105d61bd84c902ea2a220c9c193058226da0c9c30f02df05bc54440e99512000c0fa80e9050505fe47a889c81d30d6c1ac8aa514122a8c0ba80e9000905d655684f3154905be4e68a9e82cb1ab434a86830d69057641e830d071d055645481e50651053e151873c810b13bc060406f815a01bc042413f80860de2097c029017a173c2d885c70c66156c22c8ca0821b00bc6c881510219048e5ba8d3d1a8103be0b38a9081cb0dec33980e481cf0874111804702a90026004885e8187002406140dd80121652060c0090cc1025e188821e80e7037410f4045808a3642026c3e3025d00ae3258284804f007c0fd81ca801300241ab80268013013401580c100120f541e6886c801300240398e090c221814190802a80e70304210804d005600242338465129a2154039816708c2193404b40c1809a002401581d508ce1194060894d10aa25240b383db029e1184326860b0fae05bc4a940c18012075470486230c9a030422f802b0012081c251804d132a075c43840c1801238243088605009a00ac1db80c101ce21c42518e3081cf34fc0ea40c1876e00ac0ea83db018234fc4ca40c18056128c27f4073809a00ac42a83d5129101360ea88fd0182039c02681d50892141c291404d81ce01cc060802700560c3c0ea804d0aca11a423283eb07e2349c224844b0dae15cc2b481890326365c13b87030f060e2416b86cf0852001c3c840e788c601ce013838703aa03bc1f8812300e6039a091c1d501de0fc40e183eb08d6119c23487a70f1e173409182990ef9048e235846703aa0fc40e1878f004e01342b2817f071a201436640ef8a4a0752060c1d50a4a009c0ea846708ca0fac1f880ef0182048c1b48417083215cc0c9844d0f49048e01381d507d60fc40778e05018311ac233812306d21e5c039c0c10ad601ca091c417027e1062077c0ef01cf009c235846901cd03be233846908ca09dc1a687b2804f009c42e802b03aa119c23480ef11fa22b430986050c660e4c27d851e81df22dc01583c1115a0f34451802710ba075428487c7114e0edc07788b5095607243d587e2804f0024015802708ce119445b83db02ce11843268122829f119c232894d10aa18044a040738ad20592015c07308d611a4232802b0f46039e1c38794805700ac0f3884d0012039c0ae891881cf0754235846708ca039c0a787a50f320e9c180414f80e600ac0ed40e780e600ac235846701ce06f40ba814f03a5039e015867103aa11ac23384650f4a1e641d3849f01ce0abc1f1843883cf0d6c03941db837a05d40a7846b08ce074e1c3879680e700ac00488bf10ba01cc45b815d82ce11ac23384650de21bdc2f986f480e70574004885d116e01cc324861103cd01ce0ea846708ca11841e281d2805707540ed8009004a07546e489190056119c0388e090c4e1694039808511e608cc44488a504ae109a0edcdc9117d074e17e88ac80570d5c481400983aa00ac3fd80091b92205a004c1f303a620740ff882d03d2076c210830f00561fec41481d508d6119c23486130c0a184431982ab07260e5440684990012164c23c834b1b62173441183690f4d07ce0f481f283ff075401588fd0ff507a60f481da83a7076c0e981e9879a20da0e9c1d30b16181430941d380561fec0f481d306461ffc3df836f1075076e41981db03aa00ac3fd83f1106e0f046ee882c83b7076c01587fb03aa0fc46ee41db83aa00ac3fd83f108ce20b430986050c660aac2e0880c805720a40ea846b08ce076c1db8211102e00ac1ab882303fe20cc1f1882d119218dc2c886210c160d0c248831683ff08440ed80fd03aa108449083f683b707540ed8d3f1075076e41b81ff103a084440b83db03b508461ad882883ff07fc41b81d503e60f141ed882d102e1424205868b0f9d07fe419883707a207ce0f9882883b7076c3eb41f388d611943cf83870f2507a623584690e85079e1ac8e09115d075e23384651c0d07560ea81d703ce0d6c4148359115e07a43f180711c12327407141e988ce119468a83b71c1222dc31185910c9a386c23088ad02ce0fa442e41e783ae079c00381f3117e22cc0f488bd1a8207d40ff8d1310f507a60f981e7117e001c0f488b2840f382430e87ca83e7081c00381d703aa084446b8357120638240f986268423081c00381e703ae0754253802706ae0c5c30286111c12) (q (ReplayFast.packedGroup 6 0x2946f583590f3a004c05480ae814b023402982690149029e1348003014d02be03f8c5918760e5c53140a7814e108402984d5163e023414b872b0d3e06dc38f800700fe37ac054c753141d029e029808d014b0044023867c812f09bc390405386f6023400383591b7a219c02a805300b5023600182bc80e71c8c1c0869e809707ac02580a880a71a440b74047808e06ec00e82550df61d4c170856d012a05e40e2814b014e3852023c01d000e0d6413480c30386011c00184d501d61c42023c047003a001c1ac826901860a5c0e181f500a6132410c845f0bb205d46de8073108630e4530826518ae01c401280e309522242039c1f5033a03343d08c3914c20bec0578ae080a7011c00e800706b209a406181c300e636f40468053012d02360fa80c3014a210c62a8c3914c2314c04684a5024a059c6be8ae0814b067406687a118aa30e45308c5315c212940c2408d85f61ac2039c01d000e0d6413480c306ea034c0ea808c808f0074003835904d2030c0e1812302ea029415381d502460dd40238072814b030c001813e808f023409f402f90d632246b7823b0b99007600e800309aa0422013c8f70d3a2a9a00ec631037e070c00e8027043a011c01780a506ae03bc0ae838f0ad20c1402f80c70abe065c06a40ef814a06fc017801d0c62070c1c4810d124a05dc4c0845d01e502960df802f003a009c10e863103860d74052834d0882043406ac92502ee260407a80f2814b07440fa805313d603543048148805f06fc00e8027043a011c119863103860d641ad8d15006201dc02989eb00c620f43da88130ad615a422786bb005d009e0df804d003a08cc66481bf042e19fc036845f0992070c086856707fe26040778748803b06fc0fa81c30a9e0c1c184818b031a15b40c0801d08be332426685d90f861a7455380a5023a054200ec3090ad215ac18381890a9e18c40df81c3003a0d641ad8311004e113c2028dbd005f1b9c629401d8a9e06fc0e1801d026a011c6c881770356053200ec1bf061215b42b58307031a062c2a781c306f60d5c00e869d005e246c0a981d11ade131424f841b02fe19042dc413f81d604fa0a9c3b70a4a159a0a8c8431b7a29c203cc1ab00f104fe4338010821b0604086401d80c600741c7413b8a06171c14f820082730a7415881d280f30c64008404f875a371c027404985a20562022c07907fd010e00181391b22011c10e8d7d1b2205440218049008a00bc0688235055e10dc0018563035104e6176800681230d340a9816d01220c6c1ae40db926a025406d41339bfa1c42098c213018620ac6e74123871e36f40084095812a0406080802f044604263d78710820300bc133802f037d03ee003863081e72bc46358885184103be35982270ee500b601680251495032e421843703a5030e061866f0ed5030e23a844100d60b6c17089eb0dc605cc3ac40a990d607b41bb408f837201a2040c7d100d101d603a835906b600c40e3806b00c501de0e380d900c621a44ad81330c820cda03ac35b0062001403b808113d6357c3e8807501b2011c09a85110025020603b800506b20d6c6018a4917f6296425281250102372408440779a2a0edc1ad835907de0f8423b806b1b9600141ad803110ca1b1c00980d9008e0a4c3a78bb109e62d2a03ac7d10d8d01361ac835b007705d4002403580ee04ca013c0310622328c35d4021873a0dcc284850b01f5007e6ad8db2803b012409f40118022000c0104011803a2a440088b8f003e009c68a8a92804f07d401a8b93094a00745488027172a2a4c1f38b8d17220edc07788e0806b00745488011171e00d409d8b52806b00445c7801d15222a4c0af801e804f00745488011171e007c0448027003a2a440088b8f07ae0ada013c011171e0084013815f0a7a2e4a013c011004e2e3a010c01d152200445c7801f8272274a00ec011171e00745c9801f0a7a008200fc01d006a007c15b403583ea000c3ce401f80222e3c00f8b75079a2e4200fc011171e37245ca83cf172100765c8801f16ea00746f68b8c804f15045a9401f803a2e340088b8f1b922e5400f84a913a615045a9890d160a17645c081a10c36174401340219b922e5200fc03300da032a00ec01d019a001a00ec0cd002200745c78b9116ea0f346a0401d83ea344c0fc401181e600440fa8123003a2e5417e801e803b2e440798a9107ba061c01a89d2802300841db801102c600746f580a8803b00841db801102c607a45ca4011804205a400e80a9030e274c5c9801f0a06173c02680110f9e079a00ec16900422a445c9818713a62e0401d801d003e0e444588503039e171c0d681010262162c2c4819f011e01d403880c282d300841938b9502d200cc0f4cb7507b22e420b4c0d1003d03ce00f83e511fa37545ca4021830e274c00f8d0707c2033c361401f82d2007c5ca83f107da03ca00fc169030e008400f83ef040e2a4200fc021003d03ce0f98a90803f061c4e9801f01e62e4c3ce8cba81e7061c4e981f716a62dd43e9890d01e500865c684fd02d2171c319802107de2a445c882a9040900862e7860d02d20edc0c389d316ea00843d64169971a07a45ca81ff1522082c2e3863302d1082e0ff8a9103d22e540c3820783f602f2102c359170d07fe0f48b8d172a37ac5ba83c7092d07a60f48b8d064e2a441e28b9083d3) (ReplayFast.packedGroup 6 0x1564629854117b500ce6e48032808337246028c5b14ce0d640b58c3d00e2051a019cbab17fe1504602400b8052002c6e480071bd6003e66a814c801700b4014800f1b92108400580070299003e014800f1bd6372462b400f800e00a40168519001637ac0a6400b9bd6010449d800b00b20bec34d400b8082033402c800b0d460042005cdeb0066002c00786910f0a1092020c059021a00de003821a805b02240fd40238596008a014c0290bb200a4008802d000e2edc3e0823317e208ac17c8dbb01f61d6a016c007005a00a410e8dfb1ade32a40038036805b305c0148011013221ac4f68b17000e04ec5db4029805a00a426a402d800e2edc014802d00be004460b820f0d9500a60328029000e2eda014c02d00be004401482db10fe0a5c0168279052e0c3402f801103fa10dc609402980520a5c031802d00be0044184830710fe15ac0c58965006f35fc0a14029852e018c0168c0f0022253c58b84b3008200a4184830700fa075a014c037129e2c5c14b830d0c6207d402f801105b600a40868abe805300a4130825704720592032c02d1b9e0042031c007037d00b6003802d00222edc1018a4b00be018c4f680b70d3d018e001802d80222edc101802d149608dc607805f00ca305c33d82231976150c2e385cb182618cc2f184f100862afc03180bb0e9e2edc2a18c130a761dbc483830d0c3e304406f84370ef610e42008241076e0e52032c011040608dc02f80370396171c2e585d30bc6202c58b821703ba27b405b80638536097a01bc4a9006d017e00880c301ae033c0368007176e087469b8dce806f117c60c4035814200d2012c485090e15ac445401f818e000c0128001006e10841ad889906ae26041fa83ff003e022a01bc38d0ed60e3401b805f000e25b4065800307120dec02b8d1f118e04640d1888105a623c42ab405f871a00dc4b6800300ba017c064837b1ab624240d180fd02321fdc3b540378712001c1c6837b01920c1c16d802500da00dc44a843711e205240e88134806f0e343b580c9000e0c1c16d8389071a015c043875111e210dc00e402586ae000c000835b00ba017c06380c90a4a346c28f8509071a0e2400f8339032e249421b81df055d008e171806a8043001c09a400d86b20d6c003800d05da345444683b7004200ec0118071004a0194254803701d207342e386110c6614fc5768ae515ee13f421e8393068a10041b08075159d00de006806505da223468a83b700420d6c1ac803b004601c40188007017a173c2d885a3006e018c04180ad011d018e631853f17c500de05e85c7004a001c09780df0b1200dc03180ad0002221c596853f16810196176888d1a2a0edc010835b06b200ec011806500fe316c4e18c5080ff0bb44468d15076e00841ad83590076008c03f8d45094a262c144407f85da0194012807106b60d6468a803b076e2234003807f18ca2f9463381671196171c2e786110b46193c3fc407f85da0194038835b06b2345401d83b7000e01fc6378bef1196171c3088633069212641cc407f85da019468a83b7020d01d638983108047001c0118a7500ca29145368a77087a037c25288cb0b5e171c088861100ea37cc1198a248047001c0118a1b0a7e03a2011c0070326008c29f8a72804704bc29f8a6a8043223417683590042297452d8a57025e2842010cd15076e2234176835906b6001c010802303aa0012011c07f004603a429f8ada8047008c097809d0a7e2f3a03fc065189631340588c4280472f4c29f8c48804300040568887024100361ac835b001a37ac63980a7095207342e7802318e612a40e685cf0b4604943f7807f02ce0082011c9f313760f7401140a786b2280c032816113e900864de898b136900366f589af00420f8418e89b3000e267c4d7802107c226741ee8359134e0d6c4d4800d0a7e26c46e989a506c224141b8876c814b001c111409d989a2b6c0978c408137074c07483bf07ae2f92046c485090e01f62b5897880cf147c6df85070595014e33a801080a335b40914021933a26ac09789b2803307846c04013846624ca003c0130a4a004c00383e707da01f4033826900a20064029809d055a17341f383ed076e372422f81f500422b8462a8a6118a635fc17b8167094a16ba010cdc908be36f41ac831b004235bc10f407d800e004c13480530062084c03380d90a2101ae6df80748027014400980678032011c21c843700ce09a402880071bd60f841ac831b065e1d4c358807f0dce08344f4833301c1019e02380511946006421b8439000e0c6c188888d025501461348050803f017402f810f018e007c485817d04850146000801900a6001c1ac8813019e084c48a80c300ce27ac0288a8680cf033c098801080a30ab42bd8295190e09b447b40198032019c1c681c1018600040298d190ad615b4003808d00be01b41098d15122a18b43da807d00a2131c035885105c50236495801880cf0e340298cad0de615a448f82bd00be0bb4068838b0c5a1ed404d855c803302340038269003225143794019811a014c22f800704d2357c1ac8dc905fa251424384850a4a35fc68d82ad0312062c0c6856b0ada0c6c4cc89650b9a0a5407f8d2503c6006438d82e31b7e0c64033408d800e0d6c6af801280a70acc029800706b6357a029c007014a0ebc053808d04d2001c02984d50216))) (q (ReplayFast.packedGroup 6 0x5e003800911290056003801500a606fa00ac017002a003c0f58cc100d203b46a3829d08fa001c6bf809b07f2006200bc0ed000e014c010800506b6005a010c053001e008401b8022804303b40038053001e330401080090436133c09e81c88043001c0104023808e0a72010c9c90082074c08980e8803f001c186401d80c2278a007c011000e35fc00e86f3003e023400780db07fd003e0038005001d007e00e801f0386001c010807b01f215c42e68d7904d60eca010c0071a16013c00c401d8386001c00e401f8386001c242801d86b60d5c1c3807b140e0fd41d6801982b600ca008c0190022001c00e8d7f09ae14941db8d1b0a3e251422f8631001201640b680230042007c3bf81f51911008e02d821d005a07ba010c0071c2e008a008c00900aa00441ad8007003a18c400c8027012a010c08a81410041009e1ad8cd906ae13dc0c18021000607d40f78d41145606145b94021800e06fc133828c803b002400e805500210076004858700b200840fa8019000e0d5c1ad8027003a014400f84eb0522211c0ca85d90332050411482f30a7e32d2013c00900b2008400c8007004e15ec48288f706d6087401784d7025209b40c88279086d00be0038021004e24142ba858701cd009e004837b0b0e008400c8421004e06bc3a78170804f001c0aa84368043002400c84d50842001c07284d5000e004402582a5151d0066004802f0042001c02c804700be132466484cd01661764013801903361f0c4e380cb007e2474113814e80bf011c01781f50042001c3a781d313020edc0df80650b6d00be010800709aa00bc023829d02722d6c2658cb0805f011c0d2402180be0024299804700d6001c44a8021050e01b2010c02f00b60082036c007043a07944048509093d017e023800700bd01ae00385d9008e017e304805e807f011c01f401f89d602ac00f406984e209cc00a81f08053055c074401f8052007a002c02900090196014808e80c700a46b0401d8052007202ec029026501460148050804f00a401340438052010a02cc0290245015e01481b480ab00a40d5405380520602025c02910cd00fe01486aa807700a41c7403980521ac201ac54b0a4e02146d5403180122d2a016c0590bae1cb2006c00d020900ae003802b038625b4015800d00d207d40e9835b00122d645a683cd0b6d00ae006845f000e0c342408dcb00d20e1c29283b7000e07d40d3867b0e9e00242db4029801a01aa011c0c506ae012a00fcd7503b500360038023003e000c69c8359001a01d418e40238012000c0fa868f00da008c00181f500121fac160853f16f9008e014802b13d6001c6d4896d000607d40048023000e1a3a015c023000e002400181f50d1e007c050834112d9008e014801f00621f3c28d89eb0142203c6e48d15000e01b400187b5122a04d402e8035069e321c09682631ade2a9a010ccb10ce6074a00ecd810245006e0048010801b000c0fa805700590016006831b000e006c00e8005011d007600d8063000e135408f807280370dec00e8d5f00360d640ea837b06ea0d7c0038021046606fc02a8675042a1d3c5a88a27066a02e4590402186f6001c0df80b50cea19cc5a5833505b100766de835906f607540068dbd06f6024400d8020801b006c1ac8dc71a2a00040068dbd003a15d427388f5089200860038071037e01ba00ec37b1b7a18e41b8819b003a127c47a803f0a1e244200ec431007100366e380010b8234546e3837b001a0dec6af8d1500360d6400382e31a4e06fc00380b50ce6195416a8bee803706ac1ac837b0de606f46f5848b082a15b431c8d6080030d6c000400d9abe001c0bd86e30da6049c4df8137003500060008359001a00ec038400d800e047c047806480030d64003801f000200a400689eb12b6033c036802b0041003600f801d000e146c067805700da047c006401d800e14941f6801d00a605ec00380770a4a0fb41ac835b07ce0edc03c8025090e121403e81890ad2008a03cc1ab00f202fc23b405388be08cc29283ed000e00741ad83590a4a0f9c1f68077000e0c6c0d9807d03aa040c18d810b010213646de805280fb0d6429283e7000e01f414e8009150101f6003845f044501de00f80771a2a033a03bc359003e0fb403ac51b0052007c067803100ee27aa037c8670dce025a016cdcb0019002600480010012030c6e7809f18e222644f5802880130974004871104b61ac2004c02d00ea01bc004402d80ea23bc153830d005901be2218d470059002603a806f0ec61ac43ac807d0ea2024c0d684e10dc605142a6800880eb01bc4b88d47036201d4175811b0ec61ac43ac809301ee138429486570ca617ac06080dd057209fa03ac8ef0ea101be03a897118e208946c081d11ada0a4403e87510eb21b8c140806f0bd101f66c4876a80eb25c46c081d1052211d40d5814880df17c415d402d91d21b22014c01f019e007c01680ad00da00040148a65110e2cfa014c01f00ea002c01680a31976007c03a800b005200041ac80070146171c2e786110b4601bc5318a551476288c6f9843d14be203c29f8a6680eb0b040354071800e362a035c01f019d01961118710803f001c00f8d8b00ca1c44003811e80cb001c00f822280bf25b40e940598876175c36c4041844203c2019c94b03a5002e014802d001637ac02080070066) (q (ReplayFast.packedGroup 4 0xc00880090002001429283b700150026008800900020014005c96d00721d943ad88070be610bc17385fb0bee1da43b38677006900261db8009000e37544b68b5c8003018c00080050016006c01d835706b635fc01e8765022e0942005c00d001e002c1db8496801f0004003800e801b0004003800d001f04046b1400d8076007c000800504120fc40028007008606fc05a8673034a0762001c30d0021000600d80110002117c003800f000600ac1114001800a00442408483000e0034667800111f610d2000c007000a00442408483199e0034000800700ae3754265818e801b00041ab8005002212042418007076e003c001805303ea333c006866309ca3324482874f03b2010c0228dcf0092092c11984c2801b001c667896d0dd2000c0fa800713b6004c00181f5000e350451a8bb5001a04940b38028802735045df400f800a00442408483000e333c03880a500ba19cc00e4005801e0042000c30f000a00041ad800a801f007c009800f000e01c426a80b30cc601340fa828f00121d3c3474013802e004c00f80108027003c00380150a3e1424009835b06ae00243a782288027004428f8507002a003c00386f3090e1d3c0c4801300ce00c200ac00f000e147c2848011004a0d6c1ab800912da08a2007c00f002a09d424e8c83099a) (ReplayFast.packedGroup 0 0x8003070e0042001c01b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21921 : (runProg 6 (evenMask 217) (s21921,get4 s21921 0) p21921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u86 := (R (R (R (R (R Z5330 u22 22) u26 26) u36 36) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u56 := (R (R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100) u120 120)
  have u62 := (R (R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100) u126 126)
  have u64 := (R u63 (R u62 (R u60 Z3265 60) 62) 63)
  have good : Claims4 f s21921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6040 u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R Z6878 u110 110),Z980,Z980⟩,⟨Z2189,(R Z7714 u110 110),Z2189,Z2189⟩,Z3619⟩,⟨⟨(R Z268 u22 22),Z6284,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1366,Z7063,Z1366,Z1366⟩,Z2497,Z3868⟩,⟨⟨(R u12 Z463 12),Z6538,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1631 u64 64),(R Z7309 u88 88),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u49 Z2930 49),Z5178⟩,⟨⟨(R u15 Z731 15),Z6670,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u56 Z2040 56),(R Z7532 u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 Z3261 127),(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6070 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z6938 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2242,(R Z7759 u110 110),Z2242,Z2242⟩,Z3665⟩,⟨⟨(R u79 Z335 79),(R Z6358 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u12 Z1411 12),Z7109,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u49 Z2543 49),Z4802⟩,⟨⟨(R u15 Z525 15),Z6566,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1783,(R Z7399 u88 88),Z1783,Z1783⟩,(R (R (R Z3015 u90 90) u114 114) u124 124),Z5260⟩,⟨⟨(R u79 Z755 79),(R Z6720 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2115,(R (R Z7563 u88 88) u110 110),Z2115,Z2115⟩,Z3375,(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6108,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z6978 u70 70) u110 110),Z1154,Z1154⟩,⟨Z2303,Z7805,Z2303,Z2303⟩,Z3722⟩,⟨⟨Z372,(R Z6384 u88 88),Z372,Z372⟩,⟨Z1480,Z7131,Z1480,Z1480⟩,(R u113 Z2634 113),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u12 Z588 12),Z6607,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1885,(R Z7483 u110 110),Z1885,Z1885⟩,(R u60 Z3087 60),Z5457⟩,⟨⟨(R u79 Z793 79),Z6747,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2141,Z7651,Z2141,Z2141⟩,Z3464,Z5958⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6146,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,(R Z7017 u70 70),Z1235,Z1235⟩,⟨(R Z2370 u38 38),Z7836,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3765⟩,⟨⟨(R u1 Z421 1),Z6466,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u86 Z1540 86),Z7153,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u63 (R u56 Z2814 56) 63),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨Z680,Z6634,Z680,Z680⟩,⟨Z1978,(R Z7513 u88 88),Z1978,Z1978⟩,(R u63 Z3241 63),(R (R Z5538 u26 26) u90 90)⟩,⟨⟨Z950,Z6824,Z950,Z950⟩,⟨Z2164,Z7673,Z2164,Z2164⟩,Z3536,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6047 u70 70) u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z984 18),(R Z6889 u70 70),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2214,Z7726,Z2214,Z2214⟩,Z3635⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6311,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1375,(R Z7083 u88 88),Z1375,Z1375⟩,(R Z2503 u110 110),Z3881⟩,⟨⟨Z492,Z6543,Z492,Z492⟩,⟨(R Z1654 u88 88),(R Z7317 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2946 113),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z6676 u110 110),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z2060 102),(R Z7541 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3317,(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z6075 u70 70),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6948 u70 70) u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7767,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3680⟩,⟨⟨(R u79 Z344 79),(R Z6366 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7113,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 (R u18 Z2550 18) 49),Z4809⟩,⟨⟨(R u79 Z555 79),Z6571,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z7424,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u63 (R u60 Z3025 60) 63),(R (R Z5272 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z6724 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2122,Z7633,Z2122,Z2122⟩,Z3399,Z5824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z6985 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2342 u110 110),(R Z7812 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3742⟩,⟨⟨Z397,(R Z6399 u88 88),Z397,Z397⟩,⟨Z1495,Z7137,Z1495,Z1495⟩,Z2647,(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z645 79),Z6611,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7496 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z3124,(R (R Z5466 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z6776,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z2145,(R Z7656 u110 110),Z2145,Z2145⟩,Z3489,Z5970⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6151,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1273,(R Z7022 u70 70),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7843 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3823⟩,⟨⟨(R u65 Z434 65),(R Z6480 u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7158,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨Z690,(R Z6639 u110 110),Z690,Z690⟩,⟨Z2004,(R Z7517 u88 88),Z2004,Z2004⟩,(R u127 Z3248 127),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z961,(R Z6835 u110 110),Z961,Z961⟩,⟨Z2171,Z7679,Z2171,Z2171⟩,Z3574,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6055 u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z6893 u70 70),Z989,Z989⟩,⟨Z2224,Z7748,Z2224,Z2224⟩,Z3642⟩,⟨⟨(R u15 Z308 15),Z6322,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,(R Z7088 u88 88),Z1390,Z1390⟩,(R u49 Z2510 49),Z3886⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6548,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7338,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u113 Z2955 113),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z746 79),Z6688,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z7548 u88 88) u110 110),Z2083,Z2083⟩,Z3324,Z5739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6082 u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u81 81) u117 117),(R (R (R Z6955 u70 70) u88 88) u110 110),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7781,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3691⟩,⟨⟨Z356,(R Z6373 u88 88),Z356,Z356⟩,⟨(R (R Z1445 u76 76) u124 124),Z7118,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R u49 Z2598 49),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u12 Z567 12),Z6576,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1810,Z7446,Z1810,Z1810⟩,(R u127 Z3061 127),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6728 u70 70),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2133 u97 97),Z7640,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3418,Z5843⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1189 56),(R Z7004 u70 70),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u62 Z2351 62),Z7822,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3756⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z6422,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1500,Z7144,Z1500,Z1500⟩,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R u79 Z656 79),Z6618,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1906 102),(R Z7504 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3163 127),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z917,(R Z6796 u88 88),Z917,Z917⟩,⟨Z2149,Z7662,Z2149,Z2149⟩,Z3496,Z5982⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6159,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7030 u70 70),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3831⟩,⟨⟨(R u65 Z446 65),Z6494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7163 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u56 Z2866 56),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z709,Z6644,Z709,Z709⟩,⟨Z2024,(R Z7522 u88 88),Z2024,Z2024⟩,(R u127 Z3252 127),(R (R Z5566 u26 26) u90 90)⟩,⟨⟨(R Z967 u81 81),Z6845,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2178,Z7690,Z2178,Z2178⟩,Z3591,(R Z6015 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6064 u70 70),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1016,(R (R Z6897 u70 70) u110 110),Z1016,Z1016⟩,⟨Z2237,Z7753,Z2237,Z2237⟩,Z3649⟩,⟨⟨(R u15 Z320 15),Z6338,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1400 12),(R Z7094 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u49 Z2518 49),Z4769⟩,⟨⟨Z512,(R Z6555 u110 110),Z512,Z512⟩,⟨(R (R Z1737 u33 33) u38 38),Z7372,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2965,(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u79 Z750 79),(R Z6700 u110 110),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2108 u33 33),(R Z7556 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3352,(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6090 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R Z6974 u70 70),Z1130,Z1130⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7798,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3703⟩,⟨⟨Z366,(R Z6380 u88 88),Z366,Z366⟩,⟨Z1466,Z7123,Z1466,Z1466⟩,(R u113 Z2623 113),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u12 Z580 12),Z6590,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7465,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u60 Z3075 60),(R (R Z5426 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),Z6737,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2137,Z7646,Z2137,Z2137⟩,Z3439,Z5915⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6141,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u56 Z1200 56),(R Z7011 u70 70),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2358 62),(R Z7827 u110 110),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3761⟩,⟨⟨(R u1 Z408 1),Z6456,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 Z1516 62),(R Z7148 u110 110),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u49 Z2717 49),Z5069⟩,⟨⟨(R u79 Z660 79),Z6628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z7508 u88 88) u110 110),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R u62 Z3196 62),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z940 u17 17),(R Z6803 u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2153,Z7668,Z2153,Z2153⟩,Z3517,Z5994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1287 u81 81),(R Z7054 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R Z2475 u64 64),Z3861⟩,⟨⟨(R u65 Z452 65),Z6514,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1617,(R Z7169 u110 110),Z1617,Z1617⟩,(R (R u56 Z2884 56) u64 64),Z5166⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z6656,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z2029,(R Z7526 u88 88),Z2029,Z2029⟩,(R u127 Z3256 127),(R (R Z5598 u36 36) u100 100)⟩,⟨⟨(R u18 Z972 18),(R Z6865 u110 110),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2185 u110 110),Z7696,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3615,Z6026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6042 u70 70),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z981 18),(R Z6880 u110 110),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2191,Z7715,Z2191,Z2191⟩,Z3620⟩,⟨⟨(R Z269 u38 38),(R Z6294 u88 88),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1369,Z7067,Z1369,Z1369⟩,Z2498,Z3874⟩,⟨⟨Z466,Z6539,Z466,Z466⟩,⟨Z1645,(R Z7310 u88 88),Z1645,Z1645⟩,(R u49 Z2932 49),Z5179⟩,⟨⟨(R u15 Z735 15),Z6672,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u56 Z2050 56),(R Z7534 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3263 127),Z5694⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6071 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6939 u70 70),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u60 Z2245 60),Z7760,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3666⟩,⟨⟨(R u79 Z340 79),(R Z6362 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z7110,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,(R u49 Z2544 49),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u15 Z531 15),Z6567,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7401 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6721 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2116,(R Z7565 u88 88),Z2116,Z2116⟩,Z3378,(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6114 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z6979 u70 70),Z1167,Z1167⟩,⟨Z2318,Z7807,Z2318,Z2318⟩,Z3724⟩,⟨⟨Z377,(R (R Z6386 u88 88) u110 110),Z377,Z377⟩,⟨Z1490,Z7132,Z1490,Z1490⟩,(R u113 Z2635 113),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u12 Z590 12),Z6608,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7489 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u60 Z3091 60),Z5458⟩,⟨⟨(R u79 Z794 79),(R Z6765 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2142,Z7652,Z2142,Z2142⟩,Z3465,Z5959⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6147,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1247,(R (R Z7018 u70 70) u110 110),Z1247,Z1247⟩,⟨Z2401,(R Z7837 u110 110),Z2401,Z2401⟩,Z3773⟩,⟨⟨(R u1 Z423 1),Z6467,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z7154 u110 110),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,(R u63 (R u56 Z2815 56) 63),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z686,Z6635,Z686,Z686⟩,⟨Z1984,(R Z7514 u88 88),Z1984,Z1984⟩,(R u63 Z3242 63),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z951,Z6826,Z951,Z951⟩,⟨Z2165,(R Z7674 u110 110),Z2165,Z2165⟩,Z3547,Z6003⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6050 u70 70),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u18 Z985 18),(R Z6890 u70 70),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2217,(R Z7727 u110 110),Z2217,Z2217⟩,Z3637⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z6312,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1376,(R Z7084 u88 88),Z1376,Z1376⟩,(R Z2504 u110 110),Z3883⟩,⟨⟨Z503,Z6544,Z503,Z503⟩,⟨(R Z1656 u88 88),(R Z7319 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2947 113),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),Z6679,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2065,(R Z7545 u88 88),Z2065,Z2065⟩,Z3318,(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6076 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1051 86),(R (R Z6949 u70 70) u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7771,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3684⟩,⟨⟨(R u79 Z346 79),(R Z6367 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z7114 u110 110),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u49 (R u18 Z2551 18) 49),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z556 79),Z6572,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1791 u33 33),Z7426,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u63 Z3037 63),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z6725 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2125,Z7636,Z2125,Z2125⟩,Z3412,Z5828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z6994 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2343 u110 110),(R Z7814 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3745⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6410,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1496,Z7138,Z1496,Z1496⟩,(R u60 (R u56 Z2665 56) 60),Z4877⟩,⟨⟨(R u79 Z646 79),Z6612,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1897 u33 33),(R Z7501 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u63 (R u62 Z3127 62) 63),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z6785,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2146,Z7659,Z2146,Z2146⟩,Z3491,(R Z5974 u88 88)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6152,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1274,(R Z7024 u70 70),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7845 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3826⟩,⟨⟨(R u65 Z437 65),Z6482,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7159 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),Z5116⟩,⟨⟨Z691,(R Z6640 u110 110),Z691,Z691⟩,⟨Z2009,(R (R Z7518 u88 88) u110 110),Z2009,Z2009⟩,(R u127 Z3249 127),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z964 u81 81),Z6838,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2172,Z7681,Z2172,Z2172⟩,Z3575,Z6011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6059 u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z6894 u70 70),Z1004,Z1004⟩,⟨Z2229,Z7749,Z2229,Z2229⟩,Z3644⟩,⟨⟨(R u15 Z309 15),Z6328,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R Z7089 u88 88),Z1392,Z1392⟩,(R u49 Z2511 49),Z4751⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6551,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z7340,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u113 Z2956 113),(R (R Z5227 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z6690 u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2104 u33 33),(R Z7549 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3326,(R (R Z5761 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6083 u70 70),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z6971 u70 70),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7786,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3697⟩,⟨⟨Z357,(R Z6374 u88 88),Z357,Z357⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z7119,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u49 Z2610 49),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R u12 Z576 12),Z6584,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1811,Z7453,Z1811,Z1811⟩,(R u127 Z3062 127),(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z6730 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2134 u97 97),Z7642,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3420,Z5853⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6137,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z7008 u70 70),Z1190,Z1190⟩,⟨Z2352,(R Z7823 u110 110),Z2352,Z2352⟩,Z3758⟩,⟨⟨(R Z404 u88 88),(R Z6436 u110 110),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,Z7145,Z1503,Z1503⟩,(R (R (R Z2697 u100 100) u114 114) u124 124),Z5062⟩,⟨⟨(R u79 Z657 79),Z6619,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7505 u88 88),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u127 Z3166 127),(R (R Z5514 u26 26) u90 90)⟩,⟨⟨Z934,(R Z6799 u88 88),Z934,Z934⟩,⟨Z2150,(R Z7663 u110 110),Z2150,Z2150⟩,Z3498,Z5990⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6160,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7031 u70 70) u110 110),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u127 (R u79 Z2447 79) 127),Z3832⟩,⟨⟨(R u65 Z447 65),Z6495,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7164,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u56 Z2878 56),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R Z718 u70 70),Z6651,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2025,(R Z7523 u88 88),Z2025,Z2025⟩,(R u127 Z3253 127),(R (R Z5568 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),(R Z6859 u110 110),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2182,Z7692,Z2182,Z2182⟩,Z3596,(R Z6016 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6066 u70 70),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6898 u70 70),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2238,Z7754,Z2238,Z2238⟩,Z3651⟩,⟨⟨(R u79 Z328 79),(R Z6350 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u60 Z1401 60),Z7102,(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6556 u110 110),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u102 Z1756 102),Z7376,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u62 (R u60 Z2977 60) 62),Z5247⟩,⟨⟨(R u79 Z751 79),Z6708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2110,(R Z7558 u88 88),Z2110,Z2110⟩,Z3357,(R (R Z5768 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6091 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R Z6975 u70 70),Z1135,Z1135⟩,⟨Z2295,(R Z7799 u110 110),Z2295,Z2295⟩,Z3706⟩,⟨⟨Z367,(R Z6381 u88 88),Z367,Z367⟩,⟨Z1471,Z7125,Z1471,Z1471⟩,(R u113 Z2624 113),Z4852⟩,⟨⟨(R u12 Z581 12),Z6592,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7467,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u60 Z3080 60),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),Z6740,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2138,Z7647,Z2138,Z2138⟩,Z3456,Z5942⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6142,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u56 Z1201 56),(R (R Z7012 u70 70) u110 110),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u62 Z2360 62),(R Z7829 u110 110),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3762⟩,⟨⟨(R u1 Z411 1),Z6458,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1528 86),Z7149,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u49 Z2719 49),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z669,Z6630,Z669,Z669⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z7509 u88 88),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,(R (R u62 (R Z3199 u54 54) 62) u64 64),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z941 u17 17),Z6818,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2154,(R Z7669 u110 110),Z2154,Z2154⟩,Z3519,Z5996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6267,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z7057,Z1341,Z1341⟩,(R Z2477 u64 64),Z3863⟩,⟨⟨Z455,Z6522,Z455,Z455⟩,⟨Z1627,Z7171,Z1627,Z1627⟩,Z2912,Z5167⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6659 u110 110),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z2030,(R (R Z7527 u88 88) u110 110),Z2030,Z2030⟩,(R u127 Z3257 127),(R (R Z5613 u36 36) u100 100)⟩,⟨⟨(R u18 Z973 18),Z6866,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2186,Z7705,Z2186,Z2186⟩,Z3616,(R Z6031 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6043 u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z982 18),(R Z6885 u70 70),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2210,Z7717,Z2210,Z2210⟩,Z3632⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6300,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1370,Z7074,Z1370,Z1370⟩,(R Z2501 u110 110),Z3875⟩,⟨⟨(R u12 Z472 12),Z6540,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1648,(R Z7313 u88 88),Z1648,Z1648⟩,(R u113 Z2940 113),Z5183⟩,⟨⟨(R u15 Z737 15),(R Z6674 u110 110),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7538 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3300 127),(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z6072 u70 70),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,(R Z6945 u70 70),Z1023,Z1023⟩,⟨(R u60 Z2248 60),Z7762,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3668⟩,⟨⟨(R u79 Z341 79),(R Z6363 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z7111,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,(R u49 (R u18 Z2545 18) 49),Z4806⟩,⟨⟨(R u79 Z550 79),Z6568,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7403 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R (R (R (R Z3017 u90 90) u114 114) u124 124) u126 126),(R (R Z5270 u36 36) u100 100)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6722 u70 70),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2119,Z7578,Z2119,Z2119⟩,Z3380,(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6116 u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,(R Z6981 u70 70),Z1168,Z1168⟩,⟨Z2338,(R Z7808 u110 110),Z2338,Z2338⟩,Z3737⟩,⟨⟨Z378,(R (R Z6387 u88 88) u110 110),Z378,Z378⟩,⟨Z1491,(R Z7133 u110 110),Z1491,Z1491⟩,(R u113 Z2636 113),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u15 Z621 15),Z6609,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7491 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R (R u60 Z3094 60) u64 64),Z5460⟩,⟨⟨(R Z810 u76 76),Z6767,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2143,Z7653,Z2143,Z2143⟩,Z3467,Z5960⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6148,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z7019 u70 70),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7839 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3774⟩,⟨⟨(R u1 Z424 1),Z6472,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1553,Z7155,Z1553,Z1553⟩,(R u63 Z2826 63),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z688,Z6636,Z688,Z688⟩,⟨Z2001,(R Z7515 u88 88),Z2001,Z2001⟩,(R u63 Z3244 63),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z952,Z6829,Z952,Z952⟩,⟨Z2166,Z7677,Z2166,Z2166⟩,Z3553,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6051 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z986 18),(R Z6891 u70 70),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2219,Z7731,Z2219,Z2219⟩,Z3639⟩,⟨⟨Z300,Z6314,Z300,Z300⟩,⟨Z1388,(R Z7085 u88 88),Z1388,Z1388⟩,Z2505,Z3884⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6546,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),Z7335,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2952 113),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),Z6680,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z2071 102),(R Z7546 u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3320,Z5726⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z6079 u70 70),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u86 Z1052 86),(R (R Z6952 u70 70) u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7775,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3689⟩,⟨⟨Z353,(R Z6368 u88 88),Z353,Z353⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7115,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,Z2594,(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z557 79),Z6574,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,(R Z7430 u110 110),Z1808,Z1808⟩,(R u127 Z3056 127),Z5303⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6726 u70 70),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2130 u97 97),Z7638,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3415,Z5838⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6131,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z6996 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2344 u110 110),Z7816,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3746⟩,⟨⟨(R Z401 u70 70),Z6412,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1497,Z7140,Z1497,Z1497⟩,(R (R (R (R Z2694 u100 100) u114 114) u120 120) u124 124),Z4878⟩,⟨⟨(R u79 Z647 79),(R Z6615 u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1899 102),(R Z7502 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 (R u62 Z3128 62) 63),Z5495⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z6794 u88 88),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z2147,Z7660,Z2147,Z2147⟩,Z3493,(R Z5975 u88 88)⟩⟩,⟨⟨⟨Z194,(R Z6155 u110 110),Z194,Z194⟩,⟨Z1277,(R Z7026 u70 70),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7847,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3829⟩,⟨⟨(R u65 Z440 65),Z6484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7160,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2855 u117 117) u120 120),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z694,Z6642,Z694,Z694⟩,⟨Z2015,(R Z7519 u88 88),Z2015,Z2015⟩,(R u127 Z3250 127),(R (R Z5559 u26 26) u90 90)⟩,⟨⟨(R Z965 u81 81),Z6841,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2176,(R Z7682 u110 110),Z2176,Z2176⟩,Z3578,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6062 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z6895 u70 70),Z1005,Z1005⟩,⟨Z2230,(R Z7750 u110 110),Z2230,Z2230⟩,Z3645⟩,⟨⟨(R u15 Z315 15),Z6330,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,(R Z7090 u88 88),Z1393,Z1393⟩,(R u49 Z2514 49),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R Z510 u90 90),Z6552,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7352,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u113 Z2958 113),(R (R Z5228 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z6691 u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2105 u33 33),(R Z7551 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3327,(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z6084 u70 70),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R Z6972 u70 70),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7787 u110 110),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3699⟩,⟨⟨Z364,(R Z6375 u88 88),Z364,Z364⟩,⟨Z1447,Z7120,Z1447,Z1447⟩,(R u113 Z2621 113),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R u12 Z578 12),(R Z6587 u110 110),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7461,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z3063 127),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u15 Z767 15),(R Z6734 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2135 u97 97),Z7644,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3434,Z5882⟩⟩,⟨⟨⟨Z139,Z6139,Z139,Z139⟩,⟨(R u56 Z1191 56),(R Z7009 u70 70),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u62 Z2354 62),Z7824,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3759⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z6440,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u62 Z1504 62),Z7146,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R (R (R Z2699 u100 100) u114 114) u120 120) u124 124),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R u79 Z658 79),Z6620,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1951 102),(R Z7506 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3175 u117 117) u126 126),(R (R Z5516 u26 26) u90 90)⟩,⟨⟨(R Z938 u17 17),(R Z6801 u88 88),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2151,Z7666,Z2151,Z2151⟩,Z3500,Z5991⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6166,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7033 u70 70) u110 110),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2454,Z3854⟩,⟨⟨(R u65 Z449 65),Z6496,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R u56 (R Z2880 u54 54) 56) u64 64),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z6654,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2027,(R Z7524 u88 88),Z2027,Z2027⟩,(R u127 Z3254 127),(R (R Z5577 u26 26) u90 90)⟩,⟨⟨Z970,Z6862,Z970,Z970⟩,⟨(R Z2183 u110 110),(R Z7693 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3613,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6067 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z6900 u70 70),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2240,(R Z7755 u110 110),Z2240,Z2240⟩,Z3661⟩,⟨⟨(R u79 Z331 79),(R Z6353 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u12 Z1402 12),Z7107,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 Z2531 113),Z4773⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6558,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u114 114),Z7378,(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R (R Z1762 u97 97) u100 100) u114 114)⟩,(R (R (R Z3012 u114 114) u124 124) u126 126),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R u79 Z752 79),(R Z6713 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2112,(R Z7560 u88 88),Z2112,Z2112⟩,Z3372,(R (R Z5769 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6092 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R Z6976 u70 70),Z1136,Z1136⟩,⟨Z2300,Z7802,Z2300,Z2300⟩,Z3719⟩,⟨⟨Z368,(R Z6382 u88 88),Z368,Z368⟩,⟨Z1478,Z7127,Z1478,Z1478⟩,(R u113 Z2632 113),Z4853⟩,⟨⟨(R u12 Z585 12),Z6602,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1817 u97 97),Z7469,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u60 Z3085 60),Z5432⟩,⟨⟨(R u79 Z788 79),Z6741,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2139,(R Z7648 u110 110),Z2139,Z2139⟩,Z3460,(R Z5954 u70 70)⟩⟩,⟨⟨⟨Z173,Z6143,Z173,Z173⟩,⟨(R u56 Z1202 56),(R Z7015 u70 70),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u62 Z2364 62),Z7831,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3763⟩,⟨⟨(R u1 Z414 1),Z6461,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,Z7151,Z1529,Z1529⟩,(R Z2724 u54 54),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z671,Z6631,Z671,Z671⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z7511 u88 88),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,(R (R u62 (R Z3201 u54 54) 62) u64 64),(R (R Z5535 u26 26) u90 90)⟩,⟨⟨Z948,Z6819,Z948,Z948⟩,⟨Z2155,Z7670,Z2155,Z2155⟩,Z3524,Z5998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z7060,Z1343,Z1343⟩,(R Z2478 u64 64),Z3864⟩,⟨⟨Z459,Z6534,Z459,Z459⟩,⟨(R Z1629 u64 64),Z7299,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2920 49),Z5173⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z6660 u110 110),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u56 Z2038 56),(R Z7528 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3259 127),Z5627⟩,⟨⟨(R u18 Z974 18),(R Z6874 u110 110),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2187 u110 110),Z7712,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3617,(R Z6032 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6046 u70 70) u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z983 18),(R (R Z6887 u70 70) u88 88),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2212,Z7724,Z2212,Z2212⟩,Z3633⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z6310,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1371,Z7077,Z1371,Z1371⟩,(R Z2502 u110 110),Z3880⟩,⟨⟨(R Z484 u26 26),Z6541,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1653 u88 88),(R Z7315 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2943 113),Z5211⟩,⟨⟨(R u15 Z741 15),(R Z6675 u110 110),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z2058 102),(R Z7539 u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z5710 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6074 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z6947 u70 70) u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u12 Z2249 12),(R Z7765 u110 110),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3670⟩,⟨⟨(R u79 Z343 79),(R Z6364 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1425,Z7112,Z1425,Z1425⟩,(R u49 Z2549 49),Z4807⟩,⟨⟨(R u79 Z551 79),Z6570,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7404 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u63 (R u60 Z3024 60) 63),(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z6723 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2121,Z7618,Z2121,Z2121⟩,Z3395,Z5823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6120,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,(R Z6982 u70 70),Z1171,Z1171⟩,⟨Z2340,Z7811,Z2340,Z2340⟩,Z3741⟩,⟨⟨Z386,(R Z6390 u88 88),Z386,Z386⟩,⟨Z1494,Z7136,Z1494,Z1494⟩,Z2645,(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u15 Z622 15),Z6610,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7494 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R (R u60 Z3096 60) u64 64),(R (R Z5465 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),Z6772,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z2144,Z7654,Z2144,Z2144⟩,Z3488,Z5968⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6150,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z7021 u70 70),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7841,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3806⟩,⟨⟨(R u1 Z426 1),Z6476,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7157,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2849 127),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z689,(R Z6638 u110 110),Z689,Z689⟩,⟨Z2002,(R Z7516 u88 88),Z2002,Z2002⟩,(R (R u63 Z3247 63) u64 64),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z960,Z6832,Z960,Z960⟩,⟨Z2170,(R Z7678 u110 110),Z2170,Z2170⟩,Z3555,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6054 u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R Z6892 u70 70),Z988,Z988⟩,⟨Z2223,Z7734,Z2223,Z2223⟩,Z3641⟩,⟨⟨(R u15 Z302 15),Z6320,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1389,(R Z7086 u88 88),Z1389,Z1389⟩,(R u49 Z2509 49),Z3885⟩,⟨⟨(R Z507 u76 76),Z6547,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,Z7336,Z1712,Z1712⟩,(R u113 Z2953 113),(R (R Z5224 u26 26) u90 90)⟩,⟨⟨(R u79 Z745 79),Z6686,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7547 u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3323,Z5727⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6080 u70 70),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R (R Z6954 u70 70) u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2269,Z7777,Z2269,Z2269⟩,Z3690⟩,⟨⟨Z354,(R Z6370 u88 88),Z354,Z354⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z7117,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u49 Z2597 49),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R Z562 u76 76),Z6575,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,Z7445,Z1809,Z1809⟩,(R u127 Z3057 127),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z6727 u70 70) u110 110),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2131 u97 97),(R Z7639 u110 110),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3417,Z5839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R Z6997 u70 70) u110 110),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2345 u110 110),Z7818,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3747⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z6420,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1499,Z7142,Z1499,Z1499⟩,(R (R (R Z2695 u114 114) u120 120) u124 124),Z4890⟩,⟨⟨(R u79 Z648 79),(R Z6616 u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1901 102),(R Z7503 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3162 127),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z6795 u88 88),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2148,Z7661,Z2148,Z2148⟩,Z3495,Z5978⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6156 u110 110),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R (R Z7027 u70 70) u110 110),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7850 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3830⟩,⟨⟨(R u65 Z441 65),Z6490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7162,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u56 Z2865 56),Z5144⟩,⟨⟨Z703,Z6643,Z703,Z703⟩,⟨Z2016,(R Z7521 u88 88),Z2016,Z2016⟩,(R u127 Z3251 127),(R (R Z5562 u26 26) u90 90)⟩,⟨⟨(R Z966 u81 81),Z6843,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2177,(R Z7684 u110 110),Z2177,Z2177⟩,Z3579,(R Z6014 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6063 u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,(R Z6896 u70 70),Z1006,Z1006⟩,⟨Z2236,Z7751,Z2236,Z2236⟩,Z3647⟩,⟨⟨(R u15 Z318 15),(R Z6336 u110 110),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,(R (R Z7091 u88 88) u110 110),Z1394,Z1394⟩,(R u49 Z2515 49),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6554 u110 110),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1736 u33 33) u36 36),Z7355,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2961,(R (R Z5231 u26 26) u90 90)⟩,⟨⟨(R u79 Z749 79),(R Z6692 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2107 u33 33),(R (R Z7553 u88 88) u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3351,(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z6087 u70 70) u110 110),Z88,Z88⟩,⟨Z1129,(R Z6973 u70 70),Z1129,Z1129⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7793 u110 110),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3701⟩,⟨⟨Z365,(R Z6379 u88 88),Z365,Z365⟩,⟨Z1452,Z7121,Z1452,Z1452⟩,(R u113 Z2622 113),Z4827⟩,⟨⟨(R u12 Z579 12),(R Z6588 u110 110),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7463,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u60 Z3073 60),(R (R Z5424 u26 26) u90 90)⟩,⟨⟨(R u15 Z768 15),Z6736,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2136,Z7645,Z2136,Z2136⟩,Z3437,(R Z5899 u88 88)⟩⟩,⟨⟨⟨Z141,Z6140,Z141,Z141⟩,⟨(R u56 Z1192 56),(R Z7010 u70 70),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2355,Z7826,Z2355,Z2355⟩,Z3760⟩,⟨⟨Z406,Z6455,Z406,Z406⟩,⟨(R u62 Z1510 62),Z7147,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u49 Z2712 49),Z5068⟩,⟨⟨(R u79 Z659 79),Z6627,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z7507 u88 88),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,(R u62 Z3183 62),(R (R Z5517 u26 26) u90 90)⟩,⟨⟨(R Z939 u17 17),(R (R Z6802 u88 88) u110 110),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2152,Z7667,Z2152,Z2152⟩,Z3505,Z5992⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6168,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7035 u70 70),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2465,Z3860⟩,⟨⟨(R u65 Z450 65),Z6506,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R Z7167 u110 110),Z1606,Z1606⟩,(R (R u56 (R Z2883 u54 54) 56) u64 64),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R Z720 u110 110),Z6655,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2028,(R Z7525 u88 88),Z2028,Z2028⟩,(R u127 Z3255 127),(R (R Z5588 u36 36) u100 100)⟩,⟨⟨(R u18 Z971 18),Z6864,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z2184 u110 110),Z7694,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3614,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z6068 u70 70),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6920 u70 70),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2241,Z7758,Z2241,Z2241⟩,Z3663⟩,⟨⟨(R u79 Z334 79),(R Z6354 u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z7108,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u15 Z524 15),Z6560,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1765,Z7380,Z1765,Z1765⟩,(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z6719 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2113,(R (R Z7561 u88 88) u110 110),Z2113,Z2113⟩,Z3373,(R (R Z5770 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6099 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1153,(R Z6977 u70 70),Z1153,Z1153⟩,⟨Z2302,Z7803,Z2302,Z2302⟩,Z3721⟩,⟨⟨Z369,(R Z6383 u88 88),Z369,Z369⟩,⟨Z1479,Z7130,Z1479,Z1479⟩,(R u113 Z2633 113),Z4855⟩,⟨⟨(R u12 Z587 12),Z6603,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1871,Z7471,Z1871,Z1871⟩,(R u60 Z3086 60),(R (R Z5454 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z6744 u110 110),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2140,Z7649,Z2140,Z2140⟩,Z3463,(R Z5955 u70 70)⟩⟩,⟨⟨⟨Z179,Z6144,Z179,Z179⟩,⟨(R Z1203 u22 22),(R Z7016 u70 70),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u62 Z2367 62),(R Z7833 u110 110),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3764⟩,⟨⟨(R u1 Z415 1),Z6463,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1534 86),Z7152,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2806,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z678,Z6633,Z678,Z678⟩,⟨Z1977,(R Z7512 u88 88),Z1977,Z1977⟩,(R u63 Z3239 63),(R (R Z5537 u26 26) u90 90)⟩,⟨⟨Z949,Z6822,Z949,Z949⟩,⟨Z2156,Z7672,Z2156,Z2156⟩,Z3525,Z5999⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6280 u110 110),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1364,Z7061,Z1364,Z1364⟩,(R Z2479 u64 64),Z3866⟩,⟨⟨(R u12 Z460 12),Z6535,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1630 u64 64),(R Z7308 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u49 Z2921 49),Z5174⟩,⟨⟨(R u15 Z730 15),Z6664,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2039,(R Z7530 u88 88),Z2039,Z2039⟩,(R u127 Z3260 127),(R (R Z5653 u36 36) u100 100)⟩,⟨⟨Z975,Z6875,Z975,Z975⟩,⟨(R Z2188 u110 110),Z7713,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3618,(R Z6039 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21921 ok21921)
