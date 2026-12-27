import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896134290838605381660) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 122605479002132) (lf 31339370061863) (lf 31339370061863)) (node (lf 1080987069898670224) (lf 846753699786522636) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130745)) (node (node (lf 13624270987) (lf 119859653066816) (lf 13624270987) (lf 13624270987)) (node (lf 4094058517) (lf 860288695306485802) (lf 4094058517) (lf 4094058517)) (node (lf 12765696389844702937114) (lf 9002812830075578630164) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3350935)) (node (node (lf 12013756563) (lf 9150666024534118629430) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 909834889686761540) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 936856480001851428) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 12684861589) (lf 630578720997998600) (lf 12684861589) (lf 12684861589)) (node (lf 127008023109831) (lf 747672308155727880) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 7674674294856513683506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7084252365015470014480))) (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 936830092729516052) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380739747986) (lf 7231970430594467725324) (lf 981902380739747986) (lf 981902380739747986)) (lf 2072701)) (node (node (lf 3154255887) (lf 131955220676686) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 129749620613168) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101239453) (lf 7453367392674450538516) (lf 15101239453) (lf 15101239453)) (lf 3522845)) (node (node (lf 954848892909928580) (lf 7896134310629814681664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389140541) (lf 936859779543466058) (lf 8389140541) (lf 8389140541)) (node (lf 16711999657) (lf 7231925408891845099558) (lf 16711999657) (lf 16711999657)) (lf 3162451)) (node (node (lf 1269903) (lf 882780300131205128) (lf 1269903) (lf 1269903)) (node (lf 5436432453) (lf 945830694041813000) (lf 5436432453) (lf 5436432453)) (node (lf 16577896691) (lf 7674692312553558081592) (lf 16577896691) (lf 16577896691)) (lf 6715398548333900709904))) (node (node (node (lf 2617319431) (lf 7896161319033439420456) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 122608163455012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 9003074034455920082956) (lf 16443416787) (lf 16443416787)) (lf 16980484285)) (node (node (lf 26939175837705) (lf 138553095848026) (lf 26939175837705) (lf 26939175837705)) (node (lf 466999) (lf 1004418177570586674) (lf 466999) (lf 466999)) (node (lf 1827031) (lf 882796790993436708) (lf 1827031) (lf 1827031)) (lf 3195179)) (node (node (lf 10330428900450144256008) (lf 131955623329876) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 516143) (lf 630578717843881992) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 1062947375842476080) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 6509830161) (lf 122604942032908) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 7453367386077380771848) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389332) (lf 9002947957855609290808) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 131951059927056))) (node (node (node (lf 92918464454789) (lf 1490998) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124835161333628944) (lf 134155384815652) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 999917328870719638) (lf 9002776801278559600660) (lf 999917328870719638) (lf 999917328870719638)) (lf 1126035162746568894)) (node (node (lf 936828446616682632) (lf 136351119769646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136902151184553) (lf 1062972119954849848) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 882803388063301668) (lf 1925351) (lf 1925351)) (lf 3440955)) (node (node (lf 10478020867438799962132) (lf 9298122896727891165262) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115624272032) (lf 7305577260705321746440) (lf 106115624272032) (lf 106115624272032)) (node (lf 138554573168874) (lf 936856480001851440) (lf 138554573168874) (lf 138554573168874)) (lf 3277173)) (node (node (lf 100617059377319) (lf 1004411577950584844) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 6936642381429482881036) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 8707809066472044118084) (lf 7986667575) (lf 7986667575)) (lf 138548935098396)))) (node (node (node (node (lf 155659) (lf 9150539909450900865052) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 860288693830090772) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470512453668972429395) (lf 1062926485121531916) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 8389615675)) (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (node (lf 7852154901) (lf 909820589593149482) (lf 7852154901) (lf 7852154901)) (node (lf 16846119115) (lf 7453313349478921994260) (lf 16846119115) (lf 16846119115)) (lf 3326217)) (node (node (lf 1220629) (lf 8855301948771138011194) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 945863680263340100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 1098987168514752548) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 270351) (lf 105012487553032) (lf 270351) (lf 270351)) (node (lf 126458200121478) (lf 7674593206973476683784) (lf 126458200121478) (lf 126458200121478)) (node (lf 13577380161132323242064) (lf 9002857882564526833714) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 8855193839290336739344))) (node (node (node (lf 4630618117) (lf 8264925063722461151272) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 1062930883168428052) (lf 128654538793098) (lf 128654538793098)) (node (lf 1744981) (lf 9002857861673805905932) (lf 1744981) (lf 1744981)) (lf 14020102025499227553852)) (node (node (lf 9731956871) (lf 123159530176596) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 860288695843356722) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159933780124) (lf 9002893894868871446548) (lf 123159933780124) (lf 123159933780124)) (lf 3473695)) (node (node (lf 5838921751) (lf 8265105220901695832128) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 1099000918181838922) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712081577) (lf 7674674288259443916838) (lf 16712081577) (lf 16712081577)) (lf 3293523)) (node (node (lf 1564823) (lf 909801897895477256) (lf 1564823) (lf 1564823)) (node (lf 5033730061) (lf 7231925392399170682888) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 7453367412465659838520) (lf 16577880275) (lf 16577880275)) (lf 8855256889685120040976))) (node (node (node (lf 10134560903) (lf 8855446054063609479208) (lf 10134560903) (lf 10134560903)) (node (lf 26941189333009) (lf 108858027065380) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443416773) (lf 846758097832935444) (lf 16443416773) (lf 16443416773)) (lf 1007735)) (node (node (lf 44533509398537) (lf 136355548954736) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655849) (lf 1004406083345154104) (lf 3825655849) (lf 3825655849)) (node (lf 15101206689) (lf 1062942977795899428) (lf 15101206689) (lf 15101206689)) (lf 3359023)) (node (node (lf 6107389979) (lf 123159664394326) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 7231754255613330292744) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 891813885987192880) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 15100813469) (lf 105012756086796) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967695) (lf 8707754990291166740488) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028069) (lf 8707746011679214305340) (lf 139104933028069) (lf 139104933028069)) (lf 9150539902853831098384))) (node (node (node (lf 92368171745412) (lf 136351656640566) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213631667) (lf 860290894061338662) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885333) (lf 882786895388868628) (lf 8120885333) (lf 8120885333)) (lf 8658067521)) (node (node (lf 1204243) (lf 9150548926545760272430) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 882808887433527356) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876069) (lf 1098976173398310948) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 86322065875085) (lf 8265123246295321624660) (lf 86322065875085) (lf 86322065875085)) (node (lf 15302557893) (lf 747672307484622856) (lf 15302557893) (lf 15302557893)) (node (lf 7584211023) (lf 1062958370958917680) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 127005875314855) (lf 1004418175020449804) (lf 127005875314855) (lf 127005875314855)) (node (lf 7584096337) (lf 8707529812508821061644) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 8707800062571324244042) (lf 16712130743) (lf 16712130743)) (lf 8855274910680699322396)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1004406080929234964) (lf 12416524455) (lf 12416524455)) (node (lf 12470512453668972421138) (lf 7453286323483111211020) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16980599003)) (node (node (lf 86321394720901) (lf 1785946) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825508373) (lf 105015306240048) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956382669815962) (lf 9002839851673342902292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 696341) (lf 138550948364346) (lf 696341) (lf 696341)) (node (lf 1548349) (lf 1098986074036666436) (lf 1548349) (lf 1548349)) (node (lf 1892519) (lf 1099008059235991588) (lf 1892519) (lf 1892519)) (lf 3342667)) (node (node (lf 778267) (lf 1004393985495842824) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 9002776794681489833992) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107217) (lf 7748515314347014651954) (lf 132507192107217) (lf 132507192107217)) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 7822284270745919422504) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 105014500835364) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 8707745985290935238668) (lf 64327135158341) (lf 64327135158341)) (lf 16980599029)) (node (node (lf 13892706443) (lf 119861129461846) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 882803388063408178) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499222172) (lf 9002920916466635718676) (lf 138553499222172) (lf 138553499222172)) (lf 3227941)) (node (node (lf 14429642887) (lf 119860592590926) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550138) (lf 1062964968028889170) (lf 138551351550138) (lf 138551351550138)) (node (lf 136354878750888) (lf 9002947947960004640806) (lf 136354878750888) (lf 136354878750888)) (lf 3277145)) (node (node (lf 8191210140627507527822) (lf 1062924286098661384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315529741) (lf 7231952413996934955016) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 9002893914660080746552) (lf 16309182643) (lf 16309182643)) (lf 7896071233846752313360))) (node (node (node (lf 13355835527) (lf 1425454) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 114355585286180) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098995421161226388) (lf 1062930883167944724) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056439)) (node (node (lf 114908697059469) (lf 8855256906177794457646) (lf 114908697059469) (lf 114908697059469)) (node (lf 466985) (lf 891817741928415288) (lf 466985) (lf 466985)) (node (lf 942181) (lf 107756703318052) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 12550627475) (lf 123159932829786) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 9002641686692668473352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 1062950674377408560) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 1315106069458231300) (lf 860288693293219852) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131405532684431) (lf 8707800026287440527368) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298276040563618513108) (lf 9002947960054632546364) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 92369446043676))) (node (node (node (lf 2885787659) (lf 123157785346106) (lf 2885787659) (lf 2885787659)) (node (lf 133053122240658) (lf 1004411579695415334) (lf 133053122240658) (lf 133053122240658)) (node (lf 991319) (lf 1098959680723877908) (lf 991319) (lf 991319)) (lf 8657969217)) (node (node (lf 5570256915) (lf 7822284278442500816950) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 936852082962071612) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 909828284765110308) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 10537361549) (lf 9150593984532266614870) (lf 10537361549) (lf 10537361549)) (node (lf 125358554259588) (lf 828737101985251336) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175194343) (lf 945870276460675120) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 1035927981531660455) (lf 1099000914021089292) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12396716473473078771728) (lf 846753699786424332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16577781943) (lf 8855301932278463594524)))) (node (node (node (node (lf 80273610948740) (lf 113260972589096) (lf 80273610948740) (lf 80273610948740)) (node (lf 1400875) (lf 891794096455729172) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 7674674273965792755724) (lf 133605361377491) (lf 133605361377491)) (lf 16846250203)) (node (node (lf 85771571798154) (lf 2064508) (lf 85771571798154) (lf 85771571798154)) (node (lf 7852236837) (lf 111063492804656) (lf 7852236837) (lf 7852236837)) (node (lf 16980336853) (lf 7674692292762348781588) (lf 16980336853) (lf 16980336853)) (lf 3391773)) (node (node (lf 85771907383428) (lf 119859653066816) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124061) (lf 945864779774967878) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 882796790993518630) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 1319055) (lf 860288693024784392) (lf 1319055) (lf 1319055)) (node (lf 119860593516682) (lf 882780298319101960) (lf 119860593516682) (lf 119860593516682)) (node (lf 1990771) (lf 9002947954557074407474) (lf 1990771) (lf 1990771)) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 122607492284452) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704818709) (lf 9002920912068589207564) (lf 5704818709) (lf 5704818709)) (lf 16980598973)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1004411580500721714) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 9002956945263654748180) (lf 778327) (lf 778327)) (lf 3211559)) (node (node (lf 172041) (lf 138552290541646) (lf 172041) (lf 172041)) (node (lf 138551351550108) (lf 1099008059235991647) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315742763) (lf 828760191729549360) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 6509830173) (lf 860268902083624972) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 9002839845076273135624) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389599349) (lf 7674755362948341383224) (lf 8389599349) (lf 8389599349)) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446929) (lf 129749620613156) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 6936723450620822208532) (lf 118211661586583) (lf 118211661586583)) (lf 2023647)) (node (node (lf 114909770817677) (lf 8265006131814288850990) (lf 114909770817677) (lf 114909770817677)) (node (lf 8120639529) (lf 909828286174543928) (lf 8120639529) (lf 8120639529)) (node (lf 1594336947366314084) (lf 129749620228132) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 131956428636256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 666607514862911496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139104396091621) (lf 936852081955274800) (lf 139104396091621) (lf 139104396091621)) (lf 3457393)) (node (node (lf 56627600613383) (lf 1004406080392364044) (lf 56627600613383) (lf 56627600613383)) (node (lf 8781650092566125265038) (lf 666609713080860684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513980628) (lf 8707773037675025088580) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1277980))) (node (node (node (lf 10403029131) (lf 1572928) (lf 10403029131) (lf 10403029131)) (node (lf 3825623077) (lf 1062972118746890278) (lf 3825623077) (lf 3825623077)) (node (lf 991329) (lf 7305712375291212873748) (lf 991329) (lf 991329)) (lf 3219847)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 1098981670956818492) (lf 138001394393267) (lf 138001394393267)) (node (lf 2007269) (lf 936852081955274788) (lf 2007269) (lf 2007269)) (lf 3293509)) (node (node (lf 10805813389) (lf 105013293342740) (lf 10805813389) (lf 10805813389)) (node (lf 1468220762757849094) (lf 909801896485879816) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040943791) (lf 1098993765584617520) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 1384489) (lf 860278798225293332) (lf 1384489) (lf 1384489)) (node (lf 132506252353681) (lf 1062926485121433612) (lf 132506252353681) (lf 132506252353681)) (lf 8121131065) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 8855364982673246896156) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 801722101760671764) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429430928) (lf 882782497342357516) (lf 131956429430928) (lf 131956429430928)) (lf 16712114361)) (node (node (lf 11476885643) (lf 123158187999296) (lf 11476885643) (lf 11476885643)) (node (lf 7852236851) (lf 1004403883382341674) (lf 7852236851) (lf 7852236851)) (node (lf 14698569931) (lf 6936804515414115024916) (lf 14698569931) (lf 14698569931)) (lf 3178761)) (node (node (lf 14161240211) (lf 7600923351756606799930) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 909834883244310596) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 945863679390810148) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 12684861581) (lf 860268901815189512) (lf 12684861581) (lf 12684861581)) (node (lf 126458200178887) (lf 6567788562548890320904) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 9002839868166017318962) (lf 1974385) (lf 1974385)) (lf 7600761199080276983824))) (node (node (node (lf 4630585349) (lf 136350717116456) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 945860935041040404) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771796639890) (lf 7453331359479384997900) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 70926889558077)) (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 134153237332016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980385949) (lf 7674728321559367811092) (lf 16980385949) (lf 16980385949)) (lf 3359007)) (node (node (lf 116558702747780) (lf 8855392024062220468288) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723839311901) (lf 945866978798223434) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712081637) (lf 8707664934791293583398) (lf 16712081637) (lf 16712081637)) (lf 3195219)) (node (node (lf 1564827) (lf 1004410478170505224) (lf 1564827) (lf 1564827)) (node (lf 7315529803) (lf 1062924286098276360) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 7748479288848530505784) (lf 16846332147) (lf 16846332147)) (lf 7084333429808762830864))) (node (node (node (lf 4764803079) (lf 8265096200508301541416) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 107764957872164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916693) (lf 81367081975828) (lf 14295916693) (lf 14295916693)) (lf 1139548161054703804)) (node (node (lf 44531361882121) (lf 131956428636256) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 1098983324385181746) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 936839987327189028) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 6567671468958578475016) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 1098976173398310960) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 6510092321) (lf 747674510333100044) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 7674728314962298044424) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 9002956965054864048184) (lf 139104933028083) (lf 139104933028083)) (lf 9150512881256066826256))) (node (node (node (lf 756683911430455428) (lf 116560447045686) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 860285396503117862) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 801722100888240148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067577)) (node (node (lf 936836693155233932) (lf 8855364992568851546158) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105565532897448) (lf 1098983324787834936) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990887) (lf 891810587452260388) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 9150666037728258162766) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 945863679390810160) (lf 138554371817700) (lf 138554371817700)) (lf 3309941)) (node (node (lf 96218610196615) (lf 909804096918732812) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436465169) (lf 7231790286609372577804) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 9002956971651933814852) (lf 16712130803) (lf 16712130803)) (lf 7084387479601361141788)))) (node (node (node (node (lf 1161938600137375748) (lf 8265105201110486532124) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833158153) (lf 828743701672427540) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470404365078758055954) (lf 1098955282677366796) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8255135803)) (node (node (lf 1946296333) (lf 1687630) (lf 1946296333) (lf 1946296333)) (node (lf 4094107685) (lf 945849386612178986) (lf 4094107685) (lf 4094107685)) (node (lf 14698504347) (lf 7674674278363839266836) (lf 14698504347) (lf 14698504347)) (lf 3178765)) (node (node (lf 172051) (lf 9298023806540972556346) (lf 172051) (lf 172051)) (node (lf 9224227824150620029082) (lf 1004418178778546244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1958119) (lf 1062960569982205988) (lf 1958119) (lf 1958119)) (lf 3195211)) (node (node (lf 778273) (lf 74773166325768) (lf 778273) (lf 778273)) (node (lf 1035945575865442438) (lf 8707610875103090622472) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 111225898279995991998988336) (lf 7305793456577180106802) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 95667175669776))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (node (lf 128655344099466) (lf 1098983322371915796) (lf 128655344099466) (lf 128655344099466)) (node (lf 5704933445) (lf 7453367388276404027404) (lf 5704933445) (lf 5704933445)) (lf 14020088513050675347516)) (node (node (lf 11745239183) (lf 131955623329876) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1004403883919212594) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266031145116) (lf 9002902902068126203924) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3522847)) (node (node (lf 12282159251) (lf 8855446067257749012544) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 945870277333106768) (lf 139100906021021) (lf 139100906021021)) (node (lf 136355549855972) (lf 8707745999584586399782) (lf 136355549855972) (lf 136355549855972)) (lf 3342675)) (node (node (lf 1826967) (lf 936823495659749384) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 7674647250169005228040) (lf 7315480589) (lf 7315480589)) (node (lf 16577880243) (lf 7674728341350577111096) (lf 16577880243) (lf 16577880243)) (lf 9150404794865009737744))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688745) (lf 122608834625572) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295802005) (lf 882786895388770324) (lf 14295802005) (lf 14295802005)) (lf 1007727)) (node (node (lf 82209907356971112272592904) (lf 138554572243056) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 882810542673657912) (lf 8120639543) (lf 8120639543)) (node (lf 123709957996704) (lf 97859890708516) (lf 123709957996704) (lf 123709957996704)) (lf 3457327)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 7453115184498247565320) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 909828284765110320) (lf 16846250155) (lf 16846250155)) (lf 3195235)) (node (node (lf 12953329809) (lf 860285394758287372) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 9002902895471056437256) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028053) (lf 9002893916859104002108) (lf 139104933028053) (lf 139104933028053)) (lf 8265105194513416765456))) (node (node (node (lf 92368641532038) (lf 105565599039546) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213598867) (lf 1004406082137194534) (lf 133603213598867) (lf 133603213598867)) (node (lf 712789) (lf 909808493555744788) (lf 712789) (lf 712789)) (lf 8658034801)) (node (node (lf 3422724115) (lf 8855446057362144362542) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261800) (lf 1004410481660166204) (lf 136352328261800) (lf 136352328261800)) (node (lf 7852630117) (lf 846777889042399268) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 103914386186389) (lf 9150593983432754987092) (lf 103914386186389) (lf 103914386186389)) (node (lf 14228693124) (lf 765686706262540296) (lf 14228693124) (lf 14228693124)) (node (lf 7584210991) (lf 936859778536783920) (lf 7584210991) (lf 7584210991)) (lf 3187075)) (node (node (lf 100617059360903) (lf 1062926485121916940) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223377) (lf 9002677717688710758412) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 9003074068540780544074) (lf 16577880279) (lf 16577880279)) (lf 9297996768450533867548)))) (node (node (node (node (lf 1138823) (lf 102265856147496) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 882810540257738772) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 9002812825677532119052) (lf 120410953392339) (lf 120410953392339)) (lf 16980598971)) (node (node (lf 702640716170477700) (lf 1835104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852204069) (lf 105015708942384) (lf 7852204069) (lf 7852204069)) (node (lf 15101288661) (lf 7231970434992514236436) (lf 15101288661) (lf 15101288661)) (lf 3408153)) (node (node (lf 5704491029) (lf 113262583201856) (lf 5704491029) (lf 5704491029)) (node (lf 4362575931) (lf 1098986069003329604) (lf 4362575931) (lf 4362575931)) (node (lf 16040911047) (lf 801731996492890150) (lf 16040911047) (lf 16040911047)) (lf 3375437)) (node (node (lf 86441664369572614215221262) (lf 105012487651336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 801715503818473480) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194321) (lf 9002893911361545863218) (lf 16175194321) (lf 16175194321)) (lf 1179664))) (node (node (node (lf 10000343173) (lf 8265006128515753967656) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 122606686879780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 9002893890470824935436) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245757)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 882810542271004722) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8707800032884510294036) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 14429905047) (lf 123159127523406) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 1098993770618060882) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136355549855912) (lf 9003074048749571244070) (lf 136355549855912) (lf 136355549855912)) (lf 3359067)) (node (node (lf 270365) (lf 1098983321566609416) (lf 270365) (lf 270365)) (node (lf 7315431437) (lf 7453313342881852227592) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 7674737348549831868472) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8043645186436697161744))) (node (node (node (lf 11208417415) (lf 116559910174766) (lf 11208417415) (lf 11208417415)) (node (lf 35737416572945) (lf 115461539381284) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 1098959680723779604) (lf 1761367) (lf 1761367)) (lf 2056431)) (node (node (lf 114908697059465) (lf 9150404811357684154414) (lf 114908697059465) (lf 114908697059465)) (node (lf 991289) (lf 891813887665029176) (lf 991289) (lf 991289)) (node (lf 876647) (lf 108856349163556) (lf 876647) (lf 876647)) (lf 3309873)) (node (node (lf 14698111123) (lf 131956025983066) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288176160) (lf 666607514057605128) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389533805) (lf 1098979471933243440) (lf 8389533805) (lf 8389533805)) (lf 3244397)) (node (node (lf 1368103) (lf 828739303625916428) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 9002947931467330224136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863588) (lf 9003074060844199149628) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 92369446043676))) (node (node (node (lf 5033271307) (lf 131953878499386) (lf 5033271307) (lf 5033271307)) (node (lf 133053390676114) (lf 945847187588923430) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967253) (lf 6789203541226405904404) (lf 8120967253) (lf 8120967253)) (lf 8657838145)) (node (node (lf 5570453523) (lf 8855301946572114755638) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 1004418178241675324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 936849882931986468) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 12684861595) (lf 9298167937122211463254) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 846751500763168776) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 1062963868517138480) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 105013292859412) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353743) (lf 882782497342259212) (lf 132506252353743) (lf 132506252353743)) (lf 16577650871) (lf 9298023790048298139676)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (node (lf 1342130966160039946) (lf 1004411578487455764) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605092909203) (lf 7748461250260765179916) (lf 133605092909203) (lf 133605092909203)) (lf 16846250171)) (node (node (lf 85771370446980) (lf 116562057658446) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852236821) (lf 114362027737136) (lf 7852236821) (lf 7852236821)) (node (lf 14698586269) (lf 7748479269057321205780) (lf 14698586269) (lf 14698586269)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 123158187999296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 1062958370959122502) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 936839987327270950) (lf 15503777959) (lf 15503777959)) (lf 3490127)) (node (node (lf 1564833) (lf 828737104602660872) (lf 1564833) (lf 1564833)) (node (lf 128656686538890) (lf 891787497708060680) (lf 128656686538890) (lf 128656686538890)) (node (lf 7852679251) (lf 9002956961756329164850) (lf 7852679251) (lf 7852679251)) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 105015708942372) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433429) (lf 8707800028486463782924) (lf 7852433429) (lf 7852433429)) (lf 16980549869)) (node (node (lf 9346855575561) (lf 123159932829786) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 909824987639660594) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 9003074038853966594068) (lf 778319) (lf 778319)) (lf 3309863)) (node (node (lf 466965) (lf 117661971955796) (lf 466965) (lf 466965)) (node (lf 532543) (lf 1099008066416705644) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 846774590507466800) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 270353) (lf 666609717040283660) (lf 270353) (lf 270353)) (node (lf 100949364644900102929465358) (lf 7674692286165279014920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131109) (lf 8707773031077955321912) (lf 8121131109) (lf 8121131109)) (lf 117657408552976))) (node (node (node (lf 2751602697) (lf 136351119769646) (lf 2751602697) (lf 2751602697)) (node (lf 11215908654132681310224) (lf 129757338239012) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804116164759) (lf 7453232284685629177876) (lf 135804116164759) (lf 135804116164759)) (lf 2023615)) (node (node (lf 114909770817673) (lf 117659421818926) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115288719529) (lf 945857083193573432) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 134148203610148) (lf 1892581) (lf 1892581)) (lf 3506487)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 6567707497755597504520) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135039063399416036) (lf 1062952873400696880) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3482023)) (node (node (lf 10846928735012546469894) (lf 882810539720867852) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8781650092016033906830) (lf 666609713886167052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982748884) (lf 9002920942854914785348) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 116558702215196))) (node (node (node (lf 11476770955) (lf 113262583201856) (lf 11476770955) (lf 11476770955)) (node (lf 3825623061) (lf 1098983323579875366) (lf 3825623061) (lf 3825623061)) (node (lf 1549304248956272724) (lf 7453286327881157722132) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3285391)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 1099000917242314812) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876165) (lf 1062952873400696868) (lf 1876165) (lf 1876165)) (lf 3342661)) (node (node (lf 12684894365) (lf 122606687084582) (lf 12684894365) (lf 12684894365)) (node (lf 1468229558850871302) (lf 936823494652755976) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911055) (lf 1099008059235991600) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 26940786663461) (lf 747678908379611156) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429430990) (lf 1098955282677268492) (lf 131956429430990) (lf 131956429430990)) (lf 13872528070710259515448) (lf 119857237147676))))) (node (node (node (node (node (lf 90119) (lf 7896161312436369653788) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 860285395295158292) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 909804095509233676) (lf 1728595) (lf 1728595)) (lf 136905708437688)) (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (node (lf 3422855189) (lf 882810541734133802) (lf 3422855189) (lf 3422855189)) (node (lf 16846119123) (lf 7231952420594004721684) (lf 16846119123) (lf 16846119123)) (lf 3211529)) (node (node (lf 14161436819) (lf 7822284280641524072506) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 936856481008582724) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927751) (lf 1062957271447273508) (lf 7449927751) (lf 7449927751)) (lf 3293511)) (node (node (lf 6936696433977169445004) (lf 666607518017028104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117661570228358) (lf 6789149491433807593480) (lf 117661570228358) (lf 117661570228358)) (node (lf 70926084186161) (lf 7231970451485188653106) (lf 70926084186161) (lf 70926084186161)) (lf 92368640737296))) (node (node (node (lf 1409392645) (lf 138549740404776) (lf 1409392645) (lf 1409392645)) (node (lf 102266259726474) (lf 945837291984273428) (lf 102266259726474) (lf 102266259726474)) (node (lf 1089990970819895442) (lf 7674692288364302270476) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68727329366077)) (node (node (lf 5301985295) (lf 138552290541646) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 134148203995184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980287645) (lf 7748515297854340235284) (lf 16980287645) (lf 16980287645)) (lf 3408159)) (node (node (lf 1237015) (lf 9150539929242110165056) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1062960569982378058) (lf 8389107741) (lf 8389107741)) (node (lf 16175112361) (lf 9002812839971183280166) (lf 16175112361) (lf 16175112361)) (lf 3227987)) (node (node (lf 1826971) (lf 891787499385962504) (lf 1826971) (lf 1826971)) (node (lf 5436432397) (lf 1098953083654111240) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 9002857885863061717048) (lf 16443662547) (lf 16443662547)) (lf 7084369458605781860368))) (node (node (node (lf 4765048839) (lf 8855392010868080934952) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 107758515421220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 801722100888141844) (lf 134704470319301) (lf 134704470319301)) (lf 1056891)) (node (node (lf 26940249612301) (lf 136354475212896) (lf 26940249612301) (lf 26940249612301)) (node (lf 4362543159) (lf 1099000916571226162) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 1062940778772611108) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 3959660571) (lf 138552693194836) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 6789032397843495747592) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 846777889042399280) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 10805813393) (lf 1004393985764278284) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967751) (lf 8707745983091911983112) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641320661) (lf 7453367414664683094076) (lf 136905641320661) (lf 136905641320661)) (lf 9298086833846011674640))) (node (node (node (lf 79174032212100) (lf 123157516910646) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 860288695038050342) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 828743699055116308) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067569)) (node (node (lf 936836693155233928) (lf 8855392014166615818286) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1116998273120780456) (lf 1099000916973879352) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990891) (lf 936846584397053988) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 10478020865789331144716) (lf 9298239990318203011150) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1459221260487139332) (lf 8707529810309797806088) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 138554573168868) (lf 1062957271447273520) (lf 138554573168868) (lf 138554573168868)) (lf 3252619)) (node (node (lf 127005338443943) (lf 936825694683004940) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 7453151215494289850380) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 9003074065242245660740) (lf 16712130791) (lf 16712130791)) (lf 102265050841116)))) (node (node (node (node (lf 1106053) (lf 8855401011470265925660) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 1004403881905946644) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470512451469814947858) (lf 6789203536828359393292) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16980599027)) (node (node (lf 9887580933094851559428) (lf 1736788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107669) (lf 1062942977796333610) (lf 4094107669) (lf 4094107669)) (node (lf 138003407855819) (lf 7748461254658811691028) (lf 138003407855819) (lf 138003407855819)) (lf 3408145)) (node (node (lf 237589) (lf 116560715481146) (lf 237589) (lf 237589)) (node (lf 9224227824150619963546) (lf 1062957277017636932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023655) (lf 1098989367538040868) (lf 2023655) (lf 2023655)) (lf 3244363)) (node (node (lf 221207) (lf 122604673597448) (lf 221207) (lf 221207)) (node (lf 6107553867) (lf 9002758780282980319240) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323012656) (lf 7453367409167124955186) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 7822239234749645635624) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422538) (lf 1098959680724262932) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852433491) (lf 7674728317161321299980) (lf 7852433491) (lf 7852433491)) (lf 14020102025498824900668)) (node (node (lf 13892722831) (lf 136353669906516) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 860290894866645042) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499271324) (lf 7674755343157132083220) (lf 138553499271324) (lf 138553499271324)) (lf 3178789)) (node (node (lf 14429642899) (lf 116562057658446) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 1062963868517261392) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664420122792) (lf 8707773021182350671910) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178841)) (node (node (lf 1564815) (lf 945830694914506760) (lf 1564815) (lf 1564815)) (node (lf 7315529797) (lf 7748434226463977652232) (lf 7315529797) (lf 7315529797)) (node (lf 16846315731) (lf 7748515317645549535288) (lf 16846315731) (lf 16846315731)) (lf 7084387473004291375120))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622097) (lf 111057050353700) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416725) (lf 891794094777729044) (lf 16443416725) (lf 16443416725)) (lf 1007711)) (node (node (lf 82209907429036952849072140) (lf 138555109113976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4362543145) (lf 882806688410271800) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 101158828245028) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 12550643867) (lf 136353804124246) (lf 12550643867) (lf 12550643867)) (node (lf 35738222010417) (lf 7674476113383164837896) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772246187) (lf 936849882931986480) (lf 15772246187) (lf 15772246187)) (lf 3228003)) (node (node (lf 15100813457) (lf 801717705861644300) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 8707773004689676255240) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205973) (lf 8707773033276978577468) (lf 136905641205973) (lf 136905641205973)) (lf 9150548910053085855760))) (node (node (node (lf 92368641532036) (lf 1523770) (lf 92368641532036) (lf 92368641532036)) (node (lf 102266796662930) (lf 882796792805621798) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120967255) (lf 936830091722620948) (lf 8120967255) (lf 8120967255)) (lf 8658034753)) (node (node (lf 5570207763) (lf 9150593962542034059310) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1004411581171810364) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 882806686598234148) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 10537361557) (lf 8265123247394833252438) (lf 10537361557) (lf 10537361557)) (node (lf 15302434948) (lf 74770012209160) (lf 15302434948) (lf 15302434948)) (node (lf 7449731119) (lf 1062960569982206000) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 127005875298439) (lf 1098983321835044876) (lf 127005875298439) (lf 127005875298439)) (node (lf 7583965201) (lf 76969035464716) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 9003074071839315427408) (lf 16577880247) (lf 16577880247)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 882786897200971796) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 7231952416195958210572) (lf 133605092925651) (lf 133605092925651)) (lf 16846315739)) (node (node (lf 702640716170477700) (lf 1966192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852204053) (lf 107764957872176) (lf 7852204053) (lf 7852204053)) (node (lf 16980386011) (lf 7305757411287486660628) (lf 16980386011) (lf 16980386011)) (lf 3424537)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026781) (lf 1099000917779185732) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 828753594659766310) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 1319067) (lf 860285394489851912) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 828737101985349640) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177937) (lf 9002902918560800620594) (lf 16175177937) (lf 16175177937)) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 113260972589096) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 12818186276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 7674755338759085572108) (lf 64327135158293) (lf 64327135158293)) (lf 16980599021)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 882803389875388466) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 9002947938064399990804) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 131955220676686) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898730652) (lf 1098993765584724050) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136355549839528) (lf 7231925411090868355114) (lf 136355549839528) (lf 136355549839528)) (lf 3391835)) (node (node (lf 2214830097) (lf 1098953083654496264) (lf 2214830097) (lf 2214830097)) (node (lf 1495239061718728716) (lf 7674674271766769500168) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2007157) (lf 8707755016679445807160) (lf 2007157) (lf 2007157)) (lf 8855301925681393827856))) (node (node (node (lf 13355901063) (lf 119858445107246) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446953) (lf 115455096930340) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151175) (lf 747678905225494548) (lf 5839151175) (lf 5839151175)) (lf 2056383)) (node (node (lf 88520417976457) (lf 7600923345159537033262) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543145) (lf 1004411580903374904) (lf 4362543145) (lf 4362543145)) (node (lf 942183) (lf 111055640854564) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 12550627467) (lf 136354072559706) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268019740704) (lf 6124985639985762959368) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314408036) (lf 882808885621522480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391)) (node (node (lf 30239724216359) (lf 1004403881369075724) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191291231262545068174) (lf 9002956938666584981512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 7674755369545411149892) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 1004418176765280294) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 794709) (lf 6936777493816350752788) (lf 794709) (lf 794709)) (lf 3162371)) (node (node (lf 10134659219) (lf 9150449851752004452406) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 1062952873400983612) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 1062950674377408548) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 88521223348365) (lf 9150666042126304673878) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883271) (lf 882780298319003656) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194287) (lf 1098992666072973360) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 1035927981128999046) (lf 81370236092436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123709085573265) (lf 909804095509135372) (lf 123709085573265) (lf 123709085573265)) (lf 9150697582724241866934) (lf 113260167282716)))) (node (node (node (node (lf 872488965) (lf 119858042454056) (lf 872488965) (lf 872488965)) (node (lf 1342130966965346314) (lf 909808494965243924) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 133605361344659) (lf 8707691942095406694412) (lf 133605361344659) (lf 133605361344659)) (lf 16846119099)) (node (node (lf 85771571798148) (lf 117661569302606) (lf 85771571798148) (lf 85771571798148)) (node (lf 7852040213) (lf 115455096930352) (lf 7852040213) (lf 7852040213)) (node (lf 16980336797) (lf 8707709960891962720276) (lf 16980336797) (lf 16980336797)) (lf 3473693)) (node (node (lf 116558702747794) (lf 131954281152576) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570860061) (lf 1098987168514957382) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081639) (lf 1062940778772693030) (lf 16712081639) (lf 16712081639)) (lf 3539279)) (node (node (lf 1826977) (lf 1004403881100640264) (lf 1826977) (lf 1826977)) (node (lf 128657491845258) (lf 909801896485978120) (lf 128657491845258) (lf 128657491845258)) (node (lf 7852679219) (lf 9003074055346641010738) (lf 7852679219) (lf 7852679219)) (lf 136349106503696))) (node (node (node (lf 882786900221427845) (lf 131952670539816) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 131403384938639) (lf 122607894986788) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 9002947933666353479692) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527037)) (node (node (lf 26939175854093) (lf 131956025983066) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 936846585403932722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 91262686642212) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 270345) (lf 119860995244116) (lf 270345) (lf 270345)) (node (lf 516155) (lf 5460866824533992112136) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 882803388063301680) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 532513) (lf 105012755988492) (lf 532513) (lf 532513)) (node (lf 100949364644900102929432590) (lf 8707709954294892953608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131093) (lf 7748569360841078079544) (lf 8121131093) (lf 8121131093)) (lf 119856431841296))) (node (node (node (lf 9740061023700435124228) (lf 138550143057966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11216124835161333678120) (lf 134153237332004) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804116066455) (lf 9002758786880050085908) (lf 135804116066455) (lf 135804116066455)) (lf 1958111)) (node (node (lf 720655664502898824) (lf 119858445107246) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184567) (lf 1004418177973239864) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 828760191729549348) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 85835946946058649289785356) (lf 136355548954736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 6789068426640514777096) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135039063399416036) (lf 1098981670956531760) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506545)) (node (node (lf 10847144907794660253702) (lf 882782499154460684) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 6567707499954620760076) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8707800059272789360708) (lf 8121147447) (lf 8121147447)) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 116561118134336) (lf 13624254603) (lf 13624254603)) (node (lf 7852204083) (lf 1098969576328912934) (lf 7852204083) (lf 7852204083)) (node (lf 1794139) (lf 7674647256766074994708) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 891820484734795844) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 1098981670956531748) (lf 16443613413) (lf 16443613413)) (lf 3162439)) (node (node (lf 103914386137229) (lf 122607492390962) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387742214) (lf 1062924286098178056) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911023) (lf 6936804531906789441586) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 31338833174565) (lf 1004393986301149204) (lf 31338833174565) (lf 31338833174565)) (node (lf 123159329751184) (lf 8707610877302113878028) (lf 123159329751184) (lf 123159329751184)) (lf 16712130805) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 8265096193911231774748) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 1004400583371014164) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618231379) (lf 936825693676109836) (lf 50033618231379) (lf 50033618231379)) (lf 8389615707)) (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 882798991828877354) (lf 7852154917) (lf 7852154917)) (node (lf 14698569883) (lf 7305739396888977145876) (lf 14698569883) (lf 14698569883)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 8043645209526441345082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 945863686705791044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986798663) (lf 1098986069003108388) (lf 7986798663) (lf 7986798663)) (lf 3342663)) (node (node (lf 270363) (lf 1004384089891045384) (lf 270363) (lf 270363)) (node (lf 126457663250566) (lf 7231871349203642138632) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129722499121) (lf 7674692309255023198258) (lf 62129722499121) (lf 62129722499121)) (lf 8264898028930557345808))) (node (node (node (lf 2483134469) (lf 7822203205952626606120) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124075) (lf 1004418175557320724) (lf 128655344124075) (lf 128655344124075)) (node (lf 1089990970954113170) (lf 8707709956493916209164) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 14020102025499227619388)) (node (node (lf 9731956875) (lf 119860995244116) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 134155384815664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499271380) (lf 8707745989688981749780) (lf 138553499271380) (lf 138553499271380)) (lf 3440927)) (node (node (lf 450583) (lf 8043744292016778559552) (lf 450583) (lf 450583)) (node (lf 106115557187741) (lf 1098989367538212938) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711983273) (lf 6936804525309719674918) (lf 16711983273) (lf 16711983273)) (lf 3277139)) (node (node (lf 1237135) (lf 1004411577682149384) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 6789203534629336137736) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 7305793459875714990136) (lf 16443662515) (lf 16443662515)) (lf 100065222246416))) (node (node (node (lf 9597689991) (lf 8265105207707556298792) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 122608700391460) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319253) (lf 828743699055018004) (lf 134704470319253) (lf 134704470319253)) (lf 1056863)) (node (node (lf 44533509398541) (lf 138553498501216) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 860290895269298232) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450596896) (lf 93461709930532) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326251)) (node (node (lf 6107144219) (lf 119861129461846) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 6936606350433440595976) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 882806686598234160) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 12953329821) (lf 765688908842614796) (lf 12953329821) (lf 12953329821)) (node (lf 114912858267791) (lf 9002893888271801679880) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576213) (lf 7748515319844572790844) (lf 139104664576213) (lf 139104664576213)) (lf 7896161305839299887120))) (node (node (node (lf 756683911430455428) (lf 131953610063926) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959840787) (lf 1004403883113906214) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 846758097833033748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067553)) (node (node (lf 936836693155217544) (lf 8265105211006091182126) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136352328261814) (lf 882810542942093372) (lf 136352328261814) (lf 136352328261814)) (node (lf 133056612319460) (lf 1062947375842476068) (lf 133056612319460) (lf 133056612319460)) (lf 3408193)) (node (node (lf 10478020867438799912972) (lf 8043744303011894837332) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125908377182341) (lf 9002677715489687502856) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 1098986069003108400) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 100616656707719) (lf 945832893937762316) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 7674512144379207122956) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 9003074066341757288518) (lf 16712130775) (lf 16712130775)) (lf 7822257242551085383708)))) (node (node (node (node (lf 1138821) (lf 95668786282536) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 860290892853379092) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668838203410) (lf 6936777489418304241676) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16980599019)) (node (node (lf 86321394720907) (lf 1753174) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852236857) (lf 1098971775352168490) (lf 7852236857) (lf 7852236857)) (node (lf 120410684874907) (lf 8707691946493453205524) (lf 120410684874907) (lf 120410684874907)) (lf 3457297)) (node (node (lf 5704491029) (lf 117660227125306) (lf 5704491029) (lf 5704491029)) (node (lf 9224227823600260169882) (lf 1062957271447494724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892551) (lf 1098992666072973348) (lf 1892551) (lf 1892551)) (lf 3260747)) (node (node (lf 221199) (lf 747672311309844488) (lf 221199) (lf 221199)) (node (lf 12175328519692063694858) (lf 765686706665242632) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194349) (lf 7674728338052042227762) (lf 16175194349) (lf 16175194349)) (lf 102264245534736))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1099000914557960212) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 7748515293456293724172) (lf 5704933397) (lf 5704933397)) (lf 139105067245805)) (node (node (lf 11745222795) (lf 138552693194836) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1004406082942500914) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553096568988) (lf 8707773011286746021908) (lf 138553096568988) (lf 138553096568988)) (lf 3195173)) (node (node (lf 12282159239) (lf 117661569302606) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365660) (lf 1098992666073096272) (lf 105565801365660) (lf 105565801365660)) (node (lf 131956832239784) (lf 8707800042780114944038) (lf 131956832239784) (lf 131956832239784)) (lf 3211609)) (node (node (lf 1826959) (lf 1004418174752014344) (lf 1826959) (lf 1826959)) (node (lf 5436383245) (lf 9002812823478508863496) (lf 5436383245) (lf 5436383245)) (node (lf 16846315699) (lf 8707746009480191049784) (lf 16846315699) (lf 16846315699)) (lf 7600923328666862616592))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 122609103093796) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 936830091722522644) (lf 134704470204565) (lf 134704470204565)) (lf 115457138689183988937637950)) (node (node (lf 79724190736521) (lf 7084369475098456277038) (lf 79724190736521) (lf 79724190736521)) (node (lf 532537) (lf 1004410481391730744) (lf 532537) (lf 532537)) (node (lf 876645) (lf 103358119936036) (lf 876645) (lf 876645)) (lf 3211569)) (node (node (lf 14698127515) (lf 138552827412566) (lf 14698127515) (lf 14698127515)) (node (lf 96716463925156082222497824) (lf 8707493781512778776584) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9224444023324234301610) (lf 945857082320945200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923)) (node (node (lf 15101075617) (lf 1004400582834143244) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717199) (lf 9002920909869565952008) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 9002920938456868274236) (lf 139104664461525) (lf 139104664461525)) (lf 9150593946049359642640))) (node (node (node (lf 1812045835) (lf 116560715481146) (lf 1812045835) (lf 1812045835)) (node (lf 133053390700723) (lf 1004410480183771174) (lf 133053390700723) (lf 133053390700723)) (node (lf 794711) (lf 1062930883168043028) (lf 794711) (lf 794711)) (lf 8657969249)) (node (node (lf 5570224147) (lf 105565330604086) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 909830485197799484) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 891813885987192868) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 103914386186381) (lf 8855446079352376918102) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259588) (lf 801715503818375176) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175194347) (lf 1098989367538040880) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 819750800968704134) (lf 1098955282677751820) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192721) (lf 828739301008506892) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 9003074072938827055186) (lf 16577781975) (lf 16577781975)) (lf 8265006121918684200988)))) (node (node (node (node (lf 1204363) (lf 1376296) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 1004410478975811604) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 7453313345080875483148) (lf 118211795902611) (lf 118211795902611)) (lf 16846315707)) (node (node (lf 79174300680324) (lf 2031736) (lf 79174300680324) (lf 79174300680324)) (node (lf 4093943829) (lf 107758515421232) (lf 4093943829) (lf 4093943829)) (node (lf 15101288605) (lf 7453331363877431509012) (lf 15101288605) (lf 15101288605)) (lf 3375389)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311931) (lf 909835982755938374) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 846767993437683750) (lf 16577781959) (lf 16577781959)) (lf 3408207)) (node (node (lf 1319063) (lf 1004400582565707784) (lf 1319063) (lf 1319063)) (node (lf 128657491869899) (lf 846751500763267080) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507124990160) (lf 9002920932959310135346) (lf 132507124990160) (lf 132507124990160)) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 105015306240036) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433477) (lf 8707773006888699510796) (lf 7852433477) (lf 7852433477)) (lf 139105067180221)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 1004410480989077554) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 8707809040083765051412) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 3825377289) (lf 136353267253326) (lf 3825377289) (lf 3825377289)) (node (lf 138551150198940) (lf 1099000918718709842) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 9002812842170206535722) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 4362346525) (lf 1099000913752653832) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 8707691939896383438856) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9002902921859335503928) (lf 68727597867093) (lf 68727597867093)) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (node (lf 62125695639569) (lf 122609640030244) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116164807) (lf 6567788569145960087572) (lf 135804116164807) (lf 135804116164807)) (lf 2023663)) (node (node (lf 114908697043081) (lf 7822284274044454305838) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120705081) (lf 909832140437930040) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 114354578391076) (lf 942187) (lf 942187)) (lf 3408183)) (node (node (lf 14698373275) (lf 138553095848026) (lf 14698373275) (lf 14698373275)) (node (lf 106115557171361) (lf 6272559592575707807752) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091627) (lf 909830483788398640) (lf 139104396091627) (lf 139104396091627)) (lf 3441009)) (node (node (lf 56628540153895) (lf 846753702135431180) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092566125297806) (lf 9003074032256896827400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004498644) (lf 7748542345840383574084) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 105563585773596))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (node (lf 4094107699) (lf 1062940778773078054) (lf 4094107699) (lf 4094107699)) (node (lf 991317) (lf 7231925398996240449556) (lf 991317) (lf 991317)) (lf 3187075)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 1098983325056270396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941733) (lf 1098979471933243428) (lf 1941733) (lf 1941733)) (lf 3260741)) (node (node (lf 103914654638221) (lf 9150666047623862812768) (lf 103914654638221) (lf 103914654638221)) (node (lf 1468229559387799623) (lf 891787497707962376) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943823) (lf 1062964968028782640) (lf 16040943823) (lf 16040943823)) (lf 3539325)) (node (node (lf 1035927981531652230) (lf 122605478903828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178595473) (lf 936825693676011532) (lf 132505178595473) (lf 132505178595473)) (lf 2039929) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380318601226) (lf 1004413777510744084) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1089990970954121427) (lf 9002839847275296391180) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9298289549712696230074)) (node (node (lf 1171471) (lf 119860592590926) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 129755190755376) (lf 1499191) (lf 1499191)) (node (lf 16980386005) (lf 9002857866071852417044) (lf 16980386005) (lf 16980386005)) (lf 3490077)) (node (node (lf 116558232961156) (lf 136352327729216) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575901) (lf 1099000917913403462) (lf 4362575901) (lf 4362575901)) (node (lf 16175128745) (lf 1098969576328527910) (lf 16175128745) (lf 16175128745)) (lf 3211601)) (node (node (lf 1269911) (lf 1004406080123928584) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212746) (lf 936823494652854280) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7718199347) (lf 7231970454783723536440) (lf 7718199347) (lf 7718199347)) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 105015977410596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916741) (lf 9002956940865608237068) (lf 14295916741) (lf 14295916741)) (lf 16980549821)) (node (node (lf 26939175854089) (lf 136354072559706) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 945860937054306354) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 828753594659684388) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 466953) (lf 123159530176596) (lf 466953) (lf 466953)) (node (lf 516151) (lf 630578717038575624) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 936846584397054000) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 794657) (lf 76972189581324) (lf 794657) (lf 794657)) (node (lf 114912858300615) (lf 9002857859474782650376) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566549) (lf 8707800052675719594040) (lf 8389566549) (lf 8389566549)) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 105565330604086) (lf 92918464454791) (lf 92918464454791)) (node (lf 11216124826914795094032) (lf 134148203995172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553951430) (lf 6936741465019331723284) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1958079)) (node (node (lf 7674566190327676371080) (lf 123156980039726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 136901614297257) (lf 1062950674377728056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 846774590507466788) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 10477894764999764770828) (lf 7896161339924160348238) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624304800) (lf 6936642379230459625480) (lf 106115624304800) (lf 106115624304800)) (node (lf 131957302051044) (lf 909834881834975280) (lf 131957302051044) (lf 131957302051044)) (lf 3539313)) (node (node (lf 10847144912192706764806) (lf 891789698409218060) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223439) (lf 6789068428839538032652) (lf 6510223439) (lf 6510223439)) (node (lf 7986896951) (lf 9002947964452679057476) (lf 7986896951) (lf 7986896951)) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (node (lf 4094058533) (lf 1099000915765919782) (lf 4094058533) (lf 4094058533)) (node (lf 12765696389844703002650) (lf 7748434233061047418900) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326211)) (node (node (lf 14161207443) (lf 8265105215404137693238) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 1004411581708681284) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 909834881834975268) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 10537312397) (lf 105015977697340) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504854511622) (lf 1098953083654012936) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040714415) (lf 7231952437086679138354) (lf 16040714415) (lf 16040714415)) (lf 85771570872336)) (node (node (lf 22542605918217) (lf 105013292957716) (lf 22542605918217) (lf 22542605918217)) (node (lf 131955422773392) (lf 828739301008605196) (lf 131955422773392) (lf 131955422773392)) (lf 136905775554745) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p26719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc36f474d8ef61d3233fc77b0cfd1cce3bd87328e2b1dec38a46dd8ef61b7236ac77b0da91d3e3aa87608e631d54398470d8eca1c32368c7650da11cbe3b6872e8e3f1db438f46cf8eda1b3a3a4c76b0e9119d63b586748e431dac390464f8efa193a3a6c7790c9d13663a684d88e971d2c26c47498e921362355c75109b11aa63a784d883271aa40c946a78d56064a351c6a7032519fe3518192801719fc005467d8cfa002a33ac67500150bce19e82f288ff12dc23f43bd89760ef275bc3451d9d3a461a28eb69d1b13ec74641c183823a42750c53b1d413a560e58e949d0316c47404e41809a3902732c33d1cc904761a4811c9c3b0d1470e4241869209021edc4c307b50f5626183d487a7130c1e943d989860f6215bc347056d0aee1a382ba857b0d1c15e430f868a0c3a184c34506110c1e1a2830688cf1304233446589821192231c4c108c50ae61a382b89c0b0d14702445f8982117a230c4c108c10d6e1a1835a86b30d0c1ac4491897e1242749c1c71d2538c62608e309c7b0d1c71e4ee580723842707c03b1c1d3b8e27c85d28ed3039402781f28d2b1da434a424383de07d428a82429dc303ec0904edf847e02cc05580628d4b1a940c94edd805a0d9276dc4e30ba51b663b486d88ec71be43b14ed9838e0d7a76bc661047a06c276ac0570a360e2a652c0b3015e0062417c42d087610dc652482b905e0b54162882a905f23bc164882e9da70d24055811c9da313dc29846a18de21a82767c61306110dbe01a836e9d9b14442984ecb8ae215bc27347678ed21d9a61cc3a7076630e26f1cca9085e378a764c5b11d9135e66b38c71086635e2764c10508453b1e2a684e686170d141854ec58a7201c426c821b0ea21b1e37186c69d8703ec2124ec19d763afe02581f49d7b12fc260841e9d77146428a86609d7303ec2114eb78c260c2a343c7390d0d3ad628881f0861b0d141864eb3868a184c1864eb18a9a021c1154eaf8cc616e4313424586920912756c2411d5715f42bc84e6843b01c410e4ea9911e11c444b4ea788e211bc4ad4ea5827e04e45ef4ea398ca04e45ca4ea180ea087237cc7390df13a7e27084e30c3d3a7626e84df0c3d381e28d8e069d37044c0b04e9989ee144473d43d7897a0fd405683d686bb0d0c0e7835c9d2f073c1af4e958156038a749c32d06bd19a633483509d2312d433783ef098d3a3e0e5835e9d1b13dc6824e8b9cf61982744c1cd1bd13a1e30086609d0b01d410d48af8926125445740e78aa6231a070c0e703320382265c4bd039e132a06fc0ad01bd3a0e74184f309de3792741cd0509d6341a660c2090406330268cccd103fe3462740c105084d0a9619f82a48deb1a1437a4e7f80fa0e62364c77b0d91315662181ff18a939f639e86998ee61a6273dc60f1cf318342734e6f839637a605580e4813b335c68d81ff173d026604c800f0139377603e839a9bab35cc1d38d6a86c30d0c16e8360986b30d46ee8e6f1ba930d661a83a9074e30ea61acde9076630d273bc549072e18542734e7586860d82739c18f019939c60a384809cdf0eac1d38c2c9c2f130c05b8e16978701f41ce4b4d97862f441d98b4c9cdb13dc2a0855e9cd312d40e18e69098e39ae37687438e8a1d0a734c1c306a9399e01b8e1b00313996305814905e5398e1a2861b1cc315bc3304e5f897e0d1430e86609cbb00ec1b64e5b839e0d8272cc5b1020a09c272bc0ab0396037272ac509008a0df2729c1ff1ca3074402e86af0d0b1db43424e4f81ae019a726c5750b2d392e01b81189c9303e4723c03702fa0462722c6770de5390e32085609c83136c1c34e3f830212ba3a9c7650ea5024e0bb80d5012538f62f98133057138ee009800f00c938e601484f503a138de0bf811a9c6b163c3304e338b5e18741394e318be604cc2314e2f8bfa1982716c03906d938ae2b98596824706640cb82450cae0aea08ec575048901b60918011023901ae036800d00d538a625e84ca9c4f14441088e25855e388e02981f49c43386c08c4e1f8a9a021c1cd4e1d8c360c2270dc0f701ea06c270cc4ff06d9385e2bf83d69c2b0d242bf82448e4f0d241214709898615fc1ed46bd89860f5a340c6810d791c1635d86ff8e721c1237ec76b0e1119de33b86fc8d7f1dac35f467b8cf61c9a33cc6790dfd1ae63b686b89c2713e427d8d069c1f14047074e1189f60db2707c44f06dd08fe1a4823e9c1b1ae43b686c08d6f1dac35b46c38eca1b0a347c75b0d1d15960968131003115862b284dd0ac1382e097812b00310d7e1a1835e9c1313dc2cb4e0780ae07d2702c327038e0d7a1a9c33b06a5380607c82708bb7017c03080188bab176c26f85d491eb0b4c16782c111e937ee07c8dbb8b4e09c26d4cdfb1b760ecc6d44dfb87560ea46d74dc587663712614ce051c0e3802607cdfb181e09dc1458ce4981f361c13c8cf897e3303c5f882871851381e7038cfd04f23622702ce05051e09dc1458ce89c07380c147828b19b5381e13e829319bd38067008e059c0a0a0c14c8cdc9c0b33dc13f8d829c07333414c8d529c0333ac6be82871b4937fe6fe87c192b20fac3e04dfd87d20f844994dfb9b0233cc13f8da09bf3013c02981b09bef00e41b84df5806e04826f9cdf31bea00740108bd89beb37cc5a98027167937ce00f802500562cfa6f8c1c306a1) (q (ReplayFast.packedGroup 6 0x13942ad4fe98a8237727f3c4fd0c7617427f2c0c100b93f8e2ad8fe189ca174a7efc5a501f6111c2114fdd850e2aca7edc345068e0d247ecc26f04da138c00a81f69faf0d141a38b1114622aca7eac48307393f4e35a81d09fa30d141a48fcf8a9a021c1164fc589f63f127e6c4e107353f164fc8fc506d93f2e1a2834714613f2633d87028f9f11c423c87ca8f9b1f3423787ce9f8f03047284fc5868e0d24006851103ed3996732893307c61efa7e1c34706923f0628d805703ed3efe2a08bc29f7b01947ddc01301293ee627d8e5c9f6f0efc70f4fb589062f0a7d9c04d07113ec61a283471f5f04142d882749f5b15042ad4fa189f63e5a7ccc3f701c93e3e1a283491f413c5e1a283491e2d29ee0be832e9463169c13749f993f228c2534c44d14cb05fc0364a63802e047a4fccf9914c60a1413f828713f229a453d8a6503020d141a18f8f00d929967cc8a6304f229941a3834305cd3eae2148e849f5313e42eb4fa782fe37d27d2c63b0ba93e8e2d2863b0bb13e8603d82249f3f143c1c44f9d8b3e03cc2064f9b888e03ec08f4f99868a0d1c1378f510b4e27e414e8a7a9f2f00d41b64f958c7a0cc27c9c5a51d853e461a3834305c53e3e2e583329f1b0d1c1a4804b03dd3e2e1f98e289a330fdc68c4f89864219a2372c6d50dc93c962d78f249f0f322c6e0829d19e53e1604581b502c53e0e2808e2c9f0307341fc8e289eff150c2ad4f7d833e12427bdc5cb0c093de605380a900313dde2f882bc8bc3178409482a69eeb072c7b9c2e11ce93dc67028f129edf0c7443946e18db21b825deccfb177a08246ad4f6d89ea0d92730ce610c591dde18e87769ed715942324e6780f6399a073c0e711853da616581270bba0a9a753cea712913d9e23788389ecb04cc2334103820603fc0d84f63806a01a24a1c47512853d8600680130135396e1a382db1cb53d7e1a2814d03613d760a6830c9e8f185c30d8e0909cd3cce11485771e653d162bf80b707b11d8e3b185c09deb04a47a24e7380f639a62a182289ccb0f7c1f587b68d47051c74d45338a66136c29a4691836a1a4434f8e7282bb104c23140bf828a0cf40da80bf02ba02f406086958d461a540a040bf8d361a5c34a867f017e05024aec4fd0ba516fe77a895d0b7e221a45fc57f1e8d1dee0d382bc8b7f1dec2a983271d2e199446281c11cd21cf430387510c5a16fc456849b117d1dee732877a9e97152c115477b8aa60fb4310877b0ac2231425085d51eba22b2732c553068619947af8e5b10ea3d2c30482db0c5221a43b782650dba399424b88be9ebf21d446286091cd13d762df8d7a9deb221c77a879c9eb706e41f48f1a9deb232433286211dea02642b087df0aa6022c0da810d17d201b40b3869f09261dd445f8f598c0e18a277ac7df1eb2154c04581b50cca23140e08e691dea1cfc39e8649031a1b6434c875102ce18b4434829505120a927acc7df0c42154c0458f41013215847a58c089eaf0a1c5d24f558066019238cc7190e813d4e1328e649ea303e41364f4f826611927a6c25110b53d2e12b88229e9309140f181eb05d13d1e05b82449e8b17841524f438e76131a38ec01502311a9e353871c9e830b6c73a4f3f8226059a3bbc1450c121ddc0b1477b8cce070473487410c961dea79ec6a10c4d11fe0a3847e9e770784120823f0cae069c15d4ed7816e3b5a793c3451e4d3ce60198df100313cde0d080e49e6b00d41b54f338a9a1af2798c517071137566ea8d609e5f137427285d686a70d4c0b1869f0dd93c4678883649e5b066471447178e6a1c5a795c3a91ac93ca62f586608adb0e342b683ba9e4f185c1858f258b561982791c04d00c93c8630d830c9e3f16842eb4f1d828a0c540b14f1b8cce131a78cc65306193c5e2a182269cd319bc73481c09e2b00e41b54f13847e09142bc822a9e231ad437d460b8c160e342404f0f9c160aea786c61d09213c2e01b80948b1715ac1278efb0ebe162a77ec5530cca051c303838d0c523bf424047778c521a8635087769e13012c0f94e739ce6058a783c51103e53c1627f83689e0707247144f018a360e2277fc60709013bf637187749deb06e477a4efb836e3be633883529def02ac3934ef5838239f40b14ef381563b9a735ce6b098d3bc63aa858c9ddf01f404d4eed875a300a3afc6ef0ebd3bae0e68e289dd31d0c3ae4ee78aea1c9a76bc57f0e4d3b3e2888ebe9d5b143c2984d79905e35e2742c4fb06d139c633d86f69cd318a4730c7510e79394e1a18e5a8d571b1c3554e4f838e39d26f8c047009206c26f1c67d0d5134662b983d880c7004c0314cc199a213c466d477d815e08fa3bdc7550b151de62ba82408ee704142d882728ee30d2476b476d86923ab23b5c0211ca51d964178de28ec3330468c475b867639a23acc60f1cc119a619d86688e8b14ec7424739896e39c2091c19b0245024e01880928e6f00c4727435586760d52119c3410465131e25a84c6854f0cfc15342a3867e0a8a11ac34104691bc619d8df086a30cec1a8434f86760d3a240c4b709010eee25d83ba8d4f1bc435346ef8de21bba34fc7450d3d1c6e3a2871a8dc71d1439b46918e8a1a42005c6e300151ad637186b48d131b8c344467d8e7219f2394c7390e511d563ad87588e331d6c38c46cb8eb61b2a3a8c7730ee11cd63b987348dbf) (ReplayFast.packedGroup 6 0xbd41548b5716aa08740e886ab0d8a076433e437589c214dc39087490cea1034229837520391366742800b05120a7401a84d909f600445be8b6f0a7a14fc4c4898d09ca138409d8b711d0e09c429582ad1c69136626c829b09ca00d4008829d16d62dbc8038b7289b301c400d84eb09ca14dc2cd8429006a0044006829d16de13645e546c38dbe0bca29ac00d0022006c01d803509f610a429a44d989c214dc36286c30e5219f426c840d08a60dd44d945358a6a2dde5bb828705122d4a5bbcb5b053a2dba29ac54d0a821394270859b04e609c417683450a6a2d4c5be8b6b01da0a540388fff16e21b1415487290cfa2da4206804508a626ce1c48b768a6b15342a485450a82138414e84f30526261c5b28b5716ba3ffc35f86ad03a207e4813400b89f600d401d801b0022003c5b38b7f136e26cc8128bcf00162f5c2778297177e2e4435681d1050a0a440fc8baf177214d471984e10a8a15248134e3383f226cc4db839b073a15cc7198e871d9a2e340fd8ba4972300d401d8b6701da2dfc742842900162f5c14b8bbf204a2f3c008800f0d7e1c841428baf17220e7423e840f0b32407a5c8c4e50a9a09cc5c882ed1ffd002e01a9025179e2dfc01d8b6701da3a1421484fb0022003c2a0839d08fa002c35f8721081e283c26b8599175e0a5c5df901717222f2e10e82ed04e5002e742800f006a40945e78541073a11f45bf803b16ce03b44d989b7085213ec00d80110d5a0a1414b8291175e2efc5dc8e33202e3fd45c884cf09a201c4207872b0d8e002c10e8bcb05da139c13685ab1c6a14d416f852aa04f3a1c2985025806a0eac5eb8b7f00762d9c4d989b709f60a5c1488bbf17720e945e98641204716542ad84e10a7e14f47438ea09feb0a445dc8297177e0a145d789b3136e07440fc85350b1e3c945d28ff503f62e325e5c5110a1e2e340228bca8a6b14bc29a84e30a1609cc17c8e86a03f09cc17682f5203d40862878386a03f3ffc5c8501d87122d8280dcfc90811406622a8b60a02f19042a18562a02b150c2af50138bde139a808c5410735403e2a6839c80df03c40378674a01b129c0a784b0a017129c2589009829e1242803c2f504e540167188270a00709cc17682f51ffe2d5a800c2ed05ea2dac7ffc53904393ff615481f49ff7184c3214ff987ea0e1a7fbca0503a13fd6148827105522ee27f8c2a904e13f5e2a989409f8f0214043830c9ecb17cc7b24fc589ba136c1df83871f47004c1cd4f95804e00845a44f11806e048471bc01701352ab67888a5d89ea00bc0e84a3f83f60742502c6b90d5d27ce2418ec2939700bc7b649b993e621bc2278a051372113c14289ca86a706dc1a94a0594ba28fc502829d1585297651f8287050a28aa529c34506863e52507c0f3141d28fe1a28343030618fc1994a0f8b3e103a4f9c86f089e27cc5568285141d28de31d84fd0bb127ce437844f052e09fc50249bd89fa3e8a437c44f146e3f1443789f3050228fa437c44f148626f47e28a3f146e0d1c1a1828314ba294c437826506261134478486f948628fc1418a5d14a611341a2886e94a700dc214842b14a603ec71b4fc5889e28dc4de834506863f1453d89f29f8b0d141a1828914ba18fc1984fbd877e01f4241839893f3137427285d0889f113c4de8345068e3d4413785a713f20d141a18183065d27e652e89f3053628fa4c1c6b703b9113e131844f09ea13cc7eb444f889e27e44c18aa9089e27e414e89b89f63004c04b4ae380623ef2511c011002e0252504c3651ce210324fcc345068e09b4421c011002e025a227caa910860afc4fc8fcb089e28aa4fcc291108527b63208562908727e45548fc5108626e414e89839f9627b2421c98310860a747e580b91f6200fc59989b308663f1a421c983068a0d1c06b8843053a28c457148439f623f2c0d4819b0cb6085423184511c5210e4420c84108de210a4c1cfb1144628247e58a2b08623fc44c1821508a220da7f8cfb114463f2c5158431017200fc7e3c0410de93a8627b8ea09f8b00fc0fd81f9068e0d0c1718a9295530d141a38f5093f3098c1a283471ea23f5c4ccc29d142526562d28422889f0a4c14e8a08826f113c08f403f93f20d1c1a48fc51d6a084c4cc8aa9026e3fc401f802f0046262201fc347069214440fb8015001a00fc52e8dfb146e265413b8a3e932b060408c403f868e0d2428881f7002a00fc0068eb503f2084c27a828b04f23f6c5568995152204640be8fc713953fce0be809a9fe304dc5548999068e290c5888dfb04f22aca7f2c4e5045904de4cc8137052209e47ed8a04826f0d1c1a48eb5042604da554c999068e0d2475a821315523f9209bc989026e27ca7f2c13f0276260a554c99915520a4c5214aa9868e0d2428881f7002a004c01f800d1d6a07e41098aa909e23f9437a80b9012e0a4c51a80c113793f9614989889f871504565c4f70b2a157a37ac02306ca1bd402e4aa98852047a4ccc347069214440fb8013007e003475a81f90422084c7e18a3b1596266427a802f03a21acc343805d1fca02e404a834706923ad41088213133228ec01781f91f8613d40e886b30d0e3f940bf8aa89d4316542954aa9868e0d2475a8211147628241428fdb15511aae29d86ab1d413f965688a9313a2010c7f24fef901e093440a4fed89c2156a7f5c4fd0ba2))) (q (q (ReplayFast.packedGroup 6 0x42862a988988c47209431182551d1e2222673cce70f2209543c24ef188f21e62673c25704b22052463c8cd08f2231a3bfc5531049188e41282570f3d0fbe2a98888838333ec27c81c119ea0a3c68841c1912a33ec329864303823444293821509be3bc43bf82110cbe1974127825907de428411d879321520c8418f829b05061f84628862319cd42a6329864310ed428626e84db0b0208a43c5885d015a01ec19180dd038a1f52847c4290de90fbe8478f5d07de1f54191885ca11f423c84c885d062e213284cc0ab047d423e3cf83170f1d3bc6329835f05b6065477890a106151dfe44485b9110d188e0a681c51c020aac0d843ef861a068411f41c18ca6190c67d8d11211e33ec0e08255064220920e0ccfb0ace1dfc66288791d2e0d7c0e581c1040641c45be41c1904a207c3c2862303820fbc664c7410eaa16223bfc653211a332443c835f032a0c343bf90989847093442c487798460c841898876984721ac18d88889843308c1d38c2099ff02ac0e280e497e7429c67f83ab17e5429e1d983a717e942961d683b117e5340668083b317ed309e1d48c26a14701ec04b50a19c020a6c6284ef199f60a0c14d8ce71de2314284fc19503420372845cde51bd60ea4620477d8b021df41cd5089a112422a84ec0d7213700c404b50999f1a204c1778ce6830b07140c250978782377284ac04d070d423e7b7908f119539061e28e40a11b137426d908ca127071406e509184a62212847c321064a221470287dc9edf232c4398f6f062e3b64442508d847207cc0098228a117194c184830b0472020c114508985523b023bfc35f1db23dbc12b81cb0efe1e3c18e879ea10f092c44a4f6f8fba3dbc4654f8d89be136c1548ffd002a09d27a3c6531e8d3d260598f488b1719c42c54ec19f1a3b02842c43720f141ce2859072a0bb11dc82e5083804e07424a1c479128515b6052856c8c1705243055081888226f20ecc50103b13e560178f949e3706e478d46f18ce61bc27c9c4471f2534660568d18a0ff06540d080e2a0fb01c429c821aa0f710e41b2507989e20d92090ce1b02413d3e2f98f4e8bbb142c2868660854b1774152507780f601dc3934719898e1c641de4e618cde154c7308f5a812b005c00880d902f2025283ac05507090e7e2a2839ea0e714f427b84e6a0e30854035506f8a260e1a836c65f0cae1304098846520d701440d85069838a02a40d8506784b221e2832d065050a0a746cc5065996a0a1c63e5063a0c60a1c1428caaa0c731e414e8d94932700fc0ff81fb132541867928272a0bf130c05681b09d4f17dc7534971896a12e44b8505d88ea11ac4b8505b8a9a021c24e839ca0b315dc27350578ca61af23adc6730eb54156042848b0739414e03d822aa0a3051c827c1b902c53c760db8f1ca09b0a741448a38941300bc5044f9d88aa3e72825c47508d62522824c04b00c9411e2d385d2a08b411451c8297155d411614282811481410e1c68946800300041b2504185ea1c9a81fc6ff0d6537de2808df6a07b05f4785503b8b960ce281cc20f1d7d40de03d8228a06b40d413c828b155d40d6564827f155540ce154826ea06313fc716502f84e20c3a816c43706c926ce22089b2a057005c08c476b80821daa814cf67103d409e07c8118a04b1904256501f87720dea255c181097a12fc22684aaa03b150c11547cf88861f3a80cc5a7089a28da803c63f0bb125364ad846f12991a9e35383baa00700cc1079001809601a27fac4711ca93c062d38ef181f209ca774c2a91bf53af62808f969c6706745e7c35f05c50dee022850906f52f2e49d846f127d2efe26084c3081d2e4627f8e5c895718fc2554b798b4e09ca5b9c4c1097e3a025b7c2f5065d2dae15e82e696cb39d447a4b6196c2131a1aac6eb06a92d86774858c8dd73bc43754b578bee12f426084791d4d27b611881dc8f9f130425f87ce9367169475e47cf81f610823e6c541072d103e0268384879f18740ab830c86eb13341b2436f97b631ac1d48c688667015c78041d9888a0dba005c375006a00ec5a9800b1d0a076414a8b7105362dcc5bb80ed131226342cd842909f6004400787cd16f20e6c1ce847d0916126c2448499081e1cac36383332002158c5be433384da0ccc15682ab06ae06c41e786608f9b00d401d8b5305362dcc27d89ed07562df236fc7cf0f990dd6005829d06e9136602281dc86eb002c01a803b16ee002c01a803b06ea0a4c5ae4375807600d426c800b09e6166c742842900360044006837503a21ab4390840d08a611547cf8b6086eb07e436f8ffd06e91b7e271827105520dd61ba8b5489b3002c01a803b0036003407980ed16b6136435686de8e5314bc29885731d0d1b7e279829316ba07440fc8b5903f62d5429ac5111ff91366007803b006a076407680f316b6002c74280110d7e1c8414c8b5f09b22d9480184e30a6a0e741d58b628a6b166c21480350076003423e840908a60e2480c44d981da00ec01a800b03b20a645af864109f6158a0ecc00b006a00ec00d80110a6e13940ec80f301da2d6c5a984d90d5a1afc14c827316be0bb417a821d16ad136627984e5052609c45ae82a916aa07441bac1fb16b10766742800b0a6a139429b859b085200d401d801b0022003426c8b5316c613cc03983750d5a2ddc14c829304e609c45af8b5d05da) (ReplayFast.packedGroup 6 0x5060e5835f06220afc0158141104617ec0b2c165030e059a2fdc5b90cca1a6c34f87670eea3abc32485fa828300ac0108665057e0b7440881b3024e050434986990ea243da409c3bd01121b9c04988211e7e1f440e5835f062219bc0dc88190652204c40ec145209e1a6439e83e9098d206604487d103960d7c188834b104202e426f84dd09d2136c19b88251032160481b80ad103a208c2dc8e60903b20940dc866f06be0c4432982dd21ba0c3c0868143029e059473e881d0d3e161c3ba8f58903306e4117857f04b6206436783e50d5e39f401581d09e7f072c0c1835e8dcf0afc4108089077a205486986710afe2064373831121e20ce43e881b706a21bb43a1869f21f2207c24f8f3ea1f30f9426346e79042205433890d3057e02241de80930ca643c43e881b7063e0d4437686e70d3e1d4487b86230c86173c79fcf3f103543de2a9862d053a059a878c0ab038a023c04881eb05c543be0e690e987ba38a286ac5530b1107ae32f865d1c163d7c0d88f13029607ac00c43bda1d222521b9c37307794346250847711550dce1b984648ee3194c32e86571c4a1dc273ecf1b1cfa059a351c6a3212320843cd824910b1339e673882121221e6a4bbc387016608fa4bac97708de25d2862c1510bb534260c183388f570b4c16087aa92030b4c160890096d308341008b6899c7137426d8e95218a038a626cd09189a0a24671500180fa025a685c773057934166828bf90752342a407c0ab06ae400440750c9929611bc4ac50a782ae0c3a7ddc05703e52dfe05790d48dcb2ddc5bf466d8cda06f4372414f82ae053c19b4ea785ee09ca4b5cea712d53cee2bf83ff099538362bf8e0c9c830fd47444cef839a0fea5fbc00f002601a22c2ce27036107060258049057904ae0068fba812722540e0858509f22fdc0958e531cea42b40cc806b0a4e084c71d809319de43c42bf823f1e2637fc20082f51a1e09f46724cef99ea2fbc2c38cf308020f041d58cf082570c4426f865721a2149c1098e41214e23d479d82bb056e0bd4095827297ef07042c284f919de394c85690c90a4e43bc878857f08022fda878c2d30fbd2fde2bf8dff17ee225a877ccf50b0e43ba677c58521e2149c10b82c719de33d2878c58521a313e432b86050a65433e1678814a14f0b4c85350cd859e21e2864d0ad21d141b67a7894d929a11e47534b7d84a23bc2351c6a304af092c12b878a8b7f127c03645858b0a0704329865d09f616fc10a853305ba3b045be4ec587ea132a628c5530fc12df6838821506ae205c12588510156203c007803100663dc43ec810d18a22f641d98c4a8b7f07042c28357057e2df416d82e1042216fc8598ec509ba136c44b906d0b020fd4850c479112541b627c84dd2132414c19488990b72154c6884ec589ba136c86445bf89f216fc3c990db0afe222c1f383ff17ef1e4c6878b7b0b72030444c90d117ed2df61ab853305ba43a48598b7d06ae137426d881704962144762909920a60ca48504ec58ca6197432b8e2703ea1dc4746c00d21e52df65be88170272092c6288851006e433a706d06f0706004c059906d1e260bec11f41dd9c1a077235dc6bb0dfe39525b7d0db0afe0ffa407c0690cbe1974009880f1be12dae1188ec4901f43c484c46a38f0a094440745858382419c87382150a4e0844746858502ef0afc18884dd0cae21e412788510afe2dbc0bb8b6b01220ce43ec83fb036e125424f835111222234376869f0d453a361088527042a07e427c80b909d23a345be8d11198a01048668896a1eb0f1402b8386a1e701e40b7809aa1e30bec7895067a0ce1e4a877ccf3080243ae2bf90daa1d3205c12b8792858f225c43c824f058e43ac4284cef89f633b427c8cf703f213a410b8b7121d215fc0f19021086e33bc83390ed80861bd2874c58719e6137426d90eca14f43a44434ff5912e0b5c43c4e4189f607e467a8ced0b0e33cc87782131c8232fc6778509008a429c11781dd0d761bfc7fa8896a14f137426d858121720f0406b90a6a1df33d42c2821716e2074c877813d112e21e4372cf690dca0d42877c2170b0e33cc27d8ced09ba136c87590ed8b020f041d38cf0a1d7078443050e9849e216a873c81704aa21e2863c6f30cee0df2744c1cd09ba136c74490c6a1cb032437a50e39ca6438686188c8a1bf217c12a8810a1bb197c32e827104de0bdc07e81b0a19f02ac86750db8f26094442850d9830201b286bc47910ad435603d823ea1a7434c1278255101d434e40a824b109d1df61e08e1f0ef943461968098a19f197c32e817d1c4143362de86f48b7f1f7c2bf85bea16742cc865c1a701b9432673790c781ca43160568580a18711e44614b6b81564264072905305ea065c5b550c1849e2142856c1cb1ce921d6443825510451f7e7a6879c8b7f0d2c188879d10d2228c2df812709760cb419487df215a21d25e8cc3b01822f422dfc8cd0b7e1e7285fc899217b16e444b4b6fa13202ac06e82e7032e07145b782bca1772144127887882ef137432e90990156414c03d809b02ee3d7c70582e6a17342e4128824f0f2142e642782590f1542de0c18098a15b043405f41c1838213e485647db82221f6a85ac3c11c3d42ce26e84db0cbe427c06e905f01561602858c0c10f2542be3128898a15b194c32190a8a157013481050a9912a)) (q (ReplayFast.packedGroup 6 0x426482985e10aa62264321832902ed17862f08bd7178a00bc0e886b30df240b22f0c0210ed607446998d2b0d661be484244d98a4e3a241f3c35111250dce43c88931eea0d4623c8896863b04cc15d425b812605041b9889520ce07e427c852706a2161c12d82150426394c18e857f07cd0c7673a81991ca60d6c71d84dd09d2136c2c09095080208bc11f8f1305ea136484186ad0d6e0c7414982791b31136661e82931831096e87583ff09d207e427d8f9503a21ac436886b30df20d4483390eb0b0e13ec1a581f909ba136c2c0822f04b613640608b4c89b313ec27c8c3d210a30b21a8c4f920ce136410a85fb21d60d446f682931b7d136627d906703f213a47ca81d10d5a1ac435b86d109b21784875834b03f2137426d8581080208bc74b8e53039e096c1088e0d01822f240f58b8a8bc313642f080c70f2513665a784d901921e4a2fdce53080517865e8879289b32dbc61d447393061ab21f7c01500c90dce1b9818887cf1f7c1decb7d21ad0dce04c81831db10d4644583e70f250cb66d5831d005e3fda18ecd291b6607ae28484d88313419c44a414181260ef40a0818902c506de2348e548313225440b824b031215fc4284189902e07ec26e81cb21660d7c85684db0b02203c0078ce30066034c0db835f09be194c32e8ec121ba3dc4789832909f2062462b828718b90626086828518a2348a0c3c6cf0d5e07420b1d0e71129053e06e8cef01c1050e869882082830ef404984dd09b605040fd82090286053c76285811e7e072c1af90ad09ba136c0b1832920a6061c84c800d03d5058e79f81cb06be42b426d833702c6061c0068037031207ae0fa81b785ba14ca0c4d09916aa0bd41428b82830f026c879807b0ee242620a7c89502860ef40e5835f0622024c0a082090112092c0a7832d0652061c3ea8857109a19bc0dc881c830f13740e5835f0652414c19690ad09b6058c84c87711f1a43cc01b84f902cf2ddc5b38285175d053e0a0824b0286024c10481fb077a159c79f814f0faa217442b86650aa63d6c1f48cc8829f072c1af90ad09b6053c0b1c1cb06be42b4018809b21e601ec3b88ede829f13742bf8ddd09b6194c25884ad029e12443b8844308822d5414e8b8c8287024c0a08209040e0ef426e814302c607340c38885048e21642bf8ddd21d207340b3818901ae38a20c4cbb309f60e9c5d8418782c6050c04981410412081c1de84dd04aa434c2bf887b21de061c6ee849511020e346dc80d71765061e1de80930282081c104814302c6095487783ef02cf36fc06b8bb682c7024c0a08207077a058c44288c3048e070c33988590afe22842398885048e21642bf88a103f6081c465869306221bc4376874303061b9a0b1c1fb040e022412a90d3110615fc337887b07ca058c18881870dde02ac26d865f0cba0714047809102de0cac0d881eb02cd061e44481870671058e12a90d30afe21ec1f2866f03f6081c2b386491112061c2fd87d68287024c0a0820903f60ef426e86530cba0d440c48885048e21642bf88a1028643c43ee83391bba18fc24a849f117a22ac532838d022632c462d8b63050e3b041548c7a8287194c18e83bd03120504442824710b202ac1a881cd012607ec10380890cbe194c32e88cb06e61f740db83230cd21ba437686d90d3e3c740b18873031a050c18581b104c60aac151886686e706240a08885048e21641de80ab06a2073432f865d011e02442508171115606c42b2846b116906261a88093028208240fd83bd09ba0954869857f10f643bc0c490f10fae0dcc6ee8495093e220443e8a65071a044c5b180d719590dce3eb831121a615fc43d81cd09b6222419a85531dfa22040ab87711a5e035c5c541898ca60624311831d89f2190a0c4c3bd012605041a8825521de073410481fb040e17843eb825521a615fc43d84dd0d360c74435818901ae425c2a98b8b179a42341c683cf1101062626e8e89031234bc31283728d373bac06b85531779178633290d30afe21ec055865f0cba159c047809103d6437c2a983e10b121d5c36c85e110fe15940b881b086a3024c0a08207077a0d4439e88851186091c0e1867310b215fc450847388e60c4434d44738ca6190c2e785c9115611cc464473d8112095486988830afe19bc43d83e50c920c4487886ef8fae06e4263873d0d32059482888810932044c43e46498ca6190c2e785c910fa11cc43a4351812605040fd8207077a192444288c31196091c0e1867310b215fc450869306220d44376874321e21b9e3ee83df1e351a4e12388590afe228433981c311961a4c3ee83230d370d44376874307be131a349c24710b215fc45080ab0ce6070c32e81c5011e02440f5886707be131c39f87470db21bbc2f086f1116a3dbc2b28f5e8c9307ec1038255110622240c387d70ace434c2bf887b07ca19bc2fdcf1b0e821d5486a437389f234c20c4c6530cba42220c3d0d30afe21ec1f2866f0156159c32b81c5011e02440f590df0aa616243ab875d0db21d0c38d85e1098e21fc0c4856506e505061de8141215a439c41041679c463c4a0a0c089077a024c26e84db0dce0d2c0e5835f1e7e1f44409881f02822094194905302ce02e427484db045e426412d87710d9e43cc357801b03a105061a588210172137427484db0282074435886d104b608bc0b3cec50b01) (ReplayFast.packedGroup 6 0x234612688d08f43093c3d048e791ce23b423788e891cf11e423888e68fcb0c6c3f24ce38afa0af2355c6530cae1aaa661c63b1fd532de27e855a8283197c32e80fd028132b60aa90c498b7073405683f501c5315e6cc827f1a1d314667c8d87050e37424bac06d020d24264ba847908e225ba3f8c3a9194d1fa63f4890906321fc220ec41d0b6531360218c3b80423942433c4f910cd30b627d8866984f144c1c14c23832e432a02cc013001a079c7058058982f0a046c14b779b4a320c1448d7c8fd70c4c18f83210fd525ae0cb8b768fdf06cc3f7494388ca253248fd05d128625aa350c5a70d4117ee48d85fb12b111a648b891f08d2245246dc46d11b5247648e83e91235160632f86530cba177443384dd0b011fa618f83130fd12f762a2839a97a302b41fd4bc980f201dc0d84bbd82020bdc1364b8d80a20e1a3b8c0790ee12df62a3822891ab020c0d8481d82d2026a3a3c1951e6d1cee2a28ddc8d432074228457d832e1d1a2bcc3e511a915c6350873b0a5215c42bc873b1f02224a2b8cb7d0e7615c42b9856f0126195c237857d111d2df623a888c8af315e45be885097132e241048cc29717144c87a4b7f8a1614ba5bec7930492205a36cc6d910f11f6e31d85628d43225c1f387db0d4121d627184e50b011a861f386a110ea1cec7c0873b0af2024c36c85710ae6195c765847110b221fa39dc73b1129229e44d838d114d1a861f38875093e21d41f38e9706221cec35085710ae6024c32b8471111e216476546a18fba232c0d9810d092622f40b0c1470c0e05843508eae856f065c231412f85720adc09781f296ef069c0724747834e038a374c6530cae09a43a382bc8d931b2437488868d9311e436440bf863202fa20ac41508c52dbe0ca835e8e7715e439d90ba8e8f067c187473b8af22dbc39d8f750e8d2dbe049858310cd2d8e29e855c9307151c81b48858ee638c2433c50b0a551f5612787d49023214c127887c8e7f14f42af473b8af2436a2bdc57b20b115e62bc8575112915e639d8811110a15e4463873e8afb21642734579910a204439d809310ce0da42bc857d0afe195c445888d1d5611ac44788251306044420c85a509460e5c448806d071a32c421b8ca096ab37346138dc8969b32dc2158ca69307073405585790afa15fc32986571d5620942d884190b4a12bc30282150422037484c818302e20c2c829495b864a1f5a463c1cf1ee52216408888511061cfe250849f0afe1cfa461c88f112e11a4446473f913221e43ec83230e7d2216408857f1d2e0c4444184a1093e1cfe249888b0e7e1f62441c89710eb11dc4464867a0ce15d479d8811912620442bc857d0afe024c32b847509ce223442cc415104b118c22f8131070d207e09982bd1c6220762d884e69027224c408c46f111d048e16d8f4103c2048a407c00d00261dc60b8809a8eab00c4034473f91323bf4448473b812615d42be852e8e3318fc2ea471785ea09b2374c79d049a216a36cc851049a1e4a364c80f0f311a4e7c08882859b070c3398e6b059a3e22305c1c3063e1a4a11ac4751235024e049852504690a9e23286e908bd0a8e03f8228846b024c11a8575054508d63b880931f02024c291860b01261dc474781cb0ae615d426f84db046a14943b482a71299182e2c980928adb182c38b856c846b08d446346ab8922067c233467f928624fc23b895a854f072c856865706520ba409982a71a16119a2efc6270d420582178c00d0026071404d42a78cbe197432b8fbb070e0af400a80510ea908d604987711f02024c2928811012615d411a8523054d08d604985750ee242b4408857309d2159c40c8234854f208c443824710b50a8e4098816846b0afc44988511116225c40b84b50cce06fc1a080a505ba131c38c88610e7e1cec09381d50db21b2438a867f054e0a8c11a83bb05e2141c2ef86aa9033224c1ef888a902721e412388509023024c3b88f8121411da67848768901f220c12688568fbf022c3ec4771812614943b847db88ee128444647858fb61e143c882470f151e163c287db9fde094c124884e8fa304cc15e47718126205c3c98575049221423b3c28717b91d5e08687da8dcb41946878c4f051233920b3c1670dc91d5675381b08e8f205c12588508e871e6412888568e830b841f3473d893e1582378c4a30ac11bbe44b8477093e2232374c12d0849024e27b80928dcf049c152469b8ce61a4e73586f08cd7418c6264669a1721e6c61188848287050c8698885048e2162324d0bb11290cb609881f684b72dfc7b8809a82ef0fd47754093812622520a0c1010361024e0498141042a05da049c1410a4e096c856814102ee07e404984e909b613ec10988791fea093c428857f21324254445864907c20cb2324c0d70c47387c26ccda9183a30541d38c1682ef05dc44a42c789f213ec5e3417784b60b1c0bb90b30332072c43c824f0c462142163c4d904b602e40a081f90126137427484db215a085c27c84fb0a4e43d443c82c7049e21442bf864917622edc1d983a7168a37745d946498042074435986870df201740218da7210a36da311c57f029d17ee127885689b3096c26c81408bc314241bf437382ae054421241778282096c108852709f613e426e84db02ee16044288e41049e0dca0bbc8970cd6137412d80b9028207e404984e90ca6)))) (q (q (ReplayFast.packedGroup 6 0x625fac04306f128fe51f8fb9162528fe1d783a113de2c9c466c03702fe3bba460c4f5147d1a6e00e805c8387070c34d48b98b8617242bd48af868e17a433048a5810e403a3cfc45920bd16ee02b85ba8d9b148c34ec51d09cd024e0498e088d1f37e40fb40cd819a0a741438c768b7b190474b45bb8a360e1a17ecb6d050e2e4a12ec5ef08c908de17e8f4a819b312c1448ce081670d0c25e85751ca63a5c059849f0c7203320b2c575023a0974120410b89c2137429840b381663a5c2ba8e53039e12f41a18337094205cc24b8585015e0594120810b04550596108823702c9042e1a1854b019b3a1c44140b3868612f42ba8e531d2e1a3c2658f81216e073c7c5859507ba1b340858311045e160c1a58327065202cc08e8241013e387c17e8e87112e16ec2de85b9115e1f843cf88a511820334045838d1f4213ec72e88cd17e902ce74b8329068612f472981cf1f161b340858e2701660bec11b81b0816714441088f950aea1c9c7ad80b30a4607d47a790bd11711a3e34782f505f2090439385dd042202cc7fe468f9e4a4184819826f002e0904156822b0a9619820c3cf2504dd059628883430e4e3d6c0598e9d03ea0ac433040cd836a022c5eb829d02ca1a7434780cb030e03325ebcbf317f116162c2811c97ab004c05781f5023923360b3829d050e061c63148b9917211c44664bc78b5a16a433046cd9ca615d425e83431eb2180c27c8f70858f10fc782425d815e08aa085cbc71e76394c2ba85831e8239341f983f91f2a379c0858d1104ba41c45eb425d845e160c1a584f5030d042e729822f069637947d08ee509f60b1c6208f5b1cba010c00e8e1f197637ac688807304120974366810b0ce92f1e79d8e530aea08bc2c1834b0aa239341f983f91f1a2f542778bc697ab394c7098d071eb63b9470f8bfb075634325e3c18720e20b1e1638bc71dca0da41b68b51001610fc5ea41878042061a7c6cf3b0aa239341fc8e971ca608bc2c1834b216e3e341d9907116a13e56810850f171a015c08e4f8d89da008c0c383b317f5061e104818704b93e2628881f49eb70904393804f0422144479f82dd03e93cee7a08e4d07e63d6c26e84fb09f2359c6bd8f3b09260e5c1d38d6e9eb7394c2ba84bd06863d6c3018f591ee3174c24f85d69eb73d046bd8e4d07e63d6c6b38ee506d20db4605800f075635bc7b7c49307313d6e7a08d7b1c9a0fcc1d983a7181635bc79d84931cfd3d662d185a10cc13d062ca84ca9e7f08447664f3b9d2e394c72683f90e323cec85b8c0a8e33180c38c4f3b9d0a35ec1d98d66861f184c1874ca5822a045c6524f3789ee14aa2f2c5e50bc6139a78ec5f31a153c6e01980689e27116402a83889dfb179c2324efb89f60dc277cc5170cc13b862ee852a9d8b3b142994edf8032329402582449d8b085c288852a9d83138c2954eaf8f2a21f412c88aa9d4f21e419088989d13138c5c64e7d89b63fb2735c38900a21af2033c04d00cd0dae01d836a9cc315241cb4e518a7e1572685c1331e9e38c46df8d0a9c83149c2908e7a9c6f194c2cb4e0d8a46147473d4dcd8a1e14ba5b0c4f709c214fc743852c8ebb08246f1466f8cde06e45b04589871a15a433285530c0e16243ae86e30e3612040c7c18f077520a607680eb1b2115e61258578904720a4411401f803e41ea697c5911b991fbe0bf8d2e8f0315443f741bb83761e0220ac5eb082937be01190849bc713bc841431d8be60c726dfc51b1f7536ae2a290968d4f12ec3534d2389ee408a394c4c30e5130d61e2906e9863163c6914c2b9aa2351c1d98bfe983b30d461883ad07620e8c6154c19983a30641d683b11829306660c83b31b5530766df8daf075e30726ecc011002a01a26c3c50b09f614ba698cd31086e10e4638486390c607544294c378a8a0e5a618cc31074a0ebc6ec4c3198620e8461b4cc9809a41ba417c765105e10e42158cb891d713dc2af48e589fe3e5a471c5130796425246cc04b1b0d091e123825511c920f612388e29077164c07040df839a0fd406f48338156037228ac51503e120a646c824704aa23aa411c829106520562358846898f19bc66484c685af205416b8822906b20d441d83e51079373627f873e9b9301146f14845904e20c412788449b7332146488431191936de1058b809b5313cc6bd4d878a2a07ca660ccc109e613d46b34d339a6610f42198dc29a6736c421a8dac9a63359c21d8c689a5f00dc2218ee09a57004471b4d238a1624ae27b852e91b324ac12588d890532124127882899df25ac3a380e520be2e3241cc83f107611b441c493587be24d2613cc271bca10b46f04c27885610dc6f748cf8b62233a3f7c4ed1d051ea61d183ad1abd0c5618a8878837f06f40df46eb8ce21bac77d43158fb20c5443641bf837e1fba210c10308411d7e32b8513104a309a373cdfd12b11b0e3af8ef885e70414228415d82ba12b2165cbb90182307a152c54507820e5a0c6c2a5031a0bca0efc04503bd02fe0868127059609940a280bf0dce193436186d68f431ea43d047f386320c6c3f94161864a05823c0c1bd03661e02468cc831afa0a1467547a98f520964468467382820062305c6730c1523ce84a821691db288c72548cf820a10923d4c8cf11e5178602285e08f4b00c403247a18f4a1e843d448cf84a2233a474c12b070d) (q (ReplayFast.packedGroup 6 0x7240e6819b049a12ec25984b910021e0c2f383ed0cc215bc40142b79c52072426585b5092a124c2e882b712be24844b0878710010d661ac83d1161d18a60188dea8bd712d425d824d1265046e01d811a88cb02041cd435987620eb44ee42a783960d62126c35307ba093431482a70b4a1684232903320ae118a232c353054e169431484b307ba17ac1e58918854f0d4c23284fd1092093415384b5127e113424d87c311bb04343fe446587ba18a442484b30af641bc82c8fed09ce0e4435e81ad08ca1982424c24d20651f16209893e8c533e34126c7c5017212dc1ee8e2909963c0c0cc862909260932314c3dd1e06132c3e282a7096e1fdc49e8915092a25141f686288f8b12dc1ee87c509263bac3de47c5854e0f7477587b8854f11dc15343cd82ae3c3476483cc8f870d4c51483b1075a26ec2dbcf83142914ee0ab83cd8c3a0c2a153c2a7079a25c425b84b5097225b41a9853b101616dc24e89728b6f12e41e684b5054e0d4c4b8853b101616dc18883211db224a22dbc62109720f3425a82a706a625c4088853b101610a42db85d90f8615cc5b1896f0aa628a40c08af48f8712cc7ac8979030225fa29dc4b9096a1f0c4948343021e056c21485b50c9a06440c5864700da1f1429d89728f8b12e425a84b712da12cc30888b9115e198447f85ff0582282a3e1c10f02b612e425a84b712da10a432684b30322062c32387c312e6184445c806d059e25e450585ff0cc11f0e2da853b864a14ea1e6c2a7079a0f7424b83530b6a19340c8818b0c8e12e42658495122e1fe44a78787864614ea246c50f1f650f3646e82a7879a12dc25a895120a20a9a1e8c3af13d50f3615381ad09660d4c1e88f5907ba0f3423285b720b11196328845712a90f360d681a709660f74330846507020f3420c8fec88cb119c24683d287a30a9c0d3865707a211923bac78707da212229dcf3d1d350fc627c85d0854f0d4c25b84b507ba0fc429d8657054e169423181971c522542153c65708520a9c1e584190af514ee1f8835309660f7435e83d90bd60e041a984290d3e14ec2a884b707ba40cc7758e2b12a51a7e28083688a770d4c29d8429161e10e42158a291d862cc229dc4fd0a750fc61a984b307ba0fc435e83d907220e042db84e70bd73d642d285a10352118a2dbc4f906a50fc61ee83f10b6e120c20c45b786a60f741f885a50af510661a984fd0a020e8e1d18b2507422c3a1f8c6571232118c1e5905686a716dc7be83dd1c52066c0cc819706a6403c1f884b320de17ac32b857b0832118a2f5cfed0cc21af42f589568c5319340c8864706463e1434f87750c52154471589408b6f3df41a98493097624b42db8a2d06a63df424a84bb126e3df41ee8e2903360d4c249900f07e212cc2f382b7090a0da471a87c28b6f3df41ee8e2903360d4c24984951dd6403c1f88a2d097612cc2db85e7056e12143308b6306d21f0e51683f106a61f147fb45b78f860fb42db47c589063d6c83245b792ca16dc4b143a387460eb458147c38f8a16dc3e1506f89c60e0482c4fd79fae2512807c4bb097224bc7be8353092612e449d8f7d07ba38a40cc8353092612541f88a2d06d2419435e85770ae6156c7fbcff7201e2c0a833c49312bd419621b842d09062c22815c00f20553df625d84b51efa24ca831c4190bd620927bec35307e212cc1ee8f7d1f1a10642bd905908ae0e047f684e707221af40d68660a0b315ec1e983d90722069c12e84e69efb12e425a8f7d1291415e0cf81a720ae12427bec35307ba246482c86570ca60f2c7be8462a0b30f7448c838106a60fc47f683dd1232416422e84b30352198282ec139130141661ee891907020d4c1f884630ca217ac4aa86bd12af0e44273495583420f34248491988c2117c0d3865707b10ade71485e7056d237625b84b9128d0d4e4aa903320a20f7426584b71dd63c0c126c49f12a612ec25b81910c8e24c448c89570ff61ef42b9832301161af41a988a5049a3b5c46e4955a0660f7478184af096e0f748198eeb12a638a40cd84bb096612e44a3893112aa179c2b9904f9c1a19824aac4b7127a11dc4aa4953a09e254a828c3dd1e59413e1f687bca06712dc25a8950a05b069c233502383421242786c1571e19403e1d18b0e9fef10c41d783a1087a278c50e8fef8fde2c8a49bc9370b6e24e27f6c6150c32139a7e4c5730d793eee05683d89f2b3f241bc4e7189e239c27c6c4b9096a25227b8c08507393d6e21d842d1cba28927a5c29d148937e64dd8a3f853a26fa29dc54109cd01d625d84b700ea14ec1c7471f8bd6404a2c3c4e10abd0fc627d83f089d32cc43f78a2887e3137451684bb096a13a427b8b0f07620e8c4ee8b031f6a2c2451f87230e3e37e42c383f09bf302e46fc80989e8305fc78544e989d228b279dc4431d853bbe22189f29ce310c479d4e139ce20d92274c43709d20ebc1d683a11c263bbc79dc3651ce23a72777c4dd09ee27ac5928fb516613a7625b84b90b361022709c02f09ee29626fcc17f0306285414d8ae8947f166c25b84b9147d37ae03e8018947f10b420445878b0e2a5a516ca3f145a12dc25c8deb162600b41d783ad074227bc59c8b270a823ed459a80ed0866102c33d86f706ca13d452f4deb947e28b47d08de7827226d2625c07700fa1af25fcc4b7097203b420540fb81f6) (ReplayFast.packedGroup 6 0xfec1fe8d351de614a469e82010462209a310c3b7077e362c284804508aa406c1bf461580de19fa275c3b3076203bc6c783ab1b1a387c1fd83fd1a6a160c05c8d3d0462290c36086cf04be07ec670415b8b260f041fd408d89c6137c295401d803a03bc1d983ab1b1a229469a853900de12a40c084a70762363c1528435156e15546c8808d0cc218c47308d93076e0efc275859b1b161424022874b08aa19e41bf408d80de1544328864309f23c7a00ec06f095206042538551003a19442fe8642803b0ecc07783ab1b1a2adc21a806f0762363c15284a70aaa36444528d350a7201c4254815b0cc215243188e61073a364c1df801309d6166c6c58a531c821424201874901723c6c3458ba9003a02322aacbc713e509861d980ef00de0ec46c78435156e0eac6c682611b22120c4f982a5178d0986580806f04c21b1a1a6c4891cc1098607783b30756363455b84350762363c288806f04c2155430a83b3069915561d9834d0a6109861d98261069b10b454a426187560ecc0778d8d1a7a15c4108851104c214ac1a686510a92139c2d18604869b10d455b8e2f0c4109860fc83b301de33846f186b10ea61b4435686bf156e10d41d88d8f16022ea469e80c1042235fc28885830b2609841a5834d1b0a06042aa84e71eb218862168d928aab0ecc0778ce109de0eac6c685370a9a155469a86211ffe0bb419a46c7880a03bc1d98ba90d8e084409f8d7e8d8f14441d983b101de363c21a8ab7075636343638ecd0c2b14bc2c986150a9215344578a0383ea3ad402787268c2b164c28885e509ce294c33086151cee0fcc25346c781de0ecc5d48a03152901be1d983b101de363c1d58d8d085211342218d931b2213ac2cd806f17521e1c6c584551a7a1b1c5808d208d8f14241d583b301de363436383b71c3e2dac69a4b018066012c10980688d8f0eac1d980ef1b1a1424022837f0e0e1c0c363867b1486102469a847d1149077603881f90426348467080450462009c0ee406f876603bc2218d91089a364c2cd84290762363c1d58d8d00de362c7db83bf0a1e34d481085bb0706004c6908453073211f4204872b156334f43638a4280df10a41d980ef088611346c98d910b3633841d980ef156201ba501c3b301de36442cd8ab10762363c1d58d8d1f8a33846c5806f80de082469e40ef9f722c040778b3f140631147428449087e10a46408c7f0b3601bc1048c6281df3a142258fa116b502ee1db847d072d01be22a8043004e0ec41d58de30d5a1acc33b872100de1a1c1be8379081a017428280ef027a02ec3534b3f96020ec41d58b3f16862c447dc8c7c96873ee463c4b3f9f7231ea588cfc5077e0db4006800f1f9a0e1a586cfa1175d2c1e1df838696033a1427d8b011f2e04e421f8bac95eb010c22a8af496033a1422484fb06da04e40054af59f2a102a573c5a51567120c2124a9589f213ec6c94a85850e0a6414e8c7494f729ec14282971b1129ee64f827f190111fe0f08244880f101c325847e94a7164c8274a43846241f23f1c7eb0fe61f8a516c345068629ea509c4831f25276e1328d7c93331304794498989c6137c298497f9e4a09d24bcc4df0ab525c627e855e92db069c23049659faa114207dc03301f5258e01f8989040628d24b0c28919b5257e26d84e30bb1063618d818c91ab089403f88d483fb07f40ff8b9492af36dc68a4955890a107a4a9cd331b71253e4a78c4118660eb461e494f929e0ebc1d98dec929f37941d88dde926f40fc1bd49298a820e7248cc5210a4e139a47fc0cd1b260a146544849885610dc61f452d89c21374296480389c2137429548018bd20ae23d0c4fb1d591e1e1df90aa886b1e845868345086a3ac47c78b010756276a21ac7a1152a0d141a38349150a1e1c426884b086a3d44401443590022b9c1a3834910960d144268a13086a200e1328ab2886b0d141a3834906863ebc7e58b0716220cc41978435094a214a400c349068a21341a1884f0caa0c4418b82ef10ba2acc7e586428f432a541a2834906861e8478b8787109e0c4c42647c3801e04623d0cae71486294c5888999068a0d1c7a88fdc8f0f00fc1188a848edf00cc08f46dd969a10e42178de08ceb01c433a46d585821e82331c5950ac1189e26084c3056d182603d909c8bd700dc7f944d389a632042188c7e89a710f42198d9a88e713fc7d6441980e207720a9c153020d077620c84cf099a077410d441983a20b0c35684d30d7e086a161c47303a1063616182650c12198c2dc818d0ede189a0c6c6d50dba06321e8cdbf016e16ea1d1c5e708bd0d662e685c509cd0d4e5a18b51050e2cfa15bc50f070507260e48353049b112434f41c9849a12ec25b893103920d4c27e84dd049a10646ee835883930f742f58497049a0d4c32684bb0322062c32384b90392138c15b87f507ba17ac24a84cb049a0d4c2da864d097606440c586470746104c49689390f0e244a1d1c3dd0bd61254265824d06a616d432684bb0322062c32384b9124225843c3906683930f742f58497092a132c12683530c9a12ec0c8818b0c8e12e40e483a312422004249896112be16d43c343a3849a418a0e4c5eb092a3fb4273849307ba12e4323818b032212ec3268353049a17ac15b8e290336132c2da84b30ba2120c0e483a30a7a19842f3895f12421e1c4b041c98bd6))) (q (q (ReplayFast.packedGroup 6 0xeac619471b834e0f6a371c0ab08fd063e38d86e307c20e340c78efe8e971d2c21b842b1b8534061fd84030b1b02b41ed44c7886e358a1f2c671049e16320dcc1b907ca15a42634c2f8752373a424c849185e10b46194cfb83fe07ec5c94ce18bd218120d2c1a50cc133260a6830698ff12e425b84108833009c20c4c7b9c8a0d9263cc6510c09077e28481de98ef19443214a858302114253dca8514f530f615881f497e7071c7b94bbf850a2e9a59fc1991dcd1c2605b870882a70b742f482b9032e0d82012cbbf02a60d2461e8ae7167e198401288bf21552cfe28b8b3f212a0f4670388be804b2b9c1e8854b0049146e5f98d04881f1e4c1298878804b2b9c1e8840f06922efc01243d18ef20f44393402587a2146c703813317ee08ac7a38305004931068528d00987f3704687828b1ba1103e19988bf081d30f6035853302a642ac45f8ecf175a058a608cc9d19f60a746e94bfd97fa0a6453d4bfd97fa314c1418c4497fb0a0414d8ce897af18d4330415d82ba12c25d6c1cb06c1054e0a9806a97530efc8084b8d978e10925b5c2e921592cfe28b85f31f65218e3638c1c8ecb02b41fb80e282a7054c299850f21562b9c29883f71c11054e59f8dcd09f613e427b84df09ba054c85583f50f0e2d4406b80db009a30d46df8bbf16d60d840348dd904e200cc1a1866106be18e45c683370c3e121424d88630eca2232431c86307520e9c5eb884917fa07ec40d486390c60ecc61c8be505123042431c6dd1a5a218c40d4b8d864e397c2564b6b967e050a5adc54b04512d4628b85e71f652d360268f62968718bc2ad4b3f82a60fdc8554153809a054c0a1834303961d5483f857d20be42aa0a9c04d15ce165c28790ab1f6602b40a94ae78ae633220a9c6b10a821d542be80e30d9a19f40cd85ad133103360668152956301343aa4aad8a7a14fc33046cf8d9e0d7a469c4f511a52a562b886b8903f17cc40f4a539d56139c2a18726948714f42a18ef6921722fc5ee890a93e713747f04923846e1982485ce1f0481105e20b812d825a19f247fc5a508490e56058839491af170c2e484e691a700bc5564829839a038a413c2c111a520064008c93086e327a400c4390876372a3efc8bf1c3d1f46192890a8f33105c22847538bce17cc174474b9b5a10b46d846ff887210dc65d424b845208942a5830a848f091c46b824b12451b8625884ad09061142368c44d21b11b3e0cc82448d8f02b4053839a8d8b41dc04d4395872a1af2360c79909961e4235cc0ab04891ac6056857307ee1af233ec5e708c516261f085888913205c02d8792863717cc3e841dd9a860a14638415391fe341a0a7c483119d03be18d82651ea61b8477a406f8fbe1e4a02cc44115cd00960d880db00d5007607783b3075636341d88d8f004a348400e806f0a2231dc69e81dd00b2004c04381f30ae21c9a02cc3b301de007463b80251a420eac6c683b11b1e07740378435156e02240a7804b00a6016406e84c90396056c0a982611d0e35fc400882a84c31524244839c82a7042c29983f70735053e1d980ef003a31dc0128d21075636341d88d8f03ba01bc2888435156e02240f981f509d6120c2458261029e389c0a981b10032036c01e414f829e31da310c3bf0b75016607783b3004a348400e8c7700b20776108814f99c20a446bf405980b203bc1d980251a420eac6c683b11b1e0074037851118ee10d455b81f109d61224245814f07820e440ee84030cc218542988a95053a338230ac5230bc913ae4528ed70731016607783b3004a348402b805300960eac6c683b11b1e00740378511086a01641308399073a13742a4810b0e522002130c3b301de0eac6c683b11b1e00740128d2100de144421a8ab70912053c1e08661056222bc6bf8531152a0a4c67041dd8a2210d455b84c90cc206c415a81391c46084c5d4414f891612242888e1f17ba0ff439384c90d1e198415a81b080df31dc04481a1034e013c04083c30aaa40842418d8b1b22041c00c806f07fa124c24b846108aa10bc402808b0f8d01be069803c804b03bc1d9801d18ee00941d88d8f075636340378081078615541cd8e1f0906138469a8829171a01c46c580450cfa1b14310406f876603bc0e9814f00de34d41d58d8d0a9a021c70a822880df01c41d983b101de363c1d58d8d029e0f041db806f1b160114284801d18ee009421a8ab71a7a290c36286ff0cfa0dfc074882908a6120c5e38426829f0ecc1d880ef1b1e01bc6c5826107fe0eac6c68e1f1a6a01c4022801d18ee009421a8ab7011234f40a78a430462077436286c10a6619f435c882903d6120c10082a51cc23a1c6bf426181de0ecc1d58d8d1c3e34d40388045003a31dc01283b11b1e10d455b85931a7a290c11886c50d8219f435c882903d6120c0fc8201072e39846bf8e87021501be07783b30762363c21a8ab7075636341df9021002601541cc848b03621324275401d876603bc1d88d8f07563634130801d0c2a01bc6c583bf20421a2e00983988aab02041e1839880df03bc1d9801d1a420ecc07783b11b1e10d455b83ab1b1a01bc30a82a50aaa364422a88a51a6a395455887068c43290c69e461580de125c036401d81de0ecc690806f0762363c21a8ab70756363400e847d090612246c8815b0c2a38bc7438d931afe166c21686211c3e) (ReplayFast.packedGroup 6 0x3db437986771caa29ac32cc04b0a690aee0ce8a41053a284415d8fb915d50aee0ce899f043e046c6f786f30cee0aec1088a6b1caa189c57642bb833a290410f842d04c62abc08d82bb05523b0c46942bb9c66046a0cec21f05320aec5238431053627dc1318a3902361c6437986770cb228cc108851105523afc0ce471989e2098c51c8def131a00cc813817f138200a41b246598532087c261819d215639545254535842214d20cec299131a087c15d8a4704c628e408d819d1bde1bcc33b8659146608441548bce8cb339543138a4a85770a6414d8fb913ed087e0d58a57166e0a6457941ab880a26cc3e78e44823706ac10f8ae502362b2414c8a3c823706ac10f8ae504c62aac51e829d141a03e40c082bb159e112c08d42bb83560aec57086590766275232cc1ab147a098c555821f15ca0a747248a0c857706ac10f8ae5147a0a74506818105750ae600b822a84ef0bd419b421f835612fc260826315563a0456e8277141a10bc07684c305721124567802d1e2e28f44ce90ab15aa11547b686f30d7e19dc3908e55081a299c26b84d50a22084c1be8f09000a08bc10f8dd916f1087e17682f5043e2a0a15cc1ab04c62aac13b84f90b4e176431f8f1684ef12f4260827684c706ac1318283050209fc5308a3d0c0612f426089f7089a247a131c2630572411415c8285035628f415c82850212098c3b4863f0c0613e42e98a010272263215cc26303560ae432c8a0d0ed227dc31f87190c0613e421484490ba6285c4e78a01842a26224e7c9871402211e10488d28cb312ac32c8a6103021f3c52b842d139e270486c844b148e13c4014871d0716211c525471d801a1c724e7c1810576296c25f84c321b2112c52383a71cfe293a32cc18109561f3c13182871c824364214844b162a13d40178659139e392c00a838b163e211e7098f9c8cb312ac2258b15030212f425f84ad0c820ecc59d42bb897a12fc81242b985723a6c52042b9942206ac56484bd09821134301891e83570b440d58f1b0cb229841478a4103020ae415d813f131919660d58f1b05720a4c1458afb030204fc4db82bb8066409a15cceff1e1a2b120d5c13b097a13040d589f704ef11346e441ab8982130c15f8659035609dc15d8ed50572169c1458b65144e26cc260863f1e2e2bb4579844d08aa211c0364b6585160afc32c81ab04ee0aec15c821316ca18fc09f899e96cb169c513cdcf0852113422488d3142d09de513827716ca34f478f813f130d3c7e513827716ca34f415f899c96cb27f41488a32944f0afc0d5865903a60aec5b28f171e3626cc31f8f1f052209e45138a0709f2169c2ec82710852112400a8a17071613d40178a1b18f6395278fcb65027627da78dcf1b14c20a544fb4f1b85220a4c5174b65857e19640d581d3057609dc30282bf0cb206ac0e982bb057e06745b24dfb8852112c4698b1484ef0afc6fd84ab206a28e413b8a409e2f3c5c78d8a0d0516284278dc291052e2b2278bca3d13ee0a34520438b8982130c1c54f0d852628e277fc27d04f2298277cc20321c90e2e287838a9deb0b448674ecf8066046274dce9b15f609fc5624ec98a2214ba761ca6b03fe267a4c8c991135e395622a8e549d5b12f4260894c9d370a1c14c8aae9c8b12fc26087691d02388c5134b738b36167452b8b731471267609c813b133927c656084551571273e4f88287139d390659b82871581388e59b829d14ad1da63b48a2f13ee0a1c5034769a09a2b141428a608e27139426f855e890300347d843b5828e0e341da87130e2a1ccc1dd864b0901018e007806285e31da417881f2903f207c6df8f4e886703b4219840c9c2b13e430190469bdb0a746394deb8bce18126f0cd3f1aea0a1c66b4ddb9aa633341438d389ba72db47ab8b929ba331c463182871885373e27c85d89b93412c5e54dc380aa41aa348c08b0d213706043854d0451211e7b384a3108d36e667e828919bd36de05a80188c170fa43054dad9ec203721b9c63f0b4a0dcc74843cb8a8213fc287836d001a003c1c38389073a0f2c38f8fed0cc1193e27c84470b4a180c2eb43b98c0e0df41bc85050772193c39a8efe9b231844321481d80f220720c7c569031d363e2218eb88d771aec0ef4d8d8a2213e47178f591b17152c2734d858a22084c29745138a263be2382c509008a08c41bf870503d535fe2d68485084d2ff6717854b06b125864b08cca8f3f1e7c81041a583460692350c4df0d410f962b583e493270c445fe41fd83f607f2460c02f118121662f1885892ab16b44aa49639326258a510c07b046d0e562bb8394839307245104b0583922c124d5c1c913552af60e48abc94a3072452849e583922792596c1c916592c860e48b20965707245954b2f83922cba05fc319017d1a8627186a090b3138c42c47f386261fca336c2c50cd908164ab8cbd199a08145b646ed815a1af21a7c6ed069d2bc60e48af09afb07fc5cb4d63861e0cba5b7cce519e609ec627464596de0c1a316c62d085610bc642462d991a10e46d6462b8c5a19143154d3d8a22084c75f4d3586160c1c2a590369a5b15a41aa4d21815a3e624a2c17f00fa3c2a486c5911eb103be49e890d128a24ec07788f69a2b185c30d86cc9a0b14246e44671980a357c1d98d6c86ab19c41aa4c3989ee156a4abc1fd12ad30ce8458c391bb6)) (q (ReplayFast.packedGroup 6 0x158a50bd09f0309284670f8c1c941b2834612422580f634d41124a0d818e03045dd45198a3230f2504c8af09cd281e0e9803f0362382c3474179802a3b7a0b8c17902e206c2500c9c5189d1f6e27e87da93fb369414e8c8293ef179425e49f19c7642724f4c1cb01c5278614a8cfc93b713dc2c3852a93b313040fb496181f200620eec1dd12c1098e2908359068a32b430d8263061915a62b486ea93ab0a4414a8cda939f066c0d680e2938b0a4414a8d0e83bb0a740ee49c185ee05624dbc4ef09e632ea4d9c56508c126be2f3882486fb0d641be49a799e635340fd8d289347189c1384305860a08aa4cfc61102b126761a28d150771265e14b829918e126464c8829104f231f24c8cc8b050a360222ec45d1e6126366018d61074a357a3d4cdd50f5235b41d08d64930f0fdc7154607838a181a4bfca7b1b7231224bec2c113b525ee1c8861920460f6a110c22102aa3c6439349238b2a247e27b8dcc922f115c2428487077203c461a490d80a6013c0d8476f89e23b722c2c44d1f4d06be1a48347035e00fa17dc343039642b405585851de642b4747857506860bec041876f0456180408542af86860ac4157876f11f7020c0d845d189ee3a6472841538686054c33386271b15168e2d1813f0272311a2d1cb7102762d4a2d0c5d111f616842d18593077123ee76085d081e303c46e148f981e23632289c0f10a250f2e07883ca91b703c448648d581e22ff20c3c0f1030d22be0788aac908303c45c6481581e22f5a3b7c0f112451da607888d48eb303c44bf442181e210823a7c0f120c11d360788ee08b0b03c42c2474981e22f2238cc0f1178d1c5e0788f588d1f03c4347468b81e22d82333c0f1115d048607881208cc303c483445dd81e2177232ec0f11a45189e0788f248c0f03c47af45c181e2399a081c0f1020516e60788f388a0f03c4793450581e237c2261c0f10eb113060788eba897f03c474344bd81e23a2a259c0f11c5d11b60788e34886703c4731440d81e2386a1dcc0f10cc106c607881b08717210423a881486fb1794302416981e205a471042bb81e2370c1c3426381e2151c5fe404b8096084c783421f89c6137c29741af91f6075446f41ab88da236c0ea88f8833b14243a4411b88de245a08cc4e30bad03c608c811b01e2263409c89f681e3046c0788627043e286c14e8b1e823703c40ce81810e3a046c1c58a4a82370464078819d03021c7415d80f1033a436422581810e3a087c08d826307162ae458f8aff1c9214d46f789e114e21bec0ff86b51c7103c608c81ab043e067408d8263086603c45608e45135e060486c871d089639240108429161627a47b686fb0a6a1ad453a81ff1c7103c608c8433035e115410f819d098212fc72a80f103021da4206837d0086410c1bc437d843e26dc14e898681e306bc72a81ab023210cc078819d0236098c1be90d90e3a112c55b853514dd0df60d78e550356046421980f108aa087c3b4837d0771103608d84bf0986103414e89fd143e1a2c29a440d843e12fc261865d0d162ca21dcc21f162a0a7450b437d89f6046c26087f906da0434006853513f903c622a821f09820d8c21580f108a224ea078c42b005e3db437987211caa11540ce811b04c6060438e865d0b3610340748e4b01e2265c29a899081e31154215802f1eda1bcc390859b081a001c07884090dee1cc43a78e5509ea046c131813d097a14d44be8b5706fa141c28284b3077112f61be85070a0a12cc4bd89c5097a0ee623d85c10c0e199c3a683b91e8512f60ce84bd098216e423c89730c820ecc53c465d843e046c1318ac50a6a29fa0d7c4330232067433b86f3035e436438b8429139506be2198119043e1da40d78a2f027226da0d7c7030cf611540ce811b0cba06bc14e84f30b3610b44c3840d01d21c644fe82a9042209b48208eb48e33008438386b50cb11c5e38386b5043e067408d82630302436438e844b162a268c55b84f3004214d4537865983fe0742219c1ab043e06745308b7314ae11542168433148e1964381867b081a03b44fb844b21b1196608c898d008606ac52b845504c628e40ce811b0cba06bc72a837d1466140c15482110a6a07c400a87170e4d10ce08c898d0356295c22a82631472087c5308b73033a046c6f786f30cee1c8472a8433146627dc255c53503021c7215dc38b134d046625582bb043e046c26181190ed2391451789f7085a42ac32c8a1b13fa01142848fa1142e00bc8638f6c823306ac10f819d04c6060401990d90232409c214844b01d22b1451c8ac1156e166c2798a08895706ac0ce82630982130c25581810066409c38e838513e112ae15d821f0986391422a90ab14350aee0d5821f0986042471190ab1f42114415d8455163e0a7452542bb843e06ac711842f098224ea10fc19d0c7e046c30184f90ba628040ce811b0c7e3854131821f0272265a10fc19d0c7e12ac08d82631c2a281a0cec11b033a180c756419d84c6087c0ce8a61158a2bec14b8a2f01f21c643b789b705761f3c7dc8b148f9f10ac4694719833a298457d8297145e098c562821f0236130c214844b162a00bc6fd82bb136e42ac58f8f6d0de619dc72a865914fd0aee0ce8a6104122a9a0cec19d04c62abc520829d142203e410f811b098610b415d80332156409c576811f02fe112c4ec8aeb004e) (ReplayFast.packedGroup 6 0x341216acb3b097d0b2641682d5059223c2213c451084e126461c4b6b838a16e21c5c823071611d41234b4f89ee161c2974b4b8d1623aa58ac851210e205a576c57b07b12b9e7558244958f13f455c458789b6161a4bcc4e512f12ac62288493084d2aae6b38d6f0752302a54fcd4b17fe0ea46a34a7980823be21b9c44106e51a8627286a087f316bc1fc497b8aee25ea110c0af044129ae241843f09ba0e7400b84df084913060e984c0948715044b2457984aa15e2345c53d0d15206e6328ccd053a354a129c87d1036094c3ca498d962a26346b583a9180d0b6614b829919210b5e16c82d6945f34746b48e551aed2826049806a938b27147c344c38b4e130a4d3c1b31555261e4c38c091dda301a4c3c9871ac20ecc6b9498787620ebc6b24983976a0824679497d896212b4243845092b70c6c4a649579b1e1242492c2d3124923f65c5894291c31c6423148d9820206c2438ca9f07662722432c01702aa40ba42ccbb107662eda3f9cc6b07562f6a2e7c5cf1d951f463f987d09077159423147658eca2d2c1d38b4e8ecb0ecc1d48bcc8ebf23840ea88fc8d63040c42040939792024c29488168d3b29ac1dc41c38386224a349ce0d097d181e24e88ba838721e475381c283bb04240ee43218642256c44445ed8bce204a0a0c14104d916c60fe8ccd16e2080c65f456f999e35f468b44c38b4a041a219c5750a2907f64ab81fd0412081c5c243f985f209ba178c085073109a604780910031024e0498bc883830be43a7409381260d1c0fc85e9175a148c28e82f1098607041fc86530aea163c2c9883b16e61d1c4c18ecb03060cbc134830e87f3024c2f4834705e2130c28e852313ed07062f48347098614742918bad17ee07044fb8e0d1d962dcc2ba88d916fa1ba41fbc32f062f12942518bd685e3024c18b898705e20fe41fb85bb05990fde178809307f23b4c28e852303f217b440942f183f2024c18b851d1c9a10cc07082f101260c5c2cb856f086625ac36689870bd20af42d8875f07ed10ce04983170b2e2b9c1fbcf81059a024a18bc5230bd20d1c51741c18bd20d1c457858f0b2a14742918bf70d9a2f1c313901d03823bcc0f9875519c50bee19c860706610b367a7881281270b3404981f916d5024e1668093110e11e434942cd812607e4166887905f63e044098bd707ee14744d784130b26179c4ce83f707ba222c42888910ada21b2166cf81012607e4291851d17ae204c2f38879068642b40e58603059a209442c8e59103237842b88a090b2d024e5e48f8101260d2c0fc8bd71026179c1718f7a81273e041f3831707f20fdc04982d517ae204c19085e70d6210cc302851d0b260cdc4d78ac7030e111c46843179f0207e418b86b101260b541a58bd708660c841988d271a8a07ec67543179d6a3bcc2ba8e4d148638245e38aec81272f247c080930d3a164c18b469d83f20d2c0e282cd10320b5434e82e3134d1ac60fc834b05c51a7669e8a78859b1d9468c8ab11a41024e7c083e71f0207e41a582d505c62f5c21983311a8a2b1c2b8818701260f74166886512fa21c2166c2cd1131024e6a285711b42024c2cb88190d62158a219c8130bce181421984f90b8a1a725ebc88d08ea224a5e7c31f0fb11f8638b8fa8862f204c2f38899133a0c5c436432186420c7c3f04bc99f020f9a46dc65111b520c66b1833885b30b6416a8886898300fc2604309a0ea36fc7bb838282a30c340a889a3061120b641882c510592a162568a85094d2f1e2f2899c97330d140d84b8d8ec22e625b9c8d70c85207e206810308a117b62f9881f0866342a097c34709ce17b4313812e96cb408474682ba96c330841d58dc496af36442584b53929a41b42dd831a967b116c2284b3b9afe114259bc50d0be92ca65ea8226963f319c14e8d5c94f31d1c0e9803f038a33fc56245598aae156473d8a78826b179c09a4b15931a0ebc1d08c0496173de48494aff89de36a2500c13b027e2d624e2ca01138a0a4c65a4a618a3e163c2ca84f709ce39942a086bc94af298452b4afb834e389c1224af38a46147430084bd133a0cc2576c22b02ca14445ea477b8ef60472413c2d3104d2bae22b83b895cb22bc4754ae189ee157256ec17d14e11e0627884f50f02344256ac4f90c661d32567c4f90e2e174a564c803206d19ae03e83da819b19ac06690ed02cd2b16288868e95831c5c38c8450957322bc2af4ab789ee3cdc73e86370e99207601b881c955f1ae4556c6570c0903ee07d89b90205186e30b861b12310976287825c91b7153c38f455d915e157230ec61d214d176627e88db0bb11d2627e8fe281371d2404d495d8e2e257251ec01314792aae0868160954f066c0d680dc950724340f7415994f61d240ac4a7f8c720ee253dc0d901a206c253cc5ed077129d602781f482f3004c0bc428999ee33741448c46855f0d5c1574a719a56392a537c4c103e905e6006817894d726648094a6789ca08aa530cea502762cf252dc1030845295e7528b448fe31fc465745f197c62fa41d38be4870f144c1c345ed8be217b42734a4f8a920ee2525c0610135291e2ff83b89483150c2734a3d802e04d251cc0c701920d4a08dc11b123523be31b83b888bb0b04477405580aa1172519c0e5035a33ba517c8af0ac51ac62a086b0944f32b41864a1f9cf2158a50dc8af102a))))) (q (q (q (ReplayFast.packedGroup 6 0x17320fec2050b6207f45b449938bba139a4bfcc790ccd25962888a02923b10dc21c8c9091b3151c2a584b2908b0a646d0483d921a3c1a2e6c5fd097a1c5c6e742d187ce205c5eb8813082e179c16885cd012612243028b710b8a11042268e3116ba09c45df45cd8bce18142e684411b9a0e8a416c27d199520a64fe8cea90370a4c667480f81fa09ca0e1c3dd03851fc67018d448d77115435d478985560bdc0d84155802e05540d84755853209fc6c946238c46341a2dcc5b91b95188e2168d028b7310dc2168dc68af3264c4bf417b887210ac64d414382f605cc0d8404b80d6012c1a483430126050c0258347068615e44158a928af33e44025c04b0eaa01ac06a880f0a09091e0498a95028505e626d8eda82db308462140fd81fa236206dc0930ac101a6673811d0f09012e0348343048e012c0358bf71bb2036c2dc85791d9d047e206811e80d305b4123803302f201a2123cfa1048d0b3635c8b1482f328240bc424782da28241668dd90a66087c1238343108a180c446882f084a12142b884be848f1e2469e804b141201ac10f80d302da091c27c87f0848f1e241718a0900d6188c10f85331bb205b43028aaf048d1e26035804b141214cc16680db01a605b42f48347043e1e2430284f91b9e14bc31885dc8f130d1c10f80251e9e296c301882f1059188e5eb82cd941205b458a82cd00d634f454a816c859b01ac02582cd1bb2188c069816d004a28245d68f4f043e2ac42e6881a859b01ac3c490ad02da28240a182cd1a7a012c50488bf07f5206e6c287f195ce050a166c16d004a0b323c4c62300d6012c069816d004a28245fb83fb106e180c4b2857107b51b9e5f483588c471b9c0258a0900d6034c0b683e707ea394c24f85610c451b9e174816d004a18667a78ea88be317c43f883ab076632821b7c4fd115e2d0a0b6cbf702d9055615e815516f10b26527839682db0b246ec806b06de05b47678181054d05b61b782c91bb23b3c025806b01b600cc0348ef5152605b4282436f85923764767804b00d6036c019806906de0d0c282857982d60d7a1b7c2c91bb23b3c035803300d2012417582e30bd205b43c442c99f4220a4373806b059242b430c42c990520b24373836f00d6012c171834310360fd42bc83ea90372824025836f0dce0b2441482e3068617fc1fd83eb07822dca213cfd509ca2aca164c829084e01ac698883d215a0b2440d483d9a6220a4373842706de01ac0258a0905c60d0c41e83f507d609845ee84be907b0fec1f5826107820ee42f38bca90530dbc373804b141220dc48e83eb04c20f0433346e794122d3a213c4270dce282427c8b7f06de0fac1308bc909651b9e5048837084e25941f544279bb20dbc50484f7106e30c429785e5184a138c213825d0352205473e436f8dce3cd4035804b0dce0dbc7d285d50cfe0fd424a839907d50dbe025836f00d620f441482e886df1b9c025806b0cfe0fd4808836e8dcf1b9c75e8a09009601ac3738bdb07ce0fd424f89f3123b0e6c1f548639b76169c41ac10101fa2e6413746e78dce0ba441e46e780961b9c7b18dd9169a01ac06d83470a0a108c41e82eb20da3a5c250849313811b9e3738834907b275440d483588a2396421146e7809601ac373882987d6247459d46e794860dba338ca4f073914b614b852c86df0dbc555829d107918664158c2a8a5b0a1469d43eb8c3219c208dcccf11a63552025cfa1180a28240258343023601ac41a90ad071715142a484bf0a59046e035804b13d2029c5b586e68097012c0128a09028601ac055857d105214cc77e811a80973bd40258d4d153628245a5898680973e841c58a09187a316c4c3804b215a218a025cc5b130e2824602838b189e30f467384cb07d637fc10082071e8a31040258cc498b728247368c04989f39b460c4935999a31941428d388dcf4044602438b941201ac4e7907f0afa1b9c7d0838a8dcf132c0e5905f07bf37f449a86e6871701ac2be907f1bb22fdc6028a0905d60b8c77585e907be1e24301883712ca30f47a78f451f7630c41c58986987b00946e684f7130d0f7e70f8bdd20223bdc1ef8986984b172c65b4a4f8a8a293a5b5c0ad13d1208e5ee88228f130d1c5b54775890635e21f5c77507d60fa43c449d593aa310c1498c7098430a6c66d41798ae205e40a14c0b85060a646724b6ba0062dac15e4bfd97fa335a602cc051dd601aa602cfa11809301e3338a6e955f34f41718aae980b2634012806b0afa301477e8a0902363a5458a411ba052046c12a90c896d700cc5b59026963f2c7c6674c059f42282429688eb18390bce07c82f297fb31b414e8d7497d3152c2a38a4697cb199c1714bdb8c761d225e6c3470bd222ba211c1dd1ba1091e2f38ab1084620bc1234bc990e210d25dacefd10252cee8368f4f18b63dbc461491d877e3f3484a48638ae2050c4318ef68c4715c40a182d70c461c9a431cf45142120f65f68cd10752335241ac86313d114ee485853a8c3318647958c08904739dc1dc4619874e2cea2bccbdd07360e6430c8a4687a30f447a243df904620d448e857907be20f25c2cbdd16e709841dc4b3b8756300a13acfe504e92116856806a906f138426e852e848f091c422482d928220dc12a89148b6722d423588aa8a77229429d8fce81d7194c2d9857a80e3167407580710a72) (q (ReplayFast.packedGroup 6 0x6c25b7ce9707cd2d962b884228cdb225c430866d10f12d8641780cc94430c848548c109157194c5108ef690cb21941cc458ba152162a3ebc3210faa3acc18c831f10d51f563ea87d6831b2264430818d10d917d604985f490fb15c43d448538eca04e42f845f58ae221f445586b9049e214a2d4ca4f0d8d145e22b85170b5217d25abcb5709512ace1ef86e48fbf1f7c5c4458b8fb22254428858b10f115a644587d9112a15a443c49159b9e18c425945138a260e2228dc51b0eb624523b2c76515652d5653f8719166d1f7604983fa8fab1f543ee4b49a1822252408c8111155089681b822509ca20d20d2c63103491e063c08e8294cf22543ec887910a20c84854858a8233136c08c408381060bfc533880e8ebf03f43af4ac98fb20c7c43c4991862a3a4419048d597a62dec1438baa90eb22fc564475f91aa21d436f456b93222dba0d5c1ab0ebd146e2b589588917146c26c42f189160bc248dcb6116a90b5630182d48dd7024c37580e086df19441b748df8686427c72b8a828dd72f4406e456b8ffa237c48d856b0dd5123e24783988ec32e343b08b7503f62e1a559cbc517820eac5a44a6184fe318a23fc57108fe19a251ec1e1117d27863ce8f4d1191268e4218fa68a5b319c2968cce8dbf1b7c4d1499f9f222d2a434c8af10d1260e7738a750481255e30e82ad1cbd095612a89829253067c7484901898207da46dcab3192515662918bc683470d1c2ac4169834605a2414c0930abd151e1948ffa8477151c11d48278a1e2d92410cfed12ad056606c81588f3f1e7c7cf47ab8cae236a2d0c09314c1070627c85a082d306540b441178ca6070208ac117022a00623cac827120209443d542d981161e5215cc2b907710a8e2b882410cd10a6e14d8a3d12510406138826f02023aca11dc23b05450a6e4cf882112510a0e1418cca851f3aac393428d85362dcc14689e118910a36147828d18a50a6e41482d919ee0a6c6234845908a30fc147829319f1211661f884519e52dce148828b0526327a506ca0d16ed2a562218a9484db03f413646bd993204e45dd465f835a197c35e41518a7e0d1470e815116d70d1c15688ae8a2b381c3848514920b16ec70b89049213085402543ef80220fba013c0271fa5239e15682f907711b7e1a2826c898f239c36f825112110f5621684c6816302c431483d496d312747df420f841e012a5a6c04d0f491db63b68fc092ef0844764430986360c223b6ced70ed91916322830d0c2e09c23b6c76d0b76136c4bb4b4799b6347c0ff8ba4961732c41d48bea91f7097477e8f36818f031c47d47df840607ec5bd474d8c5e1d323e0cd591aea0a6466b423d8fbe3f3a0a0cfd9030e08f40a047bf8f820fb41f487be95d71db46df4a958e322baa4bac5a50b4e17144ba47e5917e1ae41ff4185a13e1f940c24281850214b466549119c9603de47680f501ee29ea482c3331c623f023ffc43911a51fb648283190fd91db676b85bb0eda3a2411f47eb97da234c60147e5822a045c58547e385560ab45a381a503610c9619287e50ffd0c96192831912211f463f187eb0fa114566df81ef0a2a013c1ed40b1816236da3aac3d9016224a2311c57b07fd0f0e82a83c28b732a5431187550b712a5621b8a95168609fc6178bf09687365c1d48c128ec741e427887629487290c6284a63801e298a575cf3b090a2bac5a14a95886e2a545fd45af9ea238042d78f5c968f06c4181880e968b00547fe4b438e323ae23d3c05b0f4d2cee32886570d392ace5f083a9192d2abe20f887505ad20264048aab84de21d40c34809861a05440d0887511a920164028808952b0ea4686468b8d1630e2521cc0b18ad267e2a08f70906b20d413848698a26139a3acc1f10982184c0e9803f03e207bc54184c1002600544cf42d385820b4c434430581060c1215cc54b06020ae43ac44919fda1242506ca0d052a09f463a4a0d993e09ec6c44a099cf6190a15dc0f103620aec0588018818f283406380c9168d23ee6008d5901862e5a1c2c07f11f50ade1c1838509c23e8a05ac2b70712004c05a89290d79280e2b8859688bb0b3c22e43c3878606c2500c99d0e9d23865278bc28cd710c46a7407780ee19aa415c2d3112d14ee043853a904302040d8481b8c863644730471f85060a6c639452f842e01a2275c39909b10fc612e84e70e3e238216bc719083d0b4638b83f084ab081c1068b7a825f39ac15b406984aa2d3c034809305a2095427b851d186216547298e29091206640cd881b0e4e1e145ca882b179a04ba034c2d10126095427b85951d9a394c71482d7091206640348b9484ab095427d84eb0a5e14440fe881689d70b44049825509f6394c2448ee51d0a0db40078ef51ca62e545db8b450f0a0eac5d9849309d509561688e531dea0b44500882114060fd41ee8e53102e21e444a888b037a0954696482185a2394c4104a0385a2394c775882199ce12244104a0185a2280c1f980931ca6122477a8bb1176e0ecc1d38b451766280404c4a0385a2024c7298597091215c4410cef517291dfe3bf88209403125c73f451b8a360a4c619400b9682002c5d049fd94023a8a4f4c093216d275622d8a5a900b11c440249c182fe026246ac0fd04e10ff604983fc9037150c291851d0c2a081430247f187b239922d8ce030fe2206c6ae420591aa) (ReplayFast.packedGroup 6 0x1e402580d3042a024c1ef80b1108a024c1ef808f0bd62712058c2270bfa01e4069804b0426085404980cf011e012c0308f0f07be03544318c0f0bd615aa03cc04b044e149c069805f00c202b4071808901aa03ac2fe8079002e03ec41d848d15da17146e44079844e03ac07180d500961484069805f00c2176c31480b100f2312c1ca865f0f3e194c45c8359201503ae0258215044e038c07585db155a312a075c04b015a017c07180d5002e022407d822700c2149c0758fbb025a1232075c6570ce603aa071c0ad0096089c10a907f0afa273c07181c505f60d14556804b044e0bec0698fbb091a105c1c8841b02590e4637680ad01c6071448c839109510d1629385fd068a1bb438b8a4f12310d164ba857a85f7012c10a82270a4e176c1ca89cf0a420bec025821501a6089c29080ad01c6176c1ca81c5068a0d6425843458096176c05680e3038a3dd4815833905190bee4fb88d71559089e1f380d3809608547298eeb01ae3e840698093100623ac1fa8ff509b215941cb40d38b023bac049804b0a4e405410a83f5215614842d48e1f1f42034c06b83dd1ca6084c11384e515ce024c293901505f6128424f8a6685f7024c2d9885110f2093c1f542278a4e148410a85e50c0a0bec1a48345044d0bee17d82048b5326bc2f38efd0c0a06a42d288d909cd16060258eeb1f42035c10a82132132160472990990b52162e2c588788b53394c8668a9e8b17024c5a445819ca6024c73686490ad3394c8668c2a8acb124c441451b80d601a2283c4f713ee3cda210c50f160d0cae021908e80b3040c02c430987720ab40c342df8a52230a15cc093013238a40cc8ee704971b644c641f1905e22320c2c2b103e1057e04c86f1080505360da808b02bd03be0548dac807300e436240df9b7e0c2201ec14d007a024c2938601157100f601e809301be03843a3896b1dd600dc0778a71038a1984047905f12c20f7c52140ef95ba038206fc03d029a149c72e86010a42084416f8f7501260ae4504830f213e308c06f81c5212619840c286eb1066417c05385a9092e3fe477e8aaf01de1da4125823b0a0e3802077c2bf0b5e0c1c2dc80ee81bf0f74049902b01be0fec45f8a6681bf0c8406f8b8512350c3e0bf8910857300f40c0803d029a08942938e5d0c023dd4815806d06720cbc24c86130ce20bec25f422582fa244208dc8791692046a0a6c03d044a308c84f82b9039606c405380a9061e05340c08e96861f089484f8c230572072c0d880a920be00f403690210886118475442b9844a308c84f82e7061e071433082b90dd50c3e173803d044a1c7415c83e685f715c41f542b981be408430c426f87720ac44ec4225807a060e0bf8a70829b045433f4083812604343ea403d8126020c29386011572020c30082df0a4e148401e8211141205346118183044a15e20c1d09f142e3dd40e6883301ba16a4137857103060ae42bc414d8a4e14845048f7501260bec0a6874712d60c3c0e2905f07be3a9c35e430f812628820a6c09301a203641fd88bf061e05342bc430f8642024c1fd88bf07ba162a17dcee51eea073477580d105f602440478497094205c42b28421105e17d413642fb9dd603441ee81cd061a149c2908a091eea024c19082fb0ebe15e217dc0930d7215c42b440838126276c1f3803d0106308c84f8a170126073474b81b11066200c05386c70452060c377826f864230046ad83ab1aad060e04987d50fae04346088be1019b0eac64b4083807a3a3c1f38093100600f410881cd05ce033481b80ab010615e2066c093100623ac1868ddd011a3b9484c8581019a19243d440cd85ce073406887e30af100f6066803d0306072c7ba86ef0dd5060e01e8093030613dc55b86370e7e12fa0c1c03d019a0384611809303061bac1fd81c5065e184c1f384bf078a2ed20c1c1cd01be0374053849f092a060a01ec0cd04de072c7ba80dd05f600f47bc8ea90f32220a17dcc2316f509be06680e10cba308c17d83390332029c05686eb092e12840c1c3991d0a214a066c21103f2024c18781cb1eea0b6c0468803019a3a4c194905304de42640c1832b0e8e25ac82f8ab28657024c046826f1a563b9433f8b651679060e049808d065209bc7498d2b156e072c77280b9061a209c2c08781093e12544208b60819b3dd41f38eeb03960c3441380931eea200c55b808d1dca07e4068883503060cdc06684af0c3a40dc5b286b8819b1e0405c842901990c3e10882bf01262d54684830f0a42149c16f86010a361d1c4b586a1038a0cac67f905f15562aca350c2bf04222d54684830f0a42149c300851b12d61d1c04984bd0ae22ff41ef80ad117e2de411288308a373b94188818301260fec45f83dd097a15c42bd8d3108461a8428d430f83060b9c049821116aa0cbc18782f510ea2d4a187c32f16fe1d1c1738093156e200c684821116aa3b9418782ad0cfe114453f8fb510f92dfe1088b550306084406c80d105ce0cbc3c4895a96ab3b940e68b551a123bac24a80d104da15c42fa86b1105d2d5624f8d08967b114424c8a7f16aa2cf40ac4b7b812613ec295825d1d510c360e680ad07ea0392136cd31111908961f3881305be396433e414d84da20d40a68617044a0c325bcc07b1e652dde2288dc887d322541f4889296eb0aa441a4b738126390a041c2ab0106))) (q (q (ReplayFast.packedGroup 6 0x976246817c835f2a6c0d687f08357165410d819b1c5200fc0d4834706923b4412e8839035606ba10dc595033638a40d481ad06920d0c04985290d922a6c2d0894d082a19fa0bec50f09ee14c403486010436143c27b84e702fa22ba10dc50f09ee14c4034817d09ca163c27b86930ac505f64b1881682eb10f43b740c984220f9205bc209187500ae27e8e5116c6291c3a4400582fa032405c80051c22364a002cce9016e34940028d9902ea2ebc1d78c1309ea01040ff802b0aca1bd20bec02b000a366401b803b18260ebc6c940c9805605f40648d9282fb3ee4015417582ea00ac02f80c9800a36641d083af1b2e2514609402b805610a464080c91b2e05f46c984fb06e2003c008842f084e366a0bec0051b32134c1d683af090636747df8c12819300146cc80c90742364a064cfab0057350c01580051b3202dc6928ce90192364c27a8a79075e2ebc609805f169903260158fa10192365c27d80051b3238b41d28c12819302dc6928baf008200146cc80c919d207ec56183cb1b3a13bc61d402b99d2320401580051b3202dc6928d950a1201146a181fb11a6364c0be84ef1b3a3e845d780c900ba1a0c33b86b7203e27b46cb825f1a6d05f667480051b3236546a180b71a4a07ec4698d93008a2c3400ec0c9187500166a180b71a4a33a40fd817d1b3a001435688c11bc6364c7728c12800b0d2c6cb801d19d205f46ce84ef016e34940fd86bf0d6e1c840f58d9516223edc1df8d931a6e00bc29c907d0436304c00280091cfe0b0c23e82b709aa114c20884831b350d2e0be8d9d0696304c1d385568713035c5a6434b82fa0eac6ce401d82fa36741a5801d18250d2e05b8d25046234dc03d834b213a2eba1a5c0b71a4a3b946c982311a6e05f46ce83a70af214ea0bec0b71a4a05f41a5822f046239cc69b434b816e34941c4859519d20d2c6c988c10d5a1adc0be81fb158607ac6ca891f042e00f40af438999d202dc692834b1b26230435686b70d7e05f40fd80d70062428c69b823103d61d146ca87871b2d0d2e818817d869605f46c9434b9f862d0a12fce1f010e22fc734417d972223945d78139190102de2b58baf016e304c6a18ce9041205f4369834b1b2613ec0608e111cba003464082911b0608444bb8f070b0608bc12f417d9a8602dc609856b175e030467482090d0e0e240be8d9487130d2c6c980b718262b0c1c48d99074a365c1e5801d1b390e2602b85110696364c1c480b718262b0c5888b8b1b2e0eac6ce85951d4217442f383b88697350c05b8c130ad62ebc0608ce904122974359868716860ebc6cc817d0c4236520bec0430d3502de2be834b1a8602dc0be8d948af333a4104802109de074435986f91dca364c469858d08524364640417d8086155c674820909ea297461d86b301721be404c858d02fa320205bc05719d2350c104834b0a222b0c2dd8389102e08446c18e3d1f821db405b807b0522320481e85c1039643321a5c34b0af11636674858189ea007a1a5c34b0afb2ebc2b5c21300950d2e1a58d9d2062364c6748d430412234c2b2c42914c90d2e1a585579dca364a29dc53b1b2d14165b990b686972b0c00e83ad18260c3c6cc41759f42364a0b4c71d008e00340b481750a09091e123878482db2c7c4cb816c863721441248792844f24347c441738ac2012c16e83430ae205cc1548565044e06641af88e7066d05ce2ab83430ae20b744ae804b06960c6c0e38ed9044e05cc41e456589ee16541a180930ae2189c1548b6b0722027427381cf0a1e1fc218dc5610b2a024c02585650e3a40ac7838f0b013a0c6c51c879708e21e722b2c5610b2a012c04981670dca03243ce84790d81155e2b082dd01660f9a233c671002e210220eca0d0e3e305c648441b859e249220cc5210a4e282220bc5c31231093e318824e87fb38dc32143fb99e20e9c67a43e589f63b2211dc23704760ee21cac4810f490e463f18834868b137c26d8b451fe10bee27c862f0aae163c127c7171325089e0fe81f905d2089c18d82fb049d089e1278ed903fa07e41748327055a0aac3b982270f42119c17dc4a11299089e76c83270ee607f47498e15049e089c2284263999633ec689424f9db207f40fc82e9064e230c442831a847b0fcc715422783023b6204ec7df013904d62948668818f031c3c9411b8cce04d207dc2110a3103ae24286b081c7128406dc3fd07f50356025806881a715044b840cf894616fa058ce311d51017e0258061044e149c1b6805e80f3093c36183e480bf012c02f82271eea433202fc07901ae012c11385270a42084c02f8061042a02c406980d501b6108485a80ce81b7035404984d91482178c4bc85c3155a12f206ac43513a23f441d48ad681a701e406b804b00be08540fc80d3007e10d44e88a3b15022a4c11883a908322b5c022842115a1034e03c80b10096084c45f8215044e035c7ba809301a6192461540d381b601e4058804b042a089c290852701ae034c04985ed15ca13641e084bc819f163410280870a9a3b1c11e88a50032179430b826b083902c603c80d30fb901e6058807901a6089c855857d176902c60698bd70096089c05880d51eea40ec067804b044e149c10980d50b8a2b9c2e584291eea07e4049826310ee046a06ac0b100f2012c06982150126035481583df13890356525804a8163) (ReplayFast.packedGroup 6 0x27fc51a827715463f2c1428a9084ef28d412f829d13fd097e13b825f154509de707827684bf28d4554825e886b3e8410b4277891a10d4267848f04ee11f2267c277139110d621a808907520ebc23e848f15323f0c54d448f86920d0c0638668891b12340448276891b10d41a4834304ce21c223ec05f154d09de13b89b888db0b8409a44678b262b3a229c0430a12080c4f6444f88522554417443d89060a942334427992e387c62f44258bda0f9a207c40f102d10562d39006877729ac21f8371001e004421340f782fe03dc2c241ad81ee37d20b4c12d200904de0b48f5480ff06b403f403b807604da187c277061d05a613b816884e7065c139437b84ee17020bec65702f90216042848e822f195408b412b812604aa1a3c3630f510cfe0fa84e309b60a3c0f740b58a1e02d219dc4f90b9905561a3815482a314f40a842f58a8a1df2176c0f10f3d0a8606388fa82833f6c0a0428184ee244213ac311050109ce0d389d4840b13e410242678b161b62130c0c70b2d08b62b980da829b028c0a3838d029a1a5c38a87330776192c39c4229870a08a210ec573012639920cdc03d05c504ae27b9014818702ac57340b78336267a031c0c71c5501460318b6718a631c40288cbb016e32a451583ad041232d41d988d317d60e9c214882f196202567da848309ca15542128095020501460318051192204fc5b3405180a2030c5158b4a818728ac06180630079030e02880c3196a057c5f580c98ac2100c251806e818702dc6548051075e0e842b08beb19622da404c40b78256018c5b38c530186014405b804118ba032419f40c380c62d9c27d805103f207fc7648c5c816f018c5b38ee517d6030c27d836d0022314c6f9805100ba1a0c34286bf0d5e378c65d80b7099e08b46308675043a099c17680050e2609ca116c4fb00a2405205bc06316ce02dc63840c380a202e40618403196904ae629812b19763b945f5826103f2378c356867709f60db4007800d06d208b4658806316ce0ec465a8421087e124c6558cb90732010c22a83b706f109866298ee517d604ac4db84fb06d2018c5b380511d92317425081ff0ed6022c3e9422d825632ec77283ab17d504ae27d836900a21cf207dc0d713e100d601a8f2280a301441168bea80d7010c05b405180a2314a02ac3f307cd01460288ee51951014663880c71976018c5b383ad196a26dc104802103a20e9c6588dab00fa1ab435b8677012628ac13083b901f63174020806b1956108402a8051025501ae284837b13da01aa07dca2b018e32ec0318b67074e32c403e83ad196a09846d583b9012600fc07d833e845b018c5b380930675077e0498480825705c409541b7897e01a2035c3b7036d018e629804b1f4232a40318cb503f2084c6388c5d11821ab433b86b700d642ac65580450a12407c4f68cb1036f387c630406b9f4232a4638821318ba230435686b70d7e07e451588bf036e32ec06381df17d639cc630823103d61d146558cb111c6143c2a0806a83bf3e846548063075e32d20dbcfa11952018c1d68cb480c7018c7d08ca880c7018c02f804b03f2084c10a8c5318e2317464888c10d5a1adc1f78e3b036e32ac022850903d6077c4f6822f053e0a84630800504ea0bd41ad86d4836f017c02687870f4a2c2a035c4f70a0e156a031c05f00c6084c03540638b2a32ec7d08ca9082a164c638859519763e84654843d1956317422784ed18a6017c0318509008a31c40fd802f14ba0b0c356822f046219dc630854d045a156441f81b711a5113e2848045145607e410a851f0a4a314c6488a5d074e1ab465886b703be27b41508c61000a189c763443d8b2a32ec3c38415874e32c2208c03120010fc649b88c087cb16545a743d984f200121c8c3bf1fd10d2e010805c867f04fc648433ba16231c2024c6ab20120f6c328902c808f1e945718047009205c201fc1d3007e04ac027805302e10bee70e861d1c7d090e77382430a3e07da15cc18d112d09de51687ef1f7210d4044886f04ee113c53482b905f6001413f8af685f710c446942b99f720224437844f14d22ccc1438abe84ef07e4025896284bf0a1c548425d8946181a125c4fd05f61d32075c1cd01d501fe03f823a848f2ee41438ba68437189c1c841af867e0cec42f41a984ee0a320c2c651098206120bec2ad0dbd031e0cd817d018e14a42ca83e709960b9a0bec4f70b2a06a471481990b1e06bc1ec821b0336065c0498f030132132c063851f0a5205f450d824709ca2cdc5298461058e092a123c4f70b2a06a4714858f0336065c0be856307e2127c16f421b8a821f3424a8562835f066c2ca81a91c5206640cb80c70a3e14a40be858f09ee286c28b81af0a82158c1f88495025d06be7e4890511e506a60cd81a38a520f9a097c0b50eaa1f32063c0930b1e066c28f81a302fa165427b81a90ac611b42a085430be604bc0d78e5b1e0638a40ca83391e42086c7d080c684373c0c15c41af8a5241b2063c099018d06ae59d845e835314fc50f40c7864a0cdc063419b89ee06a42b1817d0c6a066a0d4c17d012622bc08586010a35066e27b846d0bba1854298417d8b2a0d2401f81d30686086c1238a9b033638a40d4865b0b1e024c0d5851d035e0974231817d0cbe150416384351f6a0ebc4e4417da12a05f20d7c349007e074c1a18247035d)) (q (ReplayFast.packedGroup 6 0x28744fa8acb07ca01cc279853703f20e3c01387108c230a7452645bf83920a74528449d8a82031c47542c78ae212ec25c84b50abe158c16386110b7e22741f988b2858f12ec25b84b5113e0fcc45d425d885a2c22103c20721050806063856120620974100849d1e221d5c50a425d84ba0b1c02280c70ac212ec25a849d086e226c1fa88a8893b127c25b84b5093222ea1c8c4b7096a128c24e8968858f01142828af10532294212ec0c70ac20264100c4b7096a0972022c4b7096a1a7459c82c713de01141008893092e2242022ca8f14be2cbc34e8b39058e27bc5529031162601144da84f504121a8452e8b1d0d5a0e4437e8075164d1426095815e858f297c1638b27008a26d42848b1309ea1acc34e8b39165e2ea41df80132041142634e8b39172201440228de6858f1a7459c83a916262e4427f8f0500a210a452f82c7166a2fe414b872515f21c3480b86ae808b1aac4f7869d1672011459388e507522c4a1bfc50f0b2a248c79b821516a21812022c0450f0e2cba022ca5f163a1a7459c8b2f11ca2c4c25d84b909ee16546c28a7d008a14241bf87070d6a230455246b3963a1a8455246af80ea2a3a34eca5f0d3a2c4c35783b313dd1abe3578aa48d6312ec25c8bf48d5f2cbc34e8b13074e2c9c35784ef04121a8458e83bf1cfe120c3e78b348d3b1a7477289ee8d3b1abc25d84b90d622c74021869d0d5e1d7455246b1965e2c441d58b268d5f26d435589ef1f420ecc58946ab81f62cba350c02f097612e4104804303a21a7681f837883f712ec25c81fb0e091a6e4218099092e155a00ec04300391a5e61584d90d2e30545f788d30f9e10dc21c8c1b183e284c5ef469790b21a6c060869709ea0ecc6268db48d3733b41d98cf48d2f36bc6d384ef00d5168602f88330b411a4e61983ab076610b46eb42d185a220ba347d0a90db909862b882608d1703c4810468787e6018a086c10d100d1a1601e8216858b0b1447b46658cca1dda12dc35f04b643cc137c5790b19047e5ac8c6f18aa1dfa019c11f006600dc06e41e98126017c01e853283cf07a40f38e7b04dd10f62b887270cd10a26144843d00a20a14002443d850e37b21c2c385046d097e12f843c81ef097c07b409584be02520cdc25f0335119e12f846681d7097c075411f84be047a090c25f0241090e12f82428497097c125438584be0e12127c25f049d1a0e12f868a8357097c0d5467584be2bca113c25f044d00f612f803c844b097c112430984be0c22289c25f0a25086e12f821a8ce7097c3c4405984be0162137c25f04dd19c612f89148cc3097c373465f84be239a32ec25f10d10b5612f82d48537097c14d455d84be157232dc25f1529195612f88088787097c1e1464b84be280216bc25f05ad192612f88e08c6f097c3f042d184be0b420b8c25f02e10aee12f82ba84e7097c139462984be20f2313c25f15c10cee12f833a8c43097c407420584be081230ec25f0ce1185e12f881e81fb097c07e414384be050a1c5c25f07150dbe12f836e8c2b097c5f4460784be296a2fac25f104517b612f8a4e8bd7097c5c242c984be0b222eec25f180d176e12f8ac68bb3097c35845d184be1a4a2e6c25f11dd170612f85d88b7f097c34e45b984be29fa2d9c25f15a916be12f8ac082b3097c0ac45a984be2b3a04dc25f0135168612f8ac48b1f097c53d438784be0e1a2c6c25f14dd162e12f8a468b0b097c541457d84be245a2bcc25f1219159612f8a1a8383097c0e040f184be03c22adc25f11f10f2e12f83ca830f097c0c342ed84be0bb22acc25f115d155e12f88408a8b097c40a453d84be266229dc25f0e9d14d612f87188a2f097c38b450784be1a3a26dc25f0bb9135612f87288207097c08144bf84be12fa25ec25f097912ce12f84b2881b097c20643b984be0ee20d8c25f0361134e6cf8ceb0f9e368a11cc25f047223e2128c8510f26094444a44cf82023ada247c3cf092a125c3e8448d9ab630041d98d54836f097c0db41ad84be06b2213c52706f90fc627d8ecc8477097c2ba811d0d9e02bc11d43b7857e18120a9c57506c2054c59f42c38b96097c2f3860500be00f215bc3bf056d00ae12f802a84af10dc21c8050846307e412b9090840304ac04c41eb84be13dc2fe8521115e235c2ae40cd84be13e406389710c762d8c73e853f09663cda023c0f90b0900960128c931dca00946498be1008e3e845af40479892011c64e80cd0eba319a066c047193a03341d88c98819b00946498047193a07ac64a8b11019907ae0128c930d5a1c8433b8e851c2210a421f800d19363e7409f8e5518ea320c29a8c58804b0094246856b16bd00966338c59091a2d7c0f58215004a32546248509008a011c64e84ed005e07ec1f882c3076e08c41d3842683d7319c62c848d16be320c1008c4911821ab435b81eb18ce0d6c13341eb98b208bc45f81eb21563252246cc4918ce082412f8047193a1f3c46983b3074e0eb464d842917c2325c04a8c9888fb15c40c48ef704cd05ee15283c1092a036a023c0c702f62d7c4728e6d11b6097c0bd8b5f00be011a0bdcc6702f640c45f080c10ae21e4c0958ef71d1e099a0bdcc67192605ec4238c4882f7324c2148801137a05ea114c25f04510d26320835a85b30b643ec43438c06219a13bc22d080507fe0ff902884bf0d0c1a4826704be) (ReplayFast.packedGroup 6 0x44449e40d3897612dc06984c9092e1284498893d078a0f1c21785d91611034e01384bb096e12d44a8893309360efc1e2838105422c3c33f84fd02763fb42c58acc819306ac1d189f8805f00b458281c9005e04e44d5402f9d7a009a016c027005e00b40044073804e16d432684bb096e06440c58647096a24c44998497092a1fd449c808b0bbe1edc18883231d1e244a016c0271c1e12ec25b84b5005a2c3c4488893111612541f990a8805b00b425d84b51126222c1df83c507ae0fcc064402d804e00b47078afc805b009c016802f9c1e2c12016c027005a01f438386b500e62c3c017859501a62c0a03ec37f0d6229b42b589a080e700b403989a112122b3452284ef040e2a5a039c02d152e1d74522402f804e1c0438684bb096e01cc1c785370fb500b670780268013009c01689bb0012383c4ee4009937e00b44dd80270da211340a789e700fa12ec25b84b9096a13d401783650de61bdc37e87210e62283c204840b08f6273426b80090bee3c041c785d500da184c7ae905b13c5053e100814f13bd01f601689bb00fa009a100c02d1376009c100807d885210ac4f385a51dde278c1d3807c8403080433b86f3139626fa100c02d13760dfc35889c3160226020a7c02d1376009c7ef85a51f26115c777848513c60e9c4f584fd0cb903ce2cf80f318fd00b610089dd005a053c21480270882279c5fc867b0dee03344f584ed06c9080601385011f2e41720a7c027029e09344ee414f88722794013820113d618ec27e859516c6053a100c9e5097612dc25a892d127a24fc2648f8b092a3f5a0a7c595038230e4076c53f096501f651b89ea808b0934013c0ed004e01f44dd8a3f0089009e772802680fb3ee4013407b80fa01ec100402784ba009c1398a15061e053a139c0271e9601120baca29074e2872013c27304ba053c14b830f004e0e0c0ba89a9027228721c1c023005a26120bac093008a10dc25c84b51ce241e437b873108f617e40ba8139144a282c7da803d07150a5e139825d004e0a5c4d4894502eb05d44c24367877e108417880db099203c20bac045086e00b40a784b9096a05d473886f30dee26b433b873109063ed423d8e7f09ba17dc2fc83bf133626941bf8f3f131d0a5e0a78045004637bc09c86f31ce219dc358829706ce28747de8a2486cf25147f74027808a009c1b3802302720e9c73884e886cf009c1d389b0852f2c5c4a28a1884e7053c07d825d81da01144ee8df901da26fc076825d13ce110c022829921b2275a12ec0ed008a10c474e867b05261bdc4e98def121226020a7c04501da2794528829d03920a1c14c8abd1c922bc2076c0ed008a009c59683b3160a053c22585be829f294414e82990392436457840ed852e0ecc076814f070601142028fb9077609cc14e8a1c81db053c1c1804501da3ee43088a1c81db053c1c1825d052e0114588845b01da3a1424980db07260d9c25c84b5093612641c8436781b625ec74281ab06ce26ca076c4b7097222c4588849d1d3a1cac35a846108be17bc7dc80ed13ea28641498de306fe282c0fc8e2513f503b625d84b7053a03b45248af51f42262a24ecf6516323ee41bf8a2508be29cc09c813b0bde26b481c8ada88b71c0c33d8e9d04e60a747dc8a24872325cc4058553011625bc04987ca810b0214164845b0361053e0228a45052e09741c18b0307222c2414e8a15050e110c0a78ab487233a7414e872b0e46285435a872f050e0a641498de3156a2ba456681f901f2045c0be83910bee14cc2c983b8872312e425a847a87070eac14b425d88520a5c022825d086e0e0c7dc83ab16063bbc2728a631fa90e0e21b843b142a0eec1d58a1c84bb3eac21b825c86ff12ec25c85e085430eac1d98b02852f009c14b8b0f054226c427d8027052e3e5c58742a1804e0a5c58784fb05410b1e09c8a288543009c09c8e5d14510a5e0138045005210dc1d48b2505422c6c14b8e7116610a860138045086e12e425a90790de61bdc33b87310d6211ec4d885f912122b7a14bc4bb096e143c1df83831262104c4964273949a0eec52a4201950e01d45814027808a0804013849d052e13dc34e82c70b2215941bf84f113ba28541c88429085a2c2429a8d8f04e60a821c8c4bb097212d41c88a8700ea1c3c38587310cf211ec1bb85f70a063a821c8c12b0a8601bc2b184a5072113c61bf84f709e20ea421b865b00ea271c06390148cb712ec25c870b0dfa19e4379800106f10a5e14b89e486ff2bf41d489de858f13dc2c8849d0d3a009c1008045097612dc350865b06fe27745848073085a3a74392870d071e14dc163437f89ee164410080270d3a1274350865b07520dfc4f346a1942a0ea44dd45918b221cfa1bfc045086e080474e867b0dee37bc1bf8980893b127459080450402278c0138b030d3a287401484f71ce2165433189db16461c4c39f8635097e37ac6c7469d804e1274100869d00890b1e1638a968d3b1a7435084f70b2a2b2c39f853f100612fc09d89d28d431a842ca84f715961cfc29f8803097e0a5456c46a18752165427b8acb0e7e14fc40184bf052a2b3234ec9e516420a5e1d48b04804f12741008045004e1a740638a51052e390c578469d808a080424e8027021213fc6978f97053a165456588030a7e12fc2d14027804e2e444dd402789fe12ec25b8e5d0392)))) (q (q (ReplayFast.packedGroup 6 0x1a52026c0010d4901260008192808f18cc1dc4045896618da017c52d04ea2984621402d98d231ac1d38c6e804f031c4ed40218912374a004cbb507cd001e0b884ac8003000400480070272262a000c00700420024000829113350006000850f004e13e4003802d0872180c29881f911a50026000804d001200c402f80648003000401089a5000e04ec4848ad2805b00040048027005a3e0c57e402d80120114582802107122682010c139000f002401380070b6e001c01380211c1e2c141408008804305fc00440078042001c01080010012009c0e48a19005a03640688103005e011c214899511fe121c22c858e808f12dc25c84b512921f144a8402f8012035c25d830d111500b601084b7096a00b4017804712a2104c33f4047805e000450c81c9004212ec25b805d000228640e48009077e0fcc50e815f074e28a2017c4b9111d00b60178047005a000450c81c9004e12ec25b84b5126625441e280490b1500b60138021080a002425b84b900b2251c24b8a23005a265202cc0011432072401084bb096e016402ec931099215f202cc02f008e000450c81c9004e12dc1e2858b112201262428020808f01244c2402f800228645a680088043000400480211432011c5a68021144a10ac0008a19004e12e425a8383005e13e4287847b0bee14c44fa81f90f9d012609f8a0a808f0084512842b000228640e48009004e12e425a809301ae0e0c017847b0bee13e4287852a805f12dc25c872d0e621c8437b840909a20d92010c00914d2009a003c027001200dc7cd4001804e001c00085a500422cb40638029805e41cc014402f9cfa00ba014c24b0c5e12ca010c0270042031c014402fa0e613e479b80ed09cd00a627c85910b0e0dbc2598f368043001c0178029004226c2017c045161e009c27c80090172024c06b8aa11362008c35880430e0e1a2402e81f904063b2453b4029808a2c3c35886770de61c04386800900522c9403a8a8d214600dc52c8581145100a60049001006e0b1a000c00700022cc40008029135a1ac4380870d0e0e1a040638b2b0012009c2848a9d1516114c03a8a73005e2c8a014c0c700022cac01384f9001218246c28a8b14aa29cc0fd8a9c800f001c0228029160a0e9c590800900be1042014c0070043017c71d909d0011001e0228001004e00a40108047161226842238006808f13b42148001004e062c1c183650de619dc3588441135900b60c5802708822892014c0450002009c5828b2b135613b41d385a50d622c8433b86f3003e3bbc0e440218aa20004004802700420e9c276802d0d6219dc3798029003e03dc5124029800200b435886770de6007c014402d801226b404a89a88053002404a87ef02e9008602280091342010c35887070e021a24386807b004200a47a080068053009c27c80b901263b240fc834b14890086022800116122684013852f0c9e001e09c8a148007008432c4001800200240138007085210bc001802d01e603dc01440078002002400387230cf20dfc0168045160a28545368139134200c406b9048805b1c8c33c8001004e383c03e4007800212dc25c8bf9081603a4004800703163b9450a400780123e9c001c009004e37dc50a4001897612dc25c842b0002102c2048003000d000625d84b90e4619ec33c86f706ee0de426680008053002401380471579002602480f1032200240168029097612dc25c842b00b2102c2048007800e134463d837880b300b40788191009210ac0048029097612e4391867b0cf21bdc1ba8376809303c4013814f00e605dc2648059009200b45128439019103c60a7807302ee13241df82f1069a03c202cc4830aaa01620c8c02d0092286421c8027019313e40bb814f001212dc0648191127903260bb8073004e12e424984950906032449d4073805a00241d4802d001201cc1d98b2480e705dc0d58073092612ec496817700e612540a783f30ac101ce0a7802d0012009c25b84b904020ea41d98b2509fa18ec103896700e63fac2f3855c840f00240a78177032312840c84201801200b41d481ab809200b421c8a1c82ef12d444940738c761702024c14f00e6036c0c5807302ee009c004802d07520ecc592863b201a12c40d58f8d09fa42042488381009106ae25b84b512a201ce013844d02ee00b4004802707520ecc59286d115de053c013863b02ee406455d84fd0212002425c807307e632dc7bf8cc30aba0bec54485e705de243a0bbc027029e06ac1e08517089a05da0d5c027089a284c10081ab09760e8c44d84771145080610080db029d08060a782f1069a1324078c0f1070d06ae25d84b9125d062e226802682ef373c7d4817b0ce1053e004802d004e0ecc59684fd0c760ea459080c71f59034e280854106d2031c2398c25049500be288859512563cdc2a08417187100b60178009097612dc25c84b5005a251c4a4892f07ea1eec04584970ff100b6069802d008a285401780090976053c2648191031605dc496810f0fe9062e25d84b70356022c3fa87fb03161fda0d5c4bb096e1ef43dc87b7031710bc0c5857d1611064625d84b709261fec49883f501161ef20a7c0d3005a011450a84b511b9034e0168045142a00bc00484bb096e12d4069814f12a224cc24d893f0317009c2178b090b4a120c1508b0f09fa3f9c2bd871b1df9053e25b84970942) (q (ReplayFast.packedGroup 6 0x1c24481b7133a3fb40c380ef02ce0d4c08480010f1a1e2c3c781d504ca2e0a000c249018a02f4426884b10aa0cf40938149000103be11d877881db07e402580ef215a394c076810081df03cc0fc857101de0b341ff40ef81e607e41ff813706ae0b742b8804b11be034409e83b9115607bc2c2816f01dd04f632881850a32003412d41379d2e0d7c0e5840081e70b740fc804b027e180c04e8eb51d9239bc1a2848911a903c60fc804b01e203cc09b813d027f132c1ef413d813a13dc4bb4137a15a394c080cdff04a903ce13080f183f20f92076d0ad1ca61002074c00b00d1035e049851a817308dc0db40978c620ee203bc12b1ded01d62b880e900ce142c32b805f012601d406d83c5012e24ac03b83170122023c8548f6b174634740ff8cd880ef019c1ee8567012601dc3ec409780ea025c06b407581d201d404b807b19822e2c06c80670a16017c05c80db0afe03b40fc803d199a35246268b9481db07cc314800d21e620740b64075812e195c1db809700f6024c6608b8b00ce017c0f48533215a07e407688f503c22e2c033850b0cae01d2076c0b90cfe35245ca832b1a8d03a604b80670cae017c0498c2301d207a429988fd042d03a602f809700f6019c2858093155a00f449580db0dd60f042bf81cb01c7099c1f5409780ce025c2bb80da812f024c329886709f2019c285835911ae139c2d2815b201500ce03681c5006501ee0338093012e0d0c6c380db0aee01ea04bc05f0126361c6168657012d035e02f868481930734061888d0c2e2ac2061c4290c0e20ba04bc03d0c09019e02f8093012e30b46c38067049a00f204bc093012e15c41ee8567112a030c1a190ad10f206f4866835481870fd444585710126030c18b849f111a01b469840c3912a42a444c8d7b1aca162421b88910926223204bc6570ab223aa03dc50b185a109c7424077912619bc44a4067849a2ab202bc3eb05ea261a003c00701261204421805700ce14742918ee50e6e06dc7f680db00d21944324807707b6025c0d380371dfa0b546e44067845a015e2c98093013212844d1851b1e2a27a442180070d360e8c25f86010c063b64227864b04a600ba027c04f03da00fc1ed403186be0baa003c093000e23b40bf80078a3a019c049800709420fcc47440078a3a019c049827701b614a41e385231dca00c402b86030ba212fc2288fed1e26001a02bc52f00f6015c32885dc80cf031c0ef851d0a46164c8108085077208f425e8fed094d00c60188066810b19442f3851280fb2ca4115407b8a46002c29786050ab62baa03ac94d20da0cb44a1403f87723fb430e400b8a520f9c0638525001638b411e80c30b2e14a404989c10132210c18b80e3092e155c0e081f0801700fc00580930a5207e44418429094201bc3f5400b818e08f401f85251f42384472e8e85089210fc00784930732002c03a81390fe501d609c8c6e807f14a42b880c70a3e068c11e8261007e0d3470f807b112e220c7548f4f093e124c29e8865031900fe0d1826107ba031c11e803f042a01d4042807d01261f643c9806f1116214c05183631d0a0ed4058c493112102160d185290942220a03ec0750a5215c40498099062e0f9c04980990a4a38b429484a1111a1a6c16840758126270429480c704c201d403e80c901b6132407184930aaa0e6420687c280f70adc21083bf001a005409880db05e2132415d4075818e14a4064807d04c2036c071849f09261f6406385251cba00fc10a8765021214a444b8891027a058444c403f8a52098403a80c700fa10fc01f83e71d52120c11e84c90aaa021201fc52904c201f4063809307ce3aa411e8e53094200fc04c831d11ea136203ac2610a4a14a406380e900fa035c058807b1cba14bc245807507cd02c603e85250a52031c28f84511c22003c1f38ea9047a127c25084931c6220941cc80b10f55035e2928e2d01ae1142074c07d04c214a40d1849f08cd035e049807b026e14ba064c23d07cd030e06385930ae609842cb873b0f5100fe2dd80c30a52036c049803f1e9e15c403d82df0b5e128424f8a2308ce2ac201fc5290a4a3cfc06180db1ca6024c01f857100f6084c063851f03f207dc83b80c911ea035c67a8c8f0ffe36ba06bc0d7190a04e45d840d7874e0fec469843919110326049803f0b7614a4292851f1bba39fc70f85f509ca120c121896d166d030e29485251e7e084c06381f90186036c2dd8e5311ea1a5a061c5bb0a521862058c2d303520a2203dc0c306d601ec29485251e7e084c06381f901621a5c2dd823d0cfd030e058807b0a52149479f80c7112e428411e84a10926397481584ea816314a4415407d8a52220a03dc17f012623b203ac09309260fcc71d839880e7233c1b9406589f201940e683e70b962f5a032c63f0126169c03e80650c5e04ac03a865516d620a2032c5a70c7e019443186210556184c0d882ff00e6289c02540738b4e01943108863055606c418b815716ea0ab40aa80fd00f6427c7258073016215ec1cf802d0eae172c22084631d5102c60328863055606c415681a480e715c410d40658c7e169c03981010c060192039c1a70b4e01f411486150c7e3a3c039407d818602ac5ba407b8c06169c22485d680eb15ec056821a80e70b9c032c5a70bae1104058405d8bce12f202ccd4119b20a1463740018002) (ReplayFast.packedGroup 6 0x8e43b6409d87720be429d409597ca0baa045c29307b101fe18b856080fb14c4005852a80eb0fb41f0878280d7002c025405b8aea013c25f851d0016016c4c1854b0c02267403e405b8aea024c0278601133a174400582dd0096000433a887709122e5a027c00b01ad011e3ab80248043118c22f8131204100765f38ca3076632ca003c01d191e311c2778c65000e32140238b5d1dca00845ef4047800e3e84642401d988e001c642801d191613fc0278b5d18ca011c02884f31c5a0db45ef800d018201ac64385951f3e37ac4ed4047800e09346424007808e323c623804f16ba3194003801d1916011c647859511a610a448e8cc30c7617f4313404780b62d740238c65108e311a02dc3b317be007407d8c8a803b016c642801d1dca2f7a00ec01d16ba013c03a401d988e016c642801d09e613bc0288c8f01a60e94644401d98ca082402d8c85003a0e946438c89079601d61d88c8e80b7016c1d68c8e80b70ebc5ef83a11912150428287db0519013e6328571000213dc02f8213001640541208250808f011c214804f190a0ecc1d383ad17be322464580950c59013e34f8050808f10a42da8047085a32341dd8c8907563c545ef4047885232144a983b3074e0eb45ef8c89012a322a010c0c1075601ac6448c8716220ec464540018042011c0008816808f011c2c18532808f205c01085710002011c02788c900b60ca419388cb0fb201d44d388bd08e2397c3a988b480eb00840008047009e438a02dc0210002011c02788c91d2e430a027c075004238140258093000215c47298e970d0e0ba432f832902e6165c23380990912042c0b38fb920560e6c3b24047808e1f640278021012601fc01085711c9e0004174831702e6165c233804b1db2024c0e3808b0f3a2314124805b08ea11bc42d88ad116e2bec3a983b901de0e141548727194a059a045c0931de200842b88e4f00020ba418b81730b2e119c124805b129a008476c8e4f05d2012c0e385710ea604cc1dc838508f2393c2b888571e9203bc3938477055202bc454811502cd013e01080470fb2000446490c321a22322023c047009e008403a807f81660c6a03ac02100020f9a027c0470f360084000805b009e132c870404f8f361a8c010857100ea1c9c1228eb121c2394c74b82af0a2a2284051804e80eb008404f90e1009f21cc0a28e9706220f743cd81b50116032c34686991f09011e04988948043103c0498162803307e402580470032013c30080010c06027405e802109f6361c72e81b70b72047c1fc81dc80430064023804f03f2012c0108601013a02f410f80b90002180c5a38761086e01d406a8e591c0211444464075899602b406880a70bd60faa010c1f90032012c023804f0c02027405e80b900fe0004301835700ea06dc1fc8021034e02b40549021001101d60fc821f0a16361c06283c900ea1002062c1f90096180c5a3876119820314131859d050e2db465e8cc719b237bc29c86f30df21aa40ce81d719a628cc3d340c59cb238040b48b76813b011c0fc804b003203141fc809d036d02e602381f90096006402783570172031404e821a818b011c062409d8b26132c04e40c583f2012c02780010c062d1c04980d4813b164c10e809c817307e400c804f0002180c1ab80b9018a087c03a883500410356025848905f9031600c804f06ae086c0008603017207e402583570042037411281f9043e20d4211402183f2012c01040bd8d0630c42e640b9808e006402784cb06ae07e4025809d01ca1efa027c1f901a9011e0fc804b00d207e400c800106ae011c19380b9017a06840278603084502f60fc801906ae089a05cc3f9177a09ba023c01906ae07e40008141008e02e421181f9062e00641ab80c5034229d405e826e818b03140298142818b0c5c2c681f5017b3a7c24d895e817307e400c83570002011c0b58226808f050419b8759008e108c38e8f88808f17fc02385c30b923aaa027c71d2056163411b833e803300641ad8ed90002180c0fc80b903f2012c2b78b4702da3d4414c828280330d7c0ca8e9700320c1c3228e59025a204a00cc1f900020d6c05e86031db2006407680c480330004027835b0c063b6400c8b7d01db40ac0b6401986b60d7c0cb81950ca60c2c72c867d03f2012c00080bd0ade180c3008e9701de08844cf8d871cb207e40258b470bee1d841ea801904e20bcc6e440198b3209ac00c801b0ec60a643128cd8809f0d6c3018ed9009d031602581b70d9e2d6a05ec35b0c063b6405ccf89009f1c740b64007841208346234001817202f40e381cf018a100c13b85230a3a00042e884bf1fda12b2000c0c5017202f40e784030a3a148c13b800103f2012c07680070a5e3ad40f985e90026013a003c35b0a3a148c00081f90096054c0038ed681db147429181f9009607f470381531b7d031605e81cf017200040fc804b018a018c3df8254818b02e400081f905ba0f440318230817b0d841af8e75017200040fc804b0ae212240db83f9017a1a8c76b8afb070902f630186010ba2267419b818102cd02e600081f9009602b485681cb01ca03741af8075097e22ac0498b148003000407880ed1ca6036c501400797aa02e2000c0ed0a3a07e416e8601000210cc25f8965133a152c03e40018c06180416e82bf01da148c04980f10a3a07e402585711406))) (q (q (ReplayFast.packedGroup 6 0x20e102860480ef002c17540618016000201cc0010e820624019c0010ae21b8c35c803300720184107803d05ce18fc7474061807200cc18b85710d72074c00086e3215a2b243364039800200cc0418033062e00042b886b90156073424f8039111a018409080c480730c5c35c81e51dee00e401e861511ad00ce019807700a60f9a03bc03307ce017c01980bd000215c435c81d30dc6024c1868897112a2264336888b1ed20c8436d8497031e2242029c0b51ca500ce00085710d72079477b803300ee1284060805f0073073435c81e503c63bdc055883306f600e410280528183017c330803c80ef017c01980010ae21ae40f18ef7015601dc6f4883306f6024c2ad8ee50c2e114413486e112fa0bb46804077838a065c2b886b900120ccc2f3815c806702ac019888d017a15c435c80c500ee1f6408780010422030203bc0010ae202ac8498ee5038a02ac35c81e3212609a4081888d00ee024c34740c580023dd410790cd0222001a060c2c1000d02f62b880010dc6218205ac0b51eea02e616e8019102d02d61f38e97012607a42d983430b5102ce1848422815f000404f40ad89f201f2054c02511a20a4413d8cde813f027c63680a90276012c10a8d4c8153027c6368139173d028e4c380c7169d027e04f8d71014610ac7dc8d608147335c0518d4d052609e41458d751a7e356427c844d0829028e05184f9089a180c08c807c814724247dc8d61173e335c6f087c1014612ac68d40a393961bec35a84f50005027e221809f21b21f0204fc0a31c1e027c6b040a38b4a110c51b409f94260d1a024c0490d9608ca042c085013e0d2422e409f89ee0d24042809f179a3fd204fc0c70abd027627b807c810b18d426d84f70c8201f4063809f013a100c06d812b054e3b5c1338084813f027c31a84db09ee01f431d8deb013a372204fc63509b613dc03e863b0aa2127c24c84a5013e110c5568deb018e02d409783d3103236f46d9845512921fe44a581b9125d027e24c809f0c6a136c27b807d0c8218ec6f584511d02107204fc6410c762e44146409d893e3c14320835d094618ec24a8deb013a031c04c8713083e1d2c16c8eaf17fd027631d80930e2641cc24f8f050a8a179c24a82d7011b1d2c44640858c82024c15390cd0e2641cc04284250a89021631d8d530a8a179c31a8667039a127c24a829b1e0a0b5c6a583d71a8e19ac453408390260b0c5eb4029805202342e1897880f7021403d80151f1207e469e8082810b00ec04e84f9002a3e2428881f7002201f41b885fd0b8a08e42228359010a15642f68eab0342153c083861b146102760088e111a7a168c00a8f8903f201ec003829d11a636c2041c0070b4604e44698bb080f7020c003809d09f601ea04ec0830852001c008837100f5020e21480070076020c261814b0ead020e21480111df613e4288801503ee3aac214803b0c5a13e4288807d013e12cc77e895480f734cc082828880a718142f385e3019100ee03d803b1c4e065c1598511034e03f413885ab09be218c00586050a5500ee03d8197013a13e40058511034e389c109808300a614ac7b980dd03f207ac051893501ea00ec34b40a38ae2156c21e405380f613e400580530a2214ac7cf8f131c62027a04ece2700f6084c0418ddb013a065c0d380dd0f25027604e82cb018230341438bee813b091c5b840839c4e020c14480f50139020e71381a7032e067c28884f90106004400b80f5140e24d42b88727047201f2041c4f900f6002c0fc80531c4e069c0cb819f0a2214ac7b980a3126a15c419d80850106141a051cfa70076391c725844706f6172c664887709a5020e003893508fe09a4041409d8512391c614407b809601ea042c4f904721714147407b9c4e01a2038c4e109ba01f202ec4db00f9006e02e801b09f63e5c074405d813a017403884fb06d2006c7cb8ee50a420df4272807b015202140e6909f0b4209344bf408589f60db400d805d06d214841be84e500f602a400683ff049a31e430280a30cce0214763870903ed01ee27d807b0c4502a600d8434813b006c27d805d106e1794126860480e3204c02e840309f60da47cb8ee50bce10fc611846280bb02b400dc0af09f601f42858f3f00361f9402e84e30ba607a412884fb1cba0db4008805d015e01f4271850b0a1a174c038809d084501c600d80af09f6017403e84e30a163cfc3f285d303d2100c72e8e970cd205b200dc0af00ba119c00584fb1cba02e427d80af00fa136c1b68011022e002c049850f1e7e02a400d800f1f2e39747728001046e12245b68ba316b22d045d28b8117362e4c5c78aff00e102be27d836d00223e5c72e8603015e002c2c98001036e02cc05cc00102d902be301805d09f60da47cb8e5d12ee02e401e82e108060ffc25088bf067202bc0b640b989f6180c1b680111f2e39746c38001036e05b400086030167045c21140af800200f4236405d89f60db400680af0a1e30d47cf805d00f902be27d836906da003c05980af093e0f9a057c4bf015e1264307839c816713ec1b4807b093e09da057c5d1017102a605780b309f602a483983690b2a198c0568f7b0bca150405cc49f1a0102ce27d836d015241cc006850f1f3e01f42f384bd0cc502be01386010ab22b2a056c4fb1f2e3b12054c5950e25028e1ff86051dae17a4480409f9f82) (ReplayFast.packedGroup 6 0x123401b8a7100520054083800d00360cbc3098c2b006e041c00281bf00a600cc014805f07ba024c01e80950ace0d5444a4067806600a41ee875a80a700cc01483dd00ae1d6c00a8053062e172c0368033000a00ec5e7863f0049015e167803280a700141f3403b8222043201bc317002900ce08388788053041c0498895000a00cc2fd8015062e1f54014846f10fe000423c8475110e0b0c4084029859e182a00ac107018a041c8668029001a35440498895020e00141ee801501cd00a615f8107000a070a006c02b001900562a9875b1111003e66c8d7b053a31ba002c053002a015c0028ef5012600a44ed80370c09001602b80530076099c0028b91002a017c7514005801e014c01d8267002a001454f400f80ae00541fa8093202215043e6800f1c3225c424984830119015e029803b04ce00540028057003630aa02bc053219900de2f4845c802b017c051803b039a014c1fa8037002a019c25f82e31e3a3d3c06f83030d15005601b803b00a6017c02b806700ca12fc30084851afe3a0400a80ff1e0e0af40cd405780ae124c015803b000a014c1fa8093106e006c1cb80e280af22340e6800500be015c05380dc80af00ac00283f50126019441b801b073621243498c26807700140e6805f106500de02982ea800b0014000800500ce00dc0498533097e073400d821f106e0194068805307ea00ec0348057035a030c44640698056024c24f849321520c8430f8cd91af6356c17c82871a8100ee0bf84a104d900de002805f00d1001606881cd00be024c05a8067000a00cc3f28ef703c60dec4fe400d812601da002c05f016a085c03380b500a6144401d800d006e02440fb80050a4e0324333861b1fda1f440778335056602a2002c511007600dc05a80ad051a01c481b8511015a00ec00681f7012200dc05a80530672125403c858f01de0bdc0024079833e0acc418403b839a014c03c8527010e026c7fa803a810f144406881cd010d01e6288806700be02d406881cd00a60fd41ee80931d8a01e4043c08f0ee2281a03cc5110112024c6958f61013603ec73d861b1fda1f4444a87d90366021c03c885d0196213205ac05f0147019401e4087909e220443d856d10d5021612b8ddf0876328a03fc01b1c5101f61ad82e1017101be348834e80cb180c27c807d0a1601c4079817880b73b5c0fb40578bce008407583b8805f079445f402b8056002c05b402b80b600ac02b8189005e040a02bc0570ac100be015805b080500ae05b806f09fa04ac015805b01b63b5c05a85610bb61cfc03285ff05ce079c4ad402b816e017c01e8085016a04ac03f802b0c7a019423e8a71005d021602f80e080b7158424f805b09fa158472184a3010a13fc02b806d010e2b2440040879d5e05b2042c05b09fa01ba02dc5610c76016c037c0b700be00f202dc55f0ac2128c80a8e4301323a5c02d83ff01e20c5476b866900de300202dc55f0a8215842518099093e3c144c68e431d2e4054796843c80af16f43a080b6803300641744029801600a201fc05f072a242401f85710a16016c7d0856b00ad00fe02d803f1f42017c729856b1c76426c043808507fe19a44c3408780be00fc729856b117e19a402d8fa10ad102163f28241117e284203bc0850ac1016e01f8b4f00be085427b80290426405472982a31c8616c201fc03f00be0e5201fc05b0202012c04f80770a4e14840438fa1183a017c71d8571084a00fa043c04b00ee1484293810100b60854014808706b62fcc7b98641095a06547d689791bd620844e24087809601dc293810100b6027c109805f202a0a8a03bc9db0202016c025809f042a084c02f8fa1183a01dc4858c19098e0c743ca4077983a017c0408087047e030202dc05f0f7d0106300899c8063031c020800b0002024c04c805b003601dc1f5848d00623a5c1f9849f09261f441a680ec8063024c020809900160004063805b00360fac0188dc1091a164c05184ad079e0c92051c5d107cd01de04980410132002c00080c700b6006c085803116ae0fcc03b881b07d501de04c8001095e3a5c1f5848d1b82123a02dc09300820264005800100b63a14051405b818e039402d80930082026400580010145016e00580011f720412020c3170016000404980c712120104301848917462e5c8578ba480833b6403b40318016016c087805b16de045403580c7045e002c0008031172e356c6678c0101ea0a7c084856f1a2e378c0208a0503b5042608a80c700b6002c00083f1091903d6005805b05c900c602d800b05ca00c42ba80f502120ab41dc854b06020592084c0f5023a0684063877b0ca20c2c08586430fa103d62ba803105620aa41dc810901e900c602d857500161c9c0cc8030822b016c049800b0132043e76c82ea8217042c27c86030c620172085c6031dc6002c4c441098a960c12077cd2b02b100161448005052603ba083c0b52159006600c82e2820b00bc70a816c82071efc04f4073888201ca080c05f080503f61f1814c81f7046c1dc40f586222642079c4f9049d03c62a1815081df09f414a8c44800b0144002827b051103b67e3839881cb0ff42cb85c70b9d0356201809e81a70fdc19840cb8aa6199203fc09300fd022e6ed808b105a336a064c5e90a4e12f2062c03304cd03064f083bd21c102f637f8ca708763792055c1350001)) (q (ReplayFast.packedGroup 6 0x132424f84a30ca2195c022882f0bb2155c2aa8d2b0be10006009800b0036004424f84a3000e000400a800d1d2d0056032854700a2194432b8c77061201fc046876717b1000600580110026127c00380150036128c1738017062200342f98000802f001c0088013093e01942518ffb008e009200ac01b004e1804006c07f0b7205ec2f840078026127c003800d083600dc0108ce0801b003424f84a306ba01fc0468a568027127c25187568003106c0008089002a11a440283ed04b201ba005c00b093e3a12005c49f09460044005807900da004c4a780bd010a10dc21d83b117c5002e008800b0076307200ac05f08e2015a009c00100da1d5c009806080070024001400f89f20172005c00f0016005c00a40018002250200bc00107d1004e1f6801c8017002c000803f0055003e01086ee8017002c24f80010071002e000803900423cbc0bd809720aa18c42608495099222941cb802d0af20ad402d4003800200448548002800b000400240038002000c01f8ba28007002c7dc8002801731bc00581391745002e637801300b2083c68e804b03f2002c01a8d69001e021c0ec8dbb1aee0a7c35d400b98de359421c800a802735441488cd88017012c0fc88d319b1000e6b28cd909ea000c637801f0df61ad466c84f50046074414e820b1af601946a84003802635ec00188cd01ee1ea2001c0131af6359466c84f507d6002c4e586fb0d6a1b446ad827f00060a2c6a08d1d1dd23542009c0011aca33646f784370de619dc39082931aa2060c604898707d60a646ad8181002635dc2cd83671ad228bc021845504220de4204838b0175004e221808c801710dc2158d7b142635da000c06b00160004009803d018e020c5d18b9d07562d02009c04f0032005c02a80128033005c00d801307e601942b985d1097e147429185490d9a3fb42d68a850061005e03180138016035c00b8013186e164c01484971031004e00580010026005c76c80651c0a0d340c080b28027387c0058012802f002c70f801700270bac171851d0bd217b41cd801301023b9c0f9804901a600c200bc0170016387c0198bdd010240ac020802f003101060058816805f00bc005800100ca00c4211833706ae19ca019c02f001600c419b804112ae0ba200bc00b00020e5c7308399186e005c815804d005e0b24019817d084501360058094807b01ac03f803c8093002c17582e30a4601043748eca807b00c407440338b1627ca016d055078611940d84027804e00840088418804f000401080110c86183430786cd004e127c002402780420c5c000806d02d90086010863f0b960c5c01e40218b8617240168ecb1d5615ec2b3865700f60c5c03b808900420c7c18c8027092a11ac02680690066019c02480710682051c1c680a500e6118c092805307c21a9a026c07b02260c7c2e485c3005a15ec32b863f009a01f40398075124101f603d8113063e17242e1802d0af6195c31f80fd009a249c039807588c605a4494402780420c7c03b823500f5008618b807b004211d43fe4021862e01ec2e485c3005a15ec76580770cae125401387e900e611ac010880c804f0c5c2e185c9005a3aac76587d50af601d401340778c7e01f2016c63f0c62162c1ad8317179e00b2026c319120e03f4481402d8b9218c41dc85e50bce199c31f807b0b86172c18b8315099e08642a68223079a023c3ec884f035e01dc044885f10fe22040508129028e01340168735080d011e02387ec80f7172c446404786260c7c3f3402b80ca14ba008c0cd002200ac004808a804f011c04f4011804e004413885ab09c636ec01586050139004604c802701f200ac04880111c32024c72c80cd00f60bcc41780368133021c015852e812700ac72940278056009c2f480cd0c09024606383e90072005201dc4a300f10016002803a811f00140554075800a01d2046c00505b1022600281ba810f00141f74083800a122203fc005216d01e6002809880ef00143c84071800a1eb2034c0050f45019e00287ae80c300143dc405f800a1f2202bc0050f8d014e00287b4809300143d84047800a0ffa019c7b3000b001404983e9006500160028eea806b017c01a402f808e00bc31f835a808f0194017c04f0016011c0008357005e127c03f90d904d900be023863909b600bc29183e6808f00c41ad402f80161354017403d80da011a01dc7bf01a900e60028402806f0b1416088f08067001400a402f9032036c014402d86820122014c00b015d005604f800980120314083800980c20624000800b001200a400a88931d2e0ca419388970fb222644d380b111050056014801510da00b43ec8793112e02fc430402d862e0ae2014c009118e224a00ac00902460b6c729801480130d447b98199032e00a4262857104a209142dd8008805315c4128802f1dae00a401c83e7084a020a014c251147a218445f81d3118e3a5c44b83111ed211dc36b888d0ea2127c8548899217e18aa00ac74312b10036035803e800b015c0298029002a003400d800500ce00cc01e8037062e00ec2548775005900de0198067000a22a2019c053006600a400a8107001a006c02f8037179e00f4228849900d2066c03883eb091a108c152865f065d01c6083805f00a6066c01480d101b2108c0b686730ee501a6014805f13f900f60198037179e00a4006801b14e2) (ReplayFast.packedGroup 1 0x480050006033c00080210c62003a000c00700260004005801b0022127c417825f007617c2003c0010026002c00d8011092a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26719 : (runProg 6 (evenMask 217) (s26719,get4 s26719 0) p26719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h110 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u26 := (R (R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s26719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5166,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z975,(R Z6116 u88 88),Z975,Z975⟩,⟨(R Z2081 u100 100),(R Z6948 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z233 65),(R (R Z5368 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1294 26),Z6302,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2319 u46 46),Z7106,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3328⟩,⟨⟨(R u65 Z449 65),Z5650,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z6538,Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R Z7250 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3645⟩,⟨⟨(R u110 Z716 110),Z5955,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1808,(R Z6765 u88 88),Z1808,Z1808⟩,⟨Z2855,Z7571,Z2855,Z2855⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5205 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z6143,Z1063,Z1063⟩,⟨(R Z2131 u97 97),Z6982,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3177⟩,⟨⟨(R u15 Z308 15),(R (R Z5394 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R Z6395 u88 88),Z1343,Z1343⟩,⟨(R u110 Z2387 110),Z7129,(R u110 Z2387 110),(R u110 Z2387 110)⟩,Z3458⟩,⟨⟨(R Z510 u90 90),Z5726,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1513 26),Z6603,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u116 Z2682 116),Z7322,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3697⟩,⟨⟨(R u79 Z748 79),Z5991,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1925 38),(R Z6800 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2940 113),Z7636,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5292,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1177 u88 88),(R Z6192 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2168 110),Z7036,(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u110 Z3223 110)⟩,⟨⟨Z365,(R (R Z5411 u22 22) u86 86),Z365,Z365⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6428,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7178 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3519⟩,⟨⟨(R u12 Z586 12),(R (R Z5771 u36 36) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7499 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨(R u15 Z767 15),(R Z6036 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,Z6840,Z2006,Z2006⟩,⟨Z2986,Z7672,Z2986,Z2986⟩,(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),Z179,Z179⟩,⟨(R Z1208 u22 22),(R Z6232 u82 82),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2237 u108 108),Z7081,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R Z402 u88 88),(R (R Z5471 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1438,Z6488,Z1438,Z1438⟩,⟨(R u113 Z2530 113),(R Z7217 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3593⟩,⟨⟨(R Z694 u46 46),Z5827,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6739,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7524 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3847⟩,⟨⟨Z948,Z6068,Z948,Z948⟩,⟨(R u38 Z2033 38),Z6890,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3037 63),Z7757,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z5087 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z6122,Z982,Z982⟩,⟨(R Z2104 u33 33),(R Z6957 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u63 Z3128 63)⟩,⟨⟨Z247,(R (R Z5372 u22 22) u86 86),Z247,Z247⟩,⟨(R u26 Z1298 26),Z6319,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u110 Z2329 110),Z7110,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3359⟩,⟨⟨Z459,Z5660,Z459,Z459⟩,⟨Z1495,Z6547,Z1495,Z1495⟩,⟨(R u49 Z2610 49),(R Z7264 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3661⟩,⟨⟨(R u15 Z728 15),(R Z5962 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6772,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2880 u52 52),Z7587,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z4781⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6163,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2136,Z6991,Z2136,Z2136⟩,(R Z3201 u46 46)⟩,⟨⟨(R u79 Z331 79),(R (R Z5399 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z6402,Z1369,Z1369⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7136,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3464⟩,⟨⟨(R u15 Z531 15),Z5739,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,Z6628,Z1530,Z1530⟩,⟨(R u116 Z2691 116),Z7336,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3704⟩,⟨⟨(R u79 Z752 79),Z5999,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1931 38),Z6808,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),Z7644,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5307,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1188,(R Z6199 u82 82),Z1188,Z1188⟩,⟨(R u110 Z2179 110),(R Z7042 u82 82),(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R u63 Z3237 63)⟩,⟨⟨Z372,(R (R Z5415 u22 22) u86 86),Z372,Z372⟩,⟨(R u12 Z1402 12),Z6452,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u110 Z2495 110),(R Z7200 u82 82),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3536⟩,⟨⟨(R u15 Z634 15),(R (R Z5775 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6721,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7503 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨(R u79 Z788 79),(R Z6046 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2013,Z6854,Z2013,Z2013⟩,⟨Z3002,Z7695,Z3002,Z3002⟩,Z4887⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5350 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1274,Z6250,Z1274,Z1274⟩,⟨(R u44 Z2245 44),(R Z7085 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3268 63)⟩,⟨⟨Z406,Z5497,Z406,Z406⟩,⟨(R (R Z1444 u76 76) u90 90),Z6495,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2541,(R Z7226 u82 82),Z2541,Z2541⟩,Z3616⟩,⟨⟨Z702,Z5843,Z702,Z702⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6748 u82 82),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u63 Z2814 63),(R Z7537 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨Z952,Z6080,Z952,Z952⟩,⟨(R u38 Z2044 38),Z6899,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3051 127),Z7801,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z5135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5195 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1005 116),Z6128,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2109 u33 33),Z6963,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3153 127)⟩,⟨⟨Z284,(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),Z284,Z284⟩,⟨(R u26 Z1302 26),(R Z6350 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2347,Z7117,Z2347,Z2347⟩,Z3397⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5671 u36 36) u100 100),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1500,Z6566,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7292 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3670⟩,⟨⟨(R u15 Z734 15),Z5968,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,Z6792,Z1911,Z1911⟩,⟨Z2888,Z7591,Z2888,Z2888⟩,(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5261,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,(R Z6170 u82 82),Z1130,Z1130⟩,⟨Z2144,Z6999,Z2144,Z2144⟩,(R u110 Z3209 110)⟩,⟨⟨(R u79 Z341 79),(R (R Z5403 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z6409,Z1376,Z1376⟩,⟨(R u110 (R Z2400 u102 102) 110),Z7151,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,Z3491⟩,⟨⟨(R u79 Z556 79),(R (R Z5763 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6667,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7382,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3729⟩,⟨⟨(R u79 Z757 79),Z6023,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1940 38),Z6819,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),Z7651,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4853⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R Z6207 u82 82),Z1192,Z1192⟩,⟨(R Z2186 u108 108),(R Z7051 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨Z383,Z5440,Z383,Z383⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6458,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u49 Z2511 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3547⟩,⟨⟨(R u79 Z656 79),(R (R Z5779 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,Z6730,Z1629,Z1629⟩,⟨Z2753,(R Z7510 u88 88),Z2753,Z2753⟩,Z3774⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6054,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2022,Z6867,Z2022,Z2022⟩,⟨Z3012,Z7717,Z3012,Z3012⟩,(R (R Z5057 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5359 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6260,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z7094 u88 88),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z424 1),Z5601,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1464,Z6507,Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z7230 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨(R u110 Z706 110),Z5858,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6752 u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),(R Z7546 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨(R Z965 u81 81),Z6100,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2055 u36 36),(R Z6906 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3062 127),Z5145⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5200 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1023,Z6135,Z1023,Z1023⟩,⟨Z2121,Z6975,Z2121,Z2121⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1306 26),(R Z6370 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u110 Z2380 110),Z7121,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3452⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5712 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),Z6579,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2635 113),(R Z7310 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩,⟨⟨(R u79 Z744 79),Z5982,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6796 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2912,Z7617,Z2912,Z2912⟩,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5271 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z6184 u82 82),Z1168,Z1168⟩,⟨(R u44 Z2151 44),Z7015,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u110 Z3213 110)⟩,⟨⟨Z353,(R (R Z5407 u22 22) u86 86),Z353,Z353⟩,⟨Z1390,Z6416,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7162,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5767 u36 36) u100 100),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6711,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),(R Z7489 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨(R u15 Z762 15),Z6030,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z6828,Z1978,Z1978⟩,⟨(R u26 Z2978 26),Z7660,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5324 u22 22) u86 86),Z139,Z139⟩,⟨Z1202,(R Z6227 u82 82),Z1202,Z1202⟩,⟨Z2230,Z7057,Z2230,Z2230⟩,(R u127 Z3258 127)⟩,⟨⟨Z394,Z5460,Z394,Z394⟩,⟨(R u12 Z1414 12),Z6463,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7213 u82 82) u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3575⟩,⟨⟨Z669,(R (R Z5783 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1653 u88 88),(R Z6734 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2790,(R Z7515 u88 88),Z2790,Z2790⟩,Z3829⟩,⟨⟨Z927,Z6060,Z927,Z927⟩,⟨Z2028,(R Z6884 u82 82),Z2028,Z2028⟩,⟨(R Z3016 u90 90),Z7746,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1290 26),Z6288,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7098,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3320⟩,⟨⟨(R u65 Z440 65),(R (R Z5611 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,Z6531,Z1480,Z1480⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7241 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3639⟩,⟨⟨(R u110 Z712 110),Z5883,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6756 u82 82),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 Z2847 127),(R Z7556 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨Z970,Z6106,Z970,Z970⟩,⟨Z2076,(R Z6915 u82 82),Z2076,Z2076⟩,(R u44 Z3087 44),(R (R Z5151 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5169,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z6117,Z976,Z976⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6949 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u116 Z3112 116)⟩,⟨⟨(R u65 Z237 65),(R (R Z5369 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1295 26),Z6304,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 Z2326 110),Z7107,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3351⟩,⟨⟨(R u65 Z450 65),Z5655,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,Z6539,Z1492,Z1492⟩,⟨Z2594,(R Z7251 u82 82),Z2594,Z2594⟩,Z3647⟩,⟨⟨(R u110 Z717 110),Z5958,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6766,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2859,Z7577,Z2859,Z2859⟩,Z4760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5206 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,Z6146,Z1064,Z1064⟩,⟨(R Z2133 u97 97),Z6984,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3190⟩,⟨⟨(R u15 Z309 15),(R (R Z5395 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R Z6398 u88 88),Z1362,Z1362⟩,⟨(R u110 Z2390 110),Z7130,(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3460⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5735,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1516,Z6607,Z1516,Z1516⟩,⟨(R u116 Z2684 116),Z7330,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3699⟩,⟨⟨(R u79 Z749 79),Z5992,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1927 38),(R Z6804 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),Z7637,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4802⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),(R Z6194 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2169 110),(R (R Z7039 u82 82) u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R Z3225 u128 128)⟩,⟨⟨Z366,(R (R Z5412 u22 22) u86 86),Z366,Z366⟩,⟨(R u26 Z1398 26),Z6446,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7181 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3521⟩,⟨⟨Z618,(R (R Z5772 u36 36) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6718,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),(R Z7500 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨(R u15 Z768 15),Z6039,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,Z6841,Z2007,Z2007⟩,⟨Z2992,Z7677,Z2992,Z2992⟩,Z4881⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5345 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,Z6242,Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z7082 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z403 u88 88),Z5485,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6490,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R Z7218 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R Z695 u46 46),Z5835,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1712,Z6740,Z1712,Z1712⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7525 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3848⟩,⟨⟨Z949,Z6071,Z949,Z949⟩,⟨(R u38 Z2034 38),Z6891,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3045 127),Z7758,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5179,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z984,Z6123,Z984,Z984⟩,⟨(R Z2105 u33 33),(R Z6958 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u38 Z262 38),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1299 26),Z6327,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u110 Z2330 110),Z7111,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3372⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z5662,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1496,Z6548,Z1496,Z1496⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7270 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3663⟩,⟨⟨(R u15 Z730 15),(R Z5963 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1817 u97 97),Z6777,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2883,Z7588,Z2883,Z2883⟩,(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5237 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6166,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u44 Z2138 44),Z6993,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3202 u46 46)⟩,⟨⟨(R u79 Z334 79),(R (R Z5400 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,Z6404,Z1370,Z1370⟩,⟨(R u110 Z2397 110),Z7144,(R u110 Z2397 110),(R u110 Z2397 110)⟩,Z3467⟩,⟨⟨(R u79 Z550 79),Z5747,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6631,Z1536,Z1536⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7360,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3706⟩,⟨⟨(R u79 Z753 79),Z6003,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z6811,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2953 113),Z7645,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5314 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,(R Z6200 u82 82),Z1189,Z1189⟩,⟨(R u110 Z2180 110),(R Z7043 u82 82),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u63 Z3238 63)⟩,⟨⟨Z375,(R (R Z5416 u22 22) u86 86),Z375,Z375⟩,⟨(R u12 Z1404 12),Z6454,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7202 u82 82) u88 88),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3540⟩,⟨⟨(R u79 Z645 79),(R (R Z5776 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,Z6723,Z1606,Z1606⟩,⟨(R u113 Z2744 113),(R Z7504 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3767⟩,⟨⟨(R u79 Z792 79),Z6050,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,Z6855,Z2015,Z2015⟩,⟨Z3003,Z7696,Z3003,Z3003⟩,Z4890⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5352 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1280,Z6252,Z1280,Z1280⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7087 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),Z5503,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6496,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R Z7227 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3617⟩,⟨⟨Z703,Z5848,Z703,Z703⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6749 u82 82),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7539 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩,⟨⟨Z960,Z6095,Z960,Z960⟩,⟨(R u38 Z2045 38),Z6900,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3056 127),Z7817,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5196 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1006 116),Z6130,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2110,Z6970,Z2110,Z2110⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1303 26),(R Z6354 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u110 Z2375 110),Z7118,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3433⟩,⟨⟨(R u26 Z478 26),(R (R Z5709 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1501 26),Z6567,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2632 113),(R Z7307 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3671⟩,⟨⟨(R u15 Z741 15),(R Z5974 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z6793 u88 88),Z1912,Z1912⟩,⟨(R u116 Z2891 116),Z7596,(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5264,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1153,(R Z6172 u82 82),Z1153,Z1153⟩,⟨Z2145,Z7000,Z2145,Z2145⟩,Z3210⟩,⟨⟨(R u79 Z343 79),(R (R Z5404 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z6410,Z1381,Z1381⟩,⟨Z2401,Z7156,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u79 Z557 79),(R (R Z5764 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),Z6670,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7397,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3733⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6026,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1943 38),Z6821,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z7653,Z2961,Z2961⟩,Z4854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5320 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,(R Z6210 u82 82),Z1199,Z1199⟩,⟨Z2189,(R Z7052 u82 82),Z2189,Z2189⟩,(R u127 Z3254 127)⟩,⟨⟨Z386,Z5441,Z386,Z386⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6459,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R u49 Z2514 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3550⟩,⟨⟨(R u79 Z657 79),(R (R Z5780 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1630,(R Z6731 u82 82),Z1630,Z1630⟩,⟨(R u38 Z2767 38),(R Z7511 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3813⟩,⟨⟨Z917,Z6055,Z917,Z917⟩,⟨Z2024,Z6868,Z2024,Z2024⟩,⟨(R Z3013 u90 90),Z7732,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5360 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6271,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),Z7095,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z426 1),Z5605,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z6512,Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R Z7231 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3632⟩,⟨⟨(R u110 Z707 110),Z5859,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1765,(R Z6753 u82 82),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z7550 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R Z966 u81 81),(R Z6102 u82 82),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2064,(R Z6907 u82 82),Z2064,Z2064⟩,(R u127 Z3063 127),Z5147⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5201 u22 22) u86 86),Z35,Z35⟩,⟨(R (R Z1046 u17 17) u22 22),Z6136,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2125,Z6976,Z2125,Z2125⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5390 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1307 26),(R Z6374 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 Z2381 110),Z7122,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3454⟩,⟨⟨(R Z507 u76 76),(R (R Z5713 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1507 26),Z6595,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2636 113),(R Z7313 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3686⟩,⟨⟨(R u79 Z745 79),Z5983,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6797 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2920 49),Z7622,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5273 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,(R Z6186 u82 82),Z1171,Z1171⟩,⟨(R u44 Z2152 44),Z7020,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u110 Z3220 110)⟩,⟨⟨Z354,(R (R Z5408 u22 22) u86 86),Z354,Z354⟩,⟨Z1392,Z6419,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3505⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5768 u36 36) u100 100),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6712,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7490 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6031,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2001,Z6832,Z2001,Z2001⟩,⟨(R u26 Z2980 26),Z7665,(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5325 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1203 u22 22),(R Z6228 u82 82),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2231,Z7060,Z2231,Z2231⟩,(R u127 Z3259 127)⟩,⟨⟨Z397,(R (R Z5467 u36 36) u100 100),Z397,Z397⟩,⟨Z1425,Z6471,Z1425,Z1425⟩,⟨(R u113 Z2525 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578⟩,⟨⟨Z671,(R (R Z5784 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1654 u88 88) u128 128),Z6735,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2800 u102 102),(R Z7520 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3830⟩,⟨⟨(R Z938 u17 17),Z6062,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2029,(R Z6887 u88 88),Z2029,Z2029⟩,⟨(R Z3017 u90 90),Z7747,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z5081 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5365 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1291 26),Z6290,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z7099,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3324⟩,⟨⟨(R u65 Z441 65),(R (R Z5613 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,Z6532,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7246 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3641⟩,⟨⟨(R u110 Z713 110),Z5890,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6757 u82 82),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2849 127),(R Z7566 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨Z971,Z6107,Z971,Z971⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6916 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3093 u52 52),(R (R Z5152 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5172,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z978,Z6118,Z978,Z978⟩,⟨Z2083,(R Z6951 u88 88),Z2083,Z2083⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u65 Z238 65),(R (R Z5370 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1296 26),Z6310,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u110 Z2327 110),Z7108,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3352⟩,⟨⟨(R u65 Z452 65),Z5656,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,Z6543,Z1493,Z1493⟩,⟨(R u49 Z2606 49),(R Z7255 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3649⟩,⟨⟨Z718,Z5959,Z718,Z718⟩,⟨(R (R Z1813 u97 97) u100 100),Z6767,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2874,Z7578,Z2874,Z2874⟩,(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5207 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6147,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2134 u97 97),Z6985,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3195⟩,⟨⟨(R u15 Z320 15),(R (R Z5396 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z6399 u88 88),Z1364,Z1364⟩,⟨(R u110 Z2393 110),Z7131,(R u110 Z2393 110),(R u110 Z2393 110)⟩,Z3462⟩,⟨⟨Z512,Z5736,Z512,Z512⟩,⟨(R u26 Z1519 26),Z6623,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u116 Z2686 116),Z7331,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3701⟩,⟨⟨(R u79 Z750 79),Z5995,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1928 38),(R Z6805 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),Z7642,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5295,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),(R Z6195 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,(R Z7040 u82 82),Z2170,Z2170⟩,(R u63 Z3232 63)⟩,⟨⟨Z367,(R (R Z5413 u22 22) u86 86),Z367,Z367⟩,⟨(R u12 Z1400 12),Z6448,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2454,(R Z7186 u82 82),Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u15 Z621 15),(R (R Z5773 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6719,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R Z7501 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u79 Z786 79),Z6040,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2009,Z6846,Z2009,Z2009⟩,⟨Z2994,Z7689,Z2994,Z2994⟩,Z4882⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5348 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 Z1236 26),Z6246,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2240 u108 108),(R Z7083 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z404 u88 88),Z5491,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1442 u90 90),Z6492,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2534 113),(R Z7220 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3614⟩,⟨⟨(R Z696 u46 46),Z5836,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6746,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7529 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3854⟩,⟨⟨Z950,Z6075,Z950,Z950⟩,⟨Z2038,Z6893,Z2038,Z2038⟩,⟨(R u127 Z3049 127),Z7768,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z5128 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5180,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z987,Z6124,Z987,Z987⟩,⟨(R Z2107 u33 33),Z6959,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z268 u22 22),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1300 26),Z6343,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2338,Z7112,Z2338,Z2338⟩,Z3393⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5665 u36 36) u100 100),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1497,Z6562,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7271 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3665⟩,⟨⟨(R u15 Z731 15),(R Z5964 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1873 38),Z6778,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2884 u52 52),Z7589,(R Z2884 u52 52),(R Z2884 u52 52)⟩,(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),Z6167,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2139 44),Z6994,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u79 Z335 79),(R (R Z5401 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z6406,Z1371,Z1371⟩,⟨(R u110 (R Z2398 u102 102) 110),Z7145,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,Z3488⟩,⟨⟨(R u79 Z551 79),(R (R Z5761 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z6647,Z1542,Z1542⟩,⟨(R u116 Z2695 116),Z7375,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3725⟩,⟨⟨(R u79 Z754 79),Z6007,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1936 38),Z6812,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2955 113),Z7646,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4838⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5315 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R Z6203 u82 82),Z1190,Z1190⟩,⟨(R u110 Z2181 110),(R Z7044 u82 82),(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R u63 Z3239 63)⟩,⟨⟨Z377,(R (R Z5417 u22 22) u86 86),Z377,Z377⟩,⟨(R u26 Z1405 26),Z6455,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2509 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3545⟩,⟨⟨(R u79 Z647 79),(R (R Z5777 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1617,Z6724,Z1617,Z1617⟩,⟨(R u113 Z2745 113),(R Z7505 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3769⟩,⟨⟨(R u79 Z793 79),Z6051,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6861,Z2016,Z2016⟩,⟨Z3005,Z7710,Z3005,Z3005⟩,Z4892⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6255,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2248 44),(R Z7088 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z415 1),Z5504,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6500,Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z7228 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨(R u110 Z704 110),Z5853,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z6750 u82 82) u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u63 Z2826 63),(R Z7544 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨Z963,Z6098,Z963,Z963⟩,⟨(R u38 Z2046 38),(R (R Z6903 u82 82) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3057 127),Z7832,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5197 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1016 116),Z6131,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2112,Z6972,Z2112,Z2112⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1304 26),(R Z6362 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u110 Z2377 110),Z7119,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3434⟩,⟨⟨Z492,(R (R Z5710 u36 36) u100 100),Z492,Z492⟩,⟨Z1503,Z6568,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R Z7308 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),Z5978,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,(R Z6794 u88 88),Z1913,Z1913⟩,⟨(R u116 Z2897 116),Z7604,(R u116 Z2897 116),(R u116 Z2897 116)⟩,(R (R Z4792 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5269 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R Z6178 u82 82) u88 88),Z1155,Z1155⟩,⟨Z2146,Z7009,Z2146,Z2146⟩,(R u110 Z3211 110)⟩,⟨⟨(R u79 Z344 79),(R (R Z5405 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,Z6411,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7157,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3496⟩,⟨⟨(R Z562 u76 76),(R (R Z5765 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1550 u86 86),Z6671,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7413,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3735⟩,⟨⟨(R u15 Z760 15),Z6027,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6822,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2965,Z7658,Z2965,Z2965⟩,Z4856⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5322 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R Z6211 u82 82),Z1200,Z1200⟩,⟨(R u44 Z2191 44),(R Z7054 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3256 127)⟩,⟨⟨Z390,Z5456,Z390,Z390⟩,⟨(R u12 Z1411 12),Z6460,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2515 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨(R u79 Z658 79),(R (R Z5781 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1631,Z6732,Z1631,Z1631⟩,⟨(R Z2775 u22 22),(R Z7512 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3823⟩,⟨⟨Z922,Z6056,Z922,Z922⟩,⟨Z2025,Z6873,Z2025,Z2025⟩,⟨(R Z3014 u90 90),Z7741,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5361 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),Z6272,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7096,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3317⟩,⟨⟨(R u65 Z434 65),Z5606,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z6527,Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z7236 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3633⟩,⟨⟨Z708,Z5860,Z708,Z708⟩,⟨Z1785,(R Z6754 u82 82),Z1785,Z1785⟩,⟨(R u127 Z2841 127),(R Z7551 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3878⟩,⟨⟨(R Z967 u81 81),(R Z6103 u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2065,(R Z6909 u82 82),Z2065,Z2065⟩,Z3068,(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5203 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6139,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2128,Z6980,Z2128,Z2128⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5391 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1308 26),(R Z6379 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u110 Z2384 110),Z7126,(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3455⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5714 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1510,Z6599,Z1510,Z1510⟩,⟨(R u116 Z2678 116),(R Z7318 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3688⟩,⟨⟨(R u79 Z746 79),Z5984,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6798 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2921 49),Z7632,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5274 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1174,(R Z6188 u82 82),Z1174,Z1174⟩,⟨Z2156,Z7021,Z2156,Z2156⟩,Z3221⟩,⟨⟨Z356,(R (R Z5409 u22 22) u86 86),Z356,Z356⟩,⟨Z1393,Z6423,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7174 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3506⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z5769 u36 36) u100 100),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6713,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),(R Z7491 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6034 u82 82),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2002,Z6837,Z2002,Z2002⟩,⟨(R u26 Z2981 26),Z7667,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5326 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1204 u22 22),(R Z6230 u82 82),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2235,Z7067,Z2235,Z2235⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5468 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1427,Z6472,Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R Z7215 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589⟩,⟨⟨Z692,(R (R Z5786 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1655 u128 128),Z6736,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2801 u86 86),(R Z7521 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3831⟩,⟨⟨(R Z940 u17 17),Z6063,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,Z6888,Z2030,Z2030⟩,⟨(R u63 Z3025 63),Z7752,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5366 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1292 26),Z6291,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z5615 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,Z6535,Z1482,Z1482⟩,⟨(R u113 Z2572 113),(R Z7247 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642⟩,⟨⟨Z714,Z5902,Z714,Z714⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6762 u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2850 127),Z7567,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩,⟨⟨Z972,Z6108,Z972,Z972⟩,⟨(R (R Z2078 u100 100) u102 102),Z6930,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u116 Z3099 116),(R (R Z5153 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5174,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,Z6120,Z981,Z981⟩,⟨Z2084,(R Z6952 u88 88),Z2084,Z2084⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5371 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1297 26),Z6311,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u110 Z2328 110),Z7109,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3357⟩,⟨⟨Z455,Z5658,Z455,Z455⟩,⟨Z1494,Z6546,Z1494,Z1494⟩,⟨(R u49 Z2608 49),(R Z7256 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3651⟩,⟨⟨(R u15 Z726 15),Z5960,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6769,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2875,Z7581,Z2875,Z2875⟩,Z4780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6148,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2135 u97 97),Z6990,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u79 Z328 79),(R (R Z5398 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z6400 u88 88),Z1366,Z1366⟩,⟨(R u110 (R Z2395 u102 102) 110),Z7135,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,Z3463⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5738,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1529,Z6627,Z1529,Z1529⟩,⟨(R u116 Z2688 116),Z7332,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3703⟩,⟨⟨(R u79 Z751 79),Z5996,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),Z6806,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z7643,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5299,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R Z6196 u82 82),Z1187,Z1187⟩,⟨Z2172,(R Z7041 u82 82),Z2172,Z2172⟩,(R u63 Z3235 63)⟩,⟨⟨Z369,(R (R Z5414 u22 22) u86 86),Z369,Z369⟩,⟨Z1401,Z6450,Z1401,Z1401⟩,⟨(R Z2478 u46 46),(R (R Z7188 u82 82) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3525⟩,⟨⟨(R u15 Z622 15),(R (R Z5774 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6720,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7502 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨(R u79 Z787 79),Z6043,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2010,Z6847,Z2010,Z2010⟩,⟨Z2997,Z7691,Z2997,Z2997⟩,Z4883⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5349 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 Z1241 26),Z6248,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2241,(R Z7084 u88 88),Z2241,Z2241⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z405 u88 88),Z5495,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6494,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7225 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3615⟩,⟨⟨(R Z697 u46 46),Z5838,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1758,Z6747,Z1758,Z1758⟩,⟨Z2806,(R Z7530 u88 88),Z2806,Z2806⟩,Z3860⟩,⟨⟨Z951,Z6079,Z951,Z951⟩,⟨Z2040,Z6894,Z2040,Z2040⟩,⟨(R u127 Z3050 127),Z7796,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5193 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z6126,Z1004,Z1004⟩,⟨(R Z2108 u33 33),Z6960,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3152 127)⟩,⟨⟨Z275,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),Z275,Z275⟩,⟨(R u26 Z1301 26),Z6347,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2339,Z7116,Z2339,Z2339⟩,Z3395⟩,⟨⟨(R u12 Z472 12),(R (R Z5666 u36 36) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1499,Z6563,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7277 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3666⟩,⟨⟨(R u15 Z732 15),Z5967,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1897 u33 33),(R Z6779 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u116 Z2886 116),Z7590,(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5258 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z6168,Z1129,Z1129⟩,⟨(R u44 Z2140 44),Z6995,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3208⟩,⟨⟨(R u79 Z340 79),(R (R Z5402 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z6408,Z1375,Z1375⟩,⟨(R u110 (R Z2399 u102 102) 110),Z7150,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,Z3489⟩,⟨⟨(R u79 Z555 79),(R (R Z5762 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6651,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7381,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3726⟩,⟨⟨(R u79 Z755 79),Z6008,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1937 38),Z6817,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2956 113),Z7650,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4851⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5316 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,(R Z6204 u82 82),Z1191,Z1191⟩,⟨Z2182,(R Z7046 u82 82),Z2182,Z2182⟩,(R u63 Z3247 63)⟩,⟨⟨Z380,Z5432,Z380,Z380⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6456,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨(R u49 Z2510 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3546⟩,⟨⟨(R u79 Z648 79),(R (R Z5778 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1627,Z6729,Z1627,Z1627⟩,⟨Z2750,(R Z7506 u88 88),Z2750,Z2750⟩,Z3773⟩,⟨⟨(R u79 Z794 79),Z6052,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2019,Z6862,Z2019,Z2019⟩,⟨Z3008,Z7711,Z3008,Z3008⟩,Z4899⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5356 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6256,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7093 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z421 1),(R (R Z5598 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,Z6503,Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z7229 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3619⟩,⟨⟨Z705,Z5857,Z705,Z705⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6751 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u127 Z2834 127),(R Z7545 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨(R Z964 u81 81),Z6099,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2050,(R Z6905 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z7842,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6132,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,Z6974,Z2113,Z2113⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1305 26),(R Z6363 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2378 110),Z7120,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3451⟩,⟨⟨Z503,(R (R Z5711 u36 36) u100 100),Z503,Z503⟩,⟨Z1504,Z6571,Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z7309 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3682⟩,⟨⟨(R u79 Z743 79),Z5980,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6795 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7611,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5270 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R Z6182 u82 82),Z1167,Z1167⟩,⟨(R u44 Z2150 44),Z7014,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3212⟩,⟨⟨(R u79 Z346 79),(R (R Z5406 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z6412,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7161,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498⟩,⟨⟨(R u12 Z579 12),(R (R Z5766 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6672,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2700,Z7422,Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u15 Z761 15),Z6028,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z6827,Z1977,Z1977⟩,⟨Z2977,Z7659,Z2977,Z2977⟩,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5323 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R Z6212 u82 82),Z1201,Z1201⟩,⟨Z2229,Z7055,Z2229,Z2229⟩,(R u127 Z3257 127)⟩,⟨⟨Z392,Z5457,Z392,Z392⟩,⟨(R u12 Z1413 12),Z6462,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2518 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3574⟩,⟨⟨(R u79 Z660 79),(R (R Z5782 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1644,Z6733,Z1644,Z1644⟩,⟨Z2781,(R Z7514 u88 88),Z2781,Z2781⟩,Z3828⟩,⟨⟨Z926,Z6059,Z926,Z926⟩,⟨Z2027,Z6883,Z2027,Z2027⟩,⟨(R Z3015 u90 90),Z7742,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5362 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),Z6287,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7097,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3318⟩,⟨⟨(R u65 Z437 65),(R (R Z5610 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z6530,Z1479,Z1479⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7237 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3637⟩,⟨⟨Z711,Z5869,Z711,Z711⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6755 u82 82),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2846 127),(R Z7555 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩,⟨⟨(R Z969 u81 81),(R Z6104 u82 82),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2066,(R Z6910 u82 82),Z2066,Z2066⟩,Z3071,(R (R Z5150 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5204 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u17 17),Z6140,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2130 u97 97),Z6981,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3175⟩,⟨⟨Z300,(R (R Z5392 u22 22) u86 86),Z300,Z300⟩,⟨Z1341,(R Z6394 u88 88),Z1341,Z1341⟩,⟨(R u110 Z2386 110),Z7127,(R u110 Z2386 110),(R u110 Z2386 110)⟩,Z3456⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5715 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1512 26),Z6600,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u116 Z2680 116),(R Z7319 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3690⟩,⟨⟨(R u79 Z747 79),Z5988,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1923 u97 97),(R Z6799 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2932 49),Z7633,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5275 u36 36) u100 100),Z88,Z88⟩,⟨(R Z1176 u88 88),(R Z6190 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 Z2167 110),Z7026,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u110 Z3222 110)⟩,⟨⟨Z359,(R (R Z5410 u22 22) u86 86),Z359,Z359⟩,⟨Z1394,Z6426,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7176 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5770 u36 36) u100 100),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6714 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),(R Z7494 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6035 u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2004,Z6838,Z2004,Z2004⟩,⟨(R u26 Z2984 26),Z7671,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨Z173,(R (R Z5341 u22 22) u86 86),Z173,Z173⟩,⟨(R Z1205 u22 22),(R Z6231 u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2236 u108 108),Z7071,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z401,(R (R Z5469 u36 36) u100 100),Z401,Z401⟩,⟨Z1429,Z6487,Z1429,Z1429⟩,⟨(R u113 Z2527 113),(R Z7216 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3591⟩,⟨⟨(R Z693 u46 46),Z5817,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6737,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7523 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3832⟩,⟨⟨(R Z941 u17 17),Z6067,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z2032 38),Z6889,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3031 63),Z7753,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z5086 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5367 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1293 26),Z6292,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2318 u46 46),Z7101,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),Z5639,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,Z6536,Z1490,Z1490⟩,⟨(R u113 Z2573 113),(R Z7249 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3644⟩,⟨⟨(R u110 Z715 110),Z5911,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1791 u33 33),(R Z6763 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2852 127),Z7568,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4752 u22 22) u86 86)⟩,⟨⟨Z973,(R Z6114 u88 88),Z973,Z973⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6947 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3101,(R (R Z5156 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26719 ok26719)
