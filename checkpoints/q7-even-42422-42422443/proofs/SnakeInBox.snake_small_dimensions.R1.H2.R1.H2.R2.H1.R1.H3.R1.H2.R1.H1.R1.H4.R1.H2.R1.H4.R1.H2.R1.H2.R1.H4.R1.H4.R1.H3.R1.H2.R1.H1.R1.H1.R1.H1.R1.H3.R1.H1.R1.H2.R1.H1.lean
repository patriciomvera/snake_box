import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 1044926379994775590) (lf 57349)) (node (lf 6509830161) (lf 113262784528460) (lf 6509830161) (lf 6509830161)) (node (lf 44535120437257) (lf 13422395464) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926016521) (lf 3391835) (lf 1044942872669356080) (lf 40134926016521)) (node (lf 128104447402149) (lf 95667175669776) (lf 128104447402149) (lf 128104447402149)) (node (lf 999912930287337614) (lf 9298239987019668127816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 134149546344456) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 9664225296) (lf 990899676335702084) (lf 82209907356971112272592904)) (node (lf 62125695688745) (lf 14227767320) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 909804096918732812) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 8707773006888699510796) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 136350717116456) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 1004411580500721714) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 6936741473815424745508) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3178809) (lf 846770192460939306) (lf 1204363)) (node (lf 2751766533) (lf 1008919579315667022) (lf 2751766533) (lf 2751766533)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 8707601867903835865096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812294115631236) (lf 3162467) (lf 129749620490288) (lf 900812294115631236)) (node (lf 102816082649227) (lf 900799095412162576) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388905489) (lf 1008926169741606988) (lf 44535388905489) (lf 44535388905489)) (node (lf 111225898279994892218925104) (lf 90169349013516) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570453523) (lf 92369915805720) (lf 127556637229126) (lf 5570453523)) (node (lf 1089971177395601554) (lf 1008923970718318616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 1004400584444756004) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521933496) (lf 6789140490831622602772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 13825761358) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 1134999473396219944) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 14966882372) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 990882084149395492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8560172049193664806954) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1008926176385433690) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 801715503818473480) (lf 8255266891) (lf 8255266891))) (node (node (lf 42333143932939) (lf 3506545) (lf 101167015591986) (lf 42333143932939)) (node (lf 7315365931) (lf 9150512881256066826256) (lf 7315365931) (lf 7315365931)) (node (lf 47834460741651) (lf 8265123246295321624660) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 8560054939110678544396) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981044251920580612) (lf 878297595318222876) (lf 14764703824) (lf 10182981044251920580612)) (node (lf 1107986675685179542) (lf 123155772080156) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 828753597277077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 81369229557780) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 16107724912) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 116559910174766) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 13556768842) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 882795692287361060) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 97861903990832) (lf 4764852231)) (node (lf 31339370061861) (lf 6198808649475800924176) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162573) (lf 954873077803089992) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501005) (lf 103363220307976) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301985295) (lf 3391869) (lf 127555966140476) (lf 5301985295)) (node (lf 26941189349415) (lf 783718697226534936) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 1004410478170505224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 8560117989505461846028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 92369916100648) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8043735265026314502172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 122607492284464) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 120956211920916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 12214435894) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 15570108511) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 115459727441956) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 8707709970787567370278) (lf 90119)) (node (lf 1319057) (lf 119857706909772) (lf 1319057) (lf 1319057)) (node (lf 12101424440460528091144) (lf 123158724870216) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 6936642379230459625480) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 3539291) (lf 13288128560) (lf 92918464454791)) (node (lf 101716168319113) (lf 102264245534736) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523156041) (lf 1008919572671742028) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040714415) (lf 7231790286609372577804) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724190736521) (lf 89619861962768) (lf 115461874925636) (lf 79724190736521)) (node (lf 7583703057) (lf 927841584031383576) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206549) (lf 9396019212) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 1062926485121794060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 1008901984982138926) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 7379535391378320605224) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 14966734898) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 93469494558756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3473723) (lf 93463857463338) (lf 1597587)) (node (lf 92370051022980) (lf 963886881576763476) (lf 92370051022980) (lf 92370051022980)) (node (lf 58829979639883) (lf 136353267253326) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 6936723444023752441864) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885804043) (lf 3342691) (lf 1062964968028782640) (lf 2885804043)) (node (lf 1053944579064422562) (lf 8265042144118633463824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192777) (lf 1117015860944044108) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175186156) (lf 9002749775282748817420) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161191059) (lf 107214597963800) (lf 990902974870585418) (lf 14161191059)) (node (lf 30239992635415) (lf 1135030259721961496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1004413778584485924) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 8117306064141126238228) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 14227767363) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 8265096200508301541416) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1062972120760156228) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7305712384087305895972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 8117477213021594533930) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 136354475212896) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 909801896485978120) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167620109) (lf 3309941) (lf 8707746009480191049784) (lf 5167620109)) (node (lf 7315267621) (lf 8265105194513416765456) (lf 7315267621) (lf 7315267621)) (node (lf 102158438020455122562727954) (lf 8855446079352376918102) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 846753699786522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 13087506460) (lf 1062970465587003472) (lf 85771907383428)) (node (lf 66524279136297) (lf 900805692481929244) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 1062930883168043028) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 116561454579844) (lf 131953073193006) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892547) (lf 1062972121162809418) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 8707745998485074772004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 12348489776) (lf 10134560903)) (node (lf 57728185999397) (lf 7822122127965194256400) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625468941) (lf 1080973869248512072) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554573168874) (lf 107761266884616) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892722831) (lf 3359103) (lf 7453376426261984362564) (lf 13892722831)) (node (lf 131403384971431) (lf 92364077334552) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 9127583752) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498580) (lf 103363488743436) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 963870385950048390) (lf 1008913530189774888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393267) (lf 7379481348182792060968) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057741) (lf 122608834625584) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067049149) (lf 8707908119275567382548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 963877535123947578) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 119858981978166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 16375513183) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 134151425392676) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1044926379995037734) (lf 1138821)) (node (lf 319523) (lf 131952334995532) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 13825065036) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 738665108900970504) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110510650499205) (lf 3318163) (lf 111056043720752) (lf 110510650499205)) (node (lf 828755251310133384) (lf 116557896908816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750412361) (lf 963886874261880908) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 8707529812508821061644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87970662170764) (lf 954870333050617872) (lf 134153572876356) (lf 87970662170764)) (node (lf 11289920813158002606098) (lf 109956263641112) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 1099000914021089292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515496) (lf 127552744914956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 13087719478) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8043681228427855724584) (lf 516151) (lf 516151)) (node (lf 9298167940976811344028) (lf 1004410481660166204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958111) (lf 9002776810074652622884) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1062942977795948586) (lf 1409359877)) (node (lf 30239321546759) (lf 1080980471888609364) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233317385788735498) (lf 123159530176596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 765686706665242632) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476770955) (lf 3309929) (lf 15838576688) (lf 11476770955)) (node (lf 3288686629) (lf 954842291477512208) (lf 3288686629) (lf 3288686629)) (node (lf 101553901350691461298487368) (lf 9150539936938691559502) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7986913395) (lf 8560036924712169029644) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 13086851096) (lf 120959835799626) (lf 14161240211)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 14966620196) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 765693303735009300) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 14631329882) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 8855446054063609479208) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 945864779774967878) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3383707) (lf 8560118002699601379364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 1062942977796210730) (lf 11074183301)) (node (lf 22542605918217) (lf 1135039060579942512) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 138555109113976) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1044909887320358920) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3408249) (lf 115461069619256) (lf 702640716170477700)) (node (lf 4093943821) (lf 9150593946049359642640) (lf 4093943821) (lf 4093943821)) (node (lf 133605361361107) (lf 9150666047623862812768) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 76971183046668) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 954870333855924252) (lf 8707854110164899299410) (lf 954848892909928580)) (node (lf 12416639145) (lf 927827290380402716) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 882798991828877354) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 107762072190996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414155484147122316) (lf 900827140072210486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151012359) (lf 7822320302841473335342) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925283) (lf 129757338239056) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8707755005684329529380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 990895278289027120) (lf 13355835527)) (node (lf 57727649128457) (lf 7379454313390888255504) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806795) (lf 8855365006862502707272) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3473791) (lf 9002902928456405270596) (lf 13892706439)) (node (lf 130853629149350) (lf 1080956277062172696) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327672045637) (lf 1004392886252634124) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598996) (lf 1134999476013858856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846779546229620890) (lf 109962437656616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51132995575837) (lf 122609640030256) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104127525053) (lf 747687703466000420) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826959) (lf 109962102145096) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 109963645616186) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 6051162634893771505672) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 765703199339659302) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 129753513033766) (lf 1138823)) (node (lf 1368227) (lf 954876383787122766) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 16107044940) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 738665111048454152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900799099506311300) (lf 3473761) (lf 1098989367538040880) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 131951059927056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 1117009263874179148) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184944) (lf 6789140486433576091660) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1543675923) (lf 1008913528579162128) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 133602945163411) (lf 113254932774936) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 14966489108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 9003001976861882023948) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 13422362691) (lf 15944730714125) (lf 15944730714125)) (node (lf 1540280) (lf 963862685006004264) (lf 1540280) (lf 1540280)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 891802890870849572) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 103365502009386) (lf 2483134469)) (node (lf 100617059377319) (lf 1008923977362178134) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 123159664394326) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621220008) (lf 93467615510536) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 11476885643) (lf 3408241) (lf 1098999263142838320) (lf 11476885643)) (node (lf 4093992997) (lf 1116971880478769168) (lf 4093992997) (lf 4093992997)) (node (lf 101553901350691461298454544) (lf 9150593980134220103758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8255332403) (lf 6936741460621285212172) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 123158389325848) (lf 9003002010946742485066) (lf 15944596496403)) (node (lf 135802102669463) (lf 10469605404) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 1099000915631702052) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 8707628896098669903892) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730843) (lf 15033983072) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926090784102505085681668) (lf 102266258800686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 990900776048754758) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 846766895268331556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 129753781469226) (lf 1006706695)) (node (lf 57727649128487) (lf 900799095143333904) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 101164197019656) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771571798148) (lf 3506553) (lf 8707908139066776682552) (lf 85771571798148)) (node (lf 11068316686594471133196) (lf 10469212184) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 8929206034056162730178) (lf 1004396184519131144) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 1062926485121531916) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 134156257230956) (lf 3691192343)) (node (lf 136351858475176) (lf 1008892084881031196) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 14966669354) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 9002920916466635718676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1089999768120737954) (lf 1062972121699680338) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3473693) (lf 11006509092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3359063) (lf 909834881834975280) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 8264898028930557345808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113813078204559) (lf 8265105225299742343240) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 115457848393736) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 8117477227315245695044) (lf 26939175837705)) (node (lf 3288719401) (lf 1008901980485435416) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 1004400582834143244) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 108861046964236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 1946378259) (lf 1946378259)) (node (lf 1126002723126591642) (lf 117659019165736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890978005) (lf 122610311200816) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139548160517701820) (lf 8707610890496253411364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214830097) (lf 981894683016511560) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 119859250413626) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 6936606350433440595976) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 909818389160394790) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 1062940778772693030) (lf 90117)) (node (lf 10805813393) (lf 116561319460940) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 113263120072776) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959))) (node (node (lf 40134926082057) (lf 3440987) (lf 1062957271447273520) (lf 40134926082057)) (node (lf 101716168335497) (lf 8855220860888101011472) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 954876376337989708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 6051198665889813790732) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429036952849072140) (lf 13087408144) (lf 1044942872669454404) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 15033171992) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 1004413776973873164) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 954870335063883822) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 138549740404776) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 1004413779524010034) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 7231889378995314442276) (lf 974959) (lf 974959)))) (node (node (node (lf 1335435) (lf 3211577) (lf 882798990016774186) (lf 1335435)) (node (lf 6778331173) (lf 1080977171206242382) (lf 6778331173) (lf 6778331173)) (node (lf 50033081294923) (lf 119860592590926) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 9002749773083725561864) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3195235) (lf 134148203872304) (lf 1006739467)) (node (lf 129205167055019) (lf 7600959357463881646096) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 1080983764853276748) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 8117306059743079727116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 107214061027352) (lf 129755660517446) (lf 10134659219)) (node (lf 1089973376418857106) (lf 1080981565829988376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 1004410480049553444) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437688) (lf 6936714443421567451156) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569877) (lf 13826023502) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 8265069178910537269288) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 990899676537126980) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1044925280483147812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 8707746001783609655338) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 1080983770423492698) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921925) (lf 136354072559706) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 828737101985349640) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3539313) (lf 129754318340146) (lf 1946296333)) (node (lf 7315218445) (lf 8265096187314162008080) (lf 7315218445) (lf 7315218445)) (node (lf 63228026216531) (lf 8855446078252865290324) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 8707628891700623392780) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046450943836164) (lf 10469269532) (lf 15570108496) (lf 10182981046450943836164)) (node (lf 1107986125593821334) (lf 131951865233436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 9932505108) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 16643981347) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561655931074) (lf 117659421818926) (lf 116561655931074) (lf 116561655931074)) (node (lf 106994141370981130044981282) (lf 14966931530) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 107763145932836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 1044932977064558640) (lf 4764917767)) (node (lf 26940786647049) (lf 6420169578360718196752) (lf 26940786647049) (lf 26940786647049)) (node (lf 59929625468997) (lf 963880277192048712) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 8707709954294892953608) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956875) (lf 3416479) (lf 129754989428796) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 11274616856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 909801897895477256) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 8707691942095406694412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 927833893154439208) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8265105201110486532124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767885) (lf 122607894986800) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245757) (lf 127553281785876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 900827140340645946) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 113261912113206) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 15571083368) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 120957285662756) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 107763280150566) (lf 155655)) (node (lf 15100813457) (lf 119859854393420) (lf 15100813457) (lf 15100813457)) (node (lf 12101532530700077023240) (lf 131954818023496) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129454243913) (lf 81372987424776) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 110510650499207) (lf 3195229) (lf 990900775847247920) (lf 110510650499207)) (node (lf 128105521160357) (lf 109960827043856) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412365) (lf 1080977167783411788) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 107212048007184) (lf 120959433146436) (lf 88520417976457)) (node (lf 62125695639569) (lf 963870381587218456) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470204565) (lf 14966423564) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 115458116829196) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 7822257249148155150376) (lf 16980091037) (lf 16980091037)) (node (lf 139103053717661) (lf 1062972119552196658) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056415) (lf 8117333094534983532580) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 11408900138) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 981901280086278228) (lf 11074289796) (lf 11074289796)) (node (lf 99740291233317385855918146) (lf 138552290541646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803241) (lf 91268592222216) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033517067) (lf 3178857) (lf 1098993765584617520) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8855337954478412857360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750363153) (lf 1117024657037197388) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175186152) (lf 747674507178983436) (lf 16175186152) (lf 16175186152))) (node (node (lf 12013723795) (lf 107214866432024) (lf 1062960569982255178) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1117024657037197336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 945846088077295652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615731) (lf 8560027921910960783380) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1099000917779185732) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 97867541135396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 11409162282) (lf 10000375941)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 138553498501216) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 74772159791112) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3342709) (lf 108863999754296) (lf 86321394720907)) (node (lf 4094042125) (lf 8265123208911926280208) (lf 4094042125) (lf 4094042125)) (node (lf 102158438020456222074355730) (lf 9298167937122211463254) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 882782497342357516) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 120960372670546) (lf 954848892909928580)) (node (lf 66524279136281) (lf 7600959364060951412764) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 14966636582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1098959680723877908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 136351119769646) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1099000918181838922) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 9002893903664964468772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 1044936275599491120) (lf 11208302727)) (node (lf 57727112224777) (lf 6420223621556246741008) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1117002666804346952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16108069098) (lf 8560172030501967134728) (lf 16108069098) (lf 16108069098))) (node (node (lf 11745222795) (lf 3383707) (lf 891820483728162884) (lf 11745222795)) (node (lf 131403384971407) (lf 927833887449874456) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 14966390792) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754132) (lf 8560136003903971360780) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 18143619751945) (lf 1080956280485314600) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399583387) (lf 8855220874082240544808) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 122609103093808) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664527069) (lf 747687701318516772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 123157516910646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 16376389748) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 9003001990056021557284) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1062940778772955174) (lf 1204357)) (node (lf 352291) (lf 131954482479180) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 14227767372) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 6567779555349635563528) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261111941) (lf 3375457) (lf 13556596784) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 117657408552976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843434569) (lf 981901273039798348) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 6125057699778824273932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970662170760) (lf 963877532305375248) (lf 8707854102468317904964) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 927851479636181016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 882786897200971796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 129751768203276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 12483584058) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 8265042157312772997160) (lf 516143) (lf 516143)) (node (lf 1135030266232520860) (lf 1004418178241675324) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 137455464202462) (lf 828752495148138532) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1098971775351783466) (lf 2483101701)) (node (lf 56628540153895) (lf 1135023667417153620) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 131955623329876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 7231889363602151653384) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3244397) (lf 16375513136) (lf 13624254603)) (node (lf 4094042155) (lf 981863889644388368) (lf 4094042155) (lf 4094042155)) (node (lf 101553310987325458780586000) (lf 8265105228598277226574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852679251) (lf 8707610877302113878028) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 113262784528408) (lf 129755928952906) (lf 14161436819)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072629275) (lf 990882084351082532) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332411) (lf 7231889370199221420052) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506572230805) (lf 15033172003) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 9150666016837537234984) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 1004418178912763974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 8707691955289546227748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 115460130095146) (lf 13221666949)) (node (lf 57727112241189) (lf 1135043458626453624) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 7600959378354602573878) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1062924286098276360) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 3424633) (lf 127555697705016) (lf 79174300680324)) (node (lf 7315365925) (lf 9150666003643397701648) (lf 7315365925) (lf 7315365925)) (node (lf 120410819158163) (lf 9298240000213807661152) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867109) (lf 9395634188) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 116558702747780) (lf 963877533110681628) (lf 129757136912476) (lf 116558702747780)) (node (lf 16711622839) (lf 954848888547278876) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1004410480452206634) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 108861583835156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615890572) (lf 107214598144054) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848834) (lf 8855337970971087274030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 9002902910864219226148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 1044938474622779440) (lf 11208417415)) (node (lf 57728185999369) (lf 756683907336044560) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 8043735289215570313288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 909801896888844296) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3506559) (lf 909834882237677636) (lf 13892968591)) (node (lf 130853629149326) (lf 11677319192) (lf 130853629149326) (lf 130853629149326)) (node (lf 51132995510293) (lf 765688908842614796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 8117450174931155845132) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126003273486450858) (lf 11274911784) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718556701) (lf 778288) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 91270471270436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999887088542466190) (lf 109964249628744) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 44535120453701) (lf 12482871354) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 6124949611188743929864) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 93469628776486) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 134151559610406) (lf 1204359)) (node (lf 1400995) (lf 963883583041880142) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 16643981388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 90169080578056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 655408) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 136349106503696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434513) (lf 1135023662652096588) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 6936714439023520940044) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 909835981749305414) (lf 3422724115)) (node (lf 133603213598867) (lf 131948912148504) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 1099000914557960212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 8707908114877520871436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069845) (lf 13423370312) (lf 51129237069845) (lf 51129237069845)) (node (lf 12617973920) (lf 1008898681950797864) (lf 12617973920) (lf 12617973920)) (node (lf 794719) (lf 1004413780731969604) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 909817289648767012) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 882798990822244394) (lf 4630618117)) (node (lf 96218610196615) (lf 1080981571400237142) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 131955757547606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 8117333079141820743688) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3441009) (lf 1062977062656868400) (lf 13624369291)) (node (lf 2885984269) (lf 7822347307946563190800) (lf 2885984269) (lf 2885984269)) (node (lf 101553901350691461164236816) (lf 9150666037728258162766) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7718199347) (lf 7231889365801174908940) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 131954482479128) (lf 9003074068540780544074) (lf 46730922074131)) (node (lf 135801968418983) (lf 113260167282716) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1004396186532397094) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 9002776801278559600660) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682645) (lf 16107044899) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095008) (lf 1004423676470984774) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408145) (lf 103365099356196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 134151828045866) (lf 2617319431)) (node (lf 31338833174537) (lf 79169937670160) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 9150666024534118629430) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 8560117987306438590472) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3539321) (lf 8707746011679214305340) (lf 1171471)) (node (lf 11068532865974057386020) (lf 819740897712504856) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 8043744303020015894674) (lf 74771018940424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 1098955282677366796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838675991) (lf 11275624488) (lf 9003074078436385194076) (lf 5838675991)) (node (lf 1531963) (lf 1080949679992700956) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 990885382885965866) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1044916484390387732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1008906383028650038) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 9150666020136072118318) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315726437) (lf 1099000918718709842) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 990882084149657636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209159) (lf 3408215) (lf 107757508788272) (lf 40133852209159)) (node (lf 89464347826477860678565896) (lf 8855193839290336739344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532717199) (lf 8265123239698251857992) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 120955406614536) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 8707773037675025088580) (lf 44531361882121)) (node (lf 3288719377) (lf 12214255640) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206611) (lf 846753702135431180) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 909804095912099852) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 878304193596047406) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 119858042454056) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 129757338239024) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 765702099828031524) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 1008916278633300040) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 123157785346106) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 7231754255613330292744) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 91264834207782) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 101166210285606) (lf 155653)) (node (lf 1319069) (lf 117658683621452) (lf 1319069) (lf 1319069)) (node (lf 57729796874249) (lf 116561655005256) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 1098986069003108400) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 9150368766067990708240) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998018190) (lf 963883575726948428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 666609713886167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072136) (lf 878301992559493136) (lf 1062957271447371844) (lf 82209907429036952849072136)) (node (lf 3288670225) (lf 16107044888) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206597) (lf 945832893937762316) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 9395896332) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 819747496258879528) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218709) (lf 122607492530226) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138689183988937637950) (lf 7305676355290286866468) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3359035) (lf 891806189405732906) (lf 1597579)) (node (lf 10773348921001831055364) (lf 1080977173353726030) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829174317131) (lf 123159127523406) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 747672308155727880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3260771) (lf 14093533232) (lf 2885787659)) (node (lf 129204361715851) (lf 7822320286348798918672) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750395921) (lf 1135026961187029068) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 8560027917512914272268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 1335320) (lf 134153707094086) (lf 10403094675)) (node (lf 1499191) (lf 1080983764853276696) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1004411579561197604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708339384) (lf 7231862348601457147924) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 51131384569869) (lf 14227767331) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 8855364989270316662824) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 1044942872669577284) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 1062939679261065252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 9002893906963499352106) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1135026965952036954) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140427) (lf 138553095848026) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040960235) (lf 846751500763267080) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3178869) (lf 103366441533496) (lf 42333143965709)) (node (lf 4094042149) (lf 8855391997673941401616) (lf 4094042149) (lf 4094042149)) (node (lf 102158438020456222141603906) (lf 9150593983432754987092) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 9002776796880513089548) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 10940022812) (lf 15838576720) (lf 117108525670547)) (node (lf 1515577) (lf 136349911810076) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1004411579695415334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 990873288056373268) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730837) (lf 16644333688) (lf 121508719730837) (lf 121508719730837)) (node (lf 109964384813188) (lf 119858445107246) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 8117450188125295378468) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 1062947375842476080) (lf 4765048839)) (node (lf 57727649128485) (lf 85771570872336) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458639373) (lf 981894675969966152) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091627) (lf 7305793433487435923464) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3441021) (lf 134153036005436) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 837761893560287256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 1004413776705437704) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 9002839847275296391180) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 981891932425502760) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 107758515421232) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 116560447045686) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 15838576735) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 127554355527716) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8560172046994641551398) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 123156241842252) (lf 1843361) (lf 1843361)) (node (lf 128106595147973) (lf 136352864600136) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 6125057697579801018376) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 110512261111943) (lf 3244381) (lf 1044943972181000240) (lf 110512261111943)) (node (lf 128104447385737) (lf 9664299024) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434573) (lf 1117005965339246668) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 927831143100301328) (lf 127556503011396) (lf 720655664502898824)) (node (lf 11216124826914795094032) (lf 1008906378532012056) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269653364932) (lf 990868890211549196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926621122665) (lf 9002956940865608237068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 900812289551695912) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520916) (lf 1004418177973239864) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023663) (lf 8560054952304818077732) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3522875) (lf 990885382684278826) (lf 1089541)) (node (lf 1368103) (lf 1008922875703066708) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 117661971955796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789159081) (lf 8117315064743311228936) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 3211625) (lf 14764703792) (lf 9597722763)) (node (lf 1053944578863022218) (lf 9150485859658302554128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843385361) (lf 8265096221399022469198) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175169768) (lf 6936723446222775697420) (lf 16175169768) (lf 16175169768))) (node (node (lf 14161207443) (lf 109964249595928) (lf 8117513259410799607882) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 6420223628153316507676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1004418176631062564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 8707601874500905631764) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 14362632278) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 8265105207707556298792) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 909835982755938374) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326211) (lf 8560090981101837107236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 990885382684540970) (lf 11074117765)) (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 136355548954736) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 9127198728) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3252619) (lf 111063023042616) (lf 86321394720901)) (node (lf 7315365937) (lf 8855419019271705673744) (lf 7315365937) (lf 7315365937)) (node (lf 120410953392339) (lf 8855446081551400173658) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 891789696731316236) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 107212853313564) (lf 127557442535506) (lf 116558702747794)) (node (lf 66524279021593) (lf 7822320292945868685340) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 138550143057966) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 778320) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 891802891542118436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 1062950674377408560) (lf 13355786375)) (node (lf 31339370061833) (lf 92368640737296) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114897932) (lf 1135017065582264392) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16913375466) (lf 891787498379329544) (lf 16913375466) (lf 16913375466))) (node (node (lf 13892706443) (lf 3408255) (lf 108864805060676) (lf 13892706443)) (node (lf 131403384938639) (lf 963862685005709336) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1099000913752653832) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105300) (lf 7453367388276404027404) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 31337759285257) (lf 1080971124227833896) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 100066832859176) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 6375997488) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 6789149506826970382372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 1080971125435793466) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 131953610063926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1062970465587028060) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 120957419880486) (lf 1335429)) (node (lf 417827) (lf 136352529055820) (lf 417827) (lf 417827)) (node (lf 127556839325892) (lf 14630469708) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500509225) (lf 6789140484234552836104) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261177481) (lf 3408225) (lf 990902974870536240) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 119856431841296) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523123217) (lf 1008922871206674508) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129454063665) (lf 6272631652368769122316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87970662154376) (lf 981891930814890000) (lf 9003002007648207601732) (lf 87970662154376)) (node (lf 102816619585683) (lf 1008916274136809496) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 945837291984273428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417144) (lf 134149814779916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 13087752250) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685090977) (lf 8855337967672552390696) (lf 12685090977) (lf 12685090977)) (node (lf 1135028616763703452) (lf 12617244732) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 846766893926055972) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 101166478721066) (lf 4630585349)) (node (lf 56628540203047) (lf 981902379597906006) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 136353669906516) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110232232) (lf 7453250292487068925960) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3285391) (lf 1044956066809086000) (lf 11476787339)) (node (lf 3288686605) (lf 1008885487811264528) (lf 3288686605) (lf 3288686605)) (node (lf 101553901283135817486237712) (lf 8265123242996786741326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852679219) (lf 765688905688498188) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 119859854393368) (lf 134153975529546) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 7453250299084138692628) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186381) (lf 15033720928) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 9298239969427482083368) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450596896) (lf 13288333382) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 9002839860469435924516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 120957688315946) (lf 13221798021)) (node (lf 31339370061863) (lf 756683904919994384) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 8265042165009354391606) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 6936777487219280986120) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771571798154) (lf 3449251) (lf 129754720993336) (lf 85771571798154)) (node (lf 7315169293) (lf 9298239956233342550032) (lf 7315169293) (lf 7315169293)) (node (lf 133605361377491) (lf 122606552866852) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 990868890009862156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 981891931620196380) (lf 134155183489116) (lf 1237015)) (node (lf 136901614297257) (lf 963856087936237596) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555816989) (lf 1004418177033715754) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 111060607123476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 927848737836482614) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 954858784151928878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 14966997074) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 111061680865316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 1062952873400696880) (lf 13355901063)) (node (lf 89462576903014139050622984) (lf 7600815242275805528080) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100949364644900102929432590) (lf 8265096218100487585864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 9127460872) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7748542345840383574084) (lf 7600842263877932630150)) (node (lf 130853629116558) (lf 95662612267032) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327672045589) (lf 1004396184787566604) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 8707745985290935238668) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 11678277678) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126003273486450842) (lf 113260972589096) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718491165) (lf 1826864) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703804) (lf 8117315080136474017828) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 927851487487967304) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 113262180548666) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 630578717843881992) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 828753594659766310) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 8707908129171172032550) (lf 1335431)) (node (lf 1466531) (lf 981897981551394894) (lf 1466531) (lf 1466531)) (node (lf 127556839325832) (lf 16912449612) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803303) (lf 8117306057544056471560) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900812293645844612) (lf 3514795) (lf 120952453726256) (lf 900812293645844612)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 981902372551442508) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279995991998988336) (lf 7231862344203410636812) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 13288210502) (lf 5570207763)) (node (lf 837769598262853778) (lf 1008919572671741976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 1004396186398179364) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 6272631656766815633428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143888187405) (lf 1335372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1540256) (lf 1080956277062467624) (lf 1540256) (lf 1540256)) (node (lf 778331) (lf 945863680263340100) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 90165322580004) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 107763548586026) (lf 2483200005)) (node (lf 127005338443943) (lf 1135024766928781398) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 136353804124246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 8560054936911655288840) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3457393) (lf 1099005860212703280) (lf 13624500363)) (node (lf 7315218469) (lf 8265069165716397735952) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 9298239990318203011150) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 765688907835981836) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 138551552344088) (lf 14093533264) (lf 15944596496389)) (node (lf 1107986675685277862) (lf 116558702215196) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 122606686961702) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 846758097833033748) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638221) (lf 16107462768) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115941660810297348) (lf 11677564974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101313184) (lf 122609103142986) (lf 15101313184) (lf 15101313184)) (node (lf 3440913) (lf 8707709969688055742500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 9003001993354556440618) (lf 4764803079)) (node (lf 57728185999399) (lf 1080943082922508304) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625501773) (lf 954865381221695546) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194637) (lf 8707691939896383438856) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154255887) (lf 3187075) (lf 12617121852) (lf 3154255887)) (node (lf 11068532865974057336844) (lf 85767007469592) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 8929188018558074372242) (lf 74773166424072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 7231952416195958210572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 13087604776) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 1134992876326453276) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718605901) (lf 1062972119015325738) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 1062930883168305172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516119) (lf 1008913531129298998) (lf 516119) (lf 516119)) (node (lf 127007486189767) (lf 102266795671606) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852597349) (lf 14764728412) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 1044925280483409956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 13153894448) (lf 22541666230281)) (node (lf 101716168335525) (lf 9150341744470226436112) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532684431) (lf 8855419050058031251528) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 127552476479496) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398541) (lf 9663963152) (lf 9002920942854914785348) (lf 44533509398541)) (node (lf 7583703087) (lf 13422362648) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 1004410478438940684) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 111060070252556) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 900827139535339566) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 123156577386536) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977949) (lf 134155384815664) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 6567806592340562624548) (lf 1056879) (lf 1056879))) (node (node (lf 2214797329) (lf 1008916280780783688) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 131953878499386) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7305541231908302716936) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 11140464678) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 8560118003799113007142) (lf 286725)) (node (lf 15100813469) (lf 117660831105100) (lf 15100813469) (lf 15100813469)) (node (lf 12101532530700077023300) (lf 119860189937736) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 108857020432432) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 100065222246416) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 981897974504865868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 6789068428839538032652) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849055752) (lf 900827137522073616) (lf 1098986069003206724) (lf 82209907429036952849055752)) (node (lf 7583703081) (lf 16643981336) (lf 7583703081) (lf 7583703081)) (node (lf 121510330671253) (lf 1004418175020449804) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 990868890010124300) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 8855256902879259574312) (lf 16980091067) (lf 16980091067)) (node (lf 123709890928797) (lf 11946156082) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056439) (lf 765702101975515172) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3391803) (lf 909820588183650346) (lf 1335443)) (node (lf 11275640994) (lf 1135020368882270286) (lf 11275640994) (lf 11275640994)) (node (lf 58829979623499) (lf 131955220676686) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5033271307) (lf 3309923) (lf 990907372917112880) (lf 5033271307)) (node (lf 837765199679471754) (lf 8043681215233716191248) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418129) (lf 1080987063388209228) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124990184) (lf 8707601870102859120652) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 1597464) (lf 13556645962) (lf 12013707411)) (node (lf 31339772796967) (lf 1117015860944044056) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 909817291058266148) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905574121656) (lf 90169885884436) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 85835946946058649289785356) (lf 14228414548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 8043735271623384268840) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1062957271447494724) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 6936777502612443775012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 891806190077001770) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 131956428636256) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 882780298319101960) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167521805) (lf 3277173) (lf 107764488110136) (lf 5167521805)) (node (lf 3288637453) (lf 9150539902853831098384) (lf 3288637453) (lf 3288637453)) (node (lf 102158438002440724053245970) (lf 8265123247394833252438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 828739301008605196) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 10469531676) (lf 16375513168) (lf 117108525670533)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 1004413778718703654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 1044916484390125588) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 16643981379) (lf 121508719730829) (lf 121508719730829)) (node (lf 954873085387358340) (lf 123156980039726) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990887) (lf 1044946171204460618) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8560172045895129923620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3260753) (lf 882806686598234160) (lf 9597689991)) (node (lf 31338833158153) (lf 7379400270195359711248) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 1008916274136842312) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 882780299124572168) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11745239183) (lf 3506557) (lf 8707908141265799938108) (lf 11745239183)) (node (lf 96218744414351) (lf 900812289282998296) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 1004418174752014344) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105330) (lf 7231970430594467725324) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14429905047) (lf 1008898686447255592) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 95668786282536) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 122608700391472) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 134150351650836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826977) (lf 954870335869190202) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 117659958689846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 15839518828) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 129753378816036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 11140726822) (lf 1106053)) (node (lf 303139) (lf 123158389325900) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 6272631650169745866760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92918464454789) (lf 3277149) (lf 1062958370958917680) (lf 92918464454789)) (node (lf 128105521160329) (lf 113259361976336) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523155985) (lf 1135020364117164108) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 8559955859918876213260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 927848735286345744) (lf 129755526299716) (lf 720655664502898824)) (node (lf 1466419) (lf 1080963973643681816) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1062972117002059788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 120955675049996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 12215148598) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 7600959370658021179432) (lf 516155) (lf 516155)) (node (lf 1008927827197329564) (lf 14966784056) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023647) (lf 8707628904894762926116) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1044928579018031146) (lf 872488965)) (node (lf 30239724216359) (lf 1008922877850550356) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 119860995244116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 8560036922513145774088) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403029131) (lf 3228009) (lf 15570108464) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 927820693310636048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 8855392031758801862734) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 91268860657676) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 10939367448) (lf 9002956974950468698186) (lf 12013756563)) (node (lf 101717107957927) (lf 92369446043676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 11006631972) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 9002749779680795328532) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 1004413780866187334) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3482023) (lf 101166076067876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 1044928579018293290) (lf 13221601413)) (node (lf 31338833174565) (lf 1117024662070427760) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 138554572243056) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 990866690986606600) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3375481) (lf 12348686392) (lf 702640716170477700)) (node (lf 7315267597) (lf 8855446040869469945872) (lf 7315267597) (lf 7315267597)) (node (lf 133605092925651) (lf 9150593986731289870426) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 909804095509233676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 927848736091652124) (lf 134154512400466) (lf 116558232961156)) (node (lf 1405189058262908968) (lf 8855337961075482624028) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 53332555817045) (lf 1004400584847409194) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558125) (lf 103364025614356) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615939724) (lf 878304194132918326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687899719) (lf 7379517380278345973806) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 1826896) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 108862657576996) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 12616958000) (lf 11208351879)) (node (lf 57728186064937) (lf 6862945479326081286160) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523139655) (lf 8265069196502723313736) (lf 44535523139655) (lf 44535523139655)) (node (lf 16913400045) (lf 108860778528776) (lf 16913400045) (lf 16913400045))) (node (node (lf 11745222791) (lf 3441023) (lf 8560181070686570725444) (lf 11745222791)) (node (lf 96218677297294) (lf 1008898681950502936) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158293) (lf 738667311078342668) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 882782498147827724) (lf 2023543) (lf 2023543))) (node (node (lf 10330320810210796666888) (lf 1116999921246863400) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393243) (lf 102265856147496) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556749) (lf 14965932080) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664395965) (lf 7231871364596804927524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 138550679928886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9003056033251550101540) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 127554489745446) (lf 1597573)) (node (lf 1351843) (lf 138551552344140) (lf 1351843) (lf 1351843)) (node (lf 110514207752328) (lf 15033172044) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205487820872) (lf 7231862342004387381256) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 756683911430455428) (lf 3440993) (lf 1062960569982206000) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 123154966773776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192783) (lf 1080980466318344268) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 738667307924226060) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 8707908145663846449220) (lf 1204243)) (node (lf 133603213631667) (lf 1080973869248479256) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653250196) (lf 9932890132) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554793) (lf 8707854071681992327180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 13423108168) (lf 1286173) (lf 1286173)) (node (lf 12617973920) (lf 927833887450169384) (lf 12617973920) (lf 12617973920)) (node (lf 1135030266232471708) (lf 14966816828) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067569) (lf 882795691481890852) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 846770193803214890) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1008923975214694486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 138552693194836) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117020816129196200) (lf 765686708812726280) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624270987) (lf 3375473) (lf 1062970465587003440) (lf 13624270987)) (node (lf 7315267627) (lf 1080943082922934288) (lf 7315267627) (lf 7315267627)) (node (lf 101553901350691461298487312) (lf 8855446074954330406990) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986896947) (lf 6789167508031340363788) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 123156241842200) (lf 8707854105766852788298) (lf 1220629)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1062972118612672548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 8117333085738890510356) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 15033172035) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115943860034904130) (lf 100067235512366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101313244) (lf 14966898758) (lf 15101313244) (lf 15101313244)) (node (lf 3293449) (lf 7231970443788607258660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3359055) (lf 127554758180906) (lf 1105927)) (node (lf 26940786663433) (lf 9663873040) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 8265069186607118663734) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 97865662087176) (lf 1941613) (lf 1941613))) (node (node (lf 85771370446980) (lf 3473785) (lf 134152767569976) (lf 85771370446980)) (node (lf 7315365901) (lf 756690501989793816) (lf 7315365901) (lf 7315365901)) (node (lf 133605092909203) (lf 14965792816) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316500) (lf 1044912086343614476) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910023) (lf 1008913529384468508) (lf 129757942218856) (lf 1677910023)) (node (lf 16711622825) (lf 981870486714155036) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294605) (lf 11409285162) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 8117477200926966628372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 954870335600754742) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 1080959575597350958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 990907373118521426) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 8117477209723059650596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 891820483057057840) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 7895963147455695224848) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 131405532717255) (lf 9150539933640156676168) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1044909887320621064) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 107212047581200) (lf 111063828348996) (lf 1187857)) (node (lf 1071952929991475342) (lf 927837185984806936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 76972189679628) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 9002893890470824935436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 116559507521576) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 105181121531399715726983244) (lf 120952655151152) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1139548161054572732) (lf 8560036937906308562980) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830105) (lf 981894680869027912) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 116560715481146) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 882796790993518630) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 828755793683021866) (lf 1597575)) (node (lf 1351717) (lf 1008919577168183374) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 116562057658446) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789404873) (lf 8560027915313891016712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294115631238) (lf 3539297) (lf 127550328799280) (lf 900812294115631238)) (node (lf 3959808043) (lf 7379517363785671557136) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418185) (lf 1008923970718318668) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991730552880) (lf 738667310071709708) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422773267) (lf 107212852920344) (lf 115462009143366) (lf 3422773267)) (node (lf 1089973376620322978) (lf 1080977167783411736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 122606552743972) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437736) (lf 738671705970737172) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537050976269) (lf 1597516) (lf 33537050976269) (lf 33537050976269)) (node (lf 1507488) (lf 1116985074618302504) (lf 1507488) (lf 1507488)) (node (lf 778327) (lf 13154115652) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 11006246948) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8117450191423830261802) (lf 4630683653)) (node (lf 100617059360903) (lf 1008926174237950042) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 123159932829786) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 8707628889501600137224) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3482023) (lf 1099008059235991600) (lf 1155085)) (node (lf 4093992973) (lf 8855364976076177129488) (lf 4093992973) (lf 4093992973)) (node (lf 50033618231379) (lf 8265105231896812109908) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 93467883945996) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 1098993765584617552) (lf 46731190542357)) (node (lf 1107986675685277846) (lf 119857237147676) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 1004400584578973734) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 882786895388868628) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 16107044931) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 113261375242286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 9002857874867945439268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 57727112241161) (lf 1116971880478343184) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140365) (lf 927851479636213832) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 7231970428395444469768) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301739535) (lf 3219847) (lf 115461338054716) (lf 5301739535)) (node (lf 1433647) (lf 1080949679992307736) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 882780300131205128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 101164465455116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 878304193193394216) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 8855364982673246896156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398229021) (lf 1099000916034355242) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 115458653700116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 1080971125167358006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 109963377180726) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 14967079004) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1062939679261327396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 990899676335603760) (lf 40133852274697)) (node (lf 92919941079177) (lf 9297915697060171284496) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770998051014) (lf 8855446071655795523656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 129751499767816) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398537) (lf 10939924496) (lf 13153992772) (lf 44533509398537)) (node (lf 26941189333009) (lf 622616) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319301) (lf 891789698409218060) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 8117477196528920117260) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 107214061273134) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 131952670539816) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 1004406082942500914) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 6789167521225479897124) (lf 1007735) (lf 1007735))) (node (node (lf 6509830169) (lf 1080973874818842696) (lf 6509830169) (lf 6509830169)) (node (lf 57729796874309) (lf 136351925076026) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 990883183661023270) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p31257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e08d927c9be72c1c3d88b45138a2e049178a9b00fa37ca952c30b05fe31348d28bca9be7484c11480471be54a8e3e488c8a4f719942ec4191a50601ac93d41538322054a176c79305da07ca950c0770c0e0fba94fc0ef01d600aa1dec3a307794a7600b9190a537172400f8244a41b16142dc5071894648320cfcf4520e2067c76a5299a53213bc2758f50a5333d7c27b9108a52f039c8d25295808e464243dc79d0b3e4a4c25f887f110223ac471889310f616c40ea85188fbb1e742b3928703f6227c0d588310fb94a4e0c08737097e14d2948c73f06e516d62cd85b4a51f01241e3528d8bfa18da945c67b0cf21762944c89711a7235446952878b3607ec2b385b0a50b17f4319528380d64a060228096a4ff0e8c01f8139077a0c449128832a4fb0e8c01f814124820ef293dc02b0406038c0c281f29b570ec41d585129a37346c6ed84ed1b5549e68f791070bb149de1d786550bb138a62e4801f048d381e023806b012d37ce7148e07033e37ca93ac055079149ce00b801f012d49c6883926aa4df006c04b526d9fc213947e1526b80d6091a934c5a50b4e1362883c6050c021e4a188c21506210b5e16682d71d2d43f639f837489bb0ec426e47b7916222443db50f1a1e243f42379106a4cf08642fe8242a4cb1cfc1bb41cf830e073a931c655017a0ab21cbc205072d49862ef861aa4bf0bc492ec6870d0617621dcc3a307712d2655080c31691496620183f72241495e76f816d1d193c5e92b92591de6113478b5259a4ae49642258ef4a4b7100c2ef83bca4b3114492bcf011dfe118c776525588be116c22490f8a4a701440a452518f0e1c92927c6bf0d860de2926c453089e444a115c2170455492e2f283bea493224441d524780aa08a23e4c8910f9149161a686d68457013411552438eda1b9a920c83d0f9720bc3e5523f80aa464291ec5c50b8e1d2a8bdc60722f548ee2fe9208a47308341ce52378cea0e4c18180dd05c548d60738110a4670e2c1ce52318b361e7c25785b2a45f08241ce522d874611642f283baa45748243c95229875a16a42d383eea40b082c90252278e361e4a912c8dd1021488e10b8051045148862d1820d0b79487e074810ea43b04cc270432b87220caa90dc7b51069486601a83baa42f0eb403880f307dd485687f84671e09484e0269190a42302cc21d520f8b4e45fc015818303e548362578497155d200e4758802a41722543ebc8e30fad482639d87390bb1481e104920581ce044a06ccf9d1ff6094472540d581aa004406c424584320912901c0b3087945ee10c917aa25742842269090a20b0d4c1cf4efb9df6441477790f29df73bec227844d1e113bee89584671df548063718632a3ff1c7431951fd83b6040a08ac20902293bbe22a844d1ddd46662d480f3233147ee059843e89070eb417a848300ee0fba8fcc74109a2151a8fbd1f7220a119478451f788c611a47774f079e0e45242339100a3eb1924335489b913a226a8f9c209022547c63a391ef8cf21e4a8f6c5a30b0e16e28f5c053078947a6106839ea3cf1b34099832083a7039c104810c83a307440f081d2a3cb13dc08d8142844b178411251e38bea01941ec51e18fd21ed646f87b4a3bf19fc35451dd809605228edc20b2341433e23790cea3b3071c06b51d7841e08928eac87911d61f328e9c7a310651f1e3a884f50db11ea641c87a90f8e050a8e8c36b03e5473e41b88b3919a22ca8e6c1bd0216033a8e5d035056241a28e4c7530db1471e1329068a38b1ea446386d8a3870b547d751c18e0e059c19f484f909e237441951bf8032004404c51bd8bd200fc27b83bea3771a8c3c951b989de04740a151b78e0e059c29451b583f6077c2d887df11d6224a8d9c8b50f8d46c638b8792a35f013c1e251ad82b61bc40b9871523571f4c44e88d8a35319f435451a783ca078c17a878d0681469633f82f4a3470e440ac86f3065a1c5440c88eb119d054e39e8546829b054c009814c814302c4067409f8142003c04f51a18b4616f28cac3af2329467e2fe8285066a01cc123519d824605228cac655017a10f2003c74706e5001600380052329048e092812303e5466e2918708a317204446e88c48fe3462c3f851998d12120a8cbc5a90d12121a8b8c21d22e1465635a8310a32716a424148479122211a41fc8dd109d1e8e3d1883ea323085c114518f800e00042f98236a31b20fc8c5c8dd115546261d59188915b210442848738f5221ca3d3c7a7115921063d388408fe7237c3f951898a160f228c3c79b0e25461646e87f0a307085c115518191321efe45f87bea2ff05840b2802a82bf058c0af802aa2fb1cf40c48546a2f701dc1235179870a1ec6102839c8f5f19d4251879f0b3a037410085b3112622643d887af10fe1efc45e85370206115434e51778112023c01551759d863ad416a90309d870b2416382b11d8545ce7f38f9f059e3a828b8c1270d860c828b7c219003e1724124516d83ca07ac0e7516b889614c45055165a2ca458c8b3916998ce12bc55051678952124c6445165a2ca329c55b84ab18d1459655e8aab98fe12945554abd893a12842448abca2c7127c251848d18dd4586037807303e5457e02783c89c0b457c702802f00663a0a702d15f1c0a00e46f7515f806200dc01e8df085830b0416682d31ef54576789846522a5) (ReplayFast.packedGroup 6 0xe7c1048305153547de1ed852aa3df19f435551e5818e306a8e6d247189146d62b692b4a347129460d4005844e00127dfc67f05e100167cf80051f4f08b45c08f0785f20c1c1828bcb189a4a5c54d427782661b341914005868a001411382769ddf01f45834277a5062e045838fbf072a0d1403c8b4503ee31445c0837b234231243cc856d256a225c44a87f9118e09dc2ee85db0eb923d610c927891e7166c8da47af8aa21eba478c2191f4d21ee378887a91df086493845b18f3a16c23e3c5e30f8d23ae1a591a291c747dc78348e18b46483246fc59d2525237622a924c91ab00d492d473b8e7647ba1e4c3af07910b5e16982d6919b086491d48bf8746492a44ec3a32431089610782249123111c777488780864732418c03f23c90b8e1c982e288630e9c21845b38b3616ca1e9c3a507a50f661d283d8865b0e441964237842208da217c3a7085d0b961c982e48627085418943bb87460eea1dbc3a3076d0efe1d183be898f0ea426343d5874a0f521ebc3a507ad13161d484c489970ea426545378b3a14da239c5a108e51f8641887e0905b20c4416481f9062207a405c8311015200641888008f8720c43e141df913a077a3edc89d0fb5217e44e885e905f227444347c1913a1f023e9c89d0fa50036417800c8fdf20bc3f747b9905e1ee240bc82f102d1eae44887aa90d322444344875912221d245ec8bf1179217645f885c909b22fc4264807917e201a3fdc8bf0ff521f646a887c9097235442548c791c62382440c8e3110121564718854904f238c41347ff91c61ffa452c8eb11491eb647587ac90ff23ac43f487991d621e242bc8eb10ad20964758824903323ac40c48b5916a231a447c8b5111d2236466888c90cb23344324853919a214a407c8cd101d218e46f88629047237c41148a191ba22823d0c8dd0f4121b646e886c8f0b23c43c248ed91ea1e12474c8ed0f0922a64798784914f23bc3c248a591d21e122e1c8a50b85228e45185c2914322842e147e59152170a3f1c8a70b85077e3f181de8fc31f940ef47df8fc2077a3d6c7df03bd00363d6800c8f571eac00647a58f4a00323d0c7a100194ade029850725410d7e1c7835e86c30e3c1b04363871e0d8a29ac59d0a6914662cf85188a37167c28d44758b4211d28b3c49f22cd10b61d3842c88570e9c21544c98752132295ac59b0b6116b62cd85ac8b5f166c2d741538b4a054a959c27f25294a3e1d5928e9c0f09fc703526b843249aa8afc3ab22bd49d61d59274a4ef086c93b5231840248c2952c209246948461d79210a43b1b3490e51fb875e47ea8dec3a3237947b610391eca4070ebc90151e3874a478a8f5c3ab23d546be1d591aea3f316948fc517d8b0645f2113c217044d121e2d48486854f086c15342ab84360aaa154c21b05510f1e1d583c6878b0eac1e245438b4a150a950c3ab07910f0e1d583c288830ebc220443b875e10ea21cc3af087112062d4848088ff16a423f44858b52121226cc3b109b1091e10c824684870864121424984320922156c21b05590c7610e831c8643087419044e18762138226dc3b109b5090610c824087db0eb41f6452d8b4e14b2295c5a70a5514a62d38528863f087418f4323843a0c8a157c21b055d0fbe1d683ee87d70eb41f543e7875a0f9a1f4c3ad07d110f61d7843c887f0ebc21f44df8762137a292c5a70a49149e2d385268a9716942a545478b4a151a2a2c5a50a8915262d285488b6f168c2db45bb8b4616ea934c3ad2541498e1d892689c53086c93145d78bae38a2919c205246546de2d391b6a3cf08748f3519f8432467a8c4c053231116f62de928386b20e549418b808b7b2c1c7b98359072a0cbc6988b4503ee0dec628872b0b7a31242cd87990ada16c47d588950d6a238c4708758800b4a940028fae8b7319fc3554191822601bc1224005800a0e541ac92a503222e042dc9283a5062a6c1828f9ea50734c47b98f9f066a0be493fcbcb01ce07cc0da81108b732c1c5a285b9186a04fc79348118086025a2dccc51160e0d641ca8b451ee60cbc69885b909c60c947938fab027249fc1888fc31022141446e8fe9118a1b5a0c8c1911eda4a0c957c209073d4a0e58392831701491e2b48c1a939305c44e2c8970fa323543e84191872a0d644e489c517023efc0228d31248e05247b983350321491e69880451702006c091809701ce2f2c17c8f9e9f7f3edc7cf45b99fc616e49574fb785f20c145e5920715353e9e12082470c020bca791c5751835397e33f82f29cab07c43c94e0985de03bc0738096800b00146288fb71f7537ce01f83bc907718cc114c5c70dcd001600286ed09c627145c08c510dce491c36186bf0452488c0238b07245e2a6c1cc839d00fa0d640f08205064a0dd45a28bff0702382472f927f1ca900166288df3254a00141cc8b0706b20c941978fb71f7e3c8c7d3811b0622204446e88c50dae04fc41d47f991aa1fe2002cb07170200141cd820925074a0c54d807d1c2900160028fb7870620ee3d88b44800b0d6419783251f7e3e9c3d8814d09c61b5c46288c911ba2244408883b062200141de81171f6e014c0a4481b91aa206a958c06f03e54abe2b68c48a55b19fc35352a5938a089a6f9cf731be601445c0922f15362c1c03e839d03ca08140a492a50036025c71252ab8dae4aa61de92491191)) (q (ReplayFast.packedGroup 6 0x404e2a58549099a165a777ceef18a22d140028c1b25820e340648661041a47a41a89013153603547848ed105f62f2c33f86ab0cda0a1415182f0a027306c628866120264b140f580e30faa4b1a964ce9f1d7a0ac476852c78d5619b414785cd0e8e192c08a837901ae004c19052c582260a3c3ec50138d521ab48ef90a10cf20a141478bcb2026044c17080e305564142961c04b01a10c6e3a1818b06360de2960cc1b18a2313432c8eef168a0014337838d019208341cf92bf21423c2417e8bcb240a039c047828301ae0a8417752bf98362d140648a9b01aa0c2476c48e78cb21e5c2ba817f0e5e108c3ad88e70a6d3bbe0028c1b023231347778a9b255712842479283981a30a493fc62d23dd3bbe002820b18360464626822123d23bbc6068489185219f407486ab051e044a777c62d0fb31aac3eac6790cd904f608a8111012a03a409e42218d521ab433e862d027b30a42448c0c8233129c246849f153630a460680950416036e0748112800b088460d8eef244231242b581fb023204f4110800506f60e1c5ff80c902fa06b43ea87d90fae20943df88950b661dec1b1829d05620a7c5e5867f05e6036c073810315351eee0c0853688d705540f9422198a204641108385244231241bd8bff0e62306c1e8c7bb241908864e189c706f648846248c5102322d140028b810446088460d817b8f3207ec2b685b3112a231c42a87d71126215c0648661241a11b40d681af08d61d743c0872d0e5e1cac0ed817902f613dc36b88c5107e22843d0843107a211d2926c06b048904669108c49249a04f49108c49183608242458119185219f407484850d561044089524b97fe1cc460d920d8f3215a43308fb79f6e16ca8fed1fd035947962fe8244823330342508489153630a433e80e90d56046424251cd83121522783c60707d9239e41788e6986b037c339810504d61a7a3e0c76d0a2d1df60fd8c348d43064c3a485488d371e3429545878d421df434d413d983631340028b81027a31243cf84a30b0e31443e08eef87162d123e0c37b03f615ac2d988950fae3c1a2c3c4a30f3e0dec32c85690b0e16cc3ddc1ff160d161e44a8899118e22f43ad87810d3a099434b413d983631345c0813d0f82161c2c48b448b0f0dec8ed8a9b03f203142538eef0f761f5c1c3820d17fe161c7514eef9dde041a3e0c7c11183081c8d047c1989a306c62886590f2e04f45c0837b168a15d458381f723b62a6c06284a700fa041c3dd87c1118e23043ad87810d3904f65c0830b23b62a6a002c005071604f2791c0e705e516262c4827a986b48c43e7d20b03590d860738e5e827b2d141b08c49186a2e040028b4506c23124583813d1536306c182807d03f60dec25280c5020e1eec3eb8387035a05f45ff413d968a0d8462487cf186a0d846248b45027a0012783c38717fe0324751c17d035904f60fd8ea3027a16ba751c1fb06f622543eb838717fe05f40d680c918351f3e1b08c49168a30343e78c358ad6306a3e7c7cf186a306c7d0909d247e484c61ed07f08b63b5261ac36118922d145c08c1b044e3f6c17c80c909162f2c7518c29240e4664021887f8166035a3e7c2090f9d212e22c8eca8ff306b490585b28f9f00145a2836118922e043b887cf18361fe4048919101923e947ce8e97088e035c0598f9a8ff3044c08a80e9242630a42458f9c8f9f0c1c62691df05f22f2a358c73d0a91184e33983cd08e918363d088328b0f238461a85711835102e3eb87ce86c300145c0820d160e2d148ed88e1029a30d409f8a9b168a306c06280d5060a3a12060c1570b6900160028c51239a00142a680c104f7081c2dd42758cda4ab2002c0c1040a314413d8c490f322c1c0ff8005256a22544638893104a225c3fc87d11702020c060837b070a2ffc398875b073e2c1c5c0834506b205cc0aa81d902b60d841b18c3d061e0adc3838275045a0d0a13dc0c1000a2e04583808307e20e7c1ac827b08162a6c04f91e51c9e48fc2c38e47186a0ed460d440b8b46001406083f10b76071c0dc8587022a49c461a8c1b013a0ed402380491f2d09ee2d183051e0e0be454d833524fd07762d9815791362302060cb4518a23c8c0028b81160e2d140fb80c118a248340ab8c490f324ad444c87bf073e082454d84ab250505d634482f282af03048f4413d893a306a08cc5fb0c6d03061ca8345168a31441ac8f23000a2e045838083168a07dc628837b234231242cd8799256a225c44988950fa2212c3fc887f0fae231c0b9817502aa07640ee815b0232055c09e813f035a30f461a8707249614b41e580c10e56102c3ac875b04f61ac432b86090c26229462686710d4d102e1bd872b059e1d6a204c873107103064e389c3183615b43cc849d0182102c20487a10c1a119c46286d70eb9492e25e84cd18861cbc29a4005800a4aac5c0800524954af695a8fb78eb63e9e46388948b7b097c7d14005844e3e7c0028b812322011c7db4005800a3e9c2de52bba4921f8a926d1a31535001600292ab24994ae64528892a5572e04906839f04122e045838a9b00fa4a5472652938f5a224a941c07d0186041a93cc205073d49c6033806903e5479670e81c723ca37c292dc5fb0c651f0e081869d0f86230a926cb81000a492e9068f9ea48f19f4242523b8032025a90cc5e92555170e45a85c2a41b) (ReplayFast.packedGroup 6 0x1d663cc8758a6a7038c072802aa6a31544211848b22513136100849918994d3e104934d86ae0e7a9a5d179138d4d261c1829f02794d1e2b681aca68b056c3788518a687099c7d14e5b8bda0ef23edc17d07021f6c09e4e159c2a396c7d8826320d5396e138826b1f2538567218e5b04ca385240fc5b52676207c44f53418106393299fc0b101ad2d7e254849116bd2d3e24b8b4ea67b07ec0bf85550f9f1f3c95a533386964cca99dc34b02b21bcc19651c3a3860b541678fa2a3873b5c1648ea49f67470c76382c91d313b8e77182c71f6545ce8b9933b05aa0b24769533ba1620b1c789533982ce14b27dbc72f1f6d4cde0ff8172a66b1bc4389533382b24cba89bcf1711ba43e42339136826304c409681f296cb15a42b5855116c94cc62668524a65f1e743bec1ff0ef932e6007801901ad2b461a891e8958332e4568848b158132e6252848f19714cb60c381f2a5af15f42dd4cd181e219f496b4cb18e861d1c2ec4ac7996212645634b4585561a045a24cab99563342995c68901e61212994cf951d920aec81052fb82ba4bea993c40f081a0a6a992c0b126414c8e04a8112a643192c1555237871248da551c48b094a12745514cab9956122c65d531f830e43f298ec6c30dd12f2e18280c31d2d1f6e3ed81ac8f2f07e43cb80c517954c6e06f81f9093205ec98cd18102054c5e02180cea617133429452938b36056c94985b4831b4c2c0c6831ca5fb1a2497e531585de07bc1a1530ba3ce4c2c18f53138ca60ab2988c65b21614c3e397875aa61b0c0c34e530b8d96151a150c2ef0542057a18ac315253d4c26239930790ba2262982c56503fe1d62981c12706393e9e0b3852a8eb34ad47d387589f6f1e647db530185ea08ec11f8358a5ff0ec41d78544a5fb03cc17a52fb8dea0caa97cc29f20554bde8cc8e2902e91f7e00d814888171f7c0b941a78816069a955d2ab10b54bd60f59192a5e70d441cf47db8fb620aa402c82710091f7e3e887dea5e3012c05052ef83d615220bac0f302e94bb63d38834a5d701e4116860905314ba6045802aa5cf02f415552e5808a49c401552e387b611fa970c04525bb49c404b51a39f4e4ad2624c1eb02252d1632a919295370f7c2404005a5ba2a6c5a28005041a468c6244005800a0e7296fc127029d44ae895907a968b2d1496ec005245d4b6e0239182a5b321f444b52d787be1212777c8811129313606f81029853182c1de47c381be1f0a5e5c65917fd2e060f291a0968b00143d88a9b000a2d14626839d07320794777830505f62e045e5867f234a0a143554b45968a2a6c061830918514b560f2839ca5a721e4968c8930b694b3e066920e823305f408c52cd80f205ca932c183030a00aa08cc381023121664408858a46f061c93251fd8cea0374449889910061efc45e923723fa040a965ced51d96112c76752c7889e420a962c6ff0f254b0621192838cee11ca925c74306ea1b1e3638792a46b19dc17151fd85861a72028c05123053af630d8c518f4e1fa260dcc1b08ca114c83c4c1ba0fe113c84a4bff81ba19d43e142218d7a1ba20bdc56d0f3216ca09ec17d02331cc41b14005800a05ec08c82030442306c09e81c717fe306c110817b0232080c002849d09164b025ffc5bb18912c1e32582a8844305ec08c820306f60e2c1c28c5117fe2c1c3988c1b1d7a071c2dd822118913af60bd838517fe04641018005073e48d408a811117960a24071829f054e3e1c81483d1858e3af2110c1ff2419046608c8005153647f49108a9b189208040bd837b07160e149258c508233001462682211836046494183d1153605ec1108c4d05fa2f2c95fc2070b76071c95252ab90fa146a941cc1b02f631341c58c510cde196485043d1989a0c240bd838b189a306c628865902f60884103866f018e3b640e385ba844331340bd8c4904420e2c6288c49183605ec1bd838517fe1cc41e840c181821a7242ac20100fe1df62da89c502e505ee42a817b23b631220bdc00502f61df46268c1b093a122c941477d844205ee0bd8b4503f60dec1c38bff02fa306c2b580c90ef91fe62b580c90ff1271e17782f50d060ab242ac005153621544e38c4d23fb4aac60d485582f621546248a9b138e313477782fb179608342dd877123bd3bbe5a28a9b018630a606a8ed0938f05ec42a8c491836197495f89c38ee216da42aca9b234605ec54d8b45018607e41bd8c1b0ad60e1c5ff817d0efb06b43eb88950b5d182e3f7883c820f01fc08391810b6911b639b84230a6d08862518c1a835f038423a417b98a22d140028eef18920e343058c4d160e1df454d8209073e05ec60d848b044230a407492c482f715b43cc81fb06f6271c4e185b3112a1f5c42a88c718360324330846d035e1d7401f85e902f530363a4854a8efb15b43cc80050efa12ac24c92828efb030c0fd800506f616cc44a88990fae1efc0d691fd03b60bec0808bcb00fe19fc606862d0d55182e2b6800506f61df454d82090c1612a424b92c1981a30a4621c09501b5182e1bd856d0efa2a6c104865b0f3207ec00285b3112e225444c87d1118e22f43ad875d0f021cb4397872b0d3a1a5c62182fd0b4a064c5e580e7240e07cc04a8155181a17740fd89c71386182c45088c50dae0e7c1a28b07027e05c23bec1fb095e0c2406192310efa22640ed87bf0205))) (q (q (ReplayFast.packedGroup 6 0x342aa31c32106f151860f3839ea8bf13eca0652eda5da4982a2ec5f30be250f2a2dc0210291357616a82bb1ab95166a2a82c71ae9515e09381488a6b11bc29a54559a62514e0288d188b23065c3a68590a8a3100c44e544f8be6016c12f8236a893177ca24544d8de62292a25c64b055951261dd944787fe373a27ec4fd2811220e32188a0905b168c2d28505105a220aa22cdeb0e1e363a6d7c5a70b5217cc2f88d4724d236baa21c011055951063e688790a3550fe1388d74a87b169c2d48d4b24d236daa1dc06b013936ee02992a09a9b169c2d485f30be235349348dbaa87350346ea543782ae1a729ecc53127b150d61618de6a8671b0c0938322a8631db4a00540b85124a529f9c6c327e5395e2d285a9242122262d185a50ed6164a441d3830b46079c0f685a52312502a416c76f0b1914d603285f507ad04f6944871480bf1ad43e585e9074620c408d86d90dae07dc0bf8e5706260c442b08535070205644418889103620b43f0933b00be04f2a17c15b03fe1e644e492b4a85b01b4914542b89fe5032a13c5a70b52509a8e2d1c5107150a660b8b390aaa3052a07c5a30b4a503aa13c06d081e0fa2a12c76b0b461694284858ca847169c2d285a9087610e401085cd09c150862d285a9017a1954220541f8d860c8aa0ec5a30b4a1d342c9541b8b4a16a421d8011254150664698714a82f169c2d2921ca46b038491a469f82ae1a7aa0ac0b12827192c33783870559504620183fd1b4236dc1f4800f07891f0e41e87b90f86021a683c68d0cd133e62d385a5022e047408d8d0719f21b34270540f8ed61632a04c5a70b4a5022688c4e309ee13b46888d07281b1b04931540b8392163aa04c12909b54fb66838cf9243b0ec490e53d18c324f4404247c3906a1e9c41e87b910661e8c2f893c727da017430c80850ce60c240fe87c2a80f16942d492cb8c9210e2783c06d07d13a063cc875c9837306c9654e578d721cc41894e3b8432085c1494b5f80ee3c1a5a7c59b0aca1b542d892890e252d2e5af8b4f1695382e97686188993012402a8e1b057613241688e3b0092004471c82ad06ca3982264ce0b1d0217ac2648e3b0d66012400882d50576395aa02c35b0559395e2718e571c720ab41ad8313244a231436c874d0cda39fa9fdc065046d4a8e34692a2a7f317f49f54e0b80a6012408e8e0a9c774fe416a804905760b1c72980490c9638c271ac5fb07d51326264804900a6382a3e4c771280113269fd8e8109924fe23e2c73d0a8514be2988c92899313bc359811d009200b42f5852f280a46e43e287c910da232426486d905761d34336864b0c9238ec2988e34a80b14bc02481a11cf55006325866c8a5f17ac277811d009200b416882c70a5e46e40cb94010ee23912a01c64b0cd5500691085968a5f1acc3e287c910da232426486d90a5e1d342ca88c10b194ffe38185d8a7fb192421e53fb80924fbc9fcc04900aa386a9f8c2ab0b8a0912740c0491d01028e05181dea7bb4f741894e8da7e23a329fbc58d0312165a9fac58d0b2e06242a553f1a7e23d92112c26b04494fce1b28322a7e30b5479353e9814e18f49f453ef85aa39fa9f6c5f107fa01741eb53bf8be20ff49df53eb865e091a3f9c73f0ee91e963f987a4a7d3115421753e7a386455a99cc7072671203e01c80331bf51fd640787f4a7cb008406b53e387021b629f0c02101a54f7e2f586b523ae0c449eed2250fcd4f6e02180d6a7b3048435d84c8a7af4e5c45453d58ed61baa9e9c6490cd94f4618182368fcb0c4c40b87e480bf0844054805f00194f3e2e686e4a79b0064069538b80864e2a9e5c02101a1472627786b323914f2627586d6a78f10142f8805d0c32021424d83d6a77f01749df53c38be24f0a9e2c0850f6e18629e1c3f927831a5430c53bf88de0f5a9dec5f10c3122b6456842ea777475c30583baa773070406b53b7806a0ef490d8084a76b09240079182a7671714336538f85524e3c15353b18b8a199a9d7c1c502954eb62e68666a75746ac0b853a98c92480a9d3c76b0dc94a9e27b92a6a74301049d091d6810f017404353a58cce4e8e2e686e6a7431fa49bac7a726e930a661491d6a73f0c7c18e85c700360922112c03304494e76321842ea737004c950539990e6211275ec5e11d7a08923d7c1810e6e1eba9cbc5a101c2077a9cac8750fd92a8e5518abd18de123c55453938c0e01dc124535982da4d629c8c6290e3d4e3e2e2801904914e3632491faa51f103c947538b81324e2600c80d087a717c41e953878a7247ea9c2c06d07d94e0e282915ea7031924333537f80920f12951c74d0ccd205635a811b25460c4440a92250f922314922d24502814a8e1a3834902824a8c36b537d88de309a9bdc6c3063d4de636086e8a6ef02c415343d987fa17c402e83d8a6eb0fd42f89260a6e722d43f553718092104c1e2536f80924a829b6c6b50dad4dae0358240a61b19d49865369871e1cc445253658b8e0fac9b2536784360864178536589ae14b2365c62b0d4d1b1e36586c68eb71cc43ad47af86061eba9b1c20b0b754d86370925ca6bf07a42a5528381c24a0a9aec78d0d4d4d6e378815b0a354c2610080df261216d29acc03304ce17ac04391e1a3c2475a9abc6f102b61e740ff81710f9a1f4c43c88d90a361c541e5860908314d560c987490a8d) (ReplayFast.packedGroup 6 0x145aa59c9c90b6952c61c38322a95f0e7c10280d4a95b07bc08647b78f6e0212a55c5850ee552a639b92b8a79707049e58148a94f071c06a54a58f1a1c7aa51c13d0b695066a0c85b4a9431bcc38a5419912e1bcca0c521b806a486aa4fc41100da38d290dc0852436227245dd2890b691a5e3cd86f30d2e1c5446988baa93b039c177549b913222f434b549985d21a2aa4bc0e70406044aa4ac45908c23a72a49cfc108ce3a7aa48c0b101a5523e0f081eb0219523601a84030f67016ca2787b30109522e02180d2a913056c3be518f80da0faa8c2c5f307fe186445588b1230a49248c783baa90f1ad408d83129c17382c1dd4fbd9f7a0b341658ea69f7b3a6c1678fbca90b080c08653d1823611023dcc05b106620f441a91850f721e9c9e8548381720aaa241d21709054a4e0ff9292a60303bc9804bff86062ffa8fec30923f9041e0fe8106969f1e545a74fb78aa63eda984c49926114e862ef93a0a68f07ec9a353058f324c123cbc4a70f2d21562558854a68717dc9a1540d83f6503298cc20126314b4e2aa92d2a90300f48eb43a58bbe0e929cbc393272d4b0607092c088db060423646138926184a95fd2bf247116c62cd85b0a8ff1e7447554798bda51e2407c041101d4b5e10392d682f707ec0bd48d587462352a3ec13728a551ee0749246a2fb16948be547980820eeaa3bc1e103d604424cbc9a1136a12444cb5037858a0ac481b5475802a005c94554518bbe5142a39c04f10fd51c670a826104de387aa37cb9709322e6aa36c539087d51ae0768480a8d31c1c7d354678bee17e43c9432b8de60caaa1fc0b1015a0bcaa1cc5b3260e11d2a1ac1890a8d50c63c687890d9e4a2a737c5c90c6139a6734840107f643b2734ce6f07e639a29b2c01b02c24d929a1c6450bb149662ff83eaa2071e342d381650a562af603881f2956b2af48818ab5092a3222881c4ab09222aba875d0eb095612a424e8ab6a1d743ac567849f156943ae25684a1194d39c61368273268539b673680ff9ce203ec07f8ed29ce337fc07e8e4c9cdb426c735ce7501f23c12733c20301ca07ca732ce651cce49641fe8e709ccf39947368e6707f239aa732ce6524b243ac7384e659cda3992875d259080a43aa738ce71220543be1fa83ff1f9939de2f982369ce310141fd90ee9cdb39c473b83f51cd939c61ff83f31ce150ae1469294a84b1b1c191541b8b5203a40f9540d8aaa4ad2a04c88d10e150162b38f60a7b31aac14a867b04914f1e34085d8a7071e248c9531986060374257931924614df606f849b0ce611d29b9c0b105594b4e0bf81fb03594b0e3ce93349b1f111c2378c8a9a9b372ca108d5e88831ad418844258f3a07fc9699344874b0fd46f941ed83ce07b42d283a5285610946858dd528b204dc41681cb1bbe06842208dc32842501ca1a8d58888314c42298b56884b0e949c18ddf1cae370ca158dd50a6250f46e785a50b5211bc6a643a5a87a0e94a2e85a50b521824a338da10bbe4b0ca2c94531a321094a048d8f1a1634c46f38dd51b12083c02086bb0882228441983bb089a45c69088dc2888318ec31e84411b85363e30492c31a3250f4a33842528a651646d08d4b22e20cbc2ef8d0b1a62379c6c78e57008209a46e1844d27754cf636084e0a5874b0c6d08087287a519c2ef803f077a20d43d38d4b267a517430c92b31a6209946ba533d9aea1a546e752c3a87a368404394670bbe00fc1de88350f4e20f43dc88330f4600fc2ef943d19d650fc9e38dce9c0b1b0c3734dc58bc2186267ac2bd19e932be3ce933c958b32bc6618499158936be00891829a9b11146434ced851202723dac4ed1ba904ee2468ba2810f021c09d8da109ee37aa09dc13b09c650e209dc08709da3682043c08709c64dba043c4e3287a169c2d28daf1b8a457c043939b09b5021e0438ce709de20b46764087826e3814271941b1a6201741fe83a50bc209ac09d80870f6a1fa46a6413b84d61784107813b23ae1f9c3d08dc3014e342a6e2c4e31b8a50346ef84f51bd537166ef84e91ba936be27192749b2307049614d79a44a085445083130c7650126a9c5e104ca4f0462891d69a9b09ac8eb4d35a6e6475a691c1c30b1d33c6141926a8f6746143d94c298b9a19b23c5c0411851109668c945328b2378c2d29409084a34b4678938d231250946948d231a6a177c22584e5076e20cc43693d91a4250cc36191711a9a354c3c581e703da4c941bb9105248535be05882aa9aa745c4197879103e20bd26a6c6c303ce0e6c3c78725248534f62d385a91e0d109e3dc8848884b346421291891ace0b141588d912862354a212c4250e163464a2c8de30b4a342c9c6842704ca094ca128d790b4a4e3469e8d4a8a5f1394225852e9a7b16a42d3926926fa35a46b7846f1ad5109e02085e123ae1fb43f492490f4e0eec30d8daf284a112c6a64425884e378c2f08d19281251642d28d3d1a164e346d083a30082475c3f387ed24920eec1de84e3284a1ba43578425089613946df44258bc2083c6a68dc5084a2282a04c50328114df62d185a50b5230446118551184934f68c48d18884f51646f1826504a6342c69e85a5271a378c00286110b52169c93487911ad235bc355937d1ad510962d285a9084e109461153c18bc209949e044418b4a16a40598440a8cf0fd46d05465a8b2)) (q (ReplayFast.packedGroup 6 0x413aa7ad4f51f9944768a190ff07ea447242cc46d10b24b02982c54b03d214b27efc2c91fbd3f369828fccaaef45141648fd8a3ab475499b52ab827e2cc22d7c1ff02b216ba828c15d25553f7e82882b11fbd2bde09f81a695eb2bdc2458af496332c64245849d16252c66588849116312be657782f915f154ae00780190406035a8d1c2b11fb11d6e8d1875aa7b3044c07293d8a5570f3437a92aa9f0b3e14982c2b105924162717c265049a38ba8e6c72d1eef08d43f24f719ee23dda808c2631fc93dde7ee824d2021064692681909d0315a40ff8e809ee3099412c8f709d8709c412b82631eed38fe1588e3e9cef1e5436a952a969f3b0c73b477f83fe2d3c36a877f2609160e2c191cca7574eac389557586ca0aa2ab9c6f326d155c63ce85b4aadf1e34ab745af939216baab7c3570e4940ee8278403207555b60b38342aad755ac18282f9150155ae53682fb16cd51be2d584a528dd55a60fb87950ada3a068d18e80aacf0e1c337556582ba1462ab1c4930d2d55862548696976b513c4e34ad5976a0c1456a555f968604fc619555d80fa4cca3d9c7b32965556e1828499174955661848a96aaaf538caaac2fd06122a02a83c3530e413aa67c882b51d51482e0ff81fd14f13dfe90592b49d6f2cd409f8be4884f0c1c17e8b66810b01741ec84270109211ea83884686bb0d7454c4e999efe3a641588eb69eff0b1c15a8f7eaaa70be45e4549b938648e234bc60f0d2d4fee036848098ab0c1c5be4a8585fa0c245424c538952526a4e1c9c30cdd1fde3fb93fa8fa705643cd9333266e1a543e988d929412f3e3c88bcf18aa1a2407394c118a607cc24b8155265d5546919866eaa9f0c2454552aba55611d2aa6c2c505963a827e0cfc11fb9552e0ad953b2a9347540b95547858e3c12aa2c1370a2943be0b084dea08f3f04158904707ea40ea7e0d0ef1f81550e3079142aa77056ca9d554182b20caaa9fc30f06553a8e0fd837d1d4554f63ce9538aa770f34378851aaa7307fc40f55378f3e16d279dc79f0b59069e0fb81a702e13cbe79d82b11e5d170e2e186d8aa3f183ca8f4e199c323f042018fdca937183ca4d5535a98207caa99d34b01ad54c602083beaa5f30044738c06aa5b1bcc1a58714a9371e7ca4d85b4aa5715bc3ae55299cfa1a4473f5527825e07caa92d11d07ee43faa91c79d02e646ac389552182ce0d02a8fc79b11d5547602091d6aa37234c3885181a30204029fdc5f527f554660f191a0aa2f40ec82383f71c6d08fe104839d019606d411f51e1a3c202129eec6b527b95436104839d255e010c06b94c50162544c704532da9ca152211fc209255e039ca89934a83071e440af932d03e6271c0c1823f0055542ea86950aaa2b15342db41ab83b206aaa89c7890f221e34a6382ecaa23542ca8683072a17542c5bf550f90360caaa86c3051531542e1848a6caa130c245385507a9d601dc3449258aa0b309c54c8499188d540ea7e830929d954060c59176a9ff09bc12a8f7697b753b411c94e295a72f6c17d8ad2a9fb001452b834b150d53b60028bed06962c1286cca7b14ea432624b8a789d4f2e94a768bb09d2b01cc1234e5da1b2397420190c89cef3a5475347f59cee1fd41864fb78cc23eda636cc6d1f914f2e05793caa9f702cc0694185830a063c1c64a83a81645ca535ca8306120bf41838a6aa9f3010ca6254c381ce0e54a1d94c2a9ef3f7c1678e9e97772eec17e8c0a98db0adc7c14bd38cb619746364b95897e1092461c8c3172a0be45e948c385fa0c1c5b448019002230aa7acd6f22e553ce0c98378a9e3013c20f54ef9902198463454ed89162e72a75c0770489383670682591c3d531e03994c6a9cf013c06b4ba18cb619745d054cb8f121e443c6919f05d952dea658e1a9f9b3f9c15b8f889e573cac3488f2c9f0b539c7e682b71f1a0ff47c24f8f80b6486a753cf8f056a3a9aa27c0eb296d1fc62f9944f0fe21862a73ce211c1f0adc7074e95859e0adc74a54ab9fbe0adc7c348d79c32235c7e046418f1252aa1aec3450ce226fc00289bb188e309c1a8859b04021e7406f8b0517da4c242da94e70722056437988971126206c3d688a526760cac08f864106b953a63798b4ea9cf00146238c270f3a080424c8475260e16d2a60c1eb29820bbaa72c19303120e32541d4e514f60be454154e585f60c145b5431586ce0c8a150c31503de0a8218ac7910f1a07cc18a8342a9c72a6417d8bc8a9c3108c7804f5d950e295c54b800502b21bcc999879f03fe16d444b87d11036234c0b8933b0e2a1ece01887b29eb73d747ad54df98122cdc6578c06a9bb450c3489144908f1a2442354db950e295c5458a97000a1bcc0ff879f0c1e528a7aec6950d263da27adcf5d0d223d6aa6cc78d0e49535e0088019013953567f282591ee5534e8cf81f2a9a31e74a67c1ff0b6953360da9389801e4e22a65c2571ee5532606a81c70b6d4f2e0da80cea3c7012c9e55103a6d2233a423d25907ce00640779103138e0dac17747f78fee211c8f154c3813a1e4400c927129865272a63c335048d531605781b501ad530e1b589c6a97b3f9c3488fe49f9b3fb4a5e8e2091af0fdc7e6484d8e2a213446b54c186d602e44e354bf86d60ab2a5ec3fd1fa152ee3ce94a286bb1ae42fa835d0fc952e60e2814ca96f02c417754b5838e) (ReplayFast.packedGroup 6 0x569a2d5c1832ab219fcaf3958b2a0616ac1848a6502b248e41bd820d0612184c470838715222a2409f817d034e03245464613861256f454e865b01aa2a340648f128b570c24543446b81a62d3a0c1c00508d619fc0c18b0483ab15fc268818d0d9d060e23581830d1207542548497162507560c1846b0b560824957839d060e1fd43ce83450cfe56cc3388afd0c1e184c37995612942528c16488cf03aa2064196822d103e0a247ee481fab32074a309c671255e0d14ac5881f0c1e55f433f95b30d061a1c3448b090c262c2c9038cf105125674a2791c327ce314c33481fb24662b6a40fc60f0f3a24a437995612946196c0fd893d2466247a3fac3450d0e1a243c68aeb06b2211c57384970c1e184c7d38aec8b5711ac33f85ab16560c2452f45ab8cfe11ac58286890cfe16ac0c1916508d656cc184954314b111ae235800480f707fcab8889711a61e749999539294201ec3fa47d382b254fa235c7d3103e039c3ce81ff030619fc34186890f220824957839d068a481c95280790086530c2358283293a5304a2782ad03e64d2c1c3815516964cdc3e88897256a15b465e849119011f4e40f80e7030616ac16f8209255e0e741a28b872b16481c03c828308d61f4c2548bce88d70d143c8807905064cbca60846a970f207c104839d255e060cabf920690bf0134050481f8d1219fc0c1881f2bce562c2d5916517da4ccc54c807f1815207e344867f0b56060c8b281ff2b660c2440f958b0b5653f4a6d481f860e19c4a848c530cae0b2411394bc8f6707fcab8889711a61e740ac881f0f664cca1aec2e9234d0a867d98ee283070d7442f8687030648cc1508095164b543495242a186ba08241ce885f03060e1c33f868303a608ac9b995b11f99060e9578209073a039c2ea85d30d061a1c9038095011602441ac81832a265274150831ba6e64a920c1c5d50ba653040c282e9030600ac18d838c96470b241588f38963f1824a504b0f83fe55c444b88d30f3e56423eec9c903b21f7256fc5812b412afea9983588fbb04fc3ee435d800a3d741ae885f0cfe1a243c486710f3a532c55f8a5d161e2c7c379839f07320784102837b15be030caed9309195e225c2108b2510fa152c25e84d52aca2c8a55fd4cb1eba0d7442f867f15320fc42d5867f0d12540c55f8bed2a0a4a2255fc67f0d122e1c55f4f5da99619fca8194cb060e3d721aec0052ab619fc54c95e72ab6532c2d5867f0d125414100879d068a16ac33f86892ae2225c4698bed0de6528438985dd06b9556ea6595e704960d147aec3f106121a247ae8497151d3d7618485ab05be3d72a65d58b2bcd2e1e3ce867f0d120b7c33883052bb6532cad48b86a9971e74aad83052bb6037c5c388932a7211d642b8474957f2e941828abe90bf57bc95795e92bde55f492e83ab002e0eb404a80e70412074c42f839d298a532c20d413daae21bc409e55ef8cfe57bc92e867f13820c2448155ef937a0c2447f55ed86b20e7aaf5c8f9061225b298ac21b0432087498a55e98cfe56dcaf3957d24ba0eb41d58414abcf19fca884ad595aa0c1c1848a7eabcb1e349c855e389220f3498385b48bef17dc31a5307a60e06baaf0c01d07d54f6611593d8abbf1dac33655dd89aa1b3aaedc201093216d2aecc2631c55575e2e385cd0d15473638985dd02f122062d0846d0e6e22020bcc6f302b20e4c3ca81f710321eb4452933b065605e48e653ab82b21bcc9d555d583c614a28fcc57f23f14bae9099191008e045247ac7890f221e3494588f50436087497555d3862e4a2a19ec33f067a058c1225483862e0dcca418374aba318b433686acab9f063c15555cd83de044aae5c167099e0d0ca759338ab9318b435655c783de0442adfc7890f1a0c5c975d5bf06854a260ff957125124baaacbc4bd2b2d4f5e0ac86f327ad4bae3ce92eaab8b07841ce559f8c1e567aae1c13f076a3d42ae0c17711e556fe0f48378ab7b191433455bb8432087419e55b98c9e35ba0d5c1f7256a225c44a87d10fae06ac0b84881910223a2adbc5f70c6556d63379158ab6717dc31855b18c8a19aaad7c351255d56b61ed94aaa78f1a149e355ab862e0cfaad4c519112d14ce299847288eb1fdc23a55a78f2a1b5438955a5802e009406b55a3841a4d32ad0c4d12869567e1da910cab3b1a243c6925d26ca45da320d3610c8154ee04a920490f321e4a9d5335a1aa431c2338ede8a33234c28c86d12669566e26886ceab3308ac14a55978da21b3aacac4cf02cb14a4292816507d5564e1d883ad0a4956460ac87d32a721ece3d994a0ab1f059c1a191b70d9b08741d886cd0bb1563618e86ceab170d449798239234d56263c6862f0e4954ce04a9206a5d754e499992eb2941217ea4e809503a602c4a9946138de21e7ca51871503ae236442f8612ab0f010c04e45198dea05743c4878d10fa206c28c558582e609c438a5581a956133c20895810a5127260ff813f13924a1aac1c3ef00ea0d0aac0c1e3022510960ad8425266a13bca5948798de221e44678714aaff530c02192a4aafb086c10c949ca9ab5354132957c8a33146497d84bd061e1b3aabec24d202d55ee3b786eca957133c2925471899e46da136d47104da38527efcfdf295543be3cc90eeaaf303d40f950ef8ad216b2827c52b21de1492823c0b505553f068238fc10562)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb43698f76861b065c17d842703061e34a718519068a53f41cc95bb2ad6240c1c6830d2515146633e879d03fe166c17d8671153a55ac47f8903151e23f4480856d2516038495a86af112e224c469882526922a241868a870de64734a50430d8f1a0d4418b839f03c60cfa03dc183178e0c34919818316620c3421381830c8201ec23ac34b176d01ee3fb867d0306109c186864108ea03dc957835904962efc5db8bbd091601ec3d944758cf619f433c879d0ce255ac1258a8112ea25dc5df8bb70932576c2ec80df02b254e444b889310aa146423a47f78306109c5e446418f3a07fc320922f06f60e1c5e4867d177e2ee40be8bbd09161fe23eecf1d056e3cb2320c79d0f1219c43c68bc90cf219f433d8641068a0e7c1cc8a81177e07840f1837b01864c2419f8caf08421b342a58bc48c8319f43ce878d035255ac1a883992b760e1c5408977177e2f045dc928b0932037c1c7817d28e24a4c5e1430d83062f1c0c184270c820c345e48209073a0dec95783450fba2f340ff867b0cfa19e4104839d06f61e244ba8977177e2cc42ec8adf177a2f142458fb68fbb2f343bf8bc0861b1904104839d255e109c0c18bc90fba065c1bd834501ee109c0c1838d06b2092c186880d244a2f1c1ad81f70f3a2f344ba8977176e15b49458159256a06ac357889702720c4ca8747dd84120e7495783452b5e2f1c5e681f703522f043ce867b032e1e342b68b6712ea25dc95a87dd2516225c3e888d32b962f0c378815b2b09190621381830c820d141a58399073e08140f194e3176e1e34add833f0fbb25dcae9838c8c83109c0c186410fba538c5e38bcd15021e742cd867d0ce22cc48bc8bb70de62efc5dc95db26d2224a3eec6410fba538a3fac56d1efe4d1a3eecbc72ad6092c5408bcd0f3a19f40fb86710ada2edc4ba8977177e4ad40ac928b0932037c44b88550a3254e43fb94388c831fd432087dd040a0e7c423c3512ad51f763c68941127e1f749458351073e0e640f195ab07191fd6a7181970f1a55ac1a8839f073256ec0f1838d067e0d9418b94752516460c01280cf1d311f765318305165919065998a6b040a4bca0d4c79d0351109e00281832aaa476c32081832aaa109c91982fd166256bc957834506120bf4183867103ee2edc5e38bbd0cba128c6298b0e884f060c2134641800a060caaa91db0c811a5e32782a88c83060c17e8bc72aaa4abc1a2830905fa0c1c33881ff084e56bc5e6865b18a62edc5de84a3161d076632792e6835307fc2b387dd027e4a1c4e482cb112a07643eb81a8847f006407789c6830708fc33f8b05047e060c34b864112522c0a320c0050cfe19040c1823f16061fd4a9d95b307862bf4580959f15fd1fd61838ae28d2f19040c1823f060e476c95783450d1219c45938b1d15de2ca4ac5865b161a54ccab18b148c8308fc33f8b05047e0c2452b46138af616da18dc06902d108fe0028183047e0c6c30992bf246619fc627917917fa1cc41c787950d12309c2d086710d2e2a645f681fd01be1bcc0ac88a903be060496b8c40863708fc33f86870d121e343fa8847063655f460589c1184e497443c95952b6230641f38c3b0c820f346278661224521e633f8b431816053461983c32b8630623fac6870636211ca9d87f4908f08fc0c18612863708fc0c1867f0636311c91c820d23d223841bd8387068a1a5c5fe8a9917da2d0caaf817d018605640d3431b847e060c33f86130d2e211c2db80d50af22d0c3448683087219fc11f95bd1532309c6278c191882030c18d4847a3d20d145f68b43189e30cc40fc79515b51a5eac5950a8c2719fc62345ab85920b1c748431b8cc2538211fc1830cfe1a0c34386132b6616ac10492af073a0dec18d923322f256f411f958b103e183c34b9206903f1e6c344867118122f7c6078bf118060e44379865b0e62168460088e9118e39dc8f68c048d2f33c4144949d26e64f9a11fc67f246656f48bc8209073a4abc3418687047e089c0e98b4f2886530a18dc5ab04120e741bd92af068a55f433f86132b66060c48f8359108e0e1c40f831b0c1e19fcad986890ce20534ad88a5f11ce3adc34b865d182604fc59c481f8cfe30245ef8b3717e2266c0ac817d2b62300432080c915ee301218dc9290c1e08241ce8387255e0d14abe879b0d060c6c43c951f045a527440f937305124f9a43cc9dd26c221e218dc60f04120e741c392af068a55f43cd86830eda21e4a8f822d0636527243cc6890f121e3462b89dd10f2497462c8abfa6ca133cac648e79ed20b241678f2b04563a3a423c91f0b5608241ce837b255e0d14abe867f0c2656ccade838d108e239c55f8ae78cb6197460e4a5f8926127c60848e78f361a245ef8c0f166e266c601925d15b6301460088e714be301a56dc1f7027e1b549d54abf8c1e455a52fc57909a24d52423c91f0b564abc1a2861303061a243388c0917d630944238c4a923f16ac33f86132b660c1c0c195af123e315449483c316e22dccacf8b76925316142db491f8cfe56cc18395bd16e22e0c307865b22ad211e249865b0d2d184e2d592af0c262afc34395af047e4a92309c5ab255e2afc2d581830d0e56bc30987f5964a4812309d5af18a916ae33f95e72b16540c18481830d1219c42d5923322f22a5c8f6879b06122a1c5478a9d15222a2437985a12206) (ReplayFast.packedGroup 6 0x7ca09cd107049101ee09c807b03062bcc17e8b04827348840c1807b02ee04e49178af9044e08d41c38697245e0e1c919867d03be082433d87890f221e340c88fdf031a46ec7b88ae115ae2ba4572856b053e413211ac18302ee089c33c866d29e9077e57a82f915d2122c5754177a442060c09c82092b5e077c33c867d00f62c0c58c817683ab078462441ab8c9a480a0cdc113052a0394124417782ee066a0d4c2490525066e7ec82c705623c146b7904a831b05e43b88fde82f340dc7dc82b31f0d05de8c1822b011e04520b8c1e32b8d04e603d813905f6295a09cc18315e601ee03d8004823f00641f5407ba44219c403d839305f2047c3a69233033619f40d592af245e0d141bd838702722d0461289b713662df45fd81f70b420384ad7829f02fa2fac0ac93970f5a20ac3e6836302e21dec09f81768273047c0d5922f070e4abc1a28209033619f4919807b05f2060c33881ff0f3a0754ad781df02722cd459d832b166d04e6338867d061a0a7c3ce81ff0b361d341c987890f1a06a40be823506be1bcc0bc82e51342268c611928b0afe063409c42e582b21e740ff859b072603849cb87ad101223643e6889305ca528499b9571042210144cc817686bf19f43c486710f1a2f7c5f18991131e578c9458be70dc22afa11acbe5134a26a411a8c1e861b1e740ff8bf517ba0cac5f841d58f3a07fc5b78b2f16e603242b58f7f1d4506ae03d82fb152e066c33e811f24661d3403d82fb030619c42cd81ff0f3a06ac0ea838714ca53f40d4830c83ab48cc17d8a6507320d140d5879d03fe166c33e874d05f619c40d481d5061b23f44808a8f15122a1c14f817d046b05640bb41d5873a078433e867907261e241bb90fd151e2a1c15580bd23ce03840ac854b030a2a520d5c67d24660bec17c86710f1a06ac423839f0732078c1bd833f06822a3c5328a89061e08b4070829f02fa0b94402835e835719e43c483870732520c1a888f911e9066e08f807b084e060ca718c47245e0e1c957834524661d3417c83930f1219c43c6859b03fe1e745a189bf16fe27044de89bb17fa06a4ad7829f02fa30cc5f686f302b205dc61393c70dc205e40ea8c4082f3166ca54940c82ef1bcc1c980e1272e202446c88a905ca528438987330e6a08d42ee85c282731b84acd411f8272060c03d811f02ee48bc1bd92af068a082433e83930f1219c40d5817922f226d46128c4b13722fec5f585a10f2a4a2c14f87310de623a4453882711a60d8cad3818118622b7c61f417986b2077c1c68c4b06b60dec1a2867d0ce21e546048b41136a30944db89b313722fac0fb85a101c24a2c37981590d5e0c349d5871311b2233c468939702f2231c0cd865f0eb90c3640f8c31136a26e494586af02b219f461280e10b4207dc4d989b70f2a19c436886d302f21f344678173294210141fe9051035e30e442d84cf10361f4ca1841df812a18b49ec811483570be4ad78b7c82ef0bec54b4139823e109c623411f82721e740ff807b084e060c33881770cf219f433d81ab255e48bc1a2837b023e0e340ef83592ba20c345f78c0f18560cae37981590922528c3be85b507fa4c1a186c67b0cfa19e43ce81ff0b360e4c3c486710efe0cac1868519131e264c4cb86f30e624ae42da430d8f3a166c4c889a3132a0c344cd45198f3a166c2ec8adf08424ad44498895118e14645fc957317d114663ce859b0e5e4c3c45286610de62f82210c5690aa63052195c79d0b362f945fb8c1f180a0c36379849126d24b420efc183084e01ec09c81770cf219f433d81ab023e0be4ad78b832b5e48bc1bd867d03fe2dbc5ba873116e6122c906411f8306109c0bb86790cfa19ec0d5922f06f64abc1a282f90f1219c48bc81df168e0d6c3ce81ff0b360e4c3bf8b3d16762cd44a289471286252407086f302b21764357830d256a225c449881b11a622943d6933b2a825284389872d023e08d42ee87e4861b15342a98b3f032613442a341dfa2f256bc59741ab85f61e2433881ab061a0d14ab58351153a1e740ff859b05f60e4c5328a89150e2a3c47f89030e621bcc0ac94e901c217644548a9103be2b7c0c08a94861b0e7c1cc8205071906ae17d917914c905de17c839329c62d0c8bc8b7f2b5e313c3ce81ff0b3619c45fe8bed0e621bcc4528893256a15a460c4139832e1e7403d82f90726109c0c18789061a0824957839d068a0e340d481390cf219f40d583590a32174c0bb8c3718562fbc0708159030a31140c984d10a96480c3369195087a36bc5a741858aaa05fc47941778f121e740cb838d06560dec0ff856d256a225c44988950fa2206c42b87d7118e19042108177030a062c9a39177017e523a210c1ff0f121cac1bc830f084255045f1472b8f220aac05880e303e604340aa92cc88430c3c8f3954117d2152c2108be109164a0a320c56d0f3a32bc167930e8a331e2433e832b0cf21464945432b8726086c10e898f13960cac4d045198726009401489cd1322268c1558321065715b40ac80e12b820de20d5c67b068a1e740ff87890f1a0d444ae8b8312b62ddc2b6928b256a0c5c44b95cb10fa234c5bc92c32b2e4d1209cc19704120e741c6835b06f64abc1a2879d03fe166c1c98671137e26ec6278b7f0ada56bc95a81ab17da225c44981390de6056440d88d3114a1c4c99d832b0e56)) (q (ReplayFast.packedGroup 6 0xab241bd479106e12c281bce350bf60b9403b91a4a04b0a2c1134b118bfa091a550caa1171a01f4588483790ca20da610c6bf0d7a1e4a590c07d164112fe2d385a50b52308461184bf183d408637c86f70bb1405637d871ea00f18a43924fdd87b610727dcc62324113ede371871e8b6b1e7c10084af0b693ece1c5922e9f4f008c21f473b8e761e4c39e91fa9ed71b7438f4e758a3e01d41f64e698cfa03a435493d3232509767348e7504d209747b54f7f8c061e4a7bbd4670c611df65af82f50d121df27b8d36700564a7c03582f49ed3183c5bf4f5d849a09848034f4b84320bda00ec015003a026a7a2c517267a143a79fd3cf0cd12f365e6907c9e7b172caf04f2b8b8e0b9262acc5520fe42e427b8f449cd341ac7348f9280e30fb403891929e2f41fc85384ed1e893c3e3c486a69e13187c9044abf8f3612a455f4f018f0e1c7a77dc7890d513bb630e920883db07b46f14ee38bf6104431a4edd8b8a191c91386329d8707948d241a58342069479e4e47875a391a75ec2e919793ade76b82bb205d178e2f191c88f2f0c0c3cb487b8a9e21ea62bc64f18ad2fbe2f68bee9d571a8cad946778dfe52aa0d7c677035d160e39e85829d4f1c1ca904e918c0e53aa3e1c389263d0ff61fe87c2986b0c2c61a4ae595ca54da73ad001049e3e8a735c6a30bed39a61298ff49c8f17fc2ec4e339df638cc22c8461088e3bb271fd10b1e1e113c8984e3d88ae111483c4e378c9a10e2719ce330892116c87d4e339dea110c7804ca7994e459c2448491191538be00a801d0139383603692589b5f3c14893844f21fd32de7cf90af04a63ff2653d167194e12268b3849d091232da65ec06b17d1324e3c4878d0a5a07a42a34c818bda01049dd46db8bd200fc27b92a90db531fe76b82531d5531c622f846520f52e5e753813b972e128c09d4c5598aa3d2c2788f3e98ab13d42799084962b2c5462a4c598f3e50dc79d4bfd8c02090a0eec79f03ba1a722decbfd0b79315e3009498962b2c547c482c31d412e5e5cd8497172d315682c8f1305763f9a629c461088e3bf2624cdf708063b7261bc0ab273930ae7748fbb057640e20a9c15327f9301e1708be497fb3b0c7178e0c97f7099c7124bf98d46107a5fac11d09da49f25f7c5e50bbe3fb25f5c5e10bce17b488b4be98c0209125f3c2531d792f9612f948c9633094458c4be3a0560af48584bcda16613dc7a145bd8b7a39445e68e108b7b2f8c2de8f6a97c709ac128900097bb39441348e10979f004c9f24bcd84d6094c7124bc58d661b625e1c84f085d2efe7268ffd04a23e7a5c3d08920fa0fdc7264b4ba1420af48144b3ba11239341fe90ae966b3934857825f1ff92cce05780d6965b2cb4725909f080641ea596cb2d07fe10147234b2d9ca210048404b2b8eba0754089941b05c92ca67268f9f04d642ba593ce591f5e09448024a899512319a592cb25093a12a45084b25941a127c5234b1d9cea3f64128900e9637122c6384a5f94be38cc71e83ff1c6d297e81d840514bd2c6602d8b0c962b0af48ba4b1385d2077a587cf2702da3eba586c03323c12c2e01f84f724312c26a7b82c91e120b1ca7b4af99f3a0b547684af7a1624224857909b21261a3c6c74aeb9c9a42248598f9f20d23d0c02e935885830b045754af5888e116483c4aefa0460af47cb4aed9f320af4812458795da161c84083f321192bb683d908707ea427a160c2c120620ae47d2468b8c9e1a2a575d02120ea0af47ca4ae58f3e1a7a570c80324692b7e2aa8c9295b70d2c9d54ad7802a008c06b4abfaa6e183c34f41658f1a17fc0b2877c9513458c63f4a87a15a41f4849852f2149161e1fc83ff20ed055e79d81570b0d298e83490af0e1e42ca52fc401208103063cf80c0939304fca0249bf917a1a624ddd2912b9e43f24dbd0e50e1e43824d9c3ad0756105a4d4c1330a2526961d88017075600a44d0c1490a1d2666268859691771e7445d92c2932f15fc3b948dd9e2e44dc46e846908ca43ea4bbc32f0535251e3ca91b49287078c1ce49418aae220249fc3510731247e1009570918f12bc2528c188eaf231c3ab48098f2220249588248920346042d9413d8f3a04f247ecaa3156a2a8247cc043013123d625284af163523ce3c695ad278d23a670d83fb1f9d239e094850c91a309dca19850e919f005401180d0914f0e7c0f1834090fb0a2c1cc487981fe39aa397c54303291cb6396872f13ea1274500485b8f121e349824855a196434c1fa90c6862b1e443c6834303e6215418a475b8ada1d6a42ac7910256549a423c18f2a01209e020803d1ea1209632c915a903f17fc1f7481b81d21202406c03327bd20260398138900b537434a869322ad1fe66078c090aa6301a3fbd05505c240523f2c79123391f4e32782ae8eff39a4a928e748efb17fc1f3477b83c652b23aec1e32b991cd689390ff227a14bc8a0472f8922122c4f9472d941e288424489fc8ac315d42b08ca08e57179490d41398f121e4409c46d38c9a10f234bc7910cbf02bc05681f286bf51bc1af8a748c834d2c06a45c38f220ba417595348a3348cc06a44278f221a5c82391d086cf014c28092a086bf122c539432b801e004407a430d94f2124453a42f9825e0d9c18e42e580e20faa11ace3f1c41077e32782aa831b2dd42458b72830748cc33641778172) (ReplayFast.packedGroup 6 0x2cc06840fd9bd2000c0168d9f01fa11742308ddd085712dc68440fd885637a4001802d1b3e03f468484b31bba12de27c915e896737a4001802d1b3e013c34785a10b3612cc445886309620fc41e240fd885637a4001802d1b3e1a3c2d0859b01fa33a494784e309f23774944888b10c64ac425b40fd9bd2000c0168d9f0d1e101443580fd24fa34bc4338dc100aa223c2598ddd09f20f22259c849251110ae6f48003005a0d9c6cf402d8d1e17741ff84591aee20dc93e886110c61e8c41a81d9237a0edc916889d09d600b401d8d091b820ebc0598d2f1b6a345c6748dd3042e04a4036802a8813013406741d987f20f4a07ec5a10b3610140ec4003a5b2000c6f280fd0812457c68444099bd212cc27c84e3081234246e991af098a103c43b842b19d112ce27183ab1bd212cc024937f081e37746848db507a62114421887310ca214c2628dd30b064cac9928d57086237049c680b309a6133495a8cd08b07160c22293a91b81160e2d0859d140a321a280c0f1005512ce1d586091bd2167c2cd8ddd1a1233a402791af083a12cc2808583088a37049c680b327fa134c26683df005628dc8f685bb04160342259c4e31ba6131443b842b8fde08ac1128d2e81fb4b640018de50c1237a42d0859b111a10ac02a9275078a138c20e80fd1bba33a422f88c901f614042598dd32572218207ed27509c637a427c8dd3098a21bc43180fd1ae522361d58de900924dfc950840f09c622344798ddd09f210266da84091ba523ce2d0859d0b3e166c2a6845f0a2228145048c87193a32844798ec50b7528162d0859f0b3613442668a05193e32142dd93c71d89223602492a109c637a495b888c88574b640018de51bd210ac95b8dbb09c622362808ddd08be47842bc888d098a374a2bcc6470c92150a215d2d9000637942bc86091bd223245a884e319d2377469784f9044a10ac6e94b518c124b640018de50af2232495083c316a211240088ce901f62d549fe8dc096ab02fc2cf859b07b64884564921f040603245b14b519bd2167c2cd8b512442327a5a8c5a10b3a166c1ed8c891906321c6ee857b191e1b5480a8c8c919337a42d0859f0a9a117c2c183c3109232447ee8c82909313d468b45838b3e166c2888583109216dc64f48758c921762424c5a10b3a0f6c2668c868b0716742cf92be8af318246f4859d0b3e10741e283c323d6004427185830af2153422f92bf0a21160e26484c510ee4b346974579817e16742cf859b0b06318c6338c65099a15e46eb473b90ca210a2c1c5830e760f4c16388490fde089466e473b99de34ac6998449250e349a2c1cdb919fe36c422492871b5910ae9ca84c488130f4c9cc84c483b303ec2594003a5b2367c6f28de90bba000c22d8457088607646e085dd0b320ebc324938d240619ac336867d260a0054016804d0096102439d92f308564e1c8208d330bb2180c6ad442b8b3e166c6eb8d150af615fc27b8cbe83b316646808d0d0c9219ac336874d0ee21d9467d8583085621d43c9867f03b233dc1598cf290eb1abc3628d0509d6131436c88751191160e2cc859f0b3619ec3c986030e06160c24280b7087e51b42bd857f1a0a13ac65f45838b42167c2cd84390af632ca215c3af24ee17646798217057233ba001cde90b42167c2cd842b000612cc25880f70d1a19acad886490b06035468480c316922d449718b548b0716742cd85890b063282001c5dd0b4216744308863107e20d41dd802d000600ec2168dc11a124c16919887e885716842ce859b0cda19bc31d86490d1a12c4430883f0856370207ec5a10b361a5407e84b8886316842ce80ab0c8610c2979c66b0cda19f439e87930dfe4ffa973c5c50cd54b661f883ff080a4b446cf4ced808e33b2968d37f19d121ae34785a10b3612c443592cd8fde089293ec5a10b36111c93e84b110a3218c42852c380da103c04e52bf98c6133463252b990da13126bbc5a10b36116434784b09ab74cac9928d5b056235da95ac6951ae54ac607e8d72a41b16842ce920ca51316742cd9288881313ac1de8409098b16742cf86b309894aa66cf83ff1bc115de085941a89cf16742cf86b309ce15dca0484c48aef16742cd875109ce15da951c0b300554a4e058802aa5131d442bb52878c9251b2668c5a10b3e166c25c80f701a209ec6648a3719a14a0e05680b3232549f62d0859d0c7a10aa1e9c5a10b3e0f4a906c0a7085947862d0859d0b3e166c6508c87193a47ac2dd83db03c6149a8e8c06d013922362d0859d0b3621bc4388863111a12c4951857699a3334401548378b42166c41b51cd8d760c428e4c0552305146ea9b92d90a35470e257849b184946d69d69242954723f45518c670932317a621c2091885469e36e93c6a3031bf43c9510380ee440a8bac61d0bb13b160f284849d533aa416382b11d89459e00993e0a2c3005401180d2a26f458412451318b9e19b2891c0c701922992881c60707d543ee041808114ad32dea6a8cb6a1c31c0c29550a786da4c4a81dc67f234a40ec17850878b8a18da842c6c7063d41de4e6904d13554166a6991a4a0ab0bc417980ef048d414600c80eb048e4692826c6d50009410636486c50f253ca637f87930d9214b278cc4f109ee3ca2786c6470cd93c0e9fe919501d60bca77bc4f9078514be7818f191dee14bc786503b81d6))) (q (q (ReplayFast.packedGroup 6 0x31ec666849f1b82374c6c38121099621c44298431241a355c6b78d0887bb1e34ac9868109c6413c1ed83e507ba0f1c00a8e4687bb0f749e343b580a6000c2cc9193090a30841ed83e3076a195c2ce842b23b646a4446442b8cae16742cd8c7b1942127c8d48ccc87bb16742cd801513ee28fc56691db01310ed61d78de50c92232217bc3af10e9014e27180030b32166c1ee9193090a0ebc21983db07c60f0c029842b1bca30842ec927704320bdc1da8d511a8610d44c482e11ac910d62db853911e64e9a1dac59b076a48844fd442b87ba014c22c842a80a712141f19193075e1664029859b24422832215c48507b6138c43b43dd800610ac360878d2b261a0434283dd0bb110ae3c684a114110f7633e86810d0a1e3427180150432563c1ee92a1085616dc8ed88c1234215ec46781e32b7a14ac23b8e3288570864344867d0d0a000c2cd8a471312276c07e84a707b6105448b8417126e02548ff8967068e08bc6a043dd8b360f740f191a114190f7633e878d0b3647dc5068a1113e2476c256890880a712e43c991930dfe10cc2ec401d8b8e172c1f1889c800748842cf859b085600741ee842b1bd2223c02980030a7a007423f84810f1a19f40f791f710b5000e215801d0b3e166c00183dd87b630e21eac59b0b3e30e2001c0030856223c2cf859b141232fc1ea843528d50f56447801d0856014c20a84170b36167c5048a39146e144c1ea87410a1a16045b18c9f0afe332c022932b17b20f7424292470f1a332436784a7024e4ba456443dd808a167c2cd80e901e22b243cb80970c5a33221eac045278e11fc242843301d203c42ec8627012d000e029842b003a223c2cc859f0b360ec4001841709aa28dc65f84d309a24f1c23f8485086a150429c81e525ca145a001c3b100a610ac00e888f0006167c2cd83db07ba28dc65f84b909a24f1c2ec84332332464c5ec81eb01d2152433b857f0b02332c64f8b630f2e139c66484110c5a2eb45908ce30886337a029c42b003a223c2cf859b0756014c1ea84ef07b60f7c51b8cbf09a613441e0802b278e10d4076919289df0eac2cf859b09aa28dc65f84d309a20f0427c93c7106e121421a850089ab13542668a2d11390f56029801d07e2000c6f485a10b3e13bc6f0840d19d2374c1ea8db489df104c6f0405389de37a4447842b00a60eac00e80031bc2103423f881b09021e3433b81ef23ee10ac33e859f0b36211466446778b3e166c48b8ac907b6135444e44ef9bd2223c215805309de4adc2f1405389c64a8402988491bba14e4277cd1709de374a29ecd9f09d613c46e985391bb910de008945a8857166c2d08c248793133433b93310a4e1e1c38181e922fe176421b854a803b16842cd801d18de0f2429e937f1b6a0fec67443c98792000c5aa43c98b36168400e8c6f07d6463c592401d911e16642cd83c9076210ac26a801d13f64f1c44e851d07c612e43c9489da78e11fc242843303de43842ec401d8792223c21584cd003a0f0c29ecd9f07e636d200ec3c9111e10ac26a84cd0762166c1f1801d08660f0c2ec853d1419007621583c9111e13341e1889d08560f8c1e4851d111e0ec42cc8d9f080233a45a8919303ca03a4606801d18cb18dc631c28f073d00763158793003a12e2606c631269a18d25a8c67d0bee56cc14787228857167c2cd8c79000610aa1e4c0030b3e166c1e48c79085710ac5a88b558bf637825a8c3ed270a2c9600783c5159b367c2008ce8908707a40f793830a950f264478a0907921e34250c78908ee4d7c29443c994120f8c1d6888f0b360f240f79193094214ec25c801513f628341e2850d0a7b28b41da8d9e894328241e485230b321e4a1e4ca0907c60eb4447859b0a521e1c37f8aa7232610cc2ec89fb113a2824294888f086a10cc3c38aa7075a37a42cd802d002a28341e284a1122e2b340c4853d0a1a28b41e48842959b1664559c20903e52a9e0f584790a952826293852503de1e342424a058b3a166c2d08cb50cfa56cc6f048f3a3421becaea48c99f4e176244ec0031bc1223e9108872911b223c63e888d18c9223e4478acd093e2aca447c4a1095a328a446c4a7154d222e9bf811490ef0f0c6cf48738b3a166c61f486fa32621ae0748acb10cf128465048439086367427b8d14908713ac421486588fe12043c681ef0a5921860f5854a90b7167c2cd8cc90b3e166c40d8ac9108b129c64f484389de344a41bc47f09021e2497745e38a8615143c492f48327064c606458393f6245c2508a0c89cf371c2218da4898b216c23f44b98e821d142ec44b78cfa464a259c0e909090f5602e84c527320f52215c5a10b3e166c64f8cb318f2127c2508cc928f62b221e9c78d08ee14b21e4c1d9005a45fc0a5852d024e17ec36785d883b30054013814a81fb2c944fd402d8bf21bfc2ec40039bd2000c016868f0c1216842cd80fd096e49f425981d91bba0f241e9884310ca12c4230842b1b3d0f266cc8dad09f20f241e180490839076625b868f0b42166c22e84b110c21e8c0ec8db4896703f425b8de9000600b46cf84b90966377225bc3f91b6903f66f48003005a03f46cf84b71bba12e622e84e71ba512de07e84b307e2101496844b380061a3c6f485a10b3649f46e98dc1256e345c27784c510de21b443188c5096212e42f1846101ee365468481c7009e) (ReplayFast.packedGroup 6 0x86c03683ad00864a4a51bc411146e0b248ab4a3f8562417a51bc41125b63f92516c20902212846ac4807a941310445048cb6941b283412c82651ef128367f6824d203928261259294940b5794355489d8c9622724fdc9fb1ede09647e349fb84ca093480649f784b23a924f8c1e505e9276ea1f80d29313123c5d144d781d2038c21e4161875a0f840b084d6926f1ad418944d78a52135c2ec49318076177c2f98e0a925f24247b682591f6124261328f5c91e750fc06b48cf888611348a248c9919e2322472d2211761233e221844f1e092326893845b1df9231e13f921291471e34355489da8960aa405a82f4911f0c1c640488da87e3dc23c5c5ed0f15221601f846509e61ea41dd48779fb21a547f2426f84de09847f2486f9dbe0b1c7d7451b8822146c442886f10ee29b4308914290ef01b4303922922f63a4410c83ad0122082495280e7111a49a443b83a8911b039c9528411075a1a240ba943f111921be0368607245245ec748821909462dcc24b84a308220f2c1d6807918220f6c344817501e6466405e888d152621bc52b488d81220824952815f1ee207cc402818b10a522160368607245245ec748821907960eb403c8a9916fe024410492a501ce2c144378c3b236e21de0b381310cbe00aa28dc8c7040210441e58877061622145bc86f10a36056c571488587960f6c5ba937d10ae224ca688ae290ef03dc38588751c0e3f64132914290eb2dfc439c07b0d5521c60ad954926b521be1a6815b23aa4d6a435c67d103d219e07382f490bb03a425b485b8df614a2429c64b26e5210621890148fc7129c98642d786f60b5c1628fbc85af0b5c7d282d11db11eae383956c8983100c9769450894342fc76d82c320650f663a383788753128493440a580ba17c41d4802f0bb6084c052863f11461f8c42087ab09820f62424c5c70c612116123926700de0bca11bc2e1046d210e0fc80c517fd06b60be8381035920de2e386368a6f07b461044738b4e4b12236c4e3029a31520ebc4230e6e06042368537110a075c42e84729003145ca3685128fc3148c1f747cf850e3aac17a47a5872205643f045378b663bbc29b410385f60374081471584b6097c38a47798e7e1de216dc2db10021a623cbc67100f60b8a3a0c7670f251a7e1048681870e0e7233bc0e7293a0bcc0f986871d2905de15380b502ed178e12782511c85172e5fd8ff48b6b1e243c8946723fd167e1a986fd0e49160e18186750f3e16d4257869e8af71e7c2da84af23f9151e002834d16e51506609904d183914fe498892f005514f622f845d1de914ee09091cc887f192421f45398ba219b2296c45922b914ae27786668a4b431c86884ed1e99140690a846108b23bc227dc4fb18a6449c22a8f0489f745147898449226513be2e2863289cf172431944d58b9618ca268c5d10ccd13362e78666898b171431844ad84363d2a250d1b722f511f631583550e4911ee94586a6846f1e9411b41a58be618620d1c1a51d0a068c764447996a6326c2b68c9488ef01541e2443588862f0ca3c41cf8bd634d45e2404b80964ee20e6c7c3030e073c0e6804b25bd10ce37d852488631b7c2ec43dd8d0e1e4a1e9d28b0d550ed61049322844307ec3e740fd8bf60f9a001d2210b3616840018c2480a7010c951401d8b9a1baa001c00300a6488411083b5003a1b0435e80fd10ca0f6c1e988430a510f4e001859d0b32166c6608c7b0a0a1b7c61092a90c12281207ec003003a1b041108599184211dc504401d84420f4c1ee83b52442014c00185990b36007400a8a2d099a141450483db0b0603f44fd91ef159a47441f1c28f255d0f761d883af075a131200ed3c7003a227425c85d90866464c21a879287a70ed4110922100a6000c2ce85990b3629046608a3f09f6141450483db07c631ec95493c70bb20f4c3c386fb1eee46a417b886e87a714a40f791930ca21e4a1dad22110e6088491080530006166c1da85e3106e1b04266851d145a0f4c218919287a71a0472343b58442488402980030b32166c1da81eb08f611e461084310f0e151c2668a2d08f90ed621982212442000c2cd83b507a61e1c3c486bf0e7a12141ed84a1002a28341e2866d07b912861d785d887a708841da83af2442014c00185990b360f4c25683db090a324c2668541145a1282256c599000608841e983b508660ebc2ec922100a6166c00a8a2d078a12b21e9c6c10a8e07a41e98c20895b08840018599099a151c0f081e907a630843c986fb044212141ed83b508660ebc910859b0bb227ec9548c651599128625c85d908661522215c8e511a6569a1eac6bf0d8250d2029c053044348841ea405380a607940f780e9085608848d0859d0b362b2c66784a110ce31ea250c6fb23ed0886215805303de138c001859d0b361c2c25084ad18f608848fb44cb882a4dbc20e44ad8856014c250859d0b3621aa250cb8100a510ae02981e52342014c21584310df616640018c2109c61ba4001447d875e227221ac7870a3a2a9a218c0e903de16643c98431075a0f8c1ed859b0b0612e2218c52d0a7e11fa215c05303de1e3423e852a87cb29e42538bb087bb16641ee87930a76368c22c8dec87bb115c22e8da6876b1a141f1848480a7000c2ce859f0b36014c1da878d0d0219f434483dd0d5e1b0c3608a090a520f6c23b81e32342)) (q (ReplayFast.packedGroup 6 0x15669568285207514be2e986e5004a173c1d58017075e0ec4069866d16aa23745058a17142a156436a915b0a5e0b3c85c4c3ba2924404226912897af009400b80d117ad30e624c84af1449252e4a5933912a52fbe18295ea97b700942e787890e7e0ab41794bd797ae2f6c2e791310f8a19ac00f85c917de30341c38bd907320e749f58ec2981b00a400f80250b9e172481d82ad032a091c72f81e503e207bc1cf8bff866e0bb25f7c0250b9e1cfc3b382ad17de0e723e2c3af07621f125f5c4a5091e28825edc3ab075e2f6c5f5958b0ba600a401285cf0cd619b41908bd9055a40ec72f81e5073e0a142dc4bfb933e25244dc89b1000a031c6574bef83ca397a5f5c8dd23be284a5edc68d0b9e19ac5eb4bd9870e571487e4bd787560ebc46e899e92af255c2b9856d145d255e4a8856512ad15f62be818897871a241d683af01e6121a5d9c6fb2b252ec61d583b12296442c2768f60975f19f423f418983124bfa5b0c56f0aae29125aac3ab075e23745014acf81e6465a514c025002e034a4ebc9d7267228a2549c3530dfa0cfc0f1910488f7171c30e847a93ef128c32c81dc92c745ec97e4741a92a524a0bcc209220905860b08179013d137e82084de86df53941b7923c82f305e403d816113ee1d044b18a0986b24aba4fbc16100da0274023958722e5258e301870727091d0669e87411a7a2aca3a0c66d0e8248ba110c17d0ad60df40648220925f15442b5856316c1242630186fb2709216e329836d055d1b2648494ff125d1a06340824d13ed1a0675882651d250f762488c4682f3058469e806d02f208249579587073a33b4a3b81712836527c5668f0707d6496438f85c50b8e1e4c3b186eb261648f41b68667169d05e60b0806d075a0a9435586a90bf6527c0bc9384854b19f4706417990ba1924ac38e2f02e245d442d86c908e505860b084110d020f74355878d0e3e19141d682a514125364a05866d0cfa19ec32284830ed61db410d896112c616dc0bc848b12cd0f761ee8a930d020584208806d246629ac0488209245e1db438f878d159a03a48c9887f02210f763408a93054a0584208806d075a4bf4566871f1ed61d7c3b6922f073a025c0f281e7002a0f7440f4ab38c8a191c3c949f182b20d2c99b487790d61aaa43ac65f2af11a0634082a51412104443a4681854a1a0443b80e700f60bd243bc16108224a5443b82b1058e27c434a8f05264a412a4f8cf11264a415a340c68d14d60a940b089f100f60bd417881e50d0222724f8c68d152521c64f8839c8a370f84383958e854b104474885b922f60a94910859f000a21c428d4a938cde058228dd2210a36311a438c51b152e0c2c5be481fa4ba176432582f28d2f557c58242a5854a4aba303d265040607cc08880cb02bd0a960b080951d220edc073917b00da181c914821908220eb4a638337054a008434b8f232896062c55948119f6e19ba1dbc6450c963c8a152c09522f60cdc748809100da181c10c816108220eb401582a5076e1a5e33f807b2b7a120c38f45779f760b1c77443b7a87e4a92137d0a70f250586567887104de2d5496d806d075a204404880e702c2181ca6383b70d124bdc8c98175017a00ac0c5857722e50ede438881101ce0584303826f159e531c0488b5525b601b41d683b700561a5c54992a48d2f3c8c5a7810b0d2d0a9615286831e450ede56788711022039c0b083a900da181c91492db0262042c8b9416190e22d5403683b725fa0bd43c6881f0d060582408cacf00da20444724b25974a12645d84acf84de025414183b722ce239696d917290e31044402826f1786282420886ad16fe21c404a826f17860edc010801316aa1044356806d11ca081461d83ad07b603d490748e584de02545e183b700424b6c98b917290e309bc1ab809511ca09bc1a284110d5a0f2c03c8b0502b62b3c4388c5b0dea2c92567c1ff03fa488456748e584de0d441378bc3076e2f5c504834508221ab41e5807915e22ebc472835310e22eca5ebc7ab026646da472c1ff11c92f0e1418e90975b3f0c7f084ed1e4d2d5610c8027076d176e5f58bef1f92176c7e344838dba1762137d2db082201b413782930c0e48a45aa934d03ca167c39293930f1a1bec37b848324ee0bca5bcc1e505e52d8e62384a515312d56208880504de4abc96d841105261ab45ed8ac9a1aa0b247d7486fa87e4c5a137d2af25b610443568ac900862d54437826f16fd2d56208880496a34bf48ca4b25a88205ca590c6fb0e0e0d62564c06d012d2a9e78584eb1e2928de15582a70ca60dd21dbc3b72aee104440283b7146e2a9c5648fe7058e3c4c5498fcc9593177c50482c908b20b3c7b98ea1230a0b845498f88876f28dc55385df08221ab4504806d075a085c023802b076e1a44564845916420b3c592918517ae513c7574b25812a116434882fb156d2c861db8aa71592116451b869108221ab45048b9c959b180c37d83ee9593403c51b83b70d222a9c2ef8a0907e217cc30c88b124920adc20783f120962a4c782850115910ede8a29019146e1a541d6806d042e011c0158aa70bbe28241f885f30c3222c49248acb1e26014c0588acd076e46141dd84e305c200fc0a78f38959b110c8994acb88b62b2601d83ba954f2a9c207910e954f103c16482cf056e2a9c636822b1d752a9e2078ef11527) (q (ReplayFast.packedGroup 6 0x18f430b8d071fcd1fd62848968869f24f41a787f51027204c13082551ee5204e7cf824f1ff91fd61a7824b13f9175e2f6951c869f0d3c3fa893d12720eb41d88f9f214a42242f693a12a3a42bc3f392250a760c941938ffd050e175a1a7c93d004a173c1d8881302020d3c1558821244a14ec7f082b120a5204e1928327020224f401285cf22de0aac7b982b11fe51fd600f83ab0b92204c19283270fea402a409c3ab138e0ec4884853b1026208c1a749c7875624f44e38fc293fb040494d48178bd21ad429d881711964f22427c3f308de2b2c42793e893db0eac1d689dc93c724e400b83f1003e02724f0c6e905d9277688e83f307fe44821facfcf07ea3f920e7c04109d6073a4abca2b0f8a4bfc0c48a3303c216ec4ab49c784c241f24d9c939003e005c04c499b8b1226e24c8c5d309c61bac176498192e626aa4bec3ab075e23264648daf21ee11247784965899a38ca229ce3f12ca43dc2298ef092e7053c17641858f3206120a8c0290756005c1d884e324da2eb40a881c51fc525a60148017275d259622584651df9257e080897c927326cc49c899a927b005c8c14939875a0eac3bf44c18be21302480c76f0a1d11f637e847c91bb154ca1747c38f860542430c0c31da51fd608082488faf52dc12695d88f7b173c3de866b21611f4633a867312fe2f0c50047bd87560ebc83e844d212516ce08089808ab304044c644a18f0e1c8a20cc5cf0cd50bb61d583b104eb4a648888f6709da453a12ec9e1267228f20fec9a30916267a0fcc6c904b9076e2a8885883730eb41d7881a82e70eb41d78bae820304040b995a5254905ce080820301ce174c01285cf07560ec4919817303124d2c0dc85d722f24d3415686e706c23c8c03d87b115aa076a0dcc173031248cc2e980250b9e0eac1d881790dce06e41c282ad06c23c8c56a807b03b7145483b88dc8373080c1ce417382e6039c01285cf269606e47919179055906e6101878d0f221e2495787b1066a06e4176417381ce00942e4934b255e1ec467881c703a50406080817303b6252448189c11786268c24d85cf2466273433483090cb642820edc3251292173c102923322f20e7c81d8a290bad05ce0808173124d06b619b824682e705cc919894882f708149a6417392062f0c1d683b1129227344d18991040a4ce4ac589af24e625740b99105000905ce03e81fd07560eb43ca834d235a552c304841913350406250855912062f0c91081011372065c0128017019e15344d180c303f2173c1d583af093205cc1828ecf1d964c6c50b866d089a3b620b9c3af076225cc1c1817b112a1f5c0d692d312be064c4b241018b66488448180c3032e009400b80cf03f215345e1958b02e604044308a27126627d41c18799095601fc3fa81db12010406510810113b905ce2e7862d04e9040649c8b5501be007c1d58017075a02644fe849500fe37ec0808dfd07ea1ef470087d10c5605cc1a58a4a90c307e4430838301be030c2a683af076212643cc817b120222543eb81ad25a644c4956862d127a01fc495c935032624aa49ec3af0762278c0c989f890c3562c91085cf13c2293449e84990cda19fc95686cb0c12294c3ce834b283116ce4818197004a005c06785cf0cd2030c4e083091db2196c4e64559832e12844818025002e488406785590186294493985b3149224e44b4830900fa37d22d9c903032e48840128017019e218452892731786065c2ac8c3914a24a7406181f90a9a007c2e489c706a6139c3a585b3112a22643eb87bf117a3a8c4f68bd927d616f44ae49ed83f2257c4f689e5186a2f2a4e3d29d0ba600a400f80250b9e1724190824717b2271c15681e5162a2f5e3b8839c94a3065c2ac85d3005200942e780172b160c848c18bd9055a19ac58a4861832e009400b80cf004a173c00b8399070e1dc41568a508ab300942e78559073e0e640f28387055a397a2acc5d3005200942e788612b160c845ec82ad0ab2397c3b892d490c300942e783af07622f5c1ce83870ed20ab460688611cbd2f5e33f81e503ce2f6c8d28793066e175a5aac3ad076205640ad8a3993ba4ce451c4a4fa672274a489c9052672244a250c4a11205285648e89070c1e243c249914289432f5c91984a08e971d2c525879f149d1d2e3cd879d149112863a58205269a28542504ad5804a173c00b838503820ab43348a51a3062c52514c66d0ab11d2e93c81890ba6007c01285cf0b9228a433f9179055a1d2c81d82f3048e0cdc72a4a45875e289c5228a4d26a2285a514c1890b9e19a45148a5115aa2fbc32e8a16945306245aa83ab075e2ffc1828a291836284a5ffc18916aa173c334830b0cb62fbe1d583af0762425c85490b722d6420a5aac5cf0cd20ebc1d8896d12e62594af5865b212e42a429890b6942b174c1d583b10dce1432297c20507160e6a250cb55031208142e9801f004a173c2e49233094219fc8bc839f055a1d2c81d94c705e6091c0f581f117fd12869198b550312081400f85c90942091c882852e894300949a585cf246619a46298b550312174c3758c5b070a0ab450a8bef0382128262dc025002e034c8b64c53a4f21b449198b550052173c1d5801720ee0d4c8bc814f0bae40ec5f78c5513552d560c4820524664d342974a1591ba0c244e048dd87560ebc1d88c55213242e485585311455) (ReplayFast.packedGroup 6 0x5c49a89330a7e15442d6889310ae0f3a04cc79d0052007c01280170132231444b889311a6215c1c98491126a24cc29f83cfa5820f3a248c3af2a5a276448289d513a601fc2118e72872724b4a9689d0835f22541d684e9075e0ec443283a101be1cb4346933913721e74032815b003e0eac00b81af013223147328897112624b448389f913a227d44f988d310ae0d2c379955d2a7254b499992c10e2617743f841af87560eb407b88730b0e0216496808529a1037e1d683b109d24ce444a89b900ca0e840ad83af09ce39bc43280df092203dc3ce815b0052007c0128017035e53442d689350aa214fa0d7c3ab075a4474042c89310ae225c469879d125a27444fa815906961bcca9c952d266622ec38a80310f6602140d740df8f3a166c00f83ab002e0eb404c9165118a28547328893040224b44ff89f9072627444fa885702b21bcc33980df0f5a14cc45248c5a9a2247c47b48bb83fe52ca273c3ad076213a41d5852703c6105449c8c6309cd13a603284e9147622544dc8a070946173c1d583af21fe449c33588ce89d322544dc80650742056c51a83af02e6281c50d848b09d122561d0858500520eac00b83b10b122682274c423224d124624884e913fd124624884a9144916c6014801f004a005c462853e82df07fc1d583b1127236ac2868079026e15340b789c50b61056e2bf87c480cb056c00b8029029201920fec345255d01961d583b11b560194287415b8742249c44a815b0b1226e40fe8903094a267a0fec58913720eb41d7881b03f9056e1d0858b1336056c1d583b10f3a07fc45d94b30da25512462c4a5091623dc0dc8932912b0d14297425d875a0ec4378825c87430e844e648559d3221522bdc2010af50e8600b83a1230600942e781010556005c33680d71629220e1a6800490ab407c7c982bb1d8d0e8600b918310aa00942e781010556174c37383ab0762144c28683a1038a30aa42ac37f070626548bc8948908705cc5f54823875a0ec437886f3147120863c5910e87270e4c4af481787560ebc4b247f5ab4a38ca3f7c3af076224aa3f3c3ad0762275499c8a1a8eaf0eb41d889128daf01e449c425d8de6097235dc3ad076225e499c89848c2f0eb41d886f10de6252a2fac0250b9e0404155866d127a088a298ca3526722762292c757112913a61d683af092e206c4fa43a18ba6070c2c583a087eb19cc33a8a211786262a1e7c10112450e960b9866687431b9c6d5434f894e210a062c0c526310b160a78f9e84473f345f18f9e82a33f34160414f829e3afc163902a829f0ac415d8ed280cb174c1d583af0dce1dacad28e33133d00361a7800d00ca053c1d583b1000a26ac5d9850f0dc626bc09b89cd134a249c0c491ed136223744dc414f8052005c271814f02430eac1d88531176213a4279910880cb003401483ab002e0ec42868980801b085449e8939004a0e841d585c9075a0ebc1d8815104460b140068fc31faa3f847e78fe9024217a440b84eb0dae0c944628cf11ee617d44508d790c863e22006c1510762003416882c700720e942f6806509c60bb4a5c90df09d64392032c2231272007c1d58017075a01941f8809d051e161a032c3b1058a01921d2c3ab20f900361d88151058a088c10a8939004a173c1d083ab0b920eb41d783a5001a43b487b9109222204842f586d7118a489429d8313064a0d6c67882ad201640f42fa8882801b088c49c83ad076217b4020800d04960a3ca8e89570fd2447c9ba914c874b00a41d580170762138c176814b03862a9c778400d87620b141118215127200942e783a1075617241d683af074a43b487b91092222048436b88c51196489429d8313064a0d6c67882ad2016003481e43a587620b144f18065877a20cc41e922500c90b1635d86b5229d01961118215127200942e783a10b920eb41d783b1243244d48a79125024214ec189832506b633c4156901b20b6003603280ab0019088e1a7893d07560ec47d790c721a2435c2f680410d7613ac36b921911961fbc2eb824b13c505461a7815104460b143fa90c4858b24f47d782c520d1088e0a883b107560d3c292800513561b8c1d5834f218e24f47d783ad0446215486991c70f15088e1a783ad21960ebc86689390446092c93981b9219e268a111c005176626bc1a783b121a21aec090893d1f5e0eac86385ed075a432c01285cf074254743c5895d0fce0f3c3158d790cd23f3483441518052005c0a883f50c2e20841d2415192720eac0a882230bc217b4886828f0e3a25ba0a8c93d02a2208a410c93d075600fc01e8fc2874b185c1d583ad076220843b7800513221c740a883a5223e4424852914d04ca4e821d2c5cf07560e9416489570cda443a4abc95713da0ef24abc93d12721724419883d244a1fbc29d85d7064a33c465b43a5927a24e41d585c9075a41f484490af27420e9465b883319e24894192853a82a3085449e83b11fc21aec0a84821927a2084411cf9f127a3eec2e782cd2bbe3f9a410c5cf10420b1416995df216120862e7906f0592577c8714617875a3d4c1d58f51127a3c9c002871d1ec64e841328f428a630eac1d783b11ea2143c7aa8f5f1ec214c4272895687eb14240a74151927a05441d68fcf075e3f541d58fc30ba6173c1d087f50ede3c9c373871d1fca0fd42ef85f1074a20cc41a88a10f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c07084ed02963d62068c1550132174c03280dd0dca037c09080d111821652068c0250756005c1d79255020a4d8c13d844301a23bca090c06502aa037406f85d30dca021404c8173014a00141d583af076204840c9858d148a041436a844322290376042809902e6055405280650ba600942e783af0762037491081210326163c91b897d03860aac33f86a9274e0bb2090c9eb0916279206ec15b013200941d58017075e495406e858926c6034477f84431de5037604c83ab075e49540ad808502e602940328beb0242122c4f2890f01ba110c77995a50712080c0e640dd810a02640b98121091602944f2815b02aa0194014801701b9048604281730f8a056c0aa80a500ca00a400b89eb0242037606e8105263a1f0a0adc1550a9a158c2ab95150f8a2902082c3ab075e0ec487c912d09d644e204cc099075e449a04cd22102aa0194082854d01321f1406f4105814a0ebc1d8810503262652082c085014a05cc082893308461fba082c005010a05cc090879d0b5a225c4698155020a056c2118b950fcd056e0ff80050f3a05541d683b113b24ce451a842502020d144c392af02062452090ca4108462882082c0050dae4cca042c085138103861d783b1225e110c89f40df81be15bc0708958810b1ef40aa80a5000a01942e983ab075e0ec404286f10de6056c0c981af02421b94266825d0daa196489d810522310486052812082b70eb41d889e92672273a042c0a5010a048617e8309020223ec34f897a8133158c2ab8a40810b056c002879b02aa01942e983af07621b94266809903262d842c68121149a128c2d6889711a6021434890770e2102161d583b10109048636a88248133174c03286e5000a1e6c0aa80a507560ebc4f589ef0ad21b5432c913b2232456c090858d0e5202620adc15b102e05540528005004a005c91c91e906f60d140b789ef22f2035a0b7c659085639da0adc0a502b6040417e897a82b748e42e783ab075e0e2433587f482ab01940aa8a33014a279c002810113060e1c9178911020648e451741558e9a17d2090c5690886113429290ee820b173c211844d0fce0e948ac40e18a9a06245b040df81be15d42b88a3281bf285c2b98a02814b17d40148065076202948be80170296037c2e989e081bf01944d540dd87560ebc1d890f9225a13b47ab40a5814a16dc05285891362060439b80dd01be284c4a68173140204044bf80e1020a0df414f83631052201c3cb86a881bf02942c483ab075e569409040dd8a9a02942c489b1000a01941d683af0f36037c06e81550ce219cc23f8a1881bb001403283ad076203720aaca030e6e16741c780250756005c1d683af11522294440882f116e28643dd8bc31036260c48880d111221f8a06fc0050f361534052858913621cdc2ce838f075a0ebc1d880df129a185c0aa88a9110220bc4a788df10ca254a0aac3ad075e19c4339847f129d037e0528589136200141d583af0202569406f81219c6604163b8923881bf1e6c2a681810e6e16741c78029003e009400b83ad075e0ec43e8897f01be20bc46f8a072672219429f89d3140207dc9eb40df8f360eb41d887d111521bc43798a4f140d029600280a51482282c3ce822112aa3ecc48a81030202261a052c005014a1e7406f8fb3133e08844a440df814a0014032879d01be04140328029002e1ec42c7814b024104161bd838b17f6240a081c4a50402247c06388990f7e040a06fca03044248cc4a840a5814a01945078a2f0aae0d6c01285cf075e0404157898b02e628842118859108624647d9858f053e412206ec6f10de6275a052c74b071e001403283ad076205bc0528a03141e284c3e88a0b121621ec2cd854f0e6e48c40ad8a06814b001403283ad0762055406f8bc3014a28c45248a43131a247443d859b0302037425282011476247c99c889f13be1e9449d40a582aa037c5e1874b071e0014052859d0e6e0414411898b07ea24643c28303094e22f432e869c820b1cdc2ce8bc30e960e3c00283ad075e154425185ad11360414454867108fd041637886f30d761ebc3ab40a5871e001403283ab075a0ebc1d88a2b1482261c0d789150ac6166c25185ad01ba0c0c2c1867504024c64449889903ba200c45287bf08aa119c1718733020a43a405290f482ab1d2c03283ab0202076c339848d02aa28ac5208987122a158c181820126124c640ee80bf112105be0dc80df02de48cc080874b03b619cc0aa8a41044225520edca49148626340ebc48b03b506be1d683b10de21bcc298416f8b421d2c1c7800500ca0eb41d88a03141e284c3e88a0b10f6153c24b8737140e3cec0add339112651344e9415582aa154424581d682ab0e3c00280651046250451740df8e960e3c0028065143228845128a1d1402166c43d84a30a9e1cdc3f385ad0de6226c45486750b6502661d783b10a964fdc2a14085a2a2444c275915a80cb00141d683b109d222544dc83a102b60ebc43280650b620e4a032c4e900ca24e406f83ab075a105431692730762149c0aa95930dde01e444a89b903fe05bc36881fd2a4501961d080df075a13a41d783b110ca4ce444a89b90f3a01940ad83ab0b921cb40d786090c6e026407b80850726534444b889311a6215ca9689d913aa274c21192c1223643cc35d83f701ce477c3e78e7287271e74014801f004a) (ReplayFast.packedGroup 6 0x1ef600787de864f0c9c29d47bb8b4e16a43d9c5fb07dd1ebe67583fb1b9d1eb690e8db28f2f01140a44785a87e00aa3adc5fd0c6906860d088848eaf0cbc1ac474b8b4e16a407e46919b521a446b34143807e050c92083b88e6f192c3b686688e6709346b447138d661ad43898d2c8e5b169c2d28d83243a36fa38ac5a70b4a362c90e8dd88e27505c6904711a2ca373a37ac25904a6347a305c5d70bda182ca98449b893632b2377c03d1aa635d2372c46f1b851b5e6c18d8508de360235dc03d17cd136e2d385a5022e047426d8dda88a31aec9198450880f213420345558aaa2d742a98b568aab15542b68ca488a311442d185a50dab068c60e46bb88a2168c2d294288acf1aec2b38ade8d772d5c2a78b528d3f1734335469d80b60174a1e44518d3a16a42d284510872370a067c0cf18951146228869d888a373a228c4510c92370a234c00f27991146234869d08ba11446de469d9b9211146e844698b4a16a49088de708d2342a344c0112475126e24c849b198519ce02192dc8ac30644a9582448abb06f405044c7851648fa210c11d09da131a13cc71d1c09068e2108c170aba30fa067c5611681005647f81a3033e008c10d80150ce6272c1c3838b04f2251406780c31d6919ce17d81a8834745843a681a28bcb19d42f2465988d2420a062c56b0189068e29c81a289a7134c0a2850e80eb01d455e46178c4613aa05ec0bd0caa0aaa306c0f10055181e65c810c8c03126c86445ff8516488a281c50326f10506a39864903050006000800b028117d63c687208bcb15a44fb45e38ca613aa2ecc5ff1efd003600686068ba7003440f4483801a120a23dc00d08f5173e0068840886300342184053801a014a25cc00d09710f2600683c8805b003401643d3801a0f4a2e5c00d259d172600692648b87003477645b3801a40822d8c00d234d16b60068f088b430034423459d801a4f1a2cdc00d2861165600693428b1b00349a94583801a49722bec00d196115ce006927a8ae30034945456f801a497a2acc00d11991516006922a8a7f00349074533801a48220afc00d02bd14c6006917e8a4b00348bb402b801a00aa275c00d0bb113a65428ad287a313a415883d089d33e1c15a8e9e89cf0b246f344cd801a02444468110895b00348d88653086112461748b4e885722d48d99244884f085c10c8cb6884b085c10c82ed196d10661d18acb007618321c7c7890d5507ee0fd838e87ef179442743f5849a178a1e7c73d132d0ec655a8aa286eb170c1ba43718dee0dc21d7c6030fc10eb605890a680ab01541e34003800635b21d5c0031b990e9600682df03524a7a1d0c3072aa5017e2ce805e87271bfcac0438f8f321d6a1c4c7991d010df66538a8886eb193c21343718b8e5652083c4ab020d0d8e0fb8946865b180440442ed8baa1c7437342e396963e72157c5e50cc509e60d4829f13250976074919283bb26f44da84a31339073675a82b91d2d067e0ee9233043a086c0ee9291039a2b5c0cf422fa342164a0eed22f13961ec44a28383004600543d880cf033d076e12d8f72839b264c1be89448373085c10c85bc835f07941cf41a992ea06a40e6957d037206bc24c81db123507360e6895b12ea4d9c3c69315131e25d40d4821b04320bbc0f28fbf042e0e7c9a68345137a2494002879f2666534403c8897052a234c58f41af835e086410d8fbf144506a60d489b483b7086410d8fbe839b25d410c821b1f7e25d40d7957d039a076c0dc891b0932288a0edc97504360864abe824b042e005470480d9137a0c2c47f41cd92ea55f412581a9042e086410d8015148e245c18581b91c1203620dcc1a912ea06bc0e681b9122d07360d48975035e12bc24d8a1e8373125c48641af81e61a2425641a992ea086410d8b8105dd068e10b821b1629067e10b821b033e068c74d82b51f01068e15882c71d71067e10b821b2651062610588e083030d5c04f417396a252720b7cca9191a125c655415d8bfa0a1c935415b807e17a440a4155801a1b8c3c38fb90e3d052e1ba83710ca635ba090c5f30bc2094c30d4105986212bc5484101980a12ac54840df81be38f484a844320fd037e848909d089641ea06ec00d0e861d1c8ba409b8346067a032c54b0a8a1cf42cb40299d9e41e42339096804b05b4726401f8bd20ef2006c01f001a1a3420c401f820224f401285cf0556088a00bc3570c560a4a006c01702420374032870b0ba600a4006832106ae430200bc12101ba1b5c082801f002e277c48e80df23b628ec49d8a490dea057499b87cd1032056c196401f820a007c09085c9048e026c0a589df003e04842e48247020a026c03283050296055430480df14761c2c00686d701ba4bec40e87fb04f2056e117855882ab24f465b414b80ca24f43148cb6813703dc04d410592da005e03283ab075a005c3148414802f007c00b8104824301941a980dd004a173c49e8faf02020aac8e54105813a24e204dc01f002e026c49c40e18c561c8206ec1fd01b9037e5d9806481bb040403289b3127249cc317834500ca007c2e4893d0b3e06a2068c5e30b9502963c4877681331bf41a0408581863a12032c08500ca280c03285d30052005c3748972810b029400280650ba600a41d58017075a0ebc1d88155010a02640b980dd0dca048406881930afa27bc4f286d521e2)) (q (ReplayFast.packedGroup 6 0xef441c88b5107a1f2c419922508a2021c35a8237023620c418986d903ee1f6a043c063021e17a42c8803f09ee0ef441c88b5106620fc3d185a901f20004a4f8dcf008e5084396863d010e1b642df8db708de0026217800907ad021e0318061021e164427b84511bbe1d4c17087d1032e071c67c814280c7043c2f48591007e13dc1de8839116a20f43e5883310da0004304813b01f201e408e86b323722f145fa842b08422c2c0fb874f2359018600082d50586018404381190e9e018c0514119821e17a42c8803f09ee0ef441c88b5000203e436c942b0e25028e2d480f9293e373c08780a328421cb41fb942b1a49028e07c942b1a39021e108810f0bd2164401f84f7077a20e445a883d0f9620cc912813b1b9e166435a823702361104418832906261b640fb83910462066408c8419014620aa031c10f0bd2164401f84f7077a20f43e5883310da20e40008609027603e403c811d0d6646e45fa8421161610ac0ce91ac80c30b0c08785e90b2200fc27b83bd107222d441e87cb1066489436885a901f20004a4f8dcf097a36dc1fb869d02ba0c949e8872d2842011e3ef8d548003000472b940728420efc6f3400b81f2011c09d824b2321000609d824b01f21a4494a80011bc604ec37a8cd51b9e043c01f8de3064e512441a8863107222d4419883f0f46177ca2e813b0b2250f40f6808708de34e41eb87130012002c031806116161b6421681430c22061425840019b9e043c01f8de3064e512441a87a7107a1f2c419883f0f46517409d859104d24f04129943d010e11bc1eb80090016018c0308001085a050c0fb817f01f201e42cc8cd708151a4609d824b0d4a1a4469446a5a52a03e2348cde31b9e043c01f8327289220d43d3945d0b224f046b545ef821e373c22d8459280e395c687413b82761644087803f064e0ee48de84ed09b711446ef8deb28be375209dc3270275108e6e7810f088611642d285a91a6e4b2c6944327821e373c22d8422827703e409d942b0d2104ee35285ef106a1e9c419922509b616446e7810f1bc651742ef86190d2a347c6e78de30d1e1a5438580f908a2377c09d828904fe35ec6be8d631a961daca2f8e051ae20c9c6b0413b8b52168c09d8dce8d4b20d43d38591021e1a946f1945d24c11a9607c86a50d220a345cf46a589b634c407c8591051a2e3431485a91b9e168c5cb45ef8bde1a44a1580f88d3b351ca108d3a8d23136c69845ef8b22136c41a87a70bde36dc08785e91b9e378ca2e93c324c21c3c68f80f9008e358c14491908bdf043c2f48dcf01f250b403687bb0bde378c30c86951ae916460878dcf01f2169c2d4859089b7373c08780f90b4e16a426d859187e20fcc7838db689b7043c2eb87ed249217b401f8dcf245a2b2c64084db1a1e110c72b8dc889b716a42d284511bbe4b2c0878dcf0f16320427184f70886503c6e544c3851a484a25fc1c301a912f608784f7007e04dc1d984511bbe168c2d284bd23722f1428985908853043c129878a83cf01ac14391e4821f043c6e741119582323455c84991951043e087878f1b4203e421493710e3e378c2d485a52596509c3c88db71b8611bc08881e71a62484c6ba86ab05121a54a228cba83cf11446ef8da101f201249b88de328ba0f141f892b70dde3462088cda101f210a4a138db70b5216949658dc308de342c25f8da10b4616a464480f926e21e440f881e7022241c43558c8a8853368407c93711bc61e4435294270b5236dc6f38dcf0d1e363c6e194211cae0efe6ac82c31a150ae62578ba2821f1f146d040fb860a12d207cc1f103ce044c08784291b42373c1df8ceb01f234c415c8d0b01f6370ca109407162903ee07d84c308a2377c2d4882d155e37ac23785eb163250f215cc10f0852368407c8d31009e114415c8dde898711446ef84bf1a16013c15cd4a72922365c15c8d58897f16942d484610892379c9658dc28853373c1df8ceb01f234c41d985ed082e0f2ca1e82511632320407d84238846342a112c7a72779043e2d185a91b9e0ec46e780f91a6233ac1df82251bc61d2c6db81f103ce043c8d78da1084616942d492110dca317a211c5a50b52110c8b842258b4616a4a2e869d04d608942f08b0d0fd203dc3d386190d1a1c421dfcceb0b4e16a41f883bf2822378a1dfc3f10e961ebc6db42e19b26505c6bf42378bd24a9a07cd461044e0a2c13e8de328a6352ca2e80f9007e177c6ba869108a2377c11b945f044e092c145945304fa352c07c8d751bc6177c01f83a3042251740f8879105ea169c2d284db19ce13b425f8c2f185a2f0426182e119b25084672842308524aec1df44db88a2377ca2f85df007e1ed211bc22704960a2ca29827d1a9603e46ba8de30bbe00fc1d9945d03e21e4417a947d0fc233ac34e87b909ee136c68d87c324c63444a1185cd1ade372c11b8d5e8fc3089c145945304fa352c07c8d751bc6177c01f945d0d23138c3dc8cea81f3472407c4237874e0844055823681f308ac1138d6719c207c414581e70b4a16a40868cfd0d2203e49658a95151e366c2118a8c8d23338467e8de30f2207c40f3810d1ace1a9c34880f915311f7ea0b8d4e8f7309643dc47d188a250746ef47cd850a4fe23dcc4030f7223523dad45d08061ee43da88d48f8b11444168dde8f8703e402d85df0806301c90d844f1a99) (ReplayFast.packedGroup 6 0x186639982fd0c311f6e75682cf20111f46599948e8f731ee481c47858d0e1e123e6d44f262d0ff61fe88d4835b18140d647cb84fa0e623e2c7150cd105b60b68f6488973ccc79b844b1e691f0e0f8833b0f770ef427547b9856a3ba23dbd39308351ed607c815f04651ebea94816d1eb51eb68e4841e8b93091c2e4815f01f11ea6ad882f0880b38643d48e17080a3f1a3d4c3ff0802387a3c9c04f0cfe50fc3c947a39e3a3e4408c8f7c8f27034ca4b80d68f230edc335478f850a4a12082c10518651e163c6807b0c8a56f424187208ea750fca45473b8e7612d23a7c26d0ba51d2e31682e107511cce30c830917c91cb60b480f88be317c43594577a45e15da38ac5b302b51a961cc835700f621c22bbc6a50aed1c4e38895b1287d1c4602780d28deb013ca4846ef8a3219ba372c26d09d51b663449320814335bc2e280b1054e29ac14a83510492003c8bc80a08daf0a545ce46c78b8e0f4a359c5df1c151abe8df93208c33016c2f98271006a177c3f8861905f61eda352c7b101a91a7602d85f32789070e35181c28d23010ca48467783320922339c5b30e49070e0cf8621038613aa2bbd54d0aed197e03393fa8c7f2a4452b813f14c918f68a28fd90592426a23ac00508ea2bca2f7cb0915f242822f1c76703e5176616482b71f151706576908e8b7f3e8481682bd216d16a62f5948080c710c403145a7a6420aac0ef85c50d5218d22d2d0691f5e093480242e39fbe0b8a2a2d2c9017e0f447ce82bb2051124e0f8832087bb15142d2849307b916962a28c27095230922d1cc41187e125c6114599897215222c8c73d0329155606e80fa8a8b302c60184971811125633e85f6861b0c3424a84ab174514ee8ef81e689fb0fc408a875d1cca075492c84ed842232e2273cecb20f6112483c44df8b0e383459644dba35e222a261d12b097b2bd484b8443210512c6595877e80e701cc03780f8895b17a46f9411989ee20c4920801e808b011408c44518f3a54b48d589f0885f19fc104922f255e039c94b842f01f20c44a6386a70b8a0664220c7670cd910be1b092af245e19fc1b580b904de512c15692ad0e36421a216c337066a09bc215c0b901f110a637e9506830f08140c383850391108e5e994ee88432a4c10981f10bc510663c6860304ba0faa03acb0f1c35000600080748817000433943d7800217621e5c00121090efe0008874877b000455943b98002137a137c00104dd0036000800c82ef00040bb4391800219da194c0011e510c9e0009424862700047bb431180024162187c0010cbd0b86000904084db00046104233800244da118c0011db9084e00091808423000473341f38002519a0f8c0010d8d04c6000813083db000497041c38002492a0cec00124e106660009106830b0004477417f8002489a0adc0010a8904ee00091b0824700048dd411d800247c208cc0012339043e000812281f700043c940f9800207ca051c3451ce209b45ee4087827e2b6a031c5b30e4501865c78b8d16d22e4c5c481d71721017e000807507d5002e000864f095900265b2855480030004a2c80091a16138c00084511bbe168c2d28d231a31002600580091bc6017c0879447085250f41e5878b0496352c07c804307661054a1d40099b9e043c07c85a9293e00241f98db6801316a407c949f08a2377c02f806109fa043c02080430f221e2c72d8833244a00246d980871a8a0864035815d03ce0c9429d80631b01021e2d480f9293e1cca004ce570012370a031c1270f09002602f810f0082396c419883f0f4611446ef8061038603e40218dcf088611bc29a8c3700124cfc69d40099b9e043c221805f0082396c419883f0f4611bc004883510c6489403080f90f2207c40f382f301f20574192806b043211446ef81c30086373c08780b1014200ac07b8117024e12d4188888f1ac101860008d1880bf0004a2a4047a3a614d2005d46500030004a1094071cae002c6ae8cf51a1d002e0058d308003011c6f5805f023a043c27680010b2200fc6e780f908a2377c030845908b6110c6e48d030986222421181970f52396a030cdc3021e017c276803f0b220ee441992250f4600042d480f9293e373c0f88db70a6a352c10c815d0bfa079c1928d750a76362436192b30ba6139c698405f808e136a004c5c10b7e0022023cdcf021e01840238459088617bc02f872c80c3043c2f48591007e13dc1de8839116a20f43e586d10979011e030810f0bd2164401f84f7077a20d44318833107e1e8c2d480f90002527c09d824b1b9e1694031805f0e2a3604965872d02321b5c29a80471a7e086c32585fd09d635843578b0b0e164a1434680fa80bf043c2f48591007e13dc1de8839116a20f43e58833244a0004304813b01f201e42d185a70b4a1ad411b811b02b61104418831316161b641c893e303ee1e5402f91ad03f6331a031c7a30b5203e4000949f027616446e785a70b4a0c3c90e87151b664b2c39685351a9201ac3e68d8d1ae20984a158d2c80c3043c2f48591007e13dc1de8833107e16a407c8001293e169c2d2806100c6021c109863f0146046472b93ec8233373c2d385a50e5a30dc36b846f0f59028e08785e90b2200fc27b83bd107222d441992250002182409d83a30d6a08dc08d844116161b644508795046623aa043c061021e17a42c8803f09ee))) (q (q (ReplayFast.packedGroup 6 0x664123454181f6066411d8246844b1e2c2a081191c463fbc1128fd28a83384c7d482251f59112e22585410562176481f84f52089176627984f720b915062a08fc509ea3f2a2a0c4f309ee3faa225cf2f0a82112c1588f191e490ade16482b70f463e0a166cb4f017e0b34158878b208508e611c84f509e644641648fca8473176411c915a8def191c260c74309d5120e239870309d510262b68b3887d746bc9218516809b16e4026427f969a31dc63a8caf18e505267328aa4809b05243c2804d25b609fc8e483eb2b161bdc0bd822b2a061fa439943eba5b6039c115948484ff01343c2814905be06a4159958b0dee0a6411e827f269a07840f282f30bea160c11f924f071909fe957807b05e603ac2048806847f0b7c0d4807b0d06120c2fa404d82924b6c0a4804d02f608acac5878503a6201c1598149009a0e1411581d3239209f497e9183047e004415685c5083e0fac412404d829220a402692db0531013641481492392562c3c2824b056609fc11e87ad009a217c41580512306004485382e905ce47a416f81a9056620b4a81870b01f609b42d986fb24ee0a8c5af9197071a45943b786e311c6100c3d784c0905b1fa42bb404d85d201323d6c14904fe1eb2415c14904fe0ba402688290e4e052442f88292b161e14403d503100d01360e9804d11e520a60a491c90566502c13e835725fa01ec980886705ea03ac853841f0922209673285768c333abc6ff8ef10c323c42411cabb092e2b0a0b6c16d1cfd207e92b8dfe8f5f1ebc18480c316b51ebe55b87af14b513067478def1d1613047444817897257723f4c7e9059e39723f8c7f124ae37da403cedf0fe30b3c86a478582920b7c0d482b323060044a0986f70f0a1c165bc839e8def09f41ab807b05e114fe27b84f5221514de81a82b51dbd12461eb83ea84771c1438084ea82930acc0a487f10a7e0a4c14d91e9047a08ec29b881711f22d3c2488829100e46fc85380fb0dee242493b9196900f0a842d1d58b2a0514de29f8293047a1fc40a482df03520acc2d18b4f103e05ec29b87270dc6201c218481f8a7e05242d182a12b161fc4a8145a38a7e0a6c04987f10b4605ec508886e8a7f05243f883570a7e0a0c8b9807b0d231a44178453f829214fc8b947df94b20c2458b453f904a0a5411e835700f64c0415983952b161fc40a482df035250fc40f8385038e15dc2db87df102e09bc41193731cca1734027853f0e1120a68b28b08904b05248b9835700f650fc3f88711083d208e1c281b5072a0b9c137937301f217348cd45378806053429b422580ba23549db8835061208923e2c7c514ad207e3f880d48fbb2c8c3ee481d85be06a43438683103310c4a52481781e60b9c8b28fde81a7459c0698169061d205632880fa90133d941648f268fe3481c0a4958b269e01ec433823d19e21fc2403c2a307191fc640294ed15911f7e1f8817522063e123a9cb37181e302ca978c028b57537c00245378b563a0c1678f2c87fb1c6407d42cd8bb63fb47e88e2107fa3f2211cc4f709ea444a0a4c149059a08e429b91e907e20b7c0d487850ea60f4415991bf282514de16682b305060d5c03d87ca8473562c166934f041201ec433823d19e20e7a0a4c2df035205241ab934d05261e1439381e5045a08f429b85d282930b340a487910e260acc03d866f2b160e1ca81874f047a33c411c474f913a0bc2377c64b09d508e6a01885482930b3416f81a90566052411c879106ae4d348df878503ca504c1794239829215dc03d82cd10ce08f411c8cf1255d0f460ba916507a105260a48357056619bc3b687268d4b00840b441498dde0b3404a809305be06a4159807b0fbe0a4c11e82392a062154173874f0fe21a943378771070e48cca2580210292145a352c6a52466100c0a68f21058e3a1a3f8cee5058e3ed23f0cf8d056a3a920a7c14f1d420ad47c447df80f60b3415982830f970bc4ab3889c8f8b0c2458246ef859a025404982df03521bbc1ab878513b51bbe1668093012a168e03d89da859b0a6c1ab85a3059a0a5403d94031e461bbc17945a3859a0a5411d823d0566168c337876d0b7652940ba82df0352056c566841c8b770b7c0d4864b05d21f122d1c791056601ec33787670ee2500c0ba82f303d6079478185490a8a16ec2d187cb1832311c9a88c268f970c243dcd071152d0e9609a83a48e67107c2bb46ef81e60b9c159854513864592352c6a515220c24619463f85be06a415685310c7d1a968268c4f06122a7234bc36b0172512a31fc36b01f115deaa78c0a859b0a6c159835700f60b3437744038c7e0c2434b42cda82a3c8a165c76701f50ace2bb82270aee21f42bb92db0d4a0acc3ef857723920b2c3f887e085970b341658ef51c06100c78d46a58aee4b6c2bb87cb05661f7c2bb91c90e650ace35287df0aee460c00893210f721f7c35285772306004499082b305963afa352c3990aee09f435245a183d216840bb4803877a19b23fdce3920ae3fcc30c903c8feb19b439c84ea8fe31fc41678eeb08063b9a3f8d0e70806436a3f7c5b30e411fb606480c714cd1fa66248ee08fcf26dc86247df845615da1d7c3af08351f6e144828b083d1cce39987e10fb61f7c16790e70c32436a3f1ce7f02da43523f0ce63059e37e23efceeb0c323b9a399c2cd0596380c78d8eb31dea) (ReplayFast.packedGroup 6 0xa4c0cc82490e0203542b981b909d1052605082b3002e0b34026940b24660e1c583827c802f005c02682cd2ad5005e337814901424ecc96d804d011a11f41248016875f010c9e5840a859b0ebc35682cc875f0acc1d784050eda2814166c0a1012a013416644058fb219ba1d7c07b056605240508095070e022c957876701f606b444e82092bda0ce491992950122053c187c30f01ad052603d86ab0cdd034e13686e6814302840a480d3002a013420283af0d4e11ac1ab822688d715c42fa86c3044e460c14c800f152604e2202c3af009a034c0508149002a11ec35387890cf21014ab5829505361a1c1244405801e0064155846a875f02840a4807b0d4d09f606a814e8473006435241b99d521a4c38788548293052402680d32ad5052606980150142013415983af080a1db43b38665047201ec07d823b04fa05240dc427d88ee0f1414a800f0ced052615980d3002a028420286650ece1db411c807b01f60ebc0a4918304fa003c2a180d3080a48cc06a82b3070e01340508665055239943fd82b50c31150e1eb83ed0dfe15ca0a4c0d3002a0284202866505661d9c3b6823900f603ec11d92330ee20ebc02682950f9a4e4c0cc82490ae61ef4170851501a6013413a814905f62f421d7c0a101a6005402682b3080a1db43b38665047201ec07d823b037202840698015080a1994159876d047201ec1c3876701f60134919877124fe0e5436382952392460c007801100260cac1d793fd01f206542a182e10ae6180c20d427f800a2ef45e3879d04fd1b1e33280fb047606643d6857304920b8400c801b27fa1cba34ac36d0551137617084dc8d271f8415882c71d81034e05080d30d59176e990814e81a7034c05084fda4661f62259c3510465034e05086ad022a034c1599213080a1dc43b3838715ae2f3c05093630412036c9d4804d03aa1b1c35581130ac215242c685bd009e13f420f8060880b1f6405040d381a604521d0c38d27661bdc1bc40d38142034c353934f00f5034e65c804d056608ac14a829b01a61d9c3d7867681a70a549d980d30491028602680a12aad0b361d08752856f306417e8bbc84ff2f1c5dc822116610286050811483730a640cc81b884730d5c3f741b985364ed414c40a1809a02840dc8a6b06a252ba0dcc0a1037256bc90941b98412028402682b301a606e413f83852466032c06681b5038e19bc153815f283608e42db8fdf194e230a13fc2090142034c0dc8bcf0472013446184050226013c2c641b9835206e417e896a847302840698209009a0acc3ae81d5061e506c11c83852466071c153866f04fe554c15b423984121d7418794f101ad034e1a8829a8143013415980a1009e08e400a8a6b279608ac14a829b27260e5411987b70f5a035406992a1070a48cc1e4923c856f16dc5cb82e284730acc1158239009a032c1c282a724660e4213fc2e3297a1a4c34a8a3e84730824050804f15ae2f3c2c68112814308ac050423580020fb2112c5170a8609d413f40a1809a0acc2598a6b04960a5414d939301420d5c1ca84e923c61edc1248199046a1d9c3b18224846b12cc0268a6b04960a549c9829b01420d5c27482b323c60e543db82492762171c3738225846a1f7401885db1cca0acc06a9167294e065c1c2831d04720adc112911722321c3416647b7801e4f2c03944b3809a12cc20f88c31cca3a443db47d180e609023dbc5bd0ea72d9c17e8b7e880b3994026840516560ac42e28d6f14bd12ce02682b3052a4d3c9c9807b0f6e1d4c1c39233271e32e412485c50c0a19ac16f84b305c616dc1ee47538f6e013414a93931cca4d3c03d82b30412075408984b304661eb411f93b105c61d4c1c6923d25ae0f723a9c2b306f60e143a487528f6f01343db82948f9b013414a93931cc91ebe3d782b28f6b17143da47af8ece1a1a3d6c19904651a1e19b835500f603ea1c8c66f044508d611a82c91c1d0b7e3b480fa847f079482385c5046501362dc87ad05be01343e887e924661ebc03d8687047e0d4c93587cd07211ebe3d6804d252a48cc16f87d110de2d3c3d783088fd30b7c3d687d1009a1fa4ade9295169e010c04b806b1c111fa616f87ad009a19bc94a82f301d61f44a458b4e8fa33c8ca4e8209255e01ec343910519e11eb62dc87ac8f5f0b7c15987670eda10a403d82f105e603ec0f28337073d1cce33287670a8308ec07d430985660c243b3835c87230b7c0268227169e0acc18487670eda52941aec2f105e601bc2ec4309a76256f482a430781ce527410481d311e20e4400781b50fa10c161848305060e297216fc2b3009a0d7494a85410e6608141c2917305be06a405881b526e6102c0ce85c50c9e039c3d782f48f471a041678a0c8e670d7402692950e660d7405893da86bb0d740e98541009a4ab4a88435d8f460acc1d687e9220a0d4c1ae82128fd30134903854100f61a9ca88442d872a10b23d7c0cd0b911e8e2a087a305d61a9c3d6c04d240e54423d1c7a3240e02c432047a38a82013417486a72a220b9c15983ad009a08243d18cb90bb11e8e1c281b526e603e42e28e948e6715048b9423f8d0e08fa2a0c04d0566192c3998767070e512c00c854128051e165e791dc8e870b7c0d480fb05ea08ec30282468e6716e4337430994aa0c24578454185be06a433f854120751c0e0b084148bb3)) (q (ReplayFast.packedGroup 6 0x5c2d1862705660a8403d828505e20bd4075826f009a364420193730b9a1c2400b82a1051e0a2c03d8307009a0acc20b863d0a3a172c28982750209172e06989010dd1100e27482b3054201ec00b828505e20a2c183804d002a0a8c1c284eb0b96100c40445a3809a13a400b82a1050a4bf4145830722ca18f2150c6950d220c1c02682a10b4613a2348c07b09d2013400b86cb050e1a42365c695060e013427482b300f650fc6c882c90f891a961c280d48d2b13a4183804d002e50ac140958b08ea201a2e4c01728560a0423a44e9809a0c1caab447584560a42220d27904fd10b6145917286b70134a7e82fb08e90c1e00b862b0bb50b3e16787f084ff013406a421181720ab2026c211009a4a92108c27f009a0844975814f009a05c4159827b841213a2108c27f009a089c8b9420384f614aa0aec66d179e173432394628143098c12b8f74809b0284108879100990286159801704fe4abc026820301ce02841c3842d176a05e41ad82e902ba0c1a1adcf23075a05fa101d57d01ce080c06581b5019a1a549a540a1809a55f407392af002e09fc90982b319721e141c6835b085a1c7438d817916220bd4a27949d0f12160c06b83650d9e476c02184410fae0282216c07b287e039c03d835905ea3c8c19b826e84230acc13f804d01ce55f494b83610162005c2fe92af233e10b410181b5019a08442e4442d809a4abc00b867f05660d8494b85fd01ce09fc65c842d048d11064cc8592809b4abc00b804d08821c6c2d0827f05664abc00b84410e361b1c2f1c0b12b7209ba220c27f009a005c277866b04fe005c02686a484f7178c319418d83e647fa026d2af002e0acc36586a3031a1c6c026817e831b1b2c99292af04fe484c15984410406032c0e381b5019a09ec1ac92331cd24ecc29c856102be03e408487d7098206345be4441802e1b2c3519325255e09fc15983590d262b5c343861f06f20e343b3844086f31bdc08e833306f11be60ce95868d971abc13f86c7a426088a357d5b90d511a962778d6f056d1a562fe80730b911a4ea7c81d48d0f421c31b85e30cd90ade9098fcc84ff4abc13f82b7002d09fe159827f0c3307043c243a18f3a1e5466943918212043c29242cf903e0b3c0b642fd822a50ac8b9427f84fe005c95782b7851e045215ad2ab15e509fe8ed83a1056a55449a7807b002e4abc1428867056a4c941d082b307220e343b8827f056e0bf43fb8b430ad6311a1c8c2b505660e84ab342b5a69e01ec00b92af050a219c159828b07220e1415a45f58ec60c4a2d5c57d06f10e469a7807b002e4abc142886705160e449bb8fcc87230e8400b92af05160acc1c38391002e0acc1c3835b269e01ec957828510ce0d44145824b075a02c41378d6f017a0d941b581f30b9a4e8c38490130b2602821d0d34f00f6005c957828510ce0acc147828b041218b431080db074248cc0e381b5070a46bc02f93770b56034c9d485170efe112c60245aba69e01ec00b92af050a219c15983a1070a4ddc14582228743005c9a7807b255e0a14433835105660a3c2d593630d5207549928771074116ae15992af269e17d41c68017051e082406d86210c5a02fc1bd8619235e1dc43b393a903aa2cac2a4877f0b551866957934f00f6005c142886726ee0a2c7e645f585660e1c00b92af051e4d3c03d828510ce0d442fa932503aa0e865e78ad709260e822fad34f0bb701ec35442b191ae0ac4a8b45cb84da0b8428945a1877a19aa2a1c63127621d9c18944c1a346412a164c07505921f8a23dc78d0e45047607d811d09811106332823b02450ad69bb822282931bdc23940a1901202848ac8fe7218616a408d93dc81430b247d58fe91fc6046c35a87c7231624da026c3bd0881005e05080170292027c159804d0142010c00b81492b0e042ca62819c809b11ec0a4801701420134a6b82b5169e0aac2e2924d0f461d4c05080170292535c026847b056a2d3c0ef86a689d34c8434b80e301f111ee0a480a1252a005c02694d70bb505260a482b3014211ec00b82cd80860b3223ec5b30e3d11ee05088e50292005c050804d056a1abc0a742b5a5b602820c0d5471fb105260a4934f10e505260a480170142013415a81810b3e494496d829300d619da235c3bd0cd110a606585ca856b4d3c0a4c0a125b60ad40a49172880b194c34a42b5856a0284021801705660b369e591bf11f2221c0ce42b5856a028414492ae856b02840a4804d056a38ec14982230212042c02185a11ade02c43da42b581420acc0a4804d00f60d4411181090216010c10d83ad0b4235bc05880fb01f217142e685310e1109f63a494f28293028496d804d0292028400b91bf2642053c0a48017014219bc919938a8293052495741b9a0960ad4782414982920284044801719da19bc159804d070e2c1c0a74149a55e005c8d7804d264a0284047808900f60acc676866f0ee21d9c91985b701f621fc20c825d07ba3f045dd40178142013415982cd002e06e40a48a6b0d4e5364a058395075e45ca0a4c1b9002e0524ab786ca837301ec00b86a7029301341669556802f01341598017059a05241c38b07246603540509295029d052615980170eda0284026808d02920d5c21492db0e420a4c37c82488293028404682b3002e1d9c3b682cd002a013403d814924660e1c07d92db160e) (ReplayFast.packedGroup 6 0xb8a159c2bd0566074c314802d05fa484c35491df2b7206e2159d47b005a0bf490980170d1a03dc021853b26e21aa48ef95b90b823fc415882e303060fcc15981ab204d0afe8418e53200617b41288f8e850f11bc25a8851186d074e0e982870c3e00b417e82b706c2158215bc1d305fa02c458986a88563005c17182c108ba111c8169027038e21fa13dcffd21120acc849415f8a62057a0e9c2b104f5057e0af81d2856714d4237873a85630bf494b86ae855b005c72642a3888602ae32180ab08de22b429a428785fa00b49098223005a0bf484391df1add09ee01686c705f9060e00b8182823f086c30e8629023e0f9c37d8554847b39fc1338fe6846b2e145cd8ae908a22e7a112c17f255d080eadf83148307060c84141d38bf21c2208fc2a9054e171408f41cd88021caa0c0d0b105a63e7a016c02d245d05ee00b8c2b02f60b4415f8f7a82f7005c0e64169a15e0ffc83e414f94c600120a4c6650a661502080c01705ae3e5476482d520e9036e3b38f0c805b4d3c080822b029200b41b080db05360a540ea838f0332053a06dc17b020218b48d781490eba0754957802d002e13b406d866d0b9a191c32483bd08321dfc1a8924302d2071c0e080df07d6315463040db82f6040431691af0292188400b87710412036c25893a9030106e63ae81d509da136c77d82e3002e46a435484910cf217043bf92030986317c2379027212e0af47cd4183802e2bba0a4c10107c64abc04a86ad235e0424085808f0112005c1a886ab0c8a19f426f81490cd9060606f8c0082d32f3ca31838c829319f49d4867b298a03e48d780170eda1dc4919846d01be2f3c56b87e518c205240b4417b805a088a080c1010229053e10484b282034b6c08041498ee215cc2678514820300b403140eb89ce116c2218ece80c7005c1624055802e013681590b105863b4a016c68d005a01349929297240e4c9411e80e710a602c4325821b0496005c04a808f118e0a1c0858525072246bc8ec863f02624d549c2938d0b0e42248578f9f104e41f406f85f0809b00b402681d30ef609ea026c02d255e192c1419297208e28b2016c02d0cfe4a5c95782850d4d00b635792af04120bf4353837515061dea00bc2b3002e013402a802d01d629ac101806302020d4cad883088203018c075804d005a0acc00b8055040629ac1cf81e505e61e34ade876d0e4503ae00b8055005a0404075828700c61ea2080c02d002e015415981010c5e01ec0758149050a1f2a0a4c0eb002e0404317807b00c61c12080c101005a005c02a804d0566018c2a195a306ae0a44075817507a245948818713056215da080c06300aa005c140802d0f5203ae026802d2aad018e02a9403005b005c075802d00c650ac0a740eb81d6018c0168227029d03ae031801701d600b4812814e81d7018c00b802d01d60a040a740eb802e01541cf81e503c647a43168063005a1a8c026801501d60d0411d8879037219248c988fc81d7005c031839f03ca397c315802d06b614da031c055002e0acc03181490d2e0e5418880b50202512a031c14900aa192c00b86a3009a00541cf81e303ca46942fe84eb03e2018c11d833e80c705241cf80170566013400a805503ca46942fe864b09d6018c08080ea80c7005c8d285fd045a48840168055009a0054304862d0c56562c3e7828100c6060443c817b11d20b1c77c83fb1bfd05ee52c8aad153e51fc554414980aa0acc5838101870e5002031c6a3206e03cc97b81490ef900b602a80170d46013400a82b3030600b4080943f23321c44031817b044a522c20b42258c3e1a8c11281e5073e0adc7df917b0e960cdc3dd42258c3e1a8c2e9874b234905ee31b928d03e60eb47df4063859e0e7c88280630f6e2c42080c17b005b0acc0268055002e060ca5385b7017e1a8c00a837b0c5a18ac31091af059a478c0169199206e1dfc08082850e9e3efc15186f7070a0e1c27580d305c20892080d1af017e0dec1cf927903ca397c2e983ad05c209b4112402d80aa4c941598017009a1a8c3168183294e16dc220828b005a11fc156402d856611041ca80170c4218b4026805503061a8c00a82c9232607ac0f78235020213ac01682e10a51040600b8055009a005415981830c42529c351862d08820e54164919303d6166411a828b264a46bc31585b70b9a19941de93a307d6112c28e873515220bec0808bc6830719240c180d48593017ca668e34856f1a5c32583ad000213ac3a18473242d0ab61d884c0854307bc8cf82f4817302e4a5f427f8a2e0f242c940eb855a40ec2fe905080ab0154113917300aa484c13f82a101d6088c159804d002e02c41d6817f05d20bac32040eb81d6015405882b681d7015402682b3002e09fc150839f059e0c149098d9101d60b22167c1e5002a187433f8e5f234a10842ae800f16210a8613f801700aa484c15984410e36178c111427f80aa484c2ed8223002e13bc02682b30d4a4dca0bdc04d2ad503ae44383ae80ab03ac1ab805480c705fc1d682f080ab018c02a917280c703ac0bd827e80ab013400a84e9002e03ac140934d03ca0bd42c186830f1a4bf431783070b920144a158625059e1c8c03187df0d8201540b2877e81d70a840758017085a47a2150c2b3009a5324075c01705420a2c8b984e9054201ec00b828505e2013437a84e92b16)))) (q (q (q (ReplayFast.packedGroup 6 0x3fdc1298f9687ef01ac9b580e711e10fd6009926e87e7005c7cf8ed305a241ba0f6d40302f506c638c83bd0861049609281b103d90fae0f094e507390f261a988a685cf0f242e942c3802e16fa043c1f7010d08fe32482c282330b9c11f403f807e04621f3c58109a50f461e4856e85b3005c16c42dd802e0b721d0c79b07410f26abe801486131994016801509d50b6e00b82da860b146ca3442318c8a08c215bcf1f1e620aec742423b805a1a24a45802d0d120134355867f03be4a54031423586be2e6a026c02d0d12522c11a802d013e187c314804d0d464a541848358846b00b4344948b005a027c208804d073e079492383992442104c3148609252a1a2400a93fd01b6048c46482b700f20c1411d8234861300b400a8309056e19b21e3c5f30d7502ae844902b2136424c0558ffc875f3b4c84d8449212504963cb812503d90e462c9914081d703ac2739091089e3b420c0c017030241ba1c7ced320fa42c484d908907ee424a07ac0f501f10e067cb908306f30b54765404d805a01341b8c043279a025a167c501221e3c4c22d9144809b1ab41b88629059e1aa403d804c859f00b48ef868903be1aa211ac2cf04690dde64a8c8309322ac21bad10b222213d47a843738a26145c2c084e086e300b404f436988c642721b0d0111cf90d6e1ad8ed910963b421adc35b20f6119c850435b88c2116c8414341a0da1164833418f8042063ca31431ba0ce116c763412d81f204b418d4339884a259a194d3930529094603d909a814302847278fff04a23e82192c50f02623d1218cc5730a6611ca18ac48301f50c462e1817e8613052435441fb870207ea183c5b31f6d098e33f8bfc81a303441fa826304c2389a182c2190f0e08ec0c242fd8b6611f43af80fa859b426c84483f320f909361669068833b561c0ce8693245d033606580cd005502860508e2d049a387217dc7d7177d099613882651c350b5e1b48326859f204c2d2425f849632dc7fe90af252a097c72642cd9cb2098c7d742c98c522812163c73d01f50b0e33683c50e7a004421f424f8d8615c20c5c267049e38aa02bc199048500b602b802d044d015e02b922e81b31c5431b409186ee062c249837280af024416180570a721db406c82c5a94a1aaa161c09100ae0b0c33280d90eda11f2151c0df08f20a8a161c05701b20afa151cfff213a40b484a907f0546422a160c79925790afe61483d2857b036c1fe42b3833a1cb2112c225194232542ad8b58844b24bc2b340a381463852048c225012203641598115114607543ae8793009e13b415e8343043a08241e980f90632163215ec02d17d21aaa15bc64b00c50ace04880d9083e024410480d9005a005c2178b2d0d5619ec0c885bd16e10ac600c9320850f2ba45cf8b9b26ae2e620ebcb7316de2dd45be8b6703ae2dea13dc01720d107f688e89dd21da0fe488641d38652438427541cd807e3a0a0d5c0492585057e33f8cbc8123036402b87d900ae02440e6815f081e51ec9d483f101b200b400b868d01ee1dc42dc86ab197a09ec0b3c2872135057e04881cd01161a4c06c81090216057c07c81ab02ce21ac20a41ab80ae02440af867d275219fc0168cbd0cf207341f8866d005a07f406c8057002e1a343b880df06b23fd48358f930356419a0e6c693021600b437c4091839a02440af867f005a32f43c681d2844b00b450441d381b200b45048171068628b410e858d06320f4a0e6c15f0cfe00b433e80d9002e0a9426d94d70b0e077c369854501d630020afc0d90d55057663f8e9681b3036402b86a301b6089206cc057039a074c73493a9255e0824351802d002e1a3407b815f0226481c07291e502ba03340e380db0a724ecc34380d306b2048c2c683f1064a1c1c199811701b20fbc143827a82bb015c0e681d302be481c99281d5255e1a8c29c93b3071a0de40ae415f8412015c02181090562032c0da80db0cda14e407c81230b9a057a158c209255e00b4021805701b60c3c091833906b10a1e8498445215903667ce8e4b01b2428c406906084f709ec84d41d3839a015c351802d0ece08241c581f315ae0524af641cd839a018ca008056839b015c33292a5145a411c031405780ae1ab20dcc10f0262144a0d5c0410be6094c359418384be1a7202bc02d05fa484c0e9862923be015c354867d2b7238340dc405780ae00b417e9213002e3e94a3d82fd030602cc36986a88307015c8ef802d05fa484c00b868d01ee1aa4adc8f991f363dec1718447050e0fec1f98e1126e2060a08fc8e91fb1015e17e805701661aa433e86d280af074c31482fd235e047c0d5885d293e477c0168e9100ae005c07b84c3057d047e0e991df0356217408f86291c6a003c79e861d07ce527c0e68057005a0bf490980170d5219e47238e5306e210041e38182823f18a471a801903be047a0d5c057039a0adc0d581d30c5200b417e9213037106aea3d82fd002e14ec9b89031211e420c80186a907e60a8c0d59096839b015c00b90a080af074c8ef82fd005a03dc15981cd2352015a0e6c1d323be073417e80b3005a18a416041cd8566074c8ef82fd005a03dc42e82c300af18a471a801900ae003c79e861d07ce527c74882bd2426005c35485a71c620ac433c8e471fe20dc412883c7039a408a161c1d30c5238d400c91df05fa00b4160d2130b4e) (ReplayFast.packedGroup 6 0x2be2889015025901960238301082a01e4957810b073a484c045804500d60f248ed8109005a1c2c1f88043298a03e40c781a904aa058406b8185016202cc28f84c300ca163c0574161808e0114016923304be05820d4cbcd04be2dda0c7c415073a4abc1e491db005a09dc0da87190dbe1b8c2f1818f067206a42138961124225c44b581ff0bc9063e0de80d7030a0e341f085cf0e8e063a0dec429019a071c1f38324836b529438f825325062b32022c109021601120c2c0d704720c3a06fc1bd036a03e2035c079008e010c0358097021644141ce8185075a0fda057c225058501e6023830102160e7c1ac8345002e02bc0d594692442011c1808109011600b40218079061648cc06f800c861702bc1309221008e0c04084802d035651cc240923f061509860238301021607761cf804706020424085808b00860d6410c800d066a0c3a097c167015502be18080af1411043e0028261000a2db41a58ae281bf00144d68925136a07741d09488815f1c0c0574045821e01140e0819f019902be0978301245e0c040458047008604240068bcf0602022c0238043021200340169213017e00ac02980af0162088c1bd866f0ece1dc42db80df0a92001460b8c15195e2ce218dc02d0cdd0c061b8804684ef20744334261869a0d2212ac7190b41094e2898131005604be213895a825704bc09580f8847742bc0fcc00503f22dc43088c0a83f318547b4417184ee14320b0c3c715ce2dfa0aec69f0dd104960928ecb0cb241fa092c12508c6119476c4125a16e119c76a4029887600a2023c017213608ec092815d247e4dc4024804707f24abc04b806b0d920df2023c125255e011a0a7c727029d011e023815d00924dc491f81250476025c03581f906f9011e129815d00924dc491f8125008e08ec344809700d607e42179381087e184c1ff415d824a4abc1fc817106b608ec023812502ba50ac0b08ee30d1248841c783bb04aa0984995874103ce3de20b8c23b23ea011a0b0d1f5266905760b081ad02ba0fe20b0c3f9047605c41808161265629aa180c3f9024a08ec18d844d252a0c04134837da3d20e3a180ce9708b63e5a17fc76d07310b3e00283e5069a295c47a8b0284a70494957415d808e05c451680e302b905c6023868902bb4ff4167412587f208ec092809f28ee05c491082092836458c2448b1b06f9049611d83af24420d4c092923f26e20574a3b8171254a08249b5941b0601057602481ab26e248fc02380150d12025c1dd806707e904961d7835324420fe4023823b024a51dc0b892a5041228b49b5941b01c6135c5cb86d327fa19441ad929502fe1112092c3af06a648841fc804704761a2494a838f0776112c092936b02ba105438e871b086a200417f9221179a04120aec1610822057422d825287eb12141fa92a0875f011c11d9221075e51dc0b892a5041228b4a0d84d7172e1714277924d252a32da1d7d22107f208ec94a83af059e11440b0847308291146769845b20f90ebe1c7937100920eba1fcc04707f2082451680e308a11156aeb826c88a305c4a3b941b252a0eea21ac64d10290fe6910845087eb1934342881887cb29b45bf84af16f904961fa8797040a04943d843bba32a4ff458a43af812e01ac65b438f87ca12942518a7a859b1db491742b99822306424b8c1682df54148e187b882d3311c2458c268243307c61884971865029e83d90a30db63d0200ec01d0ccd011e910816f0572011c91f812104764dc405392a50b3e4dac40284fb196e2e72090c2b902de011c0d5937104764a942cf936b247e206c9528a2d01c64c8465b8b970a89029e15c816f008e06ac9b8923f0e164a942cf936b2136424c7fe90af1f3e42241fc8535231a0482023c01701d6029c0b4942b071e0b34023438f82d20ae4a4f81ad81d228b20b4c0a701d605bc385909b20fa3b4c7fe90af02d200ec2f985df077620d43d3825f0c35029e0b7823b213641f47699093014e06b4a1581e70bfa3e7c8cc949f059a42241c7846f086a190c2dd902a835b01ac94a917300c60fcc39b8f01035a1c9a0fec1290f2d05be00b929503fa0ae40d5881b26e208ec84d90af2112424c1d78b9702de11bc3088c8a8843049c4d441fd81d60ae411d81fd0c7210441f88421008f426c7cf907d2112424c7fe804728f1108695281e683fb03ac15c817128ee08ec95281fd0412506c11d830ba1360c0665b8b9683fb3a440fe881b082a319c634842118bd0bfe18082ff06162f22180ca9906022a021e4c6fd07910ae694a801724421154024809700d608ec9b8865f057111ce277866a88ab488422a434986922bea22ad09b01d6114611d844f98322a342578c1683a71a6c0e94431886202f201cc041007111368408ed708b6427a222ca0d13f6119c340443b88764b1c76c443b889a11121fec6d3087a10ec3a283fc8897258c995434f8f360d3a222c4551d9506b60d68ebd01f5110e0ba8e29159d11062e2863488634cac8ca41cd81f6219c42d403d8076073201cc039007a3a221e3d0bb1e923e941e39002885f3b4c85882d51f3d10b605e8b14884b171c3194421892e426a20cd0b320fa13c485642b9996e0ae2201c2cb02f508c6118866a84a7094c84042b9a136436459290d90c020ae2200c59d09090ffe5ce8a73095e2e6a1fdd07b20c2428c01f8f4084a7)) (q (ReplayFast.packedGroup 6 0x29cc5cd8b9f046a2e64100813c81a30d7c4c48a78819b1d7c09d40c9819a03240638a68819b2d4c0618ab0819747a40054025a0d200947a140b383e613aa057c02d01a9029e2fe8844813303ec1eb87088117394c70882d51be901f6748841680a7005c531400b802e089c005809904f5002e5718017001600b4029827b110629b403a802501fe3d0c8f1839880eb005c84d400b844e014c005807501464a1404540758016028c029800b250a2c9a005c053001609ec5be807d00ea0dec1cc40758a5e2cbc5718b7d00ea0e6c10482cf21b901d6002879d070e01d45b7407d95c62dfc1f88b830cb601f411393a50dda05b47f384e30a16208203ec00500fa2cbc32d8017014e56d4002870f0eaa055c2518546814f07fc00280a7070a2dbc39882c10ad2151a053c7e70a56438a03ec65b03fe1e7400b856d06c60e0cab482c111321c3c3c089be80eb08842a3405380a61c9c03e8075005a2dcc5be8ae314da031c0538b830dc614bc0a680d5103d029e33080a680eb014c113807d16fa2dfc13d8ae329b21c9c13680af17061b8c2978b77165e05344e4813f00ea1dbc9ea8f4f05a605b2057c65b014f029c1bd8383072e2cba053c6d107122dca029c07d0016182411386290c46005c13d8b7d12b62b8c5bf81ff00a61c5c053815b0ce216c45cb8ae4814f1824113862900a61c5c5bf8017170611ac988405389422dfc3cf801700a614bc59780a70eea0e1c5b7822116e5029e32b8b73094615ac0ab4053894211ec1098b7f15c61c2c1f88b830cb619bc8ac8fe71cfe05b42f5803323ae1fac45a805316ee05342b28397038a454a029d1590bd6138c3c5936d221e430c283805280fb089c00b807d013339341338f9e8117062c04c407d844e0932035c07323c9002e00b800b00d62dc457180af014d01ae0058017019a047c06580a68017005c03e806b00161c9c304808b16fa2b8c05980af16fd02ce00b854d0952035c0ab408b80161c9c035801700fa022c58180b3019700b406540b38c12005c2a68b050952055c32e8afe8117005c9a0400b80d6005c113800b01662df4571808b015f00b40578a6c81172b8c9578a6d00fe041c70d400b80d6005c03e854d0c12002c5be8ae3021629b401685f716fe04ec25481570ec22e82005c06b001609ea035c27b00d6167c37e872316e21b44113827b00fa1534090812b002a2bf40358c09021e07fc394876101ba303c5f8837f0eb101f603e808b01a204b413d80b3026200b40b08b67000a2df45718a6d0206151a0b0c67f0d4e0bfc0694131802e1b440028b7d15c607e45bf879d095207fca678abf112e1e0ca8d412d80fa09ec08fcb7111062bf2068c07d106e022c373863703e61d8c1cc40b3844e028a03ec27b044e02cc051808b0166002c11381210256005430e8afd151601ac03e810f1cf612e42e187f88017089c09580a30242005438b861d01a21afc2e184eb0dd60ef4005822281a3187438b813b0ae219fc08f86c301a20cf45fe411f8ae212543608165023d04ae113802d024304840c5826704d21d6c73e41219c3609cc12d8fe50eb63dca087c13b049e2a4a083c07f002e2dfc3cf810705a20b5415d8e611cfe1cdc71c410b80fe0ab206bc65d16e5022e045827a819b089c70a928d164d022e04580170166220c57e92af019743ec72640b3802e2dc49578a6d15c602be03f8e4c815719d406040a78c7208ea045c27b0e4e089c23d84a10732005c9578015014e022c09185b31f3e3934324826702ce2dca053d2af0942089c3b980a7047a0ab413390fb1fd23f8c3a88c0e814f005c5be8a6d17062dc4571879900fe041c9f78e1a8133076c70d408b888219a431a85f9059501e6073904680d72f7c57e834716e101963bd809880a7124c8f381270a21013625384a3152d012e2ce847e808f0dfc160404591c614b429e911308c23bca013c4a3091a3092011c49d188d0036006809f008e042c0ce400d804e011c209800d00960114011819f002e221c026806b179a269a026c19f03820762022c04700ca009c006806b008e0c04045804500f2009c00691a100960134208841307e2010c0578bcf061e035c02980b1090202cc00b91a10e160fc45e680ab0e9a048405340b383ce467c23d84cc815f065c066812b026209d400b83fb182630cc2518c308157165c151404b808e0194013800d009601ae38e839e8097009c0238413008601ac011819f01ae012ca5a406b808e0c04084808b001a009c02684110826010c0dc8053019a005c0dc91a123ba01ac0bc818480d7120438583f107261bec13f86170e9a029c1de84bd05710036023800d00cb042c1b8400d804e013403584250dd2011c1b8808b004e0134277866b00f201ac26a841108260fc402181dd008a005c5e680651ade00341ac909b1826043c1a0406582e6130c609400d801a035c059806480f307ac084840a80d70c04013804d084a01ac31986e7245e1d8c0f9406b804e011c02684ef0cd60c04084808b04c21354208841307e2010c0dc802b00a602c400b8065898602aa013c01700ca009c0d584ca804f01940d5806b00f20f2402383010216010c0138185086613fc80a4027808e0c040858079073a010c03294c503564abc045804500d60f24084802d019648cc0e3866f015e1b7c27f84330566009c20083fd15ed) (ReplayFast.packedGroup 6 0x1b8420a83e1026d047e046800701320a3c80a80070132045c0558017011a0a3c20a89c307b6098208bc00701320a24141828f04960fc400b868d1f3e41f41778c510bad040e75b8fa2811b001c1ab808c81b73e7c640907c811b023408180db023e3cfc08b411f8b6e04163b581a281b7040c04c808d000e0a2412583f1002e426c7cf907d0cde036c3b590ad08ae320206dc0ab049a0412046c00706ae047c00380990512024c046828f028621dc06d876d0dc20054973940307de0bdc0bd916704e5036e0038099051e023408f814310ee02ac3b8923301b5050e0038099051e105208fc66f0207001c04c808d051e21dc20a40db83fa036a04cc007013218bc20f4099823e001c00a8103274a1db420f87db0c4e02640a186e902b7173436089430315050e9d2876d0dc204de151923305590266003841f0206005408f8417274a1d7c1a8869f0b2a0262081c11f0206045e4e180aa8207005409b8007083e189c2998417023e0d440558771022e050c1ed80170832040c84d411781561dc400a850d0286133c28e811682874b9c34f95b10e120b2a09bc66f023f0bd400340d7a0fa1e2c7cf4007800e035c3148230822f0ef40ad4007801a001a06dc1a30a2d001e0c280070d46035e006841e808f1e343d5834302c621aa003c007002a011c053cc290dcd001e0068006814315041ac4007800e00545fc80478d56187c0a48358800f00341ac80070e0e200a003c41f000e029c1ca8359044e1a8c304834507e219b4a0080db0c920a5c7df80a12442011c09b81c523c6114c17d8286808f48848bc8c29044e195c06b9167294e0dcc99683b904ea011a06bcc29044e55ac5e680eb022e304a050c38d01aa0f6413e81eb045e12dc2db84530142035a003c227083e1a8c32b87b1247207d433680d50c96001c08f40a180120282023c2fb008d045e0cb8bcd0a2e0dcca53811701d60adc0a1907c83eb107c053c6a30cda192c1de8337014d011e5d48bab174e154c5808b8b17522eac9058731008d068e3b880aa8037003c00d81f482db068c0b6411f9cda047a180c71d10750bd6316841e85df42bc7fe85f31b89068e36a81a30aa23112175d1b72b050b9e1738ac3091e32b2173c48b094a2aea16bc5690aea2d0216ac7bd10d50b463d98416859f14149d342c18c5e1c9a15bc017056d0ad600b8380856713b423440f181e22a6a157c3870fe504660f5811882e7193c0b942a384361bba06cce6b01b1094e1f884de846b08743e142258f120b5a081cac50206208a0fac3df04a507768808c811fb506ae17a874f03d643f2081c4af0935031632589bb160d02ae0558051054502ae0558227054502ae91c81dd2aa24b9c34f8657127e0e641a2839d03ea0794173804d000a031411282350ac6040c00b81ab01560ad20eed2e70d3e077415142ad81aa05ea151d55101aa0fca081ca9902062f220eed1c925b619ac1de893f0e12144c28e887d0835031e0638a6483b72d4405e417385d6411a0b3c16702e630c20d5c1db03560772036c415083e01b494040919cf213246ff40078c8e001c048829786660ef213fd4290aa215ac59f427b8352426a13bcf43216613d4856406fa2f62b3c03741d9a3323a440ec427381da16748c94269809a426a133d5190a4d06a687581a884c305bc84d425f851e003212dc2cb276107f60fe850c84ab0d5c006425381da121204ac0950019093e141800c81e706fc9c940ef8efa03bc07983e8823f0bec08f424d883252e45e642418e3a46d2119c75f0625051e4738516828b0d441198294800305140a38000835306a455584a709462aa211ec1bf1d2108d61128235151908ee1a883288473136413a423598322ef418180aa844b00145e38b41188e305c1a78a968253145c286812924a50076268801c84433c5c067d0a509ca41f2004c009019d08068cc816e83630cbc9cf401da75a4ec40d8801c83f72d7c8db939283bb2c142d78bec83b72bcc2d78bb683b3120423f80f117d106fe0ba910307a23cac17741bd837a30f484e41bd98e23b2c22b8ed083730bbc0f581ef074906de7ce909f04d6392a0dacfa1216a09ac72740b7816e4ff20d8c1b10dcd01be748824117fa01bc24341ab8cea3162076c0ed0c1906a6875916918d1067618b9290831f1214076843e82a7054c965418b82c214a20c2c41f24b6105a0b9cc2f0aa2304a0b3c167182a153c60b416d8346312a0b3c5630aae30fa062c0c51825059618f95d7079505863c3878d062903165e08b3d186630c40628a9082b70f5c275404d809a113a0abc43f0b1e114a026c04d16c504f60df81b7077d04c612181990e7e090c12087d10332006400d859081f312e42a5405f852e032a015c0192895000600080f900be03b4015412d816a10aa095c127064d04863f68b4881fb004c26e40dd81fa0fb400c80f1087e464a005d1e900160482012d193009603c41f6400b801618ac065400b8242002c14886210256005c01283f11d4e2e1c06e9182804b02bc005829100a249e413d802d0049042e08588be804b005c769802529fa030c56c412b8242002c14880af00a218b401680171cda009452c40afa4f202ba090c2990015047e53c8a6114fe07ec537410f8c5a032a085d1cf055d03460688234820f1dc43e040ff8dc213aa06ec00f07d901c603880fc81af))) (q (q (ReplayFast.packedGroup 6 0x11431080dd00120a8c145862d000246bc0314001805a0054022862101ba13ac1de85230c8e192400482a301b21a8c18c828b0c5a034c91093f5002a144c25f80010b26064c1c6817a800306ec0d9800081bb1a8c0168015008a188418c8c2881b316dc351802d002a011431080250c5618b406e82e109d619241de8143175e0362069c6a30c56034a06ec6a3005a00540228621063218ac31680dd01a601c206ec6a3005a00540228621063219b43248579008a18b41e18017150d01c628691eb0a21002691080450142009402286210c5618b412586a3005a005406e809f02460024384807105c209b46148baf0e9a0ec40778fd9227a43fc0e7914681df46bc8f583c30a221dc41f94009805a00540228621013e037431686a3063203bc5d783b124f20e7c0f0901300120e42077c02d002a0114310809f0246058432586a301ba18b40798291293e06bc8c940dd808a188431686a3005a005432480dd1c5202f42be831501de10c206ec0450c5a1a8c01680150c42192427582e1013e19b418a80dd22fa035403140f98ee20e6206ec0dd031e4b2a012c02d002a1a8c0228621029218b404f866d1852048c3248707004a2b44316802d01b30ec403a40a18c5a11dc0054045802e01140cb80a10c520d62050c197008a00b408b840d28d2104c26386a301420054399861f2442027c3368c292802048c3248337175e0f4409792b7294e03649fa80f9030e0bec2c081d681b305a427c80fc8143036491f80a10c9600b43d882ac825f0fc409740a18d4600b400a80450c3e036420980cb0c52027c05040d9808a00b40038196813f191c3fa40618762426a022c165005a00540bb866d037e068c3b380d90e7a1e1c39c87650bf616dc030942b2426488c8c8877f0a2e074400881e7008a3182030c1770cda06fc3b285b70ab21cfc81d86a3113a00b400a80d90bf61e1c39e8165013e1dfc201938d175e0ec458e806082ef00b41de90870e3605da0dfc02d002a048c0f985b30c6d059623b9221005a4dc411791af1cda0ecc30480cb068a06fc0e98637251a07cc17d823f14e229dc53c8a7d175e0c343ce816514e9074e9b881fa837f00b49b880cb045e46bc35181bf0196005484381d3062a078c1508063080a0e72117c5fb0c6e07ee06581bf8e361a8c01680150622200a079c1bf0d4617ec11e81fb16be03cc1428e750a3a08d419f422589ee12b2105c2810eb5080e3b693a483fb0a2403e41f580e62c420f7c5830fa502ce3b080b283cf413c11c400b8516002a03fc07f14e5072e9b980b903950776149800c8147092c00680a281f313ac18486490b260fac07c41cd8f2e071614d80ca83471d7c33286a3016709b40594047805a011a0cdc2c10195065e00680ca811302240064195801a044a0c5c2d1083d00f601c803c830b0f8c0064177813e032a0b8c4f308c6182a0b2c6f1079a101a0abc0fb06660f2a005c281051a002a09ac64b0cfa4664823919280db07ac03641279d2e37d41358ed6821b1dec08680e702ed047e19b811e823b0394303407d80fa045206bc6530555023607d83370ced01f69178619245e045403e828b0496049c1f88209011a48cc3ae830f009e005c06b408d824e310c1a8807d0c4e18bc142828b049600b48ed91f3240e02340b28385179e0472046d207005a19bc046838526ee009c171408da40e1d740ea802d0cde08241f8838d15ae0c3c2d5804f06da02f409a90130b260232093c07d051600b49a78543098a08248ed81d50eba47cc903941b208e0f74171408d811a009c09341458f0652ea011c145093e008a0a2cc170952306203ec07d2466061203ec07d245d02c60588b4480fb06140ab807d052a1d9c0cc817080fb0d443ae81d502ae0a540c28209070e481c0a281770f5a18143b4873d00fa07541059363240a0cb416f418582ae06141a891f3052a04641114185805a4ec40b8c20906a2481c0cd416989f24a820b1c1390492181412d407d80fa0b0a06bcbcd01ad056e3c483ad1e45055e11581148287147430186c50e1104de21286e8826b038c15581730b8a173438481cc8257188c345817e808b163c0ab8044824f30ec0ee411d823a0c8205dc0bb0879047e62b80fa811b047c16b808c823f30742048c16823b575c24940f58bd24712076cb2904ca0d82046cb470ad6312a013c2b9004e05a203ec27f168230fc2af8c1680db07bc09a80ec808f001c03682af079e047c00a9233086e1ef409b8775072a011c210930302560654198867d0cfe03d2036c11f008e10840368007011a01f41ca822528ae1e5c08e83590eae0ccc19880fb0cf219f433f832b2aea080c1c6411d8c5a049a03ec1c5070a05c2036c047000e57240468015023e01b4ae491df00fa187c1ac8333023a19e4182800d0286105a08ec11d0255050e3d882d50d51011e08f80072b9201b404691df00fa572400686a906b2011c20b41378b5a3c3a093c12706a21a9c1ca92ad063a0be433d838524a6051203ec1e700f9047e0038513002a1ab416486a9235218b430f86790d9a15c42678359001a105c9348046811b18a4046409b81362ce204cc457210502369ae9390800f00540468117023e001c04c86fb0b4102669d286e90eda056a003c117011a001c04c828f026e1bec4084137823e045c046800701320a2414793a50eda) (ReplayFast.packedGroup 6 0x226c09440d786a22f82062cabf0c1e12a40a2404d86a22f84919804d14b6005c56e808581aa2182026c357000a306400b8a8d010a305c026953d29a215ec1168899177a1efc91992fd167230440618c4c810b2a3400b820d0b12238459c80d5029a020404240b38b7200048ef40a995fe020609f8c1280f30034076405d8496003459a805d04e2095c80b405d9cfa2cd412c8e2a80b713c47b340598bf6103431a4033812a103c003401fa17a3d1c8179063003e4202012c22b0007039c0718223054e000c1b28180800700b4001822300f2039c08480e901c6035c01980590522009403e85cd054e07ac0a586e70ede03f202cc02d01ce03a4084822300f2038c06b800300660a140d740338b8a1104319812b0195000e11180790b8a039c05e801701ca042407181e503d602fc05480031f3a3e947cd8fa30d1e111c0198a3700b203144bb811880b3042401686d68067038c07380e501520a7400b80e9005a0dec05982d9052a1ff45b58ae11749000e11180790b8a005c08480e900060fc41728b3a8007005c02c820f01c6039c08480e5044602a403c863b017a0a9c14e800301d200b407b803319b6394c7288e4b1c920b4c34783a7088e39141b280b31c820a547128b6b174a17cc0d2923508e222ac45888af1016228443488b30d721adc25d86630f3223b202cc5e70bc242ea019c22300f2171400b810901ce0794040803300b2017402d908f200603e4062405980b20202019c017021203dc01980b316323fea019c03301ee1a3c0c180e301ce039405480bd002e00b40598295025e3fe2059c0790b8a039c07180d701d2079401680c50232047c14d408181c6039c08480e5044602a403c85c501ae0a9c00b80e9005a42ec169907306ca020402e805b211a40041f78119023e4702054c24b27e216f2040c0f71619016607b826b161900fe125803e80630a2c10b871d006100fe55080810106296a018c83b0b6a13bc059401f89ee0e8c35a80310236085401f8237044a2c2c00f816b10661e54912805927a2521c0be813c80b3016405487a0827b1e9446d952c81eb0dd429f84f322a9025e04a8096803f03d400f41358516484a097c447173904a624b94d08247032436c4121800219ca062c0c50321045e10d81ee81bb175406e40458c5a011207ec3870ef100f61d9803c819300b406440f984760a6a06ec5c701b903be35580010d510326337864b245e0e1c1548853254903065b38b2f15c62dfc5be867503ee0302055c01701de18bc055876d255e032407c824b01b503e69b8840d1b762baa064c7710eda0dec00095b12806182432b821f050249d402882f118aa325c5ea8c990cea1e6c16d8699053e22e462e87ff246e032416e40aba55e03bc317800102ba02aa077c19701c3011411840a5a3ea167412e407782fe032a030c0770002029401686ab0cfa005c2db8060814b01dc052847726fe000414a829b078a00440078ef70ed61dc43b2819906121aac2dc80e11626067409c40e1805a005435585b90362166a052c66501fa029407c858b0b0a01dc0778001005a1aac439867d01c20ec40908ed081fb03e42bf807701de00041ab86ab10e619f471b80e101d6300207cc001049603bc03b80f90d5600b4346867d002e094c0de80fd0b6e0ec207ed07b1da2427c4988ffa81f303e403b80ef00020a0c00b8b2d037a300207cc00124f20bfc1cc8129020e051c0e640e18d5619f412940a5805a00542d986e301c101de0168077000e1994000801501fa02943af80ff03324b6c0ee40a5805a01dc00380f9014903f6000841e814b00b403b800724f201dc0a38517005a001c0009253039901de03b8051256e1994016801506ce142c07780f30cfe166c052957500c503ce00086aa80ef01dc0798665000200b400a83d30b7203f4a38939280ef03cc332800100ee03f60168015060e21cc20e83d305061b840a7407780ee21da079c665000200b400a83070782460c1f8824b0d1a21cc1e986e11f3e42cc7a182ef18a216a2077c02d0a31037637f881681b307043d840cf819e42b2069c1a3046503160738194816b4dcc10881c880e3013ca7d4025816a05cc06b817e8013002404a802d245e03141e091f52b62531434f86b10c320094288838b059601f45e78b2109c10096115807100490316004922f0c32145a038c095022a01c4062809500fa11d2062c095005a08c40654071805a1a7c00485590eee17f410c809509d601c401683b7022a07543ae82b302c501c610c85590b2a03ec01686fd2b5e4a12012c095038900261048bd68003011400482850d460004325889d0cda076c01285b723421dc40f081c2804b0004325866d008a18840168009050a1a8c44e82a304da07c4170862d026a064c1d88025018a4c843e4801100e20f1439a4025808a18b401680010c9619b43108009050a1a8c44e813507620a8c170819304da07c40d587c9228201c40b34001808a034c00080250c4218ac0168015013e03540918709246630a2069c04500120a2c0314001808a00241458285004a1884315862d0d4600b400a80d900020b8427582a307a219241de81430a422ebc069922107621512069c469027a0352000c0d90d4600b400a80450c420c64004828b0c5a037427582a30c92191c0008267175e4fd41d88545235e12fc06985128003)) (q (ReplayFast.packedGroup 6 0x27400b909b0cde500c919802701aa029400d89290351029600b8dbb156249d40bd87710eda09da00dc017013a009c337866b0c8e1744a0195b121360f04494816f0036015c0ba840d081e02948e49326814b02348c18294804f19ac2e8869f2136136c0528011004d02760168a8c807300b4aa8403580160a6a017c035101e385c0178e9c806f00e474e80371e49025e324866d017619aa036c71d0c7101a602e80d080570b9c1bb4023a3da4a82001c0030456000ca0581148007000c00fc0230229000e00f80c90412000c0118112803f088c0118017041200b432b806d25ce19bc919811d003e0d4c015824716e22dfc5b9949d093e476c060401f805a008c036866f245e1db4919869f0462005c0fc810300d218648d78bcf29622cb400f406d80fa0d5c0168203245d012e02584810d821b0c036408f800201e2043c097013901dead8807680b7031c59c404da55e008e0269221005a005c011909a809b488404a805b049e020c97e80e92816013404381ac80b7502c026800d011e025401680172142016c9198422810f02c4111405b8bde4cfc171404da55e02549bf800d00b600b4337922f009a28b40d68771016e114a02dc02d0cde48cc3c2805b012a4dfc083922e80b700b434f809526fe19bc919814d01920034957922f04124d341c3824f24861dc4a4e805b002e2f0497c8bf680ff015c0b740798152212436e93ac807f2a8401f807f15d101ce0f9804080df4c8458380190e7e03f402e4057a3ea56c423f4011a936476c8f4800700ae16dc8d085b9040e037c06a87710b0a4a8493a8011264205ea02bc5b723b60004337858901aa47d403783f100ae039c2c2871b033602ac00b841301d501be00085a080af041433740418c6e002c318402b8056092c006822705f500ee0ef826e805701bc125822700760e5402b8041244200ac3c482e904c617640398027001e53142a2402ba442092c037803b072a010402b8227001a005c03c802b255a009c0db402b80f20af4780802b00e60dac1ae407983ea01e40bf404180ae45ec020844280af015c919813080f307ac0f48789010e0bca037c24b00de089c03c402b8e3e5294780802a80df0e641ce82090f62092c11380e1049601bc5889389020101be125800d05f501060378387008205d402bc2430fa20dbc02b40418caa02e41b680728077092c0cb4035807600d40208df081bf00b400a82bf0d59028600586ac81170b3c3b58c2880d30034728406780160a52032d38900d2019202ac0611851002e00580a100a9002e00b862d001611dc00580010c5a46bc8b9400b8002002c8b9800b1e860004858802d049606047cf907d02e2529c8564055800200b402a917280cb019c06f405f802e022a02ac0f925e2088a028c08321350086919805100aa1dbc3b686c3070e52c44688021021e4724a738209021a2c52028c05500a21dbc3b68095021e046202ac6c30dd21d8c02a821300bd0156028805500ca107c028806504aa5362032c6c302121c74113800d01e90156361876d021e01549cd832080ab1b0c0bc86e880a31b0c3b1876d00a2017c10980fb00aa0874109857104461bf4115822725b60d54392820b00c90156028876300be084c07d876d0a32015207dc6c306ca4fcc010811680a3014402fc38726f5014602880fb06760ccc3b6811f021e00b42fa805e823f1b0c374876f02330e1c468405182321b0c3b7821d023e1ba42ce918300a2472400880131e8a507c36986a0823f1b0c3b683870646008408b822282331b0c8db81332961043e3618387063e043c07d876302ae046419d805fa392017a087c6c3070e0c8c00992a10ede1b0c087821d0b3a1b8c2db816f04a1046608786c3070e0c8c0108013063e14643b181f3254248048e4958b054e2c52087c6c3070e0c8c0098763043a15c40ab83c50d4e104c08741098c5e1ba207ec1990489007e1d5801e81f71d8c07d40f9830207048b9405f83ba017a04cc0f92142026485b40f981f241ec22e907e81f311641b4402b80ae1814123802b06b903d6065862f03890376084959880b70dd407a805b1ec102ee324802d002a1dc43b680f3002e19f433d86a30ae210e436980bb2406054c36680dd23f2004400c8877254206f412992a10996106463040ed8cca0482072c719077a1c7401680150dba15c417e40cd80020b12054c0cd0eda02a40cf8594819b13449d880e48153033405440e58b2a18c407284ea81cf1dac33740e58c8e04ea071d15f001246ba06bcae71832198462740d3883a3a4402e407b80f603ba012c025022503168e4829a80e701cc2ec40bf958e3312054c76d033e034a043c12d214d016e279805a81070f7401683b0810306343b18300800b0e2c0268ad7242632e40068785000a2dcc59c8aff010e0d4c0408b1105f502065b980171e8e394402e8081010617640aa8c00800b0e2c06a8cb9009a18241c5839516e6306402e8611000a0d4c2ec815b0261021e0269213001a0e1c07684ef08e64dcc111404d95fe013491980d7018a30649198b39068a0d5c10480050f3605641ce838706f648cc5f9817d0312304c0a680a9010e069c36880bf03fa3a3406482b6818b0d5c00280e501c6031460c40e583fe07dc5ac40c5868a005c60b80c51801038e1a28095188601f43688c19182e1bcc8c388d91822) (q (ReplayFast.packedGroup 6 0x89c0028003001e000400d805e800b001400c80070002005c00680030052011c1268c12801b00340029025002100360018001162a02cc05e4005800a002e007800c8007004c00180ae800b003c06540038f62005c00a80110026000c00a800b083e019402180050496021a002c00b045600141f880da800b004c00581c7000a026200ac0050016004c0e380d9000e315428b80991825000e0e385b70005002e0099233038e0014027822b0046002c77d801f002a4cb40b682c28007000c13d401f800601c200ec0030091006e001803e802b000ca48401380060352005c26900070074957804d0006002c00991db002a01d4041920706a20ed49c980dc80074abc0098003026a013490382090036075403582fa80074abc001804d240e034c00d401d81d201348f9401ba3b601d4026802d23e603a45cb401580ea013401e401180021ab2007c001014100263378001803a003c03a8009005a00140008415002200548e48111002e006c5314015805a00540028090803b19f4079400f800201d400e91ef010500260028399001200040168015000a00840128011081e003c076876d0ee2018403d802d24fe426c20c801e804b008415280ee8043008400080050532016488140218002107c00280c480130034004401f80a602fa00ec00523d1006e00d8045000a00d420788a3200e0074265805500c21b9a00ec005001a00d200dc01b26fe000400281c4803719bc00282fe8027013408a400b800e01f2004c0050195001e003800503020024003871d098e0a2c2ff919100320d64009878f0c6656dc2778031107604dc18285f9058e3d12004c007003201b414580050301001e003800901aa409400d4009830a00141ca8024800f001c004828b0016071c00dc00522e5002e38e8009246645e410280070dda14249d1828b000a02d40a84009800e1c74004957b0f61002638e86090b16141441d802d0f62005ca538008800f1c7400287b124664e8c1c29025000e02048ef82a90445001e3d8871d204a0e141028021000e001407c828500161c7491990250dce0f5436093a30dda08a417680050a1e018c20683c1037201dc02591fb0859001e38e8041246608a2002c007000a006c910835701de01ec33e8050800f0014003800f8faa03ba003c0050036001c8e480612542024c033800f06a203bc0598138800b01d400e8007000a47248fa80152936006c0b792e72b62027c02b80f123321034019808d05290076a4d8005002e09ea00dd22100ea038400e801b000a47bc068401d8056007c00680d2803755440028037012e006c0b7802707c9006e0158005003e00dc0038097003a006c06a8017247e0fc434686ab0cfa1f54068877100ba01bc748815f005e021201bc005003e001c06a802b247e07b401b867d0cf601a4158817a806f001400f8007247e035435581ec805716e4015402f8892117c82482bb1fad00ae00291f50401007e00281a90002020c00291ef035100160028002803b1db433686450eda0af40534019a04a00040c040098012006400e902502010076812874d0d1a1c743b780210ec6049403983f1003e00dc00e802f005618ec08583791f2d00ae38e876f003e00743b181f3005a005437280ff0cfa426c2db802a805f420c76c90651e923e9485b811b0bda068200fd0b1204a097c017871d0a061dbc067876303e60494919874d005a005434682b5021618ec07f814c803b138c9bc822080331c7400482790dce08a436086bd0032502c0058837082e46a41d482eb06b10066004871d0dce1af43768101001620dc58a91df00760d6400691a9003251c40c54009803a00240038079215d007600090ae801342bc84d808f0e3a00240028001002201fa004c40d00b5001e0038005a55e48bc00f831b0ee24d8c0168039012a007403e8227002e022400480e3000a11b46188b3d16ee15ac0da401d859a00b400e4089805a4abc91780890eda0902044d2af005a025403e823080b717ec020404980b6448c024403d883a020a01ac035019500de01e803680cb022403240218042381203bc45509d5018e0e580b480b319f4077404981862a32012c0250229006e003806300ee006c008805926fe11dc01a401b80c6022c00b80770002298c024801b01ee426c65481110956028c635408b813a01248c4808b014a005c919876d0135029602480a6813b018c024801b01ee005c84d814101aa013c3889233004602b433784b7000204440538a6280c7006c031937f235e39b2031c077003603dc022806309fa0352034c24500d1018e03b8045013a1074265940b00c650042dc80610245027604e801a814701148f7409d881e39b2042cecf1bea3b5c7668edb024e17749de918d277d01de00d80170cde48cc59c80f70cde48cc0424049802e006c07b8049019a19bc919808516710126024871900ee0ef4072866c8093006c07b8015009201dc000809187a603b4614407780ee457c93a866f28061db40bd40778dc619ba024c0172136024400d80f70cde01dc1e192a124ea0fc402480ab01460a6c5b94077802a4b9c04f866f12521c9c0d493710c5e01da048c0010e4d01668d783c507864dfc01685b70a0a3bdc01f8090804f076402e401b8036027400b909b247e19bca0191f5004e48cc06a8a7302f61dc42db816f03b2015c02c805c8037) (ReplayFast.packedGroup 1 0x6002400b90b10002000e919801d002e48cc0098ed28003035c005800f000a48fc001800122e500160088001001e005c00680030052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31257 : (runProg 6 (evenMask 217) (s31257,get4 s31257 0) p31257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h114 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R Z7317 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4592 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1831,(R (R (R Z5542 u26 26) u90 90) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z160,Z3735,(R Z7528 u88 88),Z160⟩,⟨Z1000,(R (R Z4799 u26 26) u90 90),Z1000,Z1000⟩,⟨(R Z2025 u104 104),Z5787,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6877 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,(R (R Z3995 u26 26) u90 90),(R Z7750 u104 104),Z375⟩,⟨Z1189,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1189,Z1189⟩,⟨Z2171,Z6071,Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z7014,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4340,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z5233 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2381,Z6416,Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z7191,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R Z7400 u88 88),(R u65 Z28 65)⟩,⟨(R u22 Z876 22),Z4636,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1871,(R (R Z5560 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2680,Z6762,Z2680,Z2680⟩⟩,⟨⟨(R Z193 u76 76),Z3765,(R (R Z7550 u88 88) u104 104),(R Z193 u76 76)⟩,⟨Z1063,(R Z4859 u102 102),Z1063,Z1063⟩,⟨Z2043,(R Z5807 u102 102),Z2043,Z2043⟩,⟨Z2885,(R (R Z6912 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z426 1),(R Z4054 u76 76),(R (R Z7788 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5043 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,Z6184,Z2231,Z2231⟩,⟨(R Z3119 u128 128),Z7041,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z689,(R (R Z4390 u26 26) u90 90),Z689,Z689⟩,⟨Z1659,(R Z5284 u102 102),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6552 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7211 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7450,(R u1 Z45 1)⟩,⟨Z964,Z4696,Z964,Z964⟩,⟨Z1923,(R (R Z5578 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2717 49),(R Z6793 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z256,Z3831,(R (R Z7573 u44 44) u108 108),Z256⟩,⟨(R u22 Z1085 22),Z4881,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2087,Z5843,Z2087,Z2087⟩,⟨(R u113 Z2946 113),Z6943,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4132,(R (R (R Z7823 u44 44) u104 104) u108 108),(R Z483 u26 26)⟩,⟨(R Z1392 u95 95),(R (R Z5111 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z6247,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,(R (R Z4412 u26 26) u90 90),Z714,Z714⟩,⟨Z1753,(R (R Z5424 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u49 Z2518 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7250 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R (R Z7494 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z981,Z4751,Z981,Z981⟩,⟨Z1940,(R Z5754 u102 102),Z1940,Z1940⟩,⟨(R u22 Z2773 22),(R (R Z6834 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R (R Z7724 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1130,(R Z4922 u76 76),Z1130,Z1130⟩,⟨Z2135,Z5992,Z2135,Z2135⟩,⟨Z2997,Z6979,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),(R Z4218 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5173,Z1470,Z1470⟩,⟨Z2358,(R Z6352 u88 88),Z2358,Z2358⟩,⟨Z3209,(R (R Z7163 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2545 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,(R (R Z7278 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,Z7351,(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4602 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1840 u44 44),(R (R Z5547 u26 26) u90 90),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2647,Z6737,Z2647,Z2647⟩⟩,⟨⟨Z173,Z3741,(R (R (R Z7534 u44 44) u88 88) u108 108),Z173⟩,⟨Z1010,(R (R Z4814 u26 26) u90 90),Z1010,Z1010⟩,⟨Z2031,(R Z5792 u102 102),Z2031,Z2031⟩,⟨(R u127 Z2852 127),Z6891,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z380,(R Z4014 u102 102),(R (R Z7754 u44 44) u108 108),Z380⟩,⟨(R u22 Z1198 22),(R Z4983 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2181,(R (R Z6083 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3068,(R Z7020 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4354,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z5248,Z1536,Z1536⟩,⟨Z2390,(R (R Z6432 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7404 u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4652,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1885,(R (R Z5564 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2690,Z6768,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R Z7555 u88 88),(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),Z4864,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2047,(R Z5812 u102 102),Z2047,Z2047⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6916,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4072 u76 76),(R Z7799 u104 104),(R u65 Z441 65)⟩,⟨Z1355,(R Z5053 u76 76),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6204,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z7049,Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R Z4395 u26 26) u90 90),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5294,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6564,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7218,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7464,(R u65 Z65 65)⟩,⟨Z969,Z4712,Z969,Z969⟩,⟨Z1928,(R (R Z5582 u26 26) u90 90),Z1928,Z1928⟩,⟨(R u113 Z2732 113),(R Z6798 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3848,Z7650,(R u22 Z267 22)⟩,⟨(R u22 Z1089 22),Z4890,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2108,Z5857,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6948 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4136 u26 26) u90 90),(R Z7828 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1403,(R Z5148 u102 102),Z1403,Z1403⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7093 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,(R (R Z4416 u26 26) u90 90),Z718,Z718⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5428 u26 26) u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2532 113),Z6624,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7255,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z116 65)⟩,⟨Z985,Z4761,Z985,Z985⟩,⟨Z1944,(R Z5758 u102 102),Z1944,Z1944⟩,⟨(R (R Z2801 u86 86) u114 114),(R (R Z6843 u44 44) u108 108),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z7733,(R u79 Z335 79)⟩,⟨Z1168,(R (R Z4928 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2143,(R (R Z6011 u44 44) u108 108),Z2143,Z2143⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z6987 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R Z562 u76 76),Z4240,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1480,Z5212,Z1480,Z1480⟩,⟨Z2362,(R Z6368 u88 88),Z2362,Z2362⟩,⟨Z3213,Z7170,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),Z4492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R (R Z5516 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7286 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7380 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4610 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1854,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1854,Z1854⟩,⟨Z2665,(R Z6750 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z180,Z3756,(R (R Z7539 u88 88) u104 104),Z180⟩,⟨(R Z1017 u88 88),(R (R Z4819 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2035,(R Z5796 u102 102),Z2035,Z2035⟩,⟨Z2872,Z6899,Z2872,Z2872⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4024,(R (R Z7762 u44 44) u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z5012 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),Z6100,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3092 u44 44),(R (R Z7028 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4372 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2397,Z6496,Z2397,Z2397⟩,⟨(R u127 Z3260 127),Z7201,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7409 u88 88),(R u1 Z37 1)⟩,⟨Z925,Z4664,Z925,Z925⟩,⟨Z1897,(R (R Z5568 u26 26) u90 90),Z1897,Z1897⟩,⟨(R Z2694 u114 114),(R Z6779 u88 88),(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u65 Z226 65)⟩,⟨(R u22 Z1077 22),(R Z4869 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2051,Z5821,Z2051,Z2051⟩,⟨(R u49 Z2914 49),Z6929,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4088 u76 76) u102 102),(R (R Z7808 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5088 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2300,(R (R Z6216 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7068 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R (R Z4404 u26 26) u90 90),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5307,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2477 u44 44),Z6579,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3341,Z7235,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7472 u104 104),(R u65 Z69 65)⟩,⟨Z973,Z4728,Z973,Z973⟩,⟨Z1932,(R (R Z5586 u26 26) u90 90),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R Z6803 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3859,(R (R Z7673 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R u22 Z1093 22),Z4899,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2115,Z5869,Z2115,Z2115⟩,⟨Z2965,(R (R Z6952 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),Z4164,Z7838,(R Z510 u90 90)⟩,⟨(R u96 Z1425 96),(R Z5157 u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2350,Z6311,Z2350,Z2350⟩,⟨Z3194,(R (R Z7132 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z722,Z4432,Z722,Z722⟩,⟨Z1784,Z5466,Z1784,Z1784⟩,⟨(R u113 Z2536 113),(R Z6648 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7263,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7518 u88 88),(R u65 Z127 65)⟩,⟨Z989,Z4774,Z989,Z989⟩,⟨Z1980,Z5765,Z1980,Z1980⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7740,(R u79 Z344 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4934 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4250,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1494 u95 95),(R (R Z5225 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2366,(R Z6380 u88 88),Z2366,Z2366⟩,⟨Z3223,(R Z7181 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z755 79),(R Z4554 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,(R (R Z5522 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u49 Z2597 49),Z6714,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7293 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R (R Z7390 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4624,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1867 u104 104),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2670,(R Z6757 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z189 u76 76),Z3761,(R Z7545 u88 88),(R Z189 u76 76)⟩,⟨(R Z1021 u88 88),(R (R Z4823 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2039,(R Z5800 u102 102),Z2039,Z2039⟩,⟨Z2881,Z6905,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z408 1),Z4036,Z7768,(R u1 Z408 1)⟩,⟨Z1277,(R (R Z5021 u76 76) u102 102),Z1277,Z1277⟩,⟨(R Z2212 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,Z7033,Z3101,Z3101⟩⟩,⟨⟨Z676,(R (R Z4383 u26 26) u90 90),Z676,Z676⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5279 u102 102),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2401,Z6535,Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z7206 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7439 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z948,Z4680,Z948,Z948⟩,⟨(R Z1918 u102 102),(R (R Z5573 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u114 114),(R (R Z6788 u44 44) u108 108),(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R Z7563 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1081 22),(R Z4874 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2055,Z5833,Z2055,Z2055⟩,⟨(R u49 Z2930 49),Z6935,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,(R Z4108 u76 76),Z7814,Z460⟩,⟨Z1377,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1377,Z1377⟩,⟨Z2326,Z6232,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z7080,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z707,(R (R Z4408 u26 26) u90 90),Z707,Z707⟩,⟨Z1734,(R (R Z5419 u26 26) u90 90),Z1734,Z1734⟩,⟨(R (R Z2503 u108 108) u128 128),Z6587,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3359,(R Z7241 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R (R Z7481 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z977,(R Z4741 u76 76),Z977,Z977⟩,⟨Z1936,Z5639,Z1936,Z1936⟩,⟨Z2767,(R (R Z6824 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3863,Z7685,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1097 22),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2130,Z5972,Z2130,Z2130⟩,⟨(R Z2990 u26 26),(R Z6957 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4188,(R (R Z7848 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5161 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2354,(R (R Z6332 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3200,Z7151,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨(R (R u113 Z2540 113) u114 114),Z6668,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3455,(R (R (R Z7273 u44 44) u104 104) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7523 u88 88),Z141⟩,⟨Z995,Z4780,Z995,Z995⟩,⟨Z2016,Z5775,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z6869 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z365,Z3984,Z7744,Z365⟩,⟨(R u22 Z1183 22),(R Z4962 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2167,Z6052,Z2167,Z2167⟩,⟨(R u127 Z3049 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1499 u95 95),(R (R Z5229 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2375,(R Z6388 u88 88),Z2375,Z2375⟩,⟨(R Z3227 u128 128),Z7186,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4572,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,(R (R Z5527 u26 26) u90 90),Z1824,Z1824⟩,⟨(R u113 Z2622 113),Z6720,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,(R Z7312 u88 88),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7318 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4596 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,(R (R Z5543 u26 26) u90 90),Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6729,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z161,Z3737,(R Z7529 u88 88),Z161⟩,⟨Z1004,Z4810,Z1004,Z1004⟩,⟨(R Z2027 u104 104),(R Z5789 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6884,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z377,(R (R Z3996 u26 26) u90 90),(R Z7751 u104 104),Z377⟩,⟨Z1192,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1192,Z1192⟩,⟨Z2172,Z6072,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4344,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1520 22),(R (R Z5234 u26 26) u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2384,Z6420,Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z7192,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7401 u88 88),(R u65 Z29 65)⟩,⟨(R u22 Z877 22),Z4638,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1873,(R (R Z5561 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2681,Z6763,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R Z7551 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1064,Z4860,Z1064,Z1064⟩,⟨Z2044,(R Z5808 u102 102),Z2044,Z2044⟩,⟨Z2886,Z6913,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),(R Z4064 u76 76),(R (R Z7789 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z5044 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨(R (R Z3120 u108 108) u128 128),Z7042,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z690,(R (R Z4392 u26 26) u90 90),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5288,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6555,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7212 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7451,(R u65 Z62 65)⟩,⟨Z965,Z4700,Z965,Z965⟩,⟨Z1925,(R (R Z5579 u26 26) u90 90),Z1925,Z1925⟩,⟨(R u49 Z2719 49),(R Z6794 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3832,(R (R Z7625 u44 44) u108 108),(R u22 Z261 22)⟩,⟨(R u22 Z1086 22),Z4885,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2095,Z5847,Z2095,Z2095⟩,⟨(R u113 Z2947 113),Z6944,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4133 u26 26) u90 90),(R (R (R Z7824 u44 44) u104 104) u108 108),(R Z484 u26 26)⟩,⟨(R Z1393 u95 95),(R (R Z5112 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,(R (R Z4413 u26 26) u90 90),Z715,Z715⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5425 u26 26) u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2524 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R Z7252 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R Z7498 u88 88),(R u1 Z103 1)⟩,⟨Z982,Z4753,Z982,Z982⟩,⟨Z1941,(R Z5755 u102 102),Z1941,Z1941⟩,⟨Z2774,Z6837,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R (R Z7725 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1153,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1153,Z1153⟩,⟨Z2136,Z5999,Z2136,Z2136⟩,⟨Z3003,Z6980,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),Z4222,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5179,Z1471,Z1471⟩,⟨Z2359,(R Z6356 u88 88),Z2359,Z2359⟩,⟨Z3210,(R (R Z7164 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4476,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z5513 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R Z7283 u44 44) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R (R Z7357 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z4604 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1843 u44 44),(R (R Z5548 u26 26) u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2653,(R (R Z6743 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨Z174,Z3743,(R Z7535 u88 88),Z174⟩,⟨Z1011,(R (R Z4816 u26 26) u90 90),Z1011,Z1011⟩,⟨Z2032,(R Z5793 u102 102),Z2032,Z2032⟩,⟨Z2855,Z6892,Z2855,Z2855⟩⟩,⟨⟨Z390,(R Z4016 u102 102),(R (R Z7759 u44 44) u108 108),Z390⟩,⟨Z1201,(R Z4985 u76 76),Z1201,Z1201⟩,⟨Z2182,(R (R Z6084 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3071,(R (R Z7022 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1542 96),Z5251,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2393,Z6444,Z2393,Z2393⟩,⟨(R u127 Z3255 127),Z7198,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4656,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1892,(R (R Z5565 u26 26) u90 90),Z1892,Z1892⟩,⟨Z2691,(R (R Z6774 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7556 u88 88),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4865,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2048,(R Z5814 u102 102),Z2048,Z2048⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z6918 u88 88),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4076 u76 76),(R Z7801 u104 104),(R u65 Z446 65)⟩,⟨Z1364,(R Z5054 u76 76),Z1364,Z1364⟩,⟨(R Z2240 u108 108),Z6211,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3125 63),Z7050,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4396 u26 26) u90 90),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,⟨Z3325,(R (R Z7222 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R (R (R Z7469 u44 44) u104 104) u108 108),(R u65 Z66 65)⟩,⟨Z970,Z4716,Z970,Z970⟩,⟨Z1929,(R (R Z5583 u26 26) u90 90),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3849,(R (R Z7655 u44 44) u108 108),Z275⟩,⟨(R u22 Z1090 22),Z4894,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2109,Z5859,Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6949 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4140,(R (R Z7833 u44 44) u108 108),(R Z507 u76 76)⟩,⟨Z1404,Z5149,Z1404,Z1404⟩,⟨Z2347,(R (R Z6276 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3175,(R Z7094 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z719,(R (R Z4418 u26 26) u90 90),Z719,Z719⟩,⟨Z1765,(R (R Z5429 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6628,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7256,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R Z7509 u88 88),(R u65 Z117 65)⟩,⟨Z986,Z4769,Z986,Z986⟩,⟨Z1948,(R Z5759 u102 102),Z1948,Z1948⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),Z6845,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R Z7734 u104 104),(R u79 Z340 79)⟩,⟨Z1171,(R Z4929 u76 76),Z1171,Z1171⟩,⟨Z2144,(R (R Z6012 u44 44) u108 108),Z2144,Z2144⟩,⟨(R (R Z3016 u90 90) u114 114),Z6989,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z576,Z4242,Z576,Z576⟩,⟨Z1481,Z5219,Z1481,Z1481⟩,⟨Z2363,(R Z6372 u88 88),Z2363,Z2363⟩,⟨Z3220,(R Z7174 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R (R Z5517 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u49 Z2550 49),(R (R Z6688 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,Z7289,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7381 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4612 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1860,Z1860⟩,⟨Z2666,Z6751,Z2666,Z2666⟩⟩,⟨⟨Z183,Z3758,(R (R (R Z7541 u44 44) u88 88) u108 108),Z183⟩,⟨(R Z1018 u88 88),(R (R Z4820 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2036,(R Z5797 u102 102),Z2036,Z2036⟩,⟨Z2875,Z6901,Z2875,Z2875⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4028,Z7764,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R Z5013 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),Z6131,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3094 u44 44),(R (R Z7029 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4374 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5273,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2398 u102 102),Z6512,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7203 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7410 u88 88),(R u1 Z38 1)⟩,⟨Z926,Z4672,Z926,Z926⟩,⟨Z1911,(R (R Z5569 u26 26) u90 90),Z1911,Z1911⟩,⟨(R Z2695 u114 114),Z6783,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u65 Z227 65)⟩,⟨(R u22 Z1078 22),(R Z4871 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2052,Z5824,Z2052,Z2052⟩,⟨(R u49 Z2920 49),Z6930,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4092 u76 76),(R (R Z7810 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1371,Z5099,Z1371,Z1371⟩,⟨Z2315,Z6219,Z2315,Z2315⟩,⟨(R u63 Z3137 63),Z7072,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z704,(R (R Z4405 u26 26) u90 90),Z704,Z704⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2478,Z6580,Z2478,Z2478⟩,⟨Z3351,Z7236,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R (R Z7474 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z974,Z4732,Z974,Z974⟩,⟨Z1933,Z5609,Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R Z6804 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3860,(R (R Z7679 u44 44) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1094 22),Z4901,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2116,Z5870,Z2116,Z2116⟩,⟨Z2976,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4168,(R (R Z7844 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 Z1427 96),(R Z5158 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2351,Z6312,Z2351,Z2351⟩,⟨Z3195,(R (R Z7140 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z723,(R Z4436 u102 102),Z723,Z723⟩,⟨Z1786,Z5470,Z1786,Z1786⟩,⟨(R u113 Z2537 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z7264,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7519 u88 88),(R u65 Z128 65)⟩,⟨Z990,(R Z4775 u102 102),Z990,Z990⟩,⟨Z2001,Z5769,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6856 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R Z7741 u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2154,Z6043,Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6997,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4252,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1495 u95 95),(R (R (R Z5226 u26 26) u90 90) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2367,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2367,Z2367⟩,⟨(R Z3224 u128 128),(R (R Z7183 u44 44) u108 108),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4556 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1819,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2598 49),Z6715,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7302 u44 44) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7391 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4628,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1868 u108 108),(R (R (R Z5557 u26 26) u90 90) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2671,(R (R Z6759 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z190,Z3762,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z190⟩,⟨(R Z1022 u88 88),(R (R Z4824 u26 26) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2040,(R Z5801 u102 102),Z2040,Z2040⟩,⟨Z2882,Z6906,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R Z7769 u104 104),(R u1 Z414 1)⟩,⟨Z1280,(R (R Z5026 u76 76) u102 102),Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z6168,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z7034,Z3106,Z3106⟩⟩,⟨⟨Z678,(R (R Z4384 u26 26) u90 90),Z678,Z678⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5281 u102 102),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6540,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7207 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7446 u104 104),(R u1 Z42 1)⟩,⟨Z949,Z4684,Z949,Z949⟩,⟨(R Z1919 u102 102),(R (R Z5574 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z6789,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R Z7564 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1082 22),Z4876,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2056,Z5835,Z2056,Z2056⟩,⟨(R u49 Z2932 49),Z6936,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,(R Z4112 u76 76),Z7817,Z463⟩,⟨Z1382,(R (R Z5107 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2329,Z6236,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z7081,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z710,(R (R Z4409 u26 26) u90 90),Z710,Z710⟩,⟨Z1735,(R (R Z5421 u26 26) u90 90),Z1735,Z1735⟩,⟨(R (R Z2504 u104 104) u128 128),Z6588,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3393,(R (R Z7243 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R (R Z7482 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z978,(R (R Z4742 u76 76) u102 102),Z978,Z978⟩,⟨Z1937,Z5650,Z1937,Z1937⟩,⟨(R u22 Z2768 22),Z6826,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z300,Z3864,Z7695,Z300⟩,⟨(R u22 Z1098 22),(R Z4908 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2131,(R Z5973 u88 88),Z2131,Z2131⟩,⟨(R Z2991 u26 26),(R Z6958 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4198 u26 26) u90 90),Z7851,(R u15 Z519 15)⟩,⟨Z1447,(R Z5162 u102 102),Z1447,Z1447⟩,⟨Z2355,Z6335,Z2355,Z2355⟩,⟨Z3201,(R Z7155 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z5506,Z1796,Z1796⟩,⟨(R u49 Z2542 49),Z6672,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7274 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z150,Z3718,(R (R Z7524 u88 88) u104 104),Z150⟩,⟨Z996,Z4781,Z996,Z996⟩,⟨Z2019,Z5779,Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z3992,Z7746,Z366⟩,⟨(R u22 Z1185 22),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2168,Z6059,Z2168,Z2168⟩,⟨(R u127 Z3050 127),(R Z7009 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4324,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,(R (R Z5230 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2377,(R Z6396 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z7188 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4574,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1825,(R (R Z5528 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u113 Z2623 113),Z6721,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3512,(R (R Z7313 u88 88) u104 104),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R (R Z7338 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4598 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1837,(R (R Z5544 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2635 113),Z6731,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z164,Z3738,(R Z7530 u88 88),Z164⟩,⟨Z1005,Z4811,Z1005,Z1005⟩,⟨(R Z2028 u104 104),(R Z5790 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6887 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z378,Z4000,(R Z7752 u104 104),Z378⟩,⟨(R u22 Z1194 22),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2179,Z6079,Z2179,Z2179⟩,⟨(R u127 Z3062 127),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1529 96),(R Z5238 u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2386,(R Z6424 u104 104),Z2386,Z2386⟩,⟨(R u63 Z3247 63),Z7193,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7402 u88 88),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),Z4640,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1874,(R (R Z5562 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2682,(R Z6765 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u1 Z200 1)⟩,⟨Z1065,Z4861,Z1065,Z1065⟩,⟨Z2045,(R Z5810 u102 102),Z2045,Z2045⟩,⟨(R (R Z2906 u104 104) u128 128),Z6914,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z7790 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1341,(R Z5048 u76 76),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6200,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3122 u108 108) u128 128),Z7043,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z691,(R (R Z4393 u26 26) u90 90),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5289,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6559,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7213 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7452,(R u65 Z63 65)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨Z1926,(R (R Z5580 u26 26) u90 90),Z1926,Z1926⟩,⟨(R u113 Z2727 113),(R Z6795 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z262,Z3842,(R (R Z7638 u44 44) u108 108),Z262⟩,⟨(R u22 Z1087 22),Z4886,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2104,Z5848,Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6945,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,(R (R Z4134 u26 26) u90 90),(R (R (R Z7825 u44 44) u104 104) u108 108),Z492⟩,⟨Z1394,(R (R Z5113 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2343,Z6260,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z7091 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z716,(R (R Z4414 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5426 u26 26) u90 90),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7253,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R Z7499 u88 88),(R u1 Z104 1)⟩,⟨Z983,(R (R Z4754 u26 26) u90 90),Z983,Z983⟩,⟨Z1942,(R Z5756 u102 102),Z1942,Z1942⟩,⟨Z2781,Z6839,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3876,(R (R Z7726 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1155,(R Z4925 u76 76),Z1155,Z1155⟩,⟨Z2141,Z6000,Z2141,Z2141⟩,⟨(R Z3012 u114 114),Z6981,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z556 79),Z4236,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨Z2360,(R Z6363 u88 88),Z2360,Z2360⟩,⟨Z3211,(R (R Z7165 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,(R (R Z5514 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R (R Z7284 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7359,(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4606 u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1847,(R (R Z5549 u26 26) u90 90),Z1847,Z1847⟩,⟨Z2663,Z6748,Z2663,Z2663⟩⟩,⟨⟨Z177,Z3745,(R Z7536 u88 88),Z177⟩,⟨Z1012,(R (R (R Z4817 u26 26) u90 90) u102 102),Z1012,Z1012⟩,⟨Z2033,(R Z5794 u102 102),Z2033,Z2033⟩,⟨Z2859,(R (R Z6896 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z4018,(R (R Z7760 u44 44) u108 108),(R Z400 u88 88)⟩,⟨(R Z1207 u32 32),(R Z4987 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2183 u108 108),Z6087,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3082,Z7026,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),Z4360,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5268 u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2395 u102 102),Z6472,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3257 127),Z7199,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7407 u88 88),Z35⟩,⟨Z917,Z4658,Z917,Z917⟩,⟨Z1893,(R (R Z5566 u26 26) u90 90),Z1893,Z1893⟩,⟨Z2692,Z6775,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z4866,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2049,Z5819,Z2049,Z2049⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z6921,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u76 76),Z7804,(R u65 Z447 65)⟩,⟨Z1366,Z5058,Z1366,Z1366⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z7051,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R Z4398 u26 26) u90 90),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u44 44),Z6571,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3327,Z7224,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7470 u104 104),(R u65 Z67 65)⟩,⟨Z971,Z4720,Z971,Z971⟩,⟨Z1930,(R (R Z5584 u26 26) u90 90),Z1930,Z1930⟩,⟨(R u113 Z2738 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3854,(R (R Z7662 u44 44) u108 108),Z284⟩,⟨(R u22 Z1091 22),Z4895,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2110,Z5863,Z2110,Z2110⟩,⟨(R u113 Z2958 113),(R Z6950 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4156 u102 102),(R (R Z7834 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1414,Z5150,Z1414,Z1414⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3177,(R (R Z7113 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z720,(R (R Z4420 u26 26) u90 90),Z720,Z720⟩,⟨Z1770,(R (R Z5430 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7258 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R Z7510 u88 88),(R u65 Z118 65)⟩,⟨Z987,(R (R Z4770 u26 26) u90 90),Z987,Z987⟩,⟨Z1950,(R Z5760 u102 102),Z1950,Z1950⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z6849 u104 104),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R (R Z7736 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1174,(R Z4931 u76 76),Z1174,Z1174⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u114 114),Z6993,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨Z1482,(R (R Z5222 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2364,(R (R Z6375 u88 88) u104 104),Z2364,Z2364⟩,⟨Z3221,Z7176,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),Z4504,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R (R Z5518 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u49 Z2551 49),Z6695,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R (R Z7388 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4616 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z5554 u26 26) u90 90) u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2667,Z6752,Z2667,Z2667⟩⟩,⟨⟨Z186,Z3759,(R Z7542 u88 88),Z186⟩,⟨(R Z1019 u88 88),(R (R Z4821 u26 26) u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2037,(R Z5798 u102 102),Z2037,Z2037⟩,⟨Z2878,Z6902,Z2878,Z2878⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4032,Z7765,(R (R Z405 u88 88) u104 104)⟩,⟨Z1273,(R Z5017 u76 76),Z1273,Z1273⟩,⟨Z2187,Z6147,Z2187,Z2187⟩,⟨(R Z3096 u44 44),(R (R Z7030 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,(R (R Z4376 u26 26) u90 90),Z669,Z669⟩,⟨(R u96 Z1644 96),Z5274,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2399 u102 102),(R (R Z6515 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7204 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7429 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z935,Z4676,Z935,Z935⟩,⟨Z1912,(R (R Z5570 u26 26) u90 90),Z1912,Z1912⟩,⟨(R Z2696 u114 114),Z6785,(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7561 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1079 22),(R Z4872 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2053,Z5828,Z2053,Z2053⟩,⟨(R u49 Z2921 49),(R Z6932 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,(R Z4104 u76 76),(R (R Z7811 u44 44) u108 108),Z455⟩,⟨Z1375,(R (R Z5102 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨(R u63 Z3139 63),Z7074,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z705,(R (R Z4406 u26 26) u90 90),Z705,Z705⟩,⟨Z1723,Z5311,Z1723,Z1723⟩,⟨(R Z2479 u44 44),(R (R Z6583 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,Z7237,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R Z7479 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z975,(R Z4734 u76 76),Z975,Z975⟩,⟨Z1934,Z5613,Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z6807,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3861,(R (R Z7680 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1095 22),Z4902,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2121,Z5886,Z2121,Z2121⟩,⟨Z2977,(R Z6955 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z512,Z4172,(R (R Z7845 u44 44) u108 108),Z512⟩,⟨Z1429,(R Z5159 u102 102),Z1429,Z1429⟩,⟨Z2352,Z6328,Z2352,Z2352⟩,⟨Z3196,(R (R Z7147 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4440,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R Z5474 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2538 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R (R Z7267 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7520 u88 88),(R u65 Z129 65)⟩,⟨Z991,Z4776,Z991,Z991⟩,⟨Z2002,Z5770,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3886,Z7742,Z349⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4957 u76 76) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2155,Z6044,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6999,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4314 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1496 u95 95),(R (R Z5227 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2368,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2368,Z2368⟩,⟨(R Z3225 u128 128),Z7184,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z758,Z4560,Z758,Z758⟩,⟨Z1821,(R (R Z5524 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R Z6717 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R Z7308 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,Z7395,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4632,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5558 u26 26) u90 90) u102 102),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2678,Z6760,Z2678,Z2678⟩⟩,⟨⟨(R Z191 u76 76),Z3763,(R (R Z7548 u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1023,(R (R Z4825 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2041,(R Z5802 u102 102),Z2041,Z2041⟩,⟨Z2883,Z6907,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R Z5032 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z6176,Z2229,Z2229⟩,⟨Z3112,Z7038,Z3112,Z3112⟩⟩,⟨⟨Z682,(R (R (R Z4386 u26 26) u90 90) u102 102),Z682,Z682⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5282 u102 102),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6547,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7208 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7448 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z950,Z4692,Z950,Z950⟩,⟨(R Z1920 u102 102),(R (R Z5575 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),Z6790,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R Z7565 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1083 22),Z4879,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6939 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z470,(R Z4120 u76 76),(R (R (R Z7818 u44 44) u104 104) u108 108),Z470⟩,⟨(R Z1389 u95 95),(R (R Z5108 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,(R Z6240 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z7084 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z711,(R (R Z4410 u26 26) u90 90),Z711,Z711⟩,⟨Z1736,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1736,Z1736⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6604 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3394,Z7246,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7485,(R u1 Z92 1)⟩,⟨Z979,(R Z4748 u76 76),Z979,Z979⟩,⟨Z1938,(R Z5673 u102 102),Z1938,Z1938⟩,⟨(R u22 Z2769 22),Z6827,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R (R (R Z7713 u44 44) u104 104) u108 108),(R u15 Z308 15)⟩,⟨(R u22 Z1102 22),(R (R Z4912 u76 76) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2133,(R Z5975 u88 88),Z2133,Z2133⟩,⟨Z2992,Z6972,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4200 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,(R Z5164 u102 102),Z1466,Z1466⟩,⟨Z2356,Z6344,Z2356,Z2356⟩,⟨Z3203,(R Z7156 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z736 15),Z4456,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1797,(R (R Z5509 u26 26) u90 90),Z1797,Z1797⟩,⟨(R u49 Z2543 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7275 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3719,(R (R (R Z7526 u44 44) u88 88) u108 108),Z158⟩,⟨Z998,Z4782,Z998,Z998⟩,⟨Z2022,Z5780,Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R (R Z6875 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z369,(R (R Z3993 u26 26) u90 90),Z7747,Z369⟩,⟨(R u22 Z1186 22),(R (R (R Z4969 u26 26) u76 76) u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2169,Z6064,Z2169,Z2169⟩,⟨(R u127 Z3051 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4332,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1508 22),(R (R Z5231 u26 26) u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2378,(R Z6400 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3234 63),Z7189,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4576,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R (R Z5529 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2624 113),Z6722,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3527,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,Z7340,(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R Z4600 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1839 u44 44),(R (R Z5546 u26 26) u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2636 113),Z6732,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z165,Z3739,(R (R Z7532 u88 88) u104 104),Z165⟩,⟨Z1006,(R (R Z4813 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2029,(R Z5791 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6889,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z379,Z4012,(R Z7753 u104 104),Z379⟩,⟨(R u22 Z1195 22),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R u127 Z3063 127),(R Z7018 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1530 96),Z5244,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2387,(R (R Z6431 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u127 Z3253 127),(R Z7195 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7403 u88 88),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z4648,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1879,(R (R Z5563 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2683,Z6767,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R Z7553 u88 88),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4863,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2046,(R Z5811 u102 102),Z2046,Z2046⟩,⟨(R (R Z2907 u88 88) u128 128),Z6915,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z440 65)⟩,⟨Z1343,(R Z5052 u76 76),Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z6203,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z7048 u44 44) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z692,(R (R Z4394 u26 26) u90 90),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5293,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6563,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7216,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7454 u104 104),(R u65 Z64 65)⟩,⟨Z967,Z4710,Z967,Z967⟩,⟨Z1927,(R (R Z5581 u26 26) u90 90),Z1927,Z1927⟩,⟨(R u113 Z2731 113),(R Z6796 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3847,(R (R Z7647 u44 44) u108 108),(R u22 Z263 22)⟩,⟨(R u22 Z1088 22),Z4887,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2107,Z5853,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6947 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,(R (R Z4135 u26 26) u90 90),(R (R (R Z7826 u44 44) u104 104) u108 108),Z503⟩,⟨Z1402,(R (R Z5114 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z7092 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,(R (R Z4415 u26 26) u90 90),Z717,Z717⟩,⟨(R Z1762 u114 114),(R (R Z5427 u26 26) u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2531 113),Z6619,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7254,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3692,(R Z7502 u88 88),(R u65 Z115 65)⟩,⟨Z984,Z4758,Z984,Z984⟩,⟨Z1943,(R Z5757 u102 102),Z1943,Z1943⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6841 u104 104),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7730,(R u79 Z334 79)⟩,⟨Z1167,(R Z4927 u76 76),Z1167,Z1167⟩,⟨Z2142,Z6008,Z2142,Z2142⟩,⟨(R (R Z3013 u90 90) u114 114),Z6982,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),Z4238,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R Z5208 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2361,(R Z6364 u88 88),Z2361,Z2361⟩,⟨Z3212,(R (R Z7166 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z746 79),Z4488,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R (R Z5515 u26 26) u90 90),Z1812,Z1812⟩,⟨(R u49 Z2548 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R (R Z7285 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4608 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1848,(R (R Z5550 u26 26) u90 90),Z1848,Z1848⟩,⟨Z2664,Z6749,Z2664,Z2664⟩⟩,⟨⟨Z179,Z3746,(R Z7537 u88 88),Z179⟩,⟨Z1016,(R (R Z4818 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2034,(R Z5795 u102 102),Z2034,Z2034⟩,⟨Z2871,Z6898,Z2871,Z2871⟩⟩,⟨⟨(R Z401 u104 104),Z4020,(R (R Z7761 u44 44) u108 108),(R Z401 u104 104)⟩,⟨Z1235,(R Z4988 u76 76),Z1235,Z1235⟩,⟨(R Z2184 u108 108),Z6096,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,(R (R Z7027 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4370 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5269,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2396 u102 102),(R (R Z6476 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3258 127),Z7200,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7408 u88 88),(R u1 Z36 1)⟩,⟨Z922,Z4660,Z922,Z922⟩,⟨Z1894,(R (R Z5567 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2693,Z6776,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z1075,(R Z4868 u102 102),Z1075,Z1075⟩,⟨Z2050,Z5820,Z2050,Z2050⟩,⟨Z2912,(R (R Z6927 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4086 u76 76) u102 102),Z7807,(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5059 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2295,(R (R Z6215 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7052,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,(R (R Z4400 u26 26) u90 90),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5300,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u44 44),Z6572,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3335,(R (R Z7233 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7471 u104 104),(R u65 Z68 65)⟩,⟨Z972,Z4724,Z972,Z972⟩,⟨Z1931,(R (R Z5585 u26 26) u90 90),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R Z6802 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,(R (R (R Z7668 u44 44) u104 104) u108 108),(R Z294 u86 86)⟩,⟨(R u22 Z1092 22),Z4898,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2112,Z5864,Z2112,Z2112⟩,⟨Z2961,(R Z6951 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4160,(R (R Z7836 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1416 u26 26) u32 32),Z5154,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2349,Z6300,Z2349,Z2349⟩,⟨Z3188,(R (R Z7123 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z721,Z4424,Z721,Z721⟩,⟨Z1773,Z5433,Z1773,Z1773⟩,⟨(R u113 Z2535 113),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R (R Z7260 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z126 65)⟩,⟨Z988,Z4772,Z988,Z988⟩,⟨Z1978,Z5764,Z1978,Z1978⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R Z6851 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,Z7738,(R u79 Z343 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4933 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2146,Z6035,Z2146,Z2146⟩,⟨Z3018,(R Z6994 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z587 u44 44),Z4248,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1483,(R (R Z5223 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2365,(R (R Z6376 u88 88) u104 104),Z2365,Z2365⟩,⟨Z3222,Z7178,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5520 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2594,Z6713,Z2594,Z2594⟩,⟨Z3496,Z7291,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R (R Z7389 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z5555 u26 26) u90 90) u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2668,Z6754,Z2668,Z2668⟩⟩,⟨⟨(R Z188 u76 76),Z3760,(R Z7544 u88 88),(R Z188 u76 76)⟩,⟨Z1020,(R (R Z4822 u26 26) u90 90),Z1020,Z1020⟩,⟨Z2038,(R Z5799 u102 102),Z2038,Z2038⟩,⟨Z2880,(R Z6903 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z406,Z4034,Z7766,Z406⟩,⟨Z1274,(R Z5018 u76 76),Z1274,Z1274⟩,⟨(R Z2188 u108 108),(R (R Z6151 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3099,Z7032,Z3099,Z3099⟩⟩,⟨⟨Z671,(R (R Z4382 u26 26) u90 90),Z671,Z671⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5277 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2400 u102 102),(R (R Z6516 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7205 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7437 u104 104),(R u1 Z40 1)⟩,⟨Z940,Z4678,Z940,Z940⟩,⟨Z1917,(R (R Z5571 u26 26) u90 90),Z1917,Z1917⟩,⟨(R Z2697 u114 114),(R Z6786 u104 104),(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R Z7562 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1080 22),(R Z4873 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2054,Z5832,Z2054,Z2054⟩,⟨(R u49 Z2927 49),Z6934,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,(R Z4106 u76 76),Z7813,Z459⟩,⟨Z1376,(R (R Z5105 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2319,Z6228,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z7078,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R (R Z4407 u26 26) u90 90),Z706,Z706⟩,⟨Z1733,(R (R Z5418 u26 26) u90 90),Z1733,Z1733⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z6584 u44 44) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R Z7480 u44 44) u108 108),Z88⟩,⟨Z976,(R (R (R Z4737 u26 26) u76 76) u90 90),Z976,Z976⟩,⟨Z1935,Z5628,Z1935,Z1935⟩,⟨Z2753,(R (R Z6813 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3862,(R (R Z7681 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1096 22),(R Z4904 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2125,(R Z5898 u88 88),Z2125,Z2125⟩,⟨(R Z2989 u26 26),(R Z6956 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4176,(R (R Z7846 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u96 Z1438 96),(R Z5160 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2353,(R (R Z6331 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3198,Z7148,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4444,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z5478 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2539 113),Z6659,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,Z7268,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R Z7522 u88 88),(R u65 Z130 65)⟩,⟨Z994,Z4778,Z994,Z994⟩,⟨Z2015,Z5772,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6866 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R (R Z7743 u44 44) u108 108),Z353⟩,⟨(R Z1181 u95 95),(R Z4958 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2156,(R Z6047 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z7000,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R (R Z4316 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1497 u95 95),(R (R Z5228 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2369,(R Z6387 u88 88),Z2369,Z2369⟩,⟨(R Z3226 u128 128),Z7185,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),Z4570,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R (R Z5525 u26 26) u90 90),Z1822,Z1822⟩,⟨(R u113 Z2621 113),Z6719,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7310 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7399 u88 88),(R u65 Z27 65)⟩,⟨Z864,Z4634,Z864,Z864⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5559 u26 26) u90 90),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2679,Z6761,Z2679,Z2679⟩⟩,⟨⟨(R Z192 u76 76),Z3764,(R (R Z7549 u88 88) u104 104),(R Z192 u76 76)⟩,⟨(R u22 Z1025 22),Z4828,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2042,(R Z5803 u102 102),Z2042,Z2042⟩,⟨Z2884,(R Z6910 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z423 1),(R Z4052 u76 76),(R (R Z7782 u44 44) u108 108),(R u1 Z423 1)⟩,⟨(R Z1283 u90 90),(R Z5033 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R Z6180 u88 88),Z2230,Z2230⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7039 u88 88),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z688,(R (R (R Z4388 u26 26) u90 90) u102 102),Z688,Z688⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5283 u102 102),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6551 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7449,(R u1 Z44 1)⟩,⟨Z960,Z4694,Z960,Z960⟩,⟨(R Z1922 u102 102),(R (R Z5577 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z6791,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3830,(R Z7566 u88 88),Z247⟩,⟨(R u22 Z1084 22),Z4880,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2084,Z5839,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z4130,(R Z7822 u104 104),Z472⟩,⟨(R Z1390 u95 95),(R (R Z5110 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7085 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,(R (R Z4411 u26 26) u90 90),Z712,Z712⟩,⟨Z1737,(R (R Z5423 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z7247,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,Z7486,(R u1 Z100 1)⟩,⟨Z980,(R Z4749 u76 76),Z980,Z980⟩,⟨Z1939,(R Z5753 u102 102),Z1939,Z1939⟩,⟨(R u22 Z2771 22),Z6829,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7718 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1129,(R Z4918 u76 76),Z1129,Z1129⟩,⟨Z2134,Z5991,Z2134,Z2134⟩,⟨Z2994,(R (R Z6977 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),Z4208,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,Z5169,Z1468,Z1468⟩,⟨Z2357,Z6348,Z2357,Z2357⟩,⟨Z3208,(R (R Z7158 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),Z4460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,(R (R Z5511 u26 26) u90 90),Z1798,Z1798⟩,⟨(R u49 Z2544 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7276 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3733,(R Z7527 u88 88),Z159⟩,⟨Z999,Z4783,Z999,Z999⟩,⟨(R Z2024 u104 104),Z5783,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6876 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z372,(R (R Z3994 u26 26) u90 90),(R (R (R Z7749 u44 44) u104 104) u108 108),Z372⟩,⟨Z1188,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z1188,Z1188⟩,⟨Z2170,Z6067,Z2170,Z2170⟩,⟨(R u127 Z3056 127),Z7012,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4336 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1509 22),(R (R Z5232 u26 26) u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2380,Z6408,Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z7190,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4580,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1830,(R (R Z5530 u26 26) u90 90),Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,(R Z7316 u88 88),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31257 ok31257)
