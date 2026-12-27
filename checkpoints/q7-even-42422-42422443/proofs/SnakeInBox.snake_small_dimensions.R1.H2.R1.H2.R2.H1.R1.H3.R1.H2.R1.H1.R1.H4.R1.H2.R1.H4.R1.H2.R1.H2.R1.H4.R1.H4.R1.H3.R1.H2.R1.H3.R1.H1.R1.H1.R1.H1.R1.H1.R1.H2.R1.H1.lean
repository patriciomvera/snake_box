import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 6509830161) (lf 9298167931624653324364) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 90169885884436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091621) (lf 120959567364166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 1004410480989077554) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164759) (lf 7453286336677250744356) (lf 135804116164759) (lf 135804116164759)) (lf 16712130775)) (node (node (lf 1224996691971784712) (lf 9298140883638609985564) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 76974940848136) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 7748515309948968140842) (lf 68725987057741) (lf 68725987057741)) (lf 140754468946140)) (node (node (lf 1946378259) (lf 113261375242286) (lf 1946378259) (lf 1946378259)) (node (lf 1035945575865450695) (lf 1062924286635638792) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7315693637) (lf 7969939296925250109496) (lf 7315693637) (lf 7315693637)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 125356406513796) (lf 1004393985764278284) (lf 125356406513796) (lf 125356406513796)) (node (lf 8781650092016033906830) (lf 7748434233061047418900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 118761349382226) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 1004411581708681284) (lf 64325524299827) (lf 64325524299827)) (node (lf 794713) (lf 7748515306650433257508) (lf 794713) (lf 794713)) (lf 66528305946681)) (node (node (lf 14161191059) (lf 109962840309806) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 7969732104954111623176) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 93466273841194) (lf 139103322218653) (lf 139103322218653)) (lf 2056415)) (node (node (lf 8043618171440365453450) (lf 109963645616186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502125765) (lf 90169349013516) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 13288128572) (lf 16040911015) (lf 16040911015)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1004421474092253204) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973368853) (lf 7969876226739257507860) (lf 5973368853) (lf 5973368853)) (node (lf 1657395039200723052) (lf 972892976018292818) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112710479093899) (lf 8264952072126085890064) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740197) (lf 1062972120894373958) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 8117513238520078680100) (lf 1794139) (lf 1794139)) (lf 8389615723)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (node (lf 1423205656064065564) (lf 74773770502152) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1843297) (lf 7969903264829696196658) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 121506840682645) (lf 138552290541646) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314784459) (lf 828739305035202572) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449976939) (lf 7785480252) (lf 7449976939) (lf 7449976939)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 1004411579695415334) (lf 16040452239) (lf 16040452239)) (node (lf 7852302357) (lf 7969939277134040809492) (lf 7852302357) (lf 7852302357)) (lf 1126035163082014898)) (node (node (lf 3154239495) (lf 138548935098396) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957911) (lf 15838576703) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 7748515307749944885286) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727732084797)) (node (node (lf 14429642887) (lf 117661435084876) (lf 14429642887) (lf 14429642887)) (node (lf 125357748953220) (lf 909801898499457032) (lf 125357748953220) (lf 125357748953220)) (node (lf 942183) (lf 990893079265771576) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 1319063) (lf 8043699249423435006004) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 7969939303522319876164) (lf 16846250155) (lf 16846250155)) (lf 3195205)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 1319057) (lf 9150593984532266614870) (lf 1319057) (lf 1319057)) (node (lf 1062970472097415308) (lf 7231871355800711905300) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167116) (lf 972886378143219782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (node (lf 837769598330101906) (lf 122607492825138) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9076798002144061571222) (lf 801730901410463780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 9731940489) (lf 1490998) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 6051198663690790535176) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 882798993238163498) (lf 6241755165) (lf 6241755165)) (lf 1056887)) (node (node (lf 3959644179) (lf 109963242962996) (lf 3959644179) (lf 3959644179)) (node (lf 1035945575865442438) (lf 666609714691473420) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 6778560549) (lf 972878682367131704) (lf 6778560549) (lf 6778560549)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3342685) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164140550) (lf 9396019212) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 63227757748243) (lf 7231952420594004721684) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194287) (lf 14093811794) (lf 16175194287) (lf 16175194287))) (node (node (lf 42332338626571) (lf 119856431841296) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538930286629) (lf 14966882372) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288969) (lf 8707745998485074772004) (lf 6510288969) (lf 6510288969)) (lf 113643491687329514818043960)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 93467615510536) (lf 102816283967642) (lf 102816283967642)) (node (lf 1135030266232520860) (lf 909824986230259762) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153058960071049438)) (node (node (lf 33537050976269) (lf 112163608428616) (lf 33537050976269) (lf 33537050976269)) (node (lf 118760746303684) (lf 7748380185467472363532) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108016365720617126) (lf 111058459639868) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 128655344099466) (lf 1004400584444756004) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852417093) (lf 882786898610257940) (lf 7852417093) (lf 7852417093)) (node (lf 17248952557) (lf 1062964968565866578) (lf 17248952557) (lf 17248952557))) (node (node (lf 112710479093893) (lf 95667980976156) (lf 112710479093893) (lf 112710479093893)) (node (lf 828761849185206420) (lf 14966931530) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584825608357357895706) (lf 972867687250853924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599027)) (node (node (lf 98966046916740) (lf 112162668904506) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515681) (lf 107761266884616) (lf 1515681) (lf 1515681)) (node (lf 12987084341976450695200) (lf 120958225186866) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105569)) (node (node (lf 8117288054694580748428) (lf 138553095848026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982156300426) (lf 972854491232043020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960523) (lf 8707755023276515573828) (lf 7449960523) (lf 7449960523)) (lf 3522871))) (node (node (node (lf 1140924423) (lf 3539313) (lf 1140924423) (lf 1140924423)) (node (lf 1433745) (lf 1004421475300212774) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 8117540251321749930004) (lf 1761367) (lf 1761367)) (lf 68727597867061)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 950367) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817037) (lf 11140923430) (lf 53332555817037) (lf 53332555817037)) (lf 68727329366109)) (node (node (lf 3825393673) (lf 138552156323916) (lf 3825393673) (lf 3825393673)) (node (lf 12027736550504854519879) (lf 120955406614536) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925349) (lf 7748515317645549535288) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 1269903) (lf 8265123228703135580212) (lf 1269903) (lf 1269903)) (node (lf 12249124504285601153036) (lf 118756651761676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930667) (lf 945863681672626244) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 160532187619332) (lf 1004410478170505224) (lf 160532187619332) (lf 160532187619332)) (node (lf 12322920488879339913230) (lf 6567806583544469602324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135037413930598604) (lf 120959835799626) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322962) (lf 1004421476508172344) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510288983) (lf 828752499174735908) (lf 6510288983) (lf 6510288983)) (lf 2039929)) (node (node (lf 1204243) (lf 1687630) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 7748299118475156291592) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709890977997) (lf 118758665027626) (lf 123709890977997) (lf 123709890977997)) (lf 974959)) (node (node (lf 10537361547) (lf 119858847760436) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 7748299120674179547148) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741613220) (lf 1062950674914705464) (lf 129757741613220) (lf 129757741613220)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 126455515504774) (lf 122604942688268) (lf 126455515504774) (lf 126455515504774)) (node (lf 133605092909203) (lf 882786895388966932) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 14496464984) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 98965710602256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 1062972120760156228) (lf 64325255864357) (lf 64325255864357)) (node (lf 136904298930391) (lf 111061680865316) (lf 136904298930391) (lf 136904298930391)) (lf 141303956054201)) (node (node (lf 1946329107) (lf 117659824472116) (lf 1946329107) (lf 1946329107)) (node (lf 1126002723126591642) (lf 97865662087176) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 107764085456946) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 85837127537679366701088780) (lf 138551887888456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118760746287240) (lf 801717703512834060) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642313) (lf 852028) (lf 66528037642313) (lf 66528037642313)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 1004413778584485924) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852499033) (lf 909808495569223700) (lf 7852499033) (lf 7852499033)) (node (lf 7852679219) (lf 1062968267100749912) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379338) (lf 109961632350236) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 99517749035156) (lf 14966997074) (lf 99517749035156) (lf 99517749035156)) (node (lf 138003542139083) (lf 1062939679798427684) (lf 138003542139083) (lf 138003542139083)) (lf 16846315739)) (node (node (lf 188435) (lf 113263120072776) (lf 188435) (lf 188435)) (node (lf 5167980613) (lf 882780300735184904) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214564942040) (lf 945853785262669874) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3219847)) (node (node (lf 990879889489035404) (lf 136355548954736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1679437) (lf 7453367388276404027404) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 909834883848290372) (lf 7181262891) (lf 7181262891)) (lf 3178813))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 1004410480452206634) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 8707854076080038838292) (lf 119311441748167) (lf 119311441748167)) (lf 8121147507)) (node (node (lf 11745222791) (lf 8855247889082935050268) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 122609640308818) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369947) (lf 990883185271996454) (lf 8389369947) (lf 8389369947)) (lf 114852675792889672658419804)) (node (node (lf 5973155861) (lf 138553095848026) (lf 5973155861) (lf 5973155861)) (node (lf 127007486189767) (lf 8117513223126915891208) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 8707755016679445807160) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 1826959) (lf 9298167921729048674362) (lf 1826959) (lf 1826959)) (node (lf 130306960629963) (lf 9396191244) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314408036) (lf 990899677141106756) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 1315106070263537668) (lf 1004421473286946824) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1071978770998051014) (lf 765693307493105684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 972888577166475338) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 778300) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 972867685371576356) (lf 6510288983) (lf 6510288983)) (lf 70926621122665)) (node (node (lf 5570453523) (lf 1966192) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 6567779555349635563528) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733389981) (lf 11409457194) (lf 121510733389981) (lf 121510733389981)) (lf 2105583)) (node (node (lf 14698111123) (lf 138550545711156) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745221) (lf 666609718449569804) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 945863679390810172) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965370923) (lf 122605479100436) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 133055538421906) (lf 81371645575188) (lf 133055538421906) (lf 133055538421906)) (node (lf 62129856946281) (lf 15838576744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474035109892) (lf 123154966773776) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524299797) (lf 14966898758) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354476007638) (lf 11006705700) (lf 136354476007638) (lf 136354476007638)) (lf 1153058410315055288)) (node (node (lf 237589) (lf 138550545711156) (lf 237589) (lf 237589)) (node (lf 68723570810909) (lf 882780298319200264) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 7453376416366379712562) (lf 1843423) (lf 1843423)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 123158993305676) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094859710474) (lf 101164465455116) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13282196222757368004680) (lf 115456506216508) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 1004400584578973734) (lf 11745452175) (lf 11745452175)) (node (lf 7852466197) (lf 120956211920916) (lf 7852466197) (lf 7852466197)) (lf 16577880243)) (node (node (lf 1140973579) (lf 119857237147676) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508519) (lf 14764728412) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407790235) (lf 8707691956389057855526) (lf 138003407790235) (lf 138003407790235)) (lf 16846119099)) (node (node (lf 5838921751) (lf 131954818023496) (lf 5838921751) (lf 5838921751)) (node (lf 125907840311429) (lf 7969885227341442498568) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564909216) (lf 882806686598266936) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293443)) (node (node (lf 221199) (lf 7527172400960118521908) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 8117450174931155845132) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 120959433146436) (lf 15906726059) (lf 15906726059)) (lf 3326269))) (node (node (node (lf 109960357789828) (lf 3506553) (lf 109960357789828) (lf 109960357789828)) (node (lf 11289920815357093109778) (lf 1004418177033715754) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 119311441649815) (lf 91270471270436) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 1187857) (lf 8043699236229295472668) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 5460866824533992112136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605853) (lf 7969822195638356869162) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180253)) (node (node (lf 10330573028832359645192) (lf 136355548954736) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 127007083520135) (lf 8707836055084459556872) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 120958627840056) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 2214830097) (lf 9298167929425630068808) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 76973599424524) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314358860) (lf 1062957271984472132) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9298276018015710412876) (lf 10805813393) (lf 10805813393)) (node (lf 1062962225558880396) (lf 7748371182666264117268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 13288407110) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 102816485367955) (lf 1004411580500721714) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 97867541135396) (lf 135804116066455) (lf 135804116066455)) (lf 16712130743)) (node (node (lf 1224996691971768328) (lf 9298167905236374257692) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639543) (lf 7969624018563054534664) (lf 8120639543) (lf 8120639543)) (node (lf 53332555702301) (lf 7969876238833885413418) (lf 53332555702301) (lf 53332555702301)) (lf 1153060609606910172)) (node (node (lf 1946378251) (lf 138550143057966) (lf 1946378251) (lf 1946378251)) (node (lf 963883583378350214) (lf 6051198665889813790732) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315693605) (lf 945857084602859576) (lf 7315693605) (lf 7315693605)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 125356406513796) (lf 122604942229516) (lf 125356406513796) (lf 125356406513796)) (node (lf 1728595) (lf 7969795161945964691476) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 120960372670546) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 112159850332176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1004413780731969604) (lf 29140480991253) (lf 29140480991253)) (node (lf 729161) (lf 7969876235535350530084) (lf 729161) (lf 729161)) (lf 66527500640313)) (node (node (lf 12013723795) (lf 112161863598126) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 738665112659066888) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053652125) (lf 1062942978333311018) (lf 139103053652125) (lf 139103053652125)) (lf 2023663)) (node (node (lf 1286173) (lf 112162668904506) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 738667312487628812) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 108858631045180) (lf 16577781959) (lf 16577781959)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 102266259726474) (lf 1004423673115541524) (lf 102266259726474) (lf 102266259726474)) (node (lf 6241804357) (lf 8117450179329202356244) (lf 6241804357) (lf 6241804357)) (node (lf 1657395039200723048) (lf 990907373722501202) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 9297969740255699828752) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740181) (lf 122608835002438) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 945846089486581796) (lf 51133398278219) (lf 51133398278219)) (lf 8389615707)) (node (node (lf 810733704834072708) (lf 136351656640566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516155) (lf 74774575808520) (lf 516155) (lf 516155)) (node (lf 12987084341976450695256) (lf 909824988243640370) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 2105593)) (node (node (lf 121506840682637) (lf 123159664394326) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410282221707) (lf 882782497342455820) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255283307) (lf 108864805060676) (lf 8255283307) (lf 8255283307)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1004413778718703654) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672228290580) (lf 8117513229723985657876) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 68727597867123)) (node (node (lf 5301985295) (lf 98966515908636) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 15838576735) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 882796794214907942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727732019261)) (node (node (lf 14429905047) (lf 123158993305676) (lf 14429905047) (lf 14429905047)) (node (lf 125358017388676) (lf 8707773004689676255240) (lf 125358017388676) (lf 125358017388676)) (node (lf 942187) (lf 1062950674377441336) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 1319055) (lf 8265060178308352278580) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 111060070252556) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 8117513256112264724548) (lf 15772246187) (lf 15772246187)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 9298167939321234718810) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 91269397528596) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 108859436630086) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376620331187) (lf 1004410481391730744) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9076798002144061472918) (lf 101166076067876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781943)) (node (node (lf 10805715085) (lf 1523770) (lf 10805715085) (lf 10805715085)) (node (lf 136901614297269) (lf 6124985639985762959368) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 108863060230186) (lf 8389369885) (lf 8389369885)) (lf 1056879)) (node (node (lf 3959644171) (lf 112162266251316) (lf 3959644171) (lf 3959644171)) (node (lf 1646665) (lf 7231790286609372577804) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8707854095871248138296) (lf 15906676933) (lf 15906676933)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 14966423564) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972421138) (lf 101165002326036) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16040943823) (lf 120960775323736) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 123154966773776) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286613) (lf 1004418178778546244) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967257) (lf 882795694703280164) (lf 8120967257) (lf 8120967257)) (lf 113643749955258445145505848)) (node (node (lf 14161436819) (lf 109963242962996) (lf 14161436819) (lf 14161436819)) (node (lf 137451504287914) (lf 7969759126551875895304) (lf 137451504287914) (lf 137451504287914)) (node (lf 9298167940976811278492) (lf 11945869362) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067577)) (node (node (lf 51129237020685) (lf 123158724870216) (lf 51129237020685) (lf 51129237020685)) (node (lf 110514207752328) (lf 747674511742386188) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 14093533244) (lf 66528037642343) (lf 66528037642343)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422538) (lf 122606552842276) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5570600981) (lf 108861583835156) (lf 5570600981) (lf 5570600981)) (node (lf 140753663541484) (lf 990910672257384536) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 702640716170477700) (lf 98966515908636) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101167217918116) (lf 1004418179181199434) (lf 101167217918116) (lf 101167217918116)) (node (lf 121510733439179) (lf 990882085760368676) (lf 121510733439179) (lf 121510733439179)) (lf 16980599019)) (node (node (lf 810733704834072708) (lf 119859250413626) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2105529) (lf 7748515291257270468616) (lf 2105529) (lf 2105529)) (node (lf 12987084341976450662432) (lf 11946229810) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3162371)) (node (node (lf 990879889489084564) (lf 131956428636256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053955576194228362) (lf 1062926485121630220) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449960491) (lf 891820486144081988) (lf 7449960491) (lf 7449960491)) (lf 3277113))) (node (node (node (lf 4899086345) (lf 3178869) (lf 4899086345) (lf 4899086345)) (node (lf 1974447) (lf 1004423674323501094) (lf 1974447) (lf 1974447)) (node (lf 103366625961301253300994070) (lf 972858890352525332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8121131061)) (node (node (lf 13892722831) (lf 7379508363183486566428) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 1826932) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 129753513033766) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366077)) (node (node (lf 2214764553) (lf 136353804124246) (lf 2214764553) (lf 2214764553)) (node (lf 12027736546106405347334) (lf 9127657480) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990885) (lf 7969876246530466807864) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 1826971) (lf 9298167918430513791028) (lf 1826971) (lf 1826971)) (node (lf 121509793849541) (lf 120955675049996) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722712141) (lf 8117540277710028996676) (lf 62129722712141) (lf 62129722712141)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 160535408967717) (lf 1004411577682149384) (lf 160535408967717) (lf 160535408967717)) (node (lf 131405532717255) (lf 7231889370199221420052) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399366860) (lf 13556842570) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 122608700391484) (lf 1482805) (lf 1482805)) (node (lf 729175) (lf 882795691481989156) (lf 729175) (lf 729175)) (lf 66528440393833)) (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 666607518621007880) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 120957688315946) (lf 139103322218715) (lf 139103322218715)) (lf 115457138689183988937637950)) (node (node (lf 12550643867) (lf 123157382692916) (lf 12550643867) (lf 12550643867)) (node (lf 57730333745223) (lf 7969660049559096819724) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 891820483057057852) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375686) (lf 1004392886789505044) (lf 126456052375686) (lf 126456052375686)) (node (lf 133055538446547) (lf 9932603412) (lf 133055538446547) (lf 133055538446547)) (node (lf 16040714415) (lf 14764802140) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 109960827043856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 122608700784708) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043081) (lf 115459727441956) (lf 136903762043081) (lf 136903762043081)) (lf 140754200477912)) (node (node (lf 29139004465171) (lf 119858847760436) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504349) (lf 7969795155348894924808) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 7969876243231931924530) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 85837127663781805736280084) (lf 113263388508236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 7231925394598193938444) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 15838576700) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 11006631972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241853461) (lf 8707773011286746021908) (lf 6241853461) (lf 6241853461)) (node (lf 8255332403) (lf 120954064535644) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095354028164) (lf 112160655638556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101167217803412) (lf 14496292952) (lf 101167217803412) (lf 101167217803412)) (node (lf 121510733373595) (lf 93469628776486) (lf 121510733373595) (lf 121510733373595)) (lf 16846315707)) (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (node (lf 11953940561512800755716) (lf 8707745983091911983112) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013431976714764448) (lf 945853786067976242) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 270359) (lf 138555109113976) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 107761535320076) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 909834884653596740) (lf 16040960235) (lf 16040960235)) (lf 3244349))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284441139) (lf 1004413778987139114) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 990873289667346452) (lf 135804250415315) (lf 135804250415315)) (lf 8121147479)) (node (node (lf 13892706439) (lf 9297996768450533867548) (lf 13892706439) (lf 13892706439)) (node (lf 828762948696850582) (lf 122610042962008) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869853) (lf 91267250585638) (lf 6241869853) (lf 6241869853)) (lf 114852675792889672658288700)) (node (node (lf 5973155849) (lf 131956428636256) (lf 5973155849) (lf 5973155849)) (node (lf 113812943986823) (lf 945830696323792904) (lf 113812943986823) (lf 113812943986823)) (node (lf 133056612319460) (lf 111063023042616) (lf 133056612319460) (lf 133056612319460)) (lf 3457297)) (node (node (lf 999887088542466190) (lf 8265105225299742343240) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 121509793849485) (lf 945832895347048460) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749317144652) (lf 990899677946413124) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162443)))) (node (node (node (node (lf 80273610948740) (lf 3424599) (lf 80273610948740) (lf 80273610948740)) (node (lf 12080947332) (lf 122604674252808) (lf 12080947332) (lf 12080947332)) (node (lf 999912930287337614) (lf 7231925398996240449556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 972888577971781706) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 7526974222785304559632) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 1826876) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401673) (lf 90167738597412) (lf 5973401673) (lf 5973401673)) (lf 70926621122617)) (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 7231862342004387381256) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 945849388021465130) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 12550627467) (lf 109963377180726) (lf 12550627467) (lf 12550627467)) (node (lf 48933166948361) (lf 6789140486433576091660) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 107759119401020) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966160039946) (lf 1004410478975811604) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1089990970954113170) (lf 7453367392674450538516) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 70926084186217) (lf 950376) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797112474236461060) (lf 136349106503696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64324987297813) (lf 1004418178912763974) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 129753378816036) (lf 136354006221000) (lf 136354006221000)) (lf 140754200232120)) (node (node (lf 434197) (lf 109963377180726) (lf 434197) (lf 434197)) (node (lf 1423171021246464028) (lf 891787497708158984) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1827035) (lf 108863597101106) (lf 1827035) (lf 1827035)) (lf 17249050849)) (node (node (lf 121506572230805) (lf 131955086458956) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519691929477130) (lf 7748461250260765179916) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13282196226605860044872) (lf 990910671452045372) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 1004403883113906214) (lf 16040452267) (lf 16040452267)) (node (lf 7852499013) (lf 9932963860) (lf 7852499013) (lf 7852499013)) (lf 16846315731)) (node (node (lf 1140973575) (lf 123155772080156) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 14967079004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 11140562982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9298289549712696230074)) (node (node (lf 12282159251) (lf 136352864600136) (lf 12282159251) (lf 12282159251)) (node (lf 125358017413317) (lf 891787499989942280) (lf 125358017413317) (lf 125358017413317)) (node (lf 843877) (lf 12348522552) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 188431) (lf 9298059832039456702516) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 882782499758440460) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 13154189380) (lf 16040943819) (lf 16040943819)) (lf 3350935))) (node (node (node (lf 109960827576454) (lf 3187075) (lf 109960827576454) (lf 109960827576454)) (node (lf 11289920815357227327506) (lf 1004423674591936554) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 135804250415255) (lf 93469494558756) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 9346855575561) (lf 8265060165114212745244) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 6051162634893771505672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 7305793452179133595690) (lf 6510321741) (lf 6510321741)) (lf 141304224653533)) (node (node (lf 10330573028833030750216) (lf 138554572243056) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 127008023109831) (lf 972852294088065032) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 12348883000) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 6509830173) (lf 9298276015816687157320) (lf 6509830173) (lf 6509830173)) (node (lf 130305886822541) (lf 1062926485658894348) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 111063962566726) (lf 139104396091627) (lf 139104396091627)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 1319069) (lf 8265123242996786741326) (lf 1319069) (lf 1319069)) (node (lf 1062970472097464460) (lf 7969732111551181389844) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 129755660517446) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 11946156082) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 7969795170742057713700) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577880279)) (node (node (lf 9731956877) (lf 1425454) (lf 9731956877) (lf 9731956877)) (node (lf 8120639541) (lf 630578721601978376) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8117450191423830261802) (lf 68725987057693) (lf 68725987057693)) (lf 139105000063196)) (node (node (lf 3959660571) (lf 100067638165556) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177416278150) (lf 6272559594774731063308) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852564549) (lf 972878681561825336) (lf 7852564549) (lf 7852564549)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1004410478438940684) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 801722104512135188) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 14093713490) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 113259361976336) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 13153894463) (lf 64324987412517) (lf 64324987412517)) (node (lf 991321) (lf 8117450188125295378468) (lf 991321) (lf 991321)) (lf 113643749955258445950943320)) (node (node (lf 14161207443) (lf 113261375242286) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 738665113464373256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 101167015591986) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2023647)) (node (node (lf 33537051025421) (lf 123157785346106) (lf 33537051025421) (lf 33537051025421)) (node (lf 119310502125705) (lf 7231871351402665394188) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 13556596796) (lf 16577781927) (lf 16577781927)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124075) (lf 122605479559188) (lf 128655344124075) (lf 128655344124075)) (node (lf 7852499027) (lf 882786897804951572) (lf 7852499027) (lf 7852499027)) (node (lf 1657395039200706664) (lf 990907374527807570) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112709673787525) (lf 8265060158517142978576) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 13556596799) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 8117540260117842952228) (lf 50033349713947) (lf 50033349713947)) (lf 8389615675)) (node (node (lf 85771907383428) (lf 138550679928886) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 7305793433487435923464) (lf 516151) (lf 516151)) (node (lf 12986944728738600517664) (lf 115460666966066) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17248952545)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 909804095509331980) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 7969885260326791331908) (lf 7315742795) (lf 7315742795)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 14966636582) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711205908) (lf 945837292588253204) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 8121131123)) (node (node (lf 9731956875) (lf 109961632350236) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 15839518828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 108862791794726) (lf 1810525) (lf 1810525)) (lf 70926889558077)) (node (node (lf 963870385950048390) (lf 131955086458956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 115457848393736) (lf 1630279) (lf 1630279)) (node (lf 1594336947366314084) (lf 101162854875192) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326217)) (node (node (lf 1826977) (lf 8855355988668131672116) (lf 1826977) (lf 1826977)) (node (lf 59929625468941) (lf 909804098328018956) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023324234301610) (lf 945863680867319876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)))) (node (node (node (node (lf 1161938600137375748) (lf 3539279) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1843361) (lf 1004384089891045384) (lf 1843361) (lf 1843361)) (node (lf 61028197556295) (lf 7748380189865518874644) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152652) (lf 115462277578826) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 1089971177462849682) (lf 1004411580903374904) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798001593970114710) (lf 7969822192339821985828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577650871)) (node (node (lf 10805715081) (lf 1638472) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 7231790284410349322248) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 111062083518506) (lf 68725718491165) (lf 68725718491165)) (lf 1007735)) (node (node (lf 6107389979) (lf 113261777895476) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 7453151215494289850380) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 990893080876646456) (lf 15906676901) (lf 15906676901)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 100067236438150) (lf 1004418175020449804) (lf 100067236438150) (lf 100067236438150)) (node (lf 133605361377491) (lf 7748461254658811691028) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 14496366680) (lf 16040943791) (lf 16040943791))) (node (node (lf 42332338626565) (lf 131951059927056) (lf 42332338626565) (lf 42332338626565)) (node (lf 64325524332597) (lf 1004421477313478724) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901705) (lf 108862657576996) (lf 8120901705) (lf 8120901705)) (lf 113643749955257345633878072)) (node (node (lf 7748434236364146507923) (lf 112162266251316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 137451504287898) (lf 765686710423339016) (lf 137451504287898) (lf 137451504287898)) (node (lf 1135028616763637916) (lf 97864319991858) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658067569)) (node (node (lf 51131384569877) (lf 131954818023496) (lf 51131384569877) (lf 51131384569877)) (node (lf 972888033719779464) (lf 7231889365801174908940) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 14496235580) (lf 66527500755017) (lf 66527500755017)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1004410480049553444) (lf 1433647) (lf 1433647)) (node (lf 7852417045) (lf 111060607123476) (lf 7852417045) (lf 7852417045)) (node (lf 1990771) (lf 990910673062690904) (lf 1990771) (lf 1990771))) (node (node (lf 7526974222789667537028) (lf 100066027552796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167217918100) (lf 122609103437898) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 1062939679261524004) (lf 138003542139091) (lf 138003542139091)) (lf 16980599003)) (node (node (lf 98966516703364) (lf 138550948364346) (lf 98966516703364) (lf 98966516703364)) (node (lf 17181376672) (lf 7969876220142187741192) (lf 17181376672) (lf 17181376672)) (node (lf 141302345474265) (lf 129754318340146) (lf 141302345474265) (lf 141302345474265)) (lf 3187075)) (node (node (lf 990879889489084556) (lf 136354475212896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1053962173263995018) (lf 76973599064076) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8255266891) (lf 111063828348996) (lf 8255266891) (lf 8255266891)) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974417) (lf 1062972118746890278) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 972858891157831700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566517)) (node (node (lf 11745222795) (lf 7600869292068403839004) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1004421478253002834) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 11141021734) (lf 53332555816989) (lf 53332555816989)) (lf 68727329235005)) (node (node (lf 3825377289) (lf 138552827412566) (lf 3825377289) (lf 3825377289)) (node (lf 12027736550504451858438) (lf 129751499767816) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925351) (lf 882806689819557944) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 1237135) (lf 7896125297933001785398) (lf 1237135) (lf 1237135)) (node (lf 130305886871749) (lf 9396092940) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 972885278631592004) (lf 68727060930637) (lf 68727060930637)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 160535408844804) (lf 9127583752) (lf 160535408844804) (lf 160535408844804)) (node (lf 113813078204559) (lf 7453250299084138692628) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 129755928952906) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286643) (lf 122608834625596) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348809) (lf 909817289648865316) (lf 53332287348809) (lf 53332287348809)) (lf 66528440393785)) (node (node (lf 3422724115) (lf 1785946) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 8707529810309797806088) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 11409358890) (lf 123709890977949) (lf 123709890977949)) (lf 2105595)) (node (node (lf 14698127515) (lf 131953475846196) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 666609717644263436) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 909834881834975292) (lf 7449944167) (lf 7449944167)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 765693306889125908) (lf 1400875) (lf 1400875)) (node (lf 119861130453138) (lf 945837291111677972) (lf 119861130453138) (lf 119861130453138)) (node (lf 8855513644349823500462) (lf 129757136912476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 112159850332176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661720085) (lf 1004413780866187334) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 118758262374436) (lf 136904298930377) (lf 136904298930377)) (lf 140754200477880)) (node (node (lf 1946329093) (lf 123157382692916) (lf 1946329093) (lf 1946329093)) (node (lf 68723570860085) (lf 801715508247674888) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 882803390479368242) (lf 778327) (lf 778327)) (lf 8657969249)) (node (node (lf 85837127663781805736280076) (lf 117661435084876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 97865930522636) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 950332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 14966620196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852466245) (lf 115458653700116) (lf 7852466245) (lf 7852466245)) (node (lf 7718199347) (lf 1062970466124005468) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 113260167282716) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1499191) (lf 14967046232) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 101166210285606) (lf 138003407855819) (lf 138003407855819)) (lf 16846250203)) (node (node (lf 450583) (lf 119860189937736) (lf 450583) (lf 450583)) (node (lf 112713432342661) (lf 882780301540491272) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191840) (lf 8117540267814424346674) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260675)) (node (node (lf 270351) (lf 7527091336166825705524) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 7748515293456293724172) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 115461874925636) (lf 16846266603) (lf 16846266603)) (lf 3277117))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289668611578937106450) (lf 11409285162) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 119311441748119) (lf 81371645935636) (lf 119311441748119) (lf 119311441748119)) (lf 8121147447)) (node (node (lf 13892968591) (lf 8265042150715703230492) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277862) (lf 122610311397468) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605901) (lf 1062940779310055462) (lf 68725718605901) (lf 68725718605901)) (lf 114852675792889672121417788)) (node (node (lf 10330573015638220111880) (lf 136354475212896) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 127008023060679) (lf 8117540244724680163336) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 115461069619256) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 1318945) (lf 9150548940839411433544) (lf 1318945) (lf 1318945)) (node (lf 130305886871693) (lf 8117540246923703418892) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314408012) (lf 1062957271447568452) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 15302295717) (lf 1004384090159480844) (lf 15302295717) (lf 15302295717)) (node (lf 1071978770998050958) (lf 7453286327881157722132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 111058459885642) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 1179664) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 122609640030268) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901719) (lf 7305793448880598712356) (lf 8120901719) (lf 8120901719)) (lf 66528306077785)) (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 7305649318299359805448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 972870984980430890) (lf 139103322218701) (lf 139103322218701)) (lf 2056439)) (node (node (lf 14698111115) (lf 112162400469046) (lf 14698111115) (lf 14698111115)) (node (lf 57729259970569) (lf 738667308729532428) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1062957271447273532) (lf 6912794663) (lf 6912794663)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966965346314) (lf 9932890132) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5973368901) (lf 107762072190996) (lf 5973368901) (lf 5973368901)) (node (lf 13577380161132323242088) (lf 15838642284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 6715425569931664982032) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 1004421477447696454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570696) (lf 11006804004) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056315)) (node (node (lf 3557007381) (lf 112162400469046) (lf 3557007381) (lf 3557007381)) (node (lf 1423205656064114740) (lf 9127297032) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1827031) (lf 8117459203021131530290) (lf 1827031) (lf 1827031)) (lf 2105597)) (node (node (lf 121506572230797) (lf 136353133035596) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416455883) (lf 7969822179145682452492) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860028488) (lf 118754235842620) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326259))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 122606687060006) (lf 11745419407) (lf 11745419407)) (node (lf 6241689621) (lf 129752305074196) (lf 6241689621) (lf 6241689621)) (lf 16846315699)) (node (node (lf 3154255887) (lf 131951865233436) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 852063) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 7453367402570055188518) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2072701)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (node (lf 112163609419908) (lf 891787500795248648) (lf 112163609419908) (lf 112163609419908)) (node (lf 876645) (lf 945857082320977976) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 7600977391653600460852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 8707745985290935238668) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 109960827576452) (lf 3219847) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816619602099) (lf 122606955954218) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 6789203550022498926628) (lf 135804116164807) (lf 135804116164807)) (lf 16712130803)) (node (node (lf 18143082815497) (lf 9298077833243826683932) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 7231754255613330292744) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 7453367404769078444074) (lf 8389402717) (lf 8389402717)) (lf 1153060609606910172)) (node (node (lf 10330573028833030733832) (lf 138555109113976) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 118211393151111) (lf 990866692597579784) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258149) (lf 129754720993336) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 270353) (lf 8265123241897275113548) (lf 270353) (lf 270353)) (node (lf 130306960629901) (lf 6789140490831622602772) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 115462009143366) (lf 132507057873101) (lf 132507057873101)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 8265123247394833252438) (lf 15100813469) (lf 15100813469)) (node (lf 8707854107422429315212) (lf 738671710534139924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 13288505414) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1004418177570586674) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 8117369123332002562084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577880247)) (node (node (lf 9731956873) (lf 1474612) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058262908980) (lf 8707493781512778776584) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389369933) (lf 882798992432857130) (lf 8389369933) (lf 8389369933)) (lf 140754468831452)) (node (node (lf 6107144219) (lf 102266661453876) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575462789254) (lf 6567707499954620760076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852564517) (lf 8707836081472738623544) (lf 7852564517) (lf 7852564517)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368627269638) (lf 1004411577950584844) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6107586579) (lf 801722105317441556) (lf 6107586579) (lf 6107586579)) (node (lf 16175194319) (lf 129756465823826) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 117657408552976) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 13154115652) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 882795693897973796) (lf 66526963769417) (lf 66526963769417)) (lf 113643749955258445950812216)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 7231889363602151653384) (lf 138001260044443) (lf 138001260044443)) (node (lf 1008927827197264028) (lf 882803388063383602) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 1958111)) (node (node (lf 33537319477261) (lf 138550948364346) (lf 33537319477261) (lf 33537319477261)) (node (lf 119310502109321) (lf 91268860657676) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1062960569982206012) (lf 15503777959) (lf 15503777959)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128654538793098) (lf 1004393987374891044) (lf 128654538793098) (lf 128654538793098)) (node (lf 6241804309) (lf 8707745989688981749780) (lf 6241804309) (lf 6241804309)) (node (lf 16175194349) (lf 115456506396754) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 13556768842) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 972867686445547556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8255135803)) (node (node (lf 98966516703378) (lf 109963645616186) (lf 98966516703378) (lf 98966516703378)) (node (lf 516143) (lf 7453367386077380771848) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 118759201898546) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105585)) (node (node (lf 720662262378037388) (lf 123159932829786) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053962173398221003) (lf 9395732492) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742763) (lf 891820485338775620) (lf 7315742763) (lf 7315742763)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 1004418176765280294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711091220) (lf 945837293393559572) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 8389599349)) (node (node (lf 9731956871) (lf 112160655638556) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 950335) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 118758396592166) (lf 6510321755) (lf 6510321755)) (lf 70926889492541)) (node (node (lf 1543675913) (lf 136353133035596) (lf 1543675913) (lf 1543675913)) (node (lf 47834058006599) (lf 118756383326216) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 1269911) (lf 9298077846437966217268) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601153092) (lf 115458116829196) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 8707809066472044118084) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1004393985495842824) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339945998) (lf 747678909788897300) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416012) (lf 118760812511306) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376486105234) (lf 12348809272) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1777753) (lf 8707691955289546227748) (lf 1777753) (lf 1777753)) (lf 9150697582724241866934)) (node (node (lf 720655664502898824) (lf 1671244) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622837) (lf 81372987424776) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726917660) (lf 909820591002435626) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 1007727)) (node (node (lf 10537361555) (lf 117659824472116) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 81373255860236) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1062950674377801784) (lf 15369543845) (lf 15369543845)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 1062972117002059788) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410953375891) (lf 828743703081713684) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 129756868477016) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 1004423676336767044) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 891802893152731172) (lf 123709622509769) (lf 123709622509769)) (lf 136905775325369)) (node (node (lf 1220629) (lf 113261777895476) (lf 1220629) (lf 1220629)) (node (lf 137451504222362) (lf 801715504489578504) (lf 137451504222362) (lf 137451504222362)) (node (lf 1135030266232406172) (lf 7453367409167124955186) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 8658067553)) (node (node (lf 51131384569869) (lf 136352864600136) (lf 51131384569869) (lf 51131384569869)) (node (lf 118760746303624) (lf 93467883945996) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642341) (lf 14764703804) (lf 66528037642341) (lf 66528037642341)) (lf 3326251))) (node (node (node (lf 4764852231) (lf 3342697) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 1004411579561197604) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241853509) (lf 8117477200926966628372) (lf 6241853509) (lf 6241853509)) (node (lf 7852679251) (lf 1062968266563846232) (lf 7852679251) (lf 7852679251))) (node (node (lf 918813498284261508) (lf 102265050841116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 828761849185206420) (lf 14093639762) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733439131) (lf 90167738957860) (lf 121510733439131) (lf 121510733439131)) (lf 16980598971)) (node (node (lf 1237015) (lf 112163608428616) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8117450172732132589576) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 11946328114) (lf 123709890961569) (lf 123709890961569)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 138553498501216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212746) (lf 7305793435686459179020) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8255266859) (lf 7969903274725300846660) (lf 8255266859) (lf 8255266859)) (lf 3522875))) (node (node (node (lf 110510650499207) (lf 3342709) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107552912) (lf 122606687518758) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215052822) (lf 990873288862040084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 112434676557187077582389300)) (node (node (lf 13892706443) (lf 8264952078723155656732) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418967) (lf 1004423677276291154) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869901) (lf 945847188998209574) (lf 6241869901) (lf 6241869901)) (lf 68726792364093)) (node (node (lf 5972860937) (lf 123159932829786) (lf 5972860937) (lf 5972860937)) (node (lf 118211393167559) (lf 9127755784) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 1826967) (lf 9298140900131284402234) (lf 1826967) (lf 1826967)) (node (lf 112713566560397) (lf 129751768203276) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 972885279436898372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1315106070263537668) (lf 14966390792) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 131405532684431) (lf 93468420816916) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 13556940874) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 516156) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 11006345252) (lf 66526963769431) (lf 66526963769431)) (lf 66528440295481)) (node (node (lf 5570207763) (lf 1835104) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232307) (lf 666607519426314248) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766861) (lf 129753781469226) (lf 139103053766861) (lf 139103053766861)) (lf 2105591)) (node (node (lf 12550627475) (lf 136351522422836) (lf 12550627475) (lf 12550627475)) (node (lf 57729259986953) (lf 8707529812508821061644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 13153894460) (lf 7986815079) (lf 7986815079)) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577880973322) (lf 1004400583371014164) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 133055269986450) (lf 972858889278554132) (lf 133055269986450) (lf 133055269986450)) (node (lf 1974385) (lf 14764900444) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461066) (lf 113259361976336) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325524299813) (lf 13288333382) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 120957285662756) (lf 123159866687688) (lf 123159866687688)) (lf 136905708208312)) (node (node (lf 3557007381) (lf 131953475846196) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860061) (lf 101164197019656) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 8707746006181656166450) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 119860458373196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12175256455500821782538) (lf 7231952416195958210572) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13282160193960349040712) (lf 972892974139195452) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 122606553301028) (lf 11745452199) (lf 11745452199)) (node (lf 5973254165) (lf 118757188632596) (lf 5973254165) (lf 5973254165)) (node (lf 16577880275) (lf 129750157590632) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 14764703807) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 7969822193439333613606) (lf 138003407855771) (lf 138003407855771)) (lf 16846250171)) (node (node (lf 712727) (lf 123158724870216) (lf 712727) (lf 712727)) (node (lf 125907571875973) (lf 108860778528776) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564941984) (lf 972875383832248370) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 221207) (lf 7527109350565335220276) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 7969876222341210996748) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 118760409858116) (lf 15906726091) (lf 15906726091)) (lf 3309885))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920813158069854226) (lf 14966669354) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804250415303) (lf 7305658340891777351716) (lf 135804250415303) (lf 135804250415303)) (lf 7986896951)) (node (node (lf 7600842263877932630150) (lf 9298059818845317169180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685277846) (lf 129750157590591) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398229021) (lf 101166478721066) (lf 51133398229021) (lf 51133398229021)) (lf 114852675792886373586534460)) (node (node (lf 10330573028833030750228) (lf 138553498501216) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 118210990497927) (lf 972852293282758664) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 118759604551736) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 270365) (lf 9150593976835685220424) (lf 270365) (lf 270365)) (node (lf 130306960629957) (lf 972854492306014220) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590604) (lf 107759925002308) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 15302172804) (lf 1004392886252634124) (lf 15302172804) (lf 15302172804)) (node (lf 1071978770998018190) (lf 97866467393556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 1062960570519355466) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 98965710602256) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 14966227004) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 107763145932836) (lf 8120967257) (lf 8120967257)) (lf 66528306077753)) (node (node (lf 12013707411) (lf 98967723868206) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 90169080578056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890863261) (lf 990885384295252010) (lf 123709890863261) (lf 123709890863261)) (lf 2056431)) (node (node (lf 14698373275) (lf 117659958689846) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 7231862344203410636812) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 107759924707388) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 14966489108) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852466259) (lf 7748515297854340235284) (lf 7852466259) (lf 7852466259)) (node (lf 1657386792662171752) (lf 8117540285406610391122) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112709673787531) (lf 7379508356586416799760) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025196665124454420) (lf 1004423676470984774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136354476007624) (lf 7969939285930133831716) (lf 136354476007624) (lf 136354476007624)) (lf 8389615731)) (node (node (lf 99516339626131) (lf 123157516910646) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900734477227950108) (lf 972852292208787464) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827023) (lf 111062620389426) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 88521223348365) (lf 138552156323916) (lf 88521223348365) (lf 88521223348365)) (node (lf 113813212455051) (lf 8707691942095406694412) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 118755041148988) (lf 1925227) (lf 1925227)) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 1004410480183771174) (lf 16040452263) (lf 16040452263)) (node (lf 7852498965) (lf 9933062164) (lf 7852498965) (lf 7852498965)) (lf 16309182643)) (node (node (lf 5301739535) (lf 136349911810076) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 1826920) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 107763280150566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732084845)) (node (node (lf 12282159239) (lf 113263388508236) (lf 12282159239) (lf 12282159239)) (node (lf 1026932878649892996) (lf 111059801817096) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 876647) (lf 972878680487854136) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 1319067) (lf 7896125296833490157620) (lf 1319067) (lf 1319067)) (node (lf 59929625468997) (lf 882782500563746828) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 13154287684) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 122607492366386) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 801730897652367396) (lf 118211661586583) (lf 118211661586583)) (lf 16712130791)) (node (node (lf 1224996691971784716) (lf 8265123215508996046876) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655861) (lf 7453115184498247565320) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 107763548586026) (lf 6510321693) (lf 6510321693)) (lf 140754468946156)) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 127008023044231) (lf 74774576168968) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 12348981304) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 794657) (lf 9298140910026889052236) (lf 794657) (lf 794657)) (node (lf 1062970472097464516) (lf 7231862348601457147924) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 118760544075846) (lf 139104127639757) (lf 139104127639757)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p33888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec27045538a72154a2a8c5390aa1155e29c85569f4f16347714eab8a7a3aaa7d2c3f70c213e8e0bb8fa190621de643b87789f3f399c1d64f9d8f8e207e41b881e8f8b21dc3e24c0f8326071a604cc09181d3e6e12c8f998132091a3ddc58b0f753e5e02b806307590996394826503e5378603185a70711338636786c9052103c607880ed00353186630843f08b2115461f4c6198c211342248c4098c331842308de0981b1b3428d870098133024606846119c13026226844918113e560c281b29bc711346f14f9388c211346f24f918e66127c27f8f831f1f07ec41c81b30f0b1f743c24f8d831a1b1c21284c69f171b3c195454b8a62152a7c4c03906c13e1e31286230ae53e16418887590ee21d27c1c53103f613fc2a34f8180ae3dfe01a80729efb095c1224be587aa0f8c5f24b7d8b1e2df27bccc491bde11046f44e4598e637cc2258e4499df1c5c38e86fc99c7197c7bc4c0f981e33bc2258ce29ef72914578844b156530e661c8db90896367a7bcc12b086d3dde2f185729eeb00ec03e4eb1807e3ac27b9c03700ae01ca3d7c7db0f5d3dc61f583629edf01141b14f6d824210e27b5c035028a3da600b80729ecf14f429c84b89ecb0a4400d823f03360cba7b1c05704653d8629d853d08653d7e2d285a10e513d7609084369eb71b3c1964db79b320e9c6db4f598e7a0d327abc58d043d1d8e426882b0ec53a3601a80788f633a343d84f5581ba09527a9c6cf065d3d460c981cc9e9f178c05082489e9b1cac33486f29e933d247044f4b8af616e211bc085046d3826042823c8ab31d142ac4dc59c1237b41cb8dc49c130e741c88e0893e712b44f949f7893a126424d89f69e933a043b34f47811e08f23f2c82b0fc908862c7804504413d1601e821a96fb011410f4b7196e22df42248b4e9e8715b42b786da9ccf169c7334f41827a06ca79fc71f0e3a08ac17d81ed04cd3cf624f8546883b14e4075841c9e771d24106834c9e731d242ab4f378e7a1c0a79ac5310e6a1522799c57f00463b1a798c57f0dd617da797c5830b8e0214766823b1e5b3a043c84f2b9df61cdc3944f298a7e14f41c44f1f8e923c7a793c267013603d41e54f25811e08ea3dbc87b0f6d3c8e1638f218082088278fc539041a156278ec0eb021d32a6654857f19553c6678c8ddd1e37161471e4f198afe16046ef4f17825610ea16dc34505b53c563b087e09e2700941a94f1180ba03d41c44f0f84be08c2786cdd707c62fa2785c09707913c260ca819107913c1e29e86130036063c0f94f05911a1ec2781c5310a9206c4780c82f1dff220c3c04efd9d1a200a77dc6cb1df31b242b940d58bb618d2068c0d10022035277bc09707953bae77a8ddd1dd6373277acef507ae0f545f74ef59c2a0f8c5f14ef38bbe0f1c36885729de32d245b683d516bd3bbe366851b0e053bb60c384c89dd70f741ea8bd28e0f14fc07a87069dd3025c1e64ee79dce37741f08bee9dcf0f7c1f28bd29dcb2fac71a83e31bb120d641b88349dc700f410f4ee18a761b6439441d18cbe04ac14641cf839e077c0e84ecf8aca3b3c2fb4edf8afa085a76ec59d00a20db276dc21510fb01b43c9876190fa1d8276cc10900e51aee36787288d6f1aec38b86b69daf21543ca4ed582ee1dde40b888d0eed3b4e37483e50bed3b463a687de9d9f214443d883a9d9b00a410c4ecb8b8a17ca764c0330212033a763c2b704313b162e385f29d871bac2fa4ec1819606e40df81f29d7f0d4c2fb8ebd8fc6215643888549d7715a41234eb98346051275bc68d02c60bda3f9c7f310f61f7a75ac015002201da759c56b1d630fe41b14eaf8cba1b641474ead8b0e0aec10c4eab8d1a058c2444ea983f607742a38787111a20b2753c17b0d563a963bd883710f105362ec8572828f0534009814680fb0254065407b80fa003c03d45f98a7215622fac5f90aba17d2751ce9502853a862e283d90bed3a7e2f180a107951b5e36b832a9d3b157c2db4e9b800a3a4274cc09504ae091a74bc14300323a5408580ca9d2b047408d81f29d0b120c34740018b3600043cec5b91d0a1e72383c6330839108629f863308411c1638287150e0d3a4e030801a9d23194413b47a38a7e10723aec75d0f4539d63d087ef90561fba3d2ce750f493a3e389864311163a36446885e8fd321ec3f9474d8e9a1fa2000c0011d17166c1134e898b1e0d8a743c7e91d0b21ec42247fd90ca1ff2741c3fb19753a0643d87a49cff1fac3fa4e7d8b8e171467e48478b320daa3ddc3f706c51d463a888468eaf1d5c3dd47eb8ea21faa73dc2c7043539e62fb8e778fe639d643d88508f3f21f43cf4e73823e052a3d3c79f10fa1e9a738c87b0f3939be3dc87a990e21ea2736c121029539ae419877390ca1dca309c15d02c2006a307c6130ad2183a734c15f02b6006a733c0630465399604c82590495398e1618e61823e0a3272dc1e103ce07326cac191032a0f32696c3e31b290a5669682951a4a0a846bf4295855a0a546a74d2d9a56356c14d8db49913078c0f481cc96b30e3c1ce839916b131fe72d8c8918fd2ec65d88b9d054a2f3263fcc7f19360a5c6964c89855a0a541548c889cbf1c5472ec193065931fe14d82b118fd396e6928c8b053a356a72cc03b02952bee57d8e59003e008c5c14e5995f62c240148af895f70084013802d15f5) (ReplayFast.packedGroup 6 0x1cb40fd901f1d823eca824c83f2091428605790a0a147037c850c1f9203e39ac07f4f258e6a0804792478b8f1603fa84fc033019542760258228a1371c74343868d1eba137a84cc71d1d5e0bda84bc03500e942564048832a11f13f40ff908ea127047c144509182c6122a847c4a10a8e3ec43794fb38e5e3eca846c1930395422e33d82daa1130f0c0ce84e0a10f420c0bd5015a02a201a842c1590cf63ce2841c7790f0d3b06419870f1d811e36025859b0f19420601d80ca8f0314143c0507f8ea220f283ec02b06a641ee05a876d0fcd1eb611e804b03031d643d64133826606023a9c7f70ea51f863a887e0a033081c80c507980b23a3283bc03f0f7541d674a8148a0e700d479e801aa0e300d4837cf3d00e541b67d88546a0d700e41ae50698bc61e8a833c373083541160fd84a1027241147c15065806a0522831c19f0659418610d821d00223aea82fc373083d417662e8e3d08c211346ee8e27007e3acc1ae84af0865416e28e8556a0b304e40d85057904a20ba82ac2070a3e4062829c0df01fd3c9630d80df1e493f2e39d8fca9e0f205c416854a8cb31964347415381863c1a0a8c15302a209dc3aac7570ea90c7e0c2831ea0a3063c0c8801a863f0cdc18f504f832a0732826c1f305d6099a3c5c7730f15412e4128804a093217c320504783263d4a822cfa102f9410e2fb90418eda216a81fc6850e5140f61da903b8c42103a81cc6d3065a40de32c8728a06b18841295033840a3d42818c5b9205f1d443c9502d8ca220ea815c02b017140a636685130e05409e3a590258f220862811cfbb01fd187e19b861ea0431c8c133501f8a0a40763978548a0371c7c197431f8d8a0c7a80cc7450aad405e2ec8244a02b206c237501380d604027e6cfcd0c814046100806b0952403e2a58fa102f540363a88852a01700fc1ae50098e7614747e750078f361f9a081c06b0952040c802ce6b0a95400e782876e89931b1c1da84c8a00339a417c4fff81c610427fec6d909c53aa609c8176830306040d946798cf60564237461f8d8a06141a185050e5e07ec298882d105e1f3477f886d063e0c740d981b50dea1bcc75480850b8e194408a80af0be6214474087b7107608ec13b86790c3e20fa7ecc61b1fb13fee01d80cc91131e144444ff9831a13227fbc05704611e0e3c187c69f673ecc2a44ff58b160d6a7f9c58d04393fc60ca84e09fdf11346ea4fed8b4e0e1a7f5c1e9021d3fa636184c89fcf160c7d48fe59dae17da7f1c3bd0e0d3f86103851f0aad1c2e0cf86d909c119161b7841a8c7f1914385863e9fbf14542ab4fdd8c52192a7e5c5211f953f6e383826e844700dc1114fd981be103a7ebc77302013f5604b80d29fa706d478085489fa3186c1b384109f9f082c2ab4fcd9f7e152a7e5c2070aad3f2679e80789f8f3cf403b4fc5830e1b0c7e1c425098d3f062a48fbf906a219a7dec461193d3eee401876e9f73188412a4fb78d86131a7dac3d7193d3ece37a8fb190da20ba7c6cfab1ef339ac08047af8f5e1e3a7aac09901421e8a79ec05300aa07ca3c6c7590f193ce60ee88429e4b03fc320877510d13c0e313841e9ddb00cc0658ee7802a01ca772c6270c953b6e06f81009da700dc10d4ec78e5e14142a34ec190c619023e7c7cf10713ab6095865f051d3aa6379857f0de93a5e01d8e96912f00ec76048958a623aa2449c1fb1e0522460118eda911b31847bc48838e663cf2440c57f1da521ee7738ee490ef14cc7c64871868e3d52432c5391e7120de2e88f24905714cc7764827805a3ab23eec5871d8d094e1a382528a9314c42a442dd868a0b7212ac34704a909461a38250899314cc264440f8a6e103a3c4c7dd0f111f3e3ee87ce8f931f743e447b58fba1ed23bec7dd0ef91dd63ee877483bb20dc0ee4783906e1e0a3ffc8370ffd202e41b880a8fb720dc413477b906e1dea006c7db00191f663ed87d88f371f6c3cd476d8fb61db23b2c7db0ec91ef63ed87bc8eb320ac3ac476b90561daa431c86510c520264328808902b21dc40a47c190ee1f0240dc877103521b64418880904b220c41248139106204a3fdc8830ff520fe446883e8eb722343ad4823911a208a40bc88d102d200e44688028f9b22343e647c3911a1f0a42ec85d10d91f5642e87d48f9721743e547f790e21fda3e9c8710fa51da64388768907721ec41d474b90f61d2a407c87b101d1c4e4498712911f225c389488b911e1c4a421c8950e2521064488712907f222c3894565907e159241ec83d0ac920ee41d85648f1f210c2b2478d908215920eec78d03b91e2e3c581dc8f131e3c0ee47878f1207723adc78703b900363ad800c8eb31d6400647558eaa00323a9c75300191d3e3a7800c8e971d2c006478183f614c42a4882f11061e040c281b311021b14379882d111a1f34153831c9f5f15fc7634fad80860d8a18ec34306390c7e1a1831e898f14cc263446d8a6a11b2235c53508d511be29a846e882314dc20845478a62151a2a1c5310a85151629885448ab314e42ac4fab84023cd27a3c5d11e8d3c5e32f8f169f53160c7664eb3807e3aca73dc0411cf5136e29d84da883714fc20d44198a7e106220fc53f083d123629e848c891714f424544898a7a1222242c53d0909121e29e84868aab14e42aa44e38a76138a26fc53b09bd137629d84dc89c3)) (q (ReplayFast.packedGroup 6 0x28c28efc53d0a7647628eec71b0e4a1ad47b351db838e149a8ecc1210869287650e84611461289e01b8f569443289c6f08a209e43163479051d78a7614fc8eac5d7078d474e02c83828def1cbc37b51d18db2067c19751cf8ca61b1413c4fed80c63fb2441c53109fa199c4418f850d4d473639f86b88d771ce435d51cb8fc216da7f5c1df1fd547260288226a38f09e473790f6a38b15c412451c3a1aa0f3a8e0c71f09b52fe601c804317f22c3a8dfc73f0d6646ee391864aa363161c15b911f04312fe62268bf8a35f1764306519f84ae429a72bc5d7079538761238e1b8ada08c2679c5e307992fe601c8b6e86b340bc10a4357807e00e40228043003a0044007858b06b20d5c8d7844d16de003c008801d235e2fe42268bf097f3003c008801d235e113465e800f002200748d7844d17f238f23aac75504f12fe60078011003a46bc220844d17f2045c2ba8567042a1e443c9874d0ea233cc70e8599072e01348d2836d0e961a4423480870976386a70ec01d042a1e443f4800f1c2e4684703840b070933ce00e8575042a1e443a6856900220f2c20591ab0ad200441e583cd089a1104223800f0ace05b429d8e371c62381c6bf84d309a20e1c20a841308f211dc0f987290a9e46ea5fcc5690ace395c6678bf916fe467c6794d21810e0f7405a4cf3801e3ea43c8880f1ce2045c00e8011236233cc025874b010a021c6908e1d079a13048de824d044e15842ce842b1c1611a41c351bd8022091a8d8c00f0462093412b8f2f1a4146be62d8b0f0aea2e3c8d78c5d18be15a42ba8567236230028ddc6b1097d46c68d88c4ca37314940ca852ea36f149429791b5832a138a8d8c3cd079608543c8874d081646ac222843f0c9e46c462551b3897e1a0425b51b1842a14ec3cb885d070e105462c8c5709a611e40f9854f186612fc15b86eb0d2219ba8d7cc5d18020f742e28087042a1e443cc87950fd21dac42a83bb017217dc26084f103461b742968c58a35b0a9460f45eb8bd616da8d0c0870b8a46828d5c599072e01341b551a985be08ca8d3c6cf0dfd42762cd909ca34b16641cb85b8a3471e7c3a751a187ba0ee28cfc2b51b81467623486910975466e1f18352a3331c7438b86fea32f027c050832ea17b1a3485e519587020e2402c83b0a32700c410c4e79810e17141ee8e790771464610c833f0fa61e528c7c02900462bf28c2c119053a09e48c28218829700ec0a5918d8032034a8c5c79f0f2546262658f6ca30f161c328821704ee46163db8790a3070774421518187aa17142fb517f80fe092a4f8c00b04f127be2eb861091e727bc4f884ed11e51ef613c87bd0f1d45f63db87d08faf1fbc3eb517b807645e60908144a2ef39c41135175802600640675173802a033a8b8c013003203328b7c56b0ae21842894c3f5225122062e38880a2db0e3c1a9516b842645a676b85f2a2070c5488151678b1e3b8a8b2c5990b6d39fe73f83b8a24f1bbc89351638ae2092a8b0c2b1042d1ebe2e887af1e8d457e2b68610a2bb003c10f515b8f8a1e1a8acc8091039455e42791558f36084a8a9c1190e9545462b3856d0c19453e08f8290a29b055c85c914b9d4a05da8a4c5d71ded43b601890ed042d451e00780170291451681785b4a1db1e4c3a890eca28717ac41d5141810a02d289fc315134144f63a885b6a277178c050824aa0ff41fc2dc5139a05e16da89bc5c7107544d62e883b8a267004c1b15131801e0d8a897c57d20623b7a0eec53701c60772896c7eb0e9d44ae3c8874d108d1d663ac8798a253175c77451278b06086476b8ea0a24b0054066512380b201e2890c087223f1e643b580b886d316641b4511d88e2446e02c8386a233023c2e883baa22f021c05c51158f2e2174337511387f60d8a888c12b0cbe0a42887c5d70c11443601c835ea21700fc1b1510990aa17c2883d0f5016944161fd835ea207000c002823d1cde09e2128c61d04a21ed444751018dd6274a87fc245048615a4008821ea1fb410405c50fb810a02e287cc31521ef171c70450f58ed21e52879c1c51cb13e767ce82dca1e3162c1fb835aa1df0e5c2cc804d06d943b61c785991e9543ae2388f5ca1d304840a44f89874e3e22873c0570459439630e8640a197127486550e386861b1441f5007a00e0852870c56f070a437e218848ca06f197481b50dd8d8a1bd286dcc2b1afe0aec645503b81c640ea86cc0c704060732749c1f3216a3a4a86bc365075543560cf86d909bd434e07280e70035416e39d905aa1a30614867c6c50639219610688648bf3082c2fc50538402414a866c2010a950b7633d815905b9432e0ab867308d943263cd878ea18f09c41684fb19f621bda862ce69003609fc17b50c38c3619024fbc9f71b1e1a8472b49f78d3a1a8c6c849f393ee27cc50450c1939a12b44d549f5895227d25c9c1ad035e2e4a85fc5b112f942f60b1848ca01f07fc80750bb83fe05ea4fac499095627d285cc6730d4d267e0aa8157133d42de0c781c6a16b04a409281f28a03140428184e9120127b60aa815713d9411639a9044a167064c0f9505f81e6189c82f50b183260cba1e0c19507821382834c2470c5641a2857c63301ea107a845c159211542b61628f20a157010c0a450a9812a429e2ec82469ff31b1c7fc50a583263d6a7d9c1e91f360cba760c50d0bda) (ReplayFast.packedGroup 6 0x10fc22c8a8d14cd296e2cc859b23ba29a452d8a67087e29ba52dca5b151b477c51f4a599506378452c4a5ba3ba16642cd8a6902e2296a533c53d0a7e299c6f08aba94272df490b4a0f8a7a14fc5098de1141d298e1c585990ab6085c3cc87e514c6485c1d08ab894c7156c29d853f06a60f441ea8f0b14c5297654a853d0a7e378452e4a5b8a7a14fc5468de114b5288629e853f14412bbe16191e28ebf39c43af4aed8586047c566c03b0291291e29e853f148d2b0604a824695671d943f84a1d943a2892557c05700663b6254dc58b007e441253ec03f06c129ee2cc8ece94f30e841b04a778aee44da52fca3f149b079473d871b0699290e08c86550f79207e020821e8f8f1f1c521881f23ae0fb45268a5e94e30064008814494bf475c1f683d115be297c3b687e7155a2aa252fc53b0a7e175c1e7807f23ae0f449038adb153623ce0d780b8903f28fc5218a5515be2b943e388f314e22aa48f98a7707c600ac2bb8a5f0b8e02141f1802b103d29de53b8a7c8fc31f847a54a77a3be112453c4a7191e647cc53b8a7b14e2477c2218a7895571f841a94a7791e62b7c8ef8a7715662b7c47991df14ee2bd42218af094ef29dc22d844915dd29de2e385771556485c55783e50dd2193c7674a6b8b1e3c8a479d1df23e6029456f87210e3614e40f281eb0a7647bc8f386fd07a2088414982c5065e07345608a770b8e29ac54e8aef150e1bac18a88f294d715dc3278a9b0dd63b3c2228a6a958329f45788a9f1512195408c8ac09527010410d4a4394862a4c5724a6d8a7a14fc2cd859914d92af60258890952728fc54987c715da14ec29f83c90032004456f8abd07ca0f8c56d91ef15512af60148abd0f321dac87d81a3159a2a6a55ec5c7005215f405281e503d63ea41498af30bee1b748f48abc95e721643b590fb0346050a576ca930b8e00a456f857d07a22bb40d190fb0ece1db43b58e8110b61e6487b85f71f520cd454d4aed95262a6c1e8808500522b7c56691b115d52b362e3857d0a7214ec0d78acd0bee47b456d4acd90a2216c740879b21ee0ccc7d44a938f8e47cc53b4a438f8e475c1e8802915be15f452187e714be2a4a521c53b0f8e14fc2eb83cf003201fc00891d707a2481c0148adf0eda1e6c05c8ecd0526068c0a18a42952714ec3e3853f0bae0f3c00c807f0022475c1f6920715be28ec5578a930ed61e64766829302912a4e1e88029017206bc5494a5180fe2a845284a73823209e2528c087010a29ca40fc5390a762bb23e3d21d147e1f1c5728ac907ba17140438a5115be15dc566881f15d63ebc54d481f903e2952566c5390a761e643ca876b15992a2e01a8f690291293e1ce8f12903f28fc3e38ae523be2df45458a4f243a28fc3e38ae50b8a021c8ef8b7d15160f8c5288adf0aee14e429d881f15db1f9c3f1876d159b215405c85f71597068c8f64a8b95be1c8438d8725156639ec54586b50d3e1bfc8808a9295830c548e34aa38b36012c1134a51805600a45608a5116fa2a8a560c02900562b941ee8a550b8a2b7c2bb91df16fa485c5558ab30c9e3b3c3758a92957f15f410a4aad8af6297a536cac11bc229b2526c01d00563d5c52647c7a43a28fc3e38a8114a92a862ec8248950301047ab47c7a3be1f1a52fc353073a0e3c1cc8ab9142e474c56a47c780522b7c2be91f70f8e2acc803881e8f8f00a456f857d0f8e47dc52f881f0fce1e6c76682b7054a29fa52fc02915be15f43e391f70e361c945518aab242e2a0404381190caa0a9476687910f6e1d2c41d82790b7e17441898a711efa297c025805114222a8455691d30d65207e40f8a4f95961124566481f95be1c6c29c853d0e4a0f5c40f83530d660e2c25b4a478b3616645238de1149d1f1e3e38abf14a9207e1eb8aed06a6484440f4aed87ae0e641a947c7a4420bf48f291f715be45b457683650f8d2bb61868aad8a7a244c29c89171236125c7b3881f955a2bcc2248aec8f8f14f44898539122e09c438d8725121219ec0ac908b0f8e207c237848f092e1acc48d52218e3607941a6516d8a7a14ec48a891322da1094565516d8afa00a410a87990fca14ec48a853f12220ed4554916d1571487e1548906a3b714e40f281eb0a76476a90eca3f23be2b4456d844515d52ad629c853d096d298e29e853f0b3616645318de11569486e8ef8ad0a3a714f429f91d2a00b037c1009005020148662c68f22a42f14f429f859b0b32297c6f08aa0957b07340a14a698a7a14fc5348de11579485601a8ac380ae01e2537c53d0a7e29bc6f08ac2a427047c14752118a7214f41c584bc957f16348564a6b8a7a14fc2cd859914d6378455f520f8bb2182a906cfbf0c81290e52181af14713b362be8ecca4170c547a352098b12464a903c3f123ad4816028859d06d5444e01f858b222547e601f87bb23f1480e29c853d074e12da900cf850d55013e027874a8f0f206c3c351ff82ae07fc24c872f23fb3e8c2a351fb8ad209228fcc7210e3614e429d83f90dfe14928afc56722bd47de1fb91f58b163eb28f9c53b0a7e47c605085e3079d47be1f591e6a3db1b7429451eb802a032a8f4c5390a7614928f3c53b0a7e0f241e380110ad20d8a8f2c53d0a763c5a8f1c11f029140d60719034a3a70e948e951e183f61524516cfbf0c85212e42e884a943b28748ef8a2d0892))) (q (q (ReplayFast.packedGroup 6 0x6400b80f6a5a33e8c2a252cf9a2a0e7467f52cd82c60bea836c20d20b52bd609b8339203e1414418882f0ef23bfc0ba81d715e906de19c81b68def41b437b52cb82b211b27d8c505203e0ce47d852c9827204ec47152c78e321c8c962c30f0d693e3e7c78548a5870c3435a52c183fe07f445552bfa35a32f460082a719052ace02690ef156601b280acbed0d3e2fc243cc5b124ad1dee5808bed073a2f4a05dc77b10f202ea7e8d01508213706212846c903b19a46e0463d8e6218f23bec15d087107560aa83670cf611bc40e882110121df47e881d502f54af60aa900e8ec30554913474f80da1d843a752bb89c2136c0cc8436a57319cc23752b78e6a152a6e2c7350a852d366e28b4c993b0e741cb8c9ca56b2c7c64f839d19714ace2cc912ea5633a540b252af8cea0c0c35552ad86de18d2955c1852107420c0bb52a9824e07ca952c0eb25493a9e33a81551d4d4a9e752817aa54b024c04b91c724fe106a951c6ef0dd6363236fc6df107d4a860cf819708714a7e0119237072e013443e529d82c60be294dc4b10d7145de8bb8790a533005c03a5297804600a4583529596da38e41cb8e04a52712a486650078062401a884d1090f2947262ce91c8a52342d421c5007a00e48d287ac02921ea4502947c029016e43d687a8214a08b41144c941d3805a08520bec71f0e321bfa0bcc6ad10f21dec0be81d302f13c060eb81b2836f141480f8f01036d1e063978780a4c3498471c528d80be08ca945c3f906b94a2675682faa4031ccc9005287833e0cc2942c063046149c602f9270a507012c78a52818cea220a5acc201082242542a54b4d96ee2d645a64b5d96ba2dfc1c78b54a4ff018423c8386a4fb31146378c74a4f71cac33486a6a4f3091c93bc011002a01e279cc67502aa3ce293ac05700aa0bea939c73303fe12ac2a551eb801e47aa3f7c305120d1e9e3d382268f431e843f78edca4e30b9411952578e62495a937c021163549b61818908a4d726642f6898aa4d33e8c2a55267827605da76aced508dd499648483031235498e3b1806c9ca31a7c72852619afa1a7c71e525f8032032a546ca8d131d480625392010a95497648b8499122502ee33a86aa816f02ec00180b6a4b70b0c0e34f15804a01b478a8f129f0b3e142a5525987e63bda92bc6750c7b18f43558bc590ea21825e1cbc507aa2f0a5e5c3d71795495604a80cea4a719b433589d297f737e470f83d717f5494619a89a2a49f0cbc858819b01a51d7e3af806ca49b00cc067524b8406071a924c24d1545491e02c8384a48b194408a8278a397472c1a9524385820cb2920c8730d4d48fe00a8246a47b027412351a98ad6159c16f91a9002e0a428b5c58322d5461632a9184a29b12748a6410383fa040a75fc5811d7d48ae342922a9db3139c76c4a5982b22962479c08511e5461e152918691071cac44150ed8af643b2847c72f211d1e0619a878094131294504523b8212427a546c497151948e6014821494f300b453c51818b0246020eec34703b940f6071903c899306342644fc589e63f1291ac589246948de0118abea31f00c48c750df8d0a437a868c33721a13f7e1038fde878314641e0501f83f6407a91ac03106a548ce2cc859b19c9293e2bd8a4ea46300fc1f78fd4a45f02142e3823aa45b132c1e6522b8c26006c1bb848aa45301641d28e8ca32715ec8c950918d1a4242441c49f1105489e33a82daa44b145480c52238a92488684a8410a43b065426f5217840e154a908c7230e3e19847c3442d8da210b2903c061070510b60ca842d0a32137a870c01702ba43828f9c5db079d47be28c8438a3db167c1c251e98e4614f40b0848b23cb01740f94c6f88b611846374b57a3d22d5c8f283971bb52d5e5ab8b48a3d347a45ab8b44a3d347946e151ada35a0a8c15d8d4ea35b46b462f51e5873a0e447014b5796d60e3c5ab51dd8586072a8e9d037051d471e29f80eb03e546c62d38efa95e7125c579516d894213fc6344a098942124c50442bd84e60af289bcc59196e0aec71b51058c5615ca880c0df0c3610427cec20d0aa53df604f84d307993dbe04a82489ec31c6438f86fc9e971cdc3594f298406031c78e4f07840a0d3276cc49110ee415c2a24af583f606ca579c73321712b0e21a856b22652ae62c78f6e94df0e9c5374a8d8e6607fc78390ca950f045c08a8a86950742e440bc81710e529e6157821694df14f429d8f61086a15ac009836094db209c796883694d30eac25b4a65a356298e3f7879894c31bfc2944a5d8b1e011453c4a5b8a7e14f45328de1157129667ce846a948f44e410b4a21806e087a509c033021201da507ca0f0b32166c5378a1314be291c15b8a5c942716642cd8a6f14b6283c149859305760a9c5238a131442003c10d4a219e5246a45304a138a7a14fc52c4a0f8b32166c2c98a8d14d22bcc90b8ed914c22a0c5078a130f8e297c5108a472226008c55a8a6314d92a0e1d38a6780722b0a509c5990b3629bc2c98a8d14d22bcc90b8ed914c2296c2ad85610a7a14ec0108a13148e085c3c887b7150611345338af508693b6629e853f07420e02509ca1315e716642cd8af308c229ba57ac01704652a0e16a82df1506045413b4af38b32166c51f91df14ce11245374af18fc62aee42a85ee952b07140a34a8d8b32166c53785990b36) (ReplayFast.packedGroup 6 0x4ede169938905954ed68e887cea41348d43f3879b241133362c0857b199937d62be85830b1237d29d9c5a104614e9665d83d519611c9e393817c9e1f168478747278e4e4c7c98153098b3644ba93fc5d3261218d2393c72702f92c5e58b84610896360a58bcd6d089a35a2588d27f161a2c442248b16a4ff49fc230844b16e549fe5aa844d169546362258cc29f0b004c8c64783a74a4b8c293472784d21e0c2c583ab021604143038fa70ad21c7c38c90a91f0a1c04393927f0e3e1c6438086070ad6144c948932f1226231c48a842502723152393c71f0e321c042b58727208e030c05e81c5037a0b440f981231cd20a429d8c14505a14e9629384e3024204ac168537d8e3e1bfa9a3c4a9122d1e0e3c1817ca58f359c59b839d1af51e0e98f8782a3d3402425f47838e321c7c38086470ba6183408585670f061c642fc856b2226041493f863323d24b6a954c95b093e255a8f4c38123da4d1c9d284cf23d149fe32385d30c1a15ac7d390cb1eb20c24954937c8f074b1c08587190f06155c25f478384d2432c3c1524f927a259c43c89648f0709a432385d30c1a3e9c25f8fcb265e0b4413882d305fa13942ba9113014a1b74149871f268649fc1848313065e493c0bf801d27621e0a967d2cf16511e0e468893b0f06256a9d8d3af256a085c3cb87d506794ebe59e8db1073a365a9d6c04b10f94ea602593a8a757160c2bb8cc6a753160c43ec02310fa085a9d3c41301a94e968f69347002e10e29d1c64f0cdd4d9e32f9366a74300b4586539f8b06085a9cec5c7010a410c05a4a2d8e6a28b293fc0eb0416144c93f810ea7370c0c8a54fcd8e6a07fc7e653998e4e4e5e85a8434a72b4adc2d88a2ca72716c432153478e46167c9799348a5231c9c948527f8c5618bc77492a50836034c93f8013268d4e4638f87190e014e3e2be90f4a183128486050078b12401a9c6c48b13e54e2e6e28fbf9f7e18fa9c4c11f02894e1e39a8fcca70b031c2918feb21b145b609c916ca0b307dc82c47838ec207dc3c19058a553071482392a89c7f109471f53838e321c8c35a538187ee0eaa98acf8b262a3d6a9bfc1e103da043a9bec527265e4744954c7cf05a1222639387cf1d2a0b4237ac6c5030a1bd2198c71f032e4aa419846f591121bd23e7d2a905210c7e80f87cf063d4ab61eb8d729f0b167c9564af3a36a149224bc733092e3e14579431da44e075c18e4fd3840202bc2818fd2a54f014411450b982ae4a9c85c537b860a12ac7805379823a05129bbc36f09194dd61bb848ca6e700cc0665371856a317a9b7cd7b0d3a35fa9b6cd771c621a7c716536b90da1bc29b4d2a900354d9e0958438a66709f4999832ca6cb00cc03a53638e5e488a9b0c37d00c944960079124a6972d9c9a58d7694e71944539525b8326496c19652a98e4e048c954535f897e35da9aecd4f053a32f29adcc971a560a946da53598b160eaa9abc47107554d562cf8388a6a70f5c623535181d6106a9a7cb671bfe0e5c716534d96ce375c1ce8e2ca69705b462b53498b3e0e022aac20b0aa94d0e2b39342a68f06848e349f5989a31741ea8c3c93e727d44f953459bae38842218e2aa68715a431a450d8a1a13e44fe53418bb60f2a99fc093012207ca99ec03f01954cee007801101ed4ce602e8384a66f17741235335813a07ca0dbc1fb036d4cce0f382f6a663003c00a80d296070e74581532f8076034c00c8144a64f0c0c99352d1894213fc968532d8276119621284649e9b19a43998f4ca657080494046a9978a1aa2994c5dd04894bde0ab8673094a0c1497b53278e5607dc25281390cce452a992c4bf09154c8e01e807ca6430e9c1ff531f8e3e1c6437f83fd0e014c762818892a3fb3e8c0eb8f9182723e428cad1950751425639791fc86cf0d9c2a590951ffd4c6e8e88526930303744c053198ade15c431a5317931a0ed44c852ab82aa4aaa8a5c1550cea452a8bed17d067d418e142906282bf0bdc17a815f046148f6195923d06594c560cd82469e031cbc09b85051e014c463999310a627129425089cca62305547d150e38ce6438a987c13906a230f2986c4b50bf147f60ff84a1027613f48fe488383fe220a05dc0bb02ed4c2e2e9860aa613167c1d550cb8bba2b02780c1f70a8e20c441787791dfe3c040bb4f4d9e9a151a232c4a5219611944098818a60f209444553058e4e06ec0a090d303e54c0e2e9860ca603008c43e9236a20b18bc88252ff850a0cb2353c72b0cce1a9a7d0c4ff027215146d3cfa102e92f2e6d38bcb1b394bf628f8fcea5f71c9c74a8144a5f3129425189aea5ef04ec335914aa5eb00ec0a252f3891212140b08384a5e3197c2b952ef837a034a140c28105ed4bb615c8cc8990b0a9c6424fa3894207fc09c8fa31f054bae363818d098d32be6578391194d05e609d8178a5d316c448c41798cd605e2356c61309151aa635687090d514b9e0ca8438a5cb145c2704f4d906220bc43a886d0d4e1c347a6477d89161df424252e3886e138a4edc9fb0cd6276a501ca030cd6279a825ce2d1bae0e3c6ff44c98992412c81e4fd183fe0554968415981c605647e84889911206ca970c66d132d3f461b3867b1fa14b7e0ff9222a5bb35ec6b7838f1acd4b6e5ab890c9fe3146c7f8514ba2961a9a96cc137036d4b5e05788e4a5ab20c440a8464a5a7)) (q (ReplayFast.packedGroup 6 0x281c1b78a04a8771cec2fc5123806e448aa1ccf6d0e163dbaa1bc73f0c9550d639f94338d021acaa08c059282150c600b8144a85f0e9c03d542d80720e8c9ea542b806e01641d28078a853004403954279cf219b47d44a6394c60da2a12c0970076033aa11c097019d508615d9398a83f11c4219541d895e3c7aa0dc03522f10ede29b8533076d50667ea8144a82f01645095415812e006aa09c017086d258604880970f45257e29b8535129e257c1b78960a8230e8c03c43698a6e14d41b443b7810e0edaa07c03700f150361fd80d0a8171d3487754098e8a3b920c4c0430b160fb41b1408b9d02022c11e81890e95501e32a8276a80b1a8c1cf85bca80717141dd5401803e01b29ffc791246d4ff63f8879b246d4f0630d84ff23c13d563138f55214d4ca6375857f0be13cb607193c099e74ca489d87a2995f144c4324c9d8d061ca25b0c0a119e52c760318b1c965b1a0435a4b1b963632746574b2380d6227a58ec5a7070920de5918b61160a2cb42c38029106e3cb410c4b1b96462c6c1c78b1ca7f740dc14549dba5c2276a638cc71188e0f4c62952e18cce4b8232bc65b0cae1ca2342c6850e52196c24653f9888a3282660c44919814fde36184f10de14fd609f814101e104b6196812d0db21b4c2194fb981c63ee2548ca9103e51dde09c849302ee1ddc23653f38cfe19f42b94d898bb23dba6c0c743061e3c1a6b5cd811b1211246b553f18ce6127435552b982ae127495c53ef8e3a12cc7a552c58e7a4b12866c73521991a961b790ae8c871cc48668831106621d443186a50e22190a9f6c2fd1e75122e340848aa7d7050406481cea7d3175c1e753e78b461ca29f2cf430e514f8e2b483cea7c3101420093df8b160d829eec58f06c1391e221845b1c8d20762d8881ca7b716c449b46a98b621aa49c95021a0420bea3d8c61d0c821ec412a53938e624e4a9e0c62120764f0412a53b9a772316a63acc751bed4f662b3856d0c154f5e03b805300b2107a9eac05900ed4f4e021835ca7a3177c1e353cf8baa182a9e6c71f0e2a192a9cac73127294a260b190911d564a1494453c9a06a40ec9e0c80b0f651d663ac8210a3c31cd48f053bd83b2103a8dcd1b9249614ba9dccc3d071e312a27cc96f12ee13e446d53b589fe4f029d8cd67073235ea666c589199945ee0e2917a85031a1c140476186061d82831c6d920c53ffe3108ffea1c31a14870539980463b7a9b4c58324714c363a0930c9fe31b347f8529d8d1a4a72942c5a72509437e0ae90de87831b541e04251868e09420a8c15502a128b651692b6a60b16fc12452919afa2ee41f18d669b4f07fc6d347278e4e4efa92dc3e117713f56009801700f11c9e0be86470e4d2e8e1f98fd49113176c1e347278e4e05f23e7c7cf1b860e4c6ed47cf87320e347014783813a0c8409381a08e4f1c9c3c187cf20120f443918ba31e9603e493b8269214e042451390c127851f3e3c18ba30ba61c9c38f87190e464c0c2b5858d04d20824184934324ee042408390a71112303492d83cd25221f3c97d848905a2050430948898e3217e43938c9527691e0e5d18727071601c413482091eae041c9e49391277a0ea41b7878307a2145c2918c9527320a4c9dc920911191e0e3938ba30e3217e4037807104d208241848109020e4f249c893bd0752104c1b78f570e3e4c0c2b5878324b61f3c44482d102ca4c123c1d3030ad63d5c2e9871f27624c549b4819b0f054ec63e7888927614f262e9871f0e3218d42cf83a9277a1c029e1ccb517d234449c78e2ca61f0dbc84852d1911a318422b843d18cd493e7a7840097471c9c5d192d120121c7c38c87010a42082c6db848f0bce0bf430a830f0612041c64a890d27924c3c92752fb8c5e446c9a852d19746465e18784be9b6f00e43dd4c95806a4bea603c0572765300e1e98be297471c9c083826906120824968848f0bce1c7c38c86150e0213945d18521122e371448c40b1842e1e643b580b097471c7c38c87010e4e01c47ab83a500de174c5d1841b07e218342b58c0325f60b42601c71f26d2465c3e74ba38e3e1c64380872700e23d5c1d3848f0bce0a4c30a934326324c0c97d83d12012145c948838b192a4f0c6db920918062e8c0d48c069b6f36dc9e5c1a9187936de5ef8b8b17ab11345ea4c9598724f2c6db844d186131d6723844b18e92e7664a8b9ca31b300c8c68c06980711242308c02a79711242308c34a5a3042439352a99c4a37f41cb8b648e4f1c9c323817ca41b082c78e494b830e06144a54dc58e6a48346e2527f8b4208ba7e0c7351f82190243ec57d072e013443e51e982aa27ce0fd813925a11c9e393817c92b30fac9a04727a3d21c642fc872323d23d2c10491e924fe179c39386150e464dfc0878f1d01ce47b424589f3269e255c4ac92a91f9947a68f493bea793233446f887911b94f1e9c184bea78b4d0c98151e9861e0824393826924fe174c78e934323d21832705c39d0722382a89ac08f2269325664983d719294ed638f87190e020b449da852696e7116c2218b72a787236c7e688dca783139c46c53bf84123d623afc04b0ebd4ef61fb93bb8b164c0a93fc7270ba61c7c38c826904123c74380934324fe0fdc30653b998c233244468c61199f10f46614c2d8b0a333a393c72702f930a66148c2f089230b2393c6470e4d) (q (ReplayFast.packedGroup 6 0x33166628c049a7b1c1c69e5217838a485aa5fc1950db552f66a2812b1d5544f61ea8d729beb0574a5445e58132026c2f24ca99bea33346544e518f26157c89e4e4f9ca2393aa5dc743185152e6340868d062152de39e91a69ad335a421f8d6ca96b31242288c42a967091c12194b18bc20cb2a57c751285152b60508402a957168c3408388a9531a04244514987ea4522a53c02f06a5528e1ba815d294552963288278a94712242188572a94300aca3bc57b0b36472a4f8c31513e208f29ffd30d00e548d6313935486af0d741ab835a9da3359c76e8ed124694ff63a084b10bf14b5e339849d02ae186c06f840f22b211b2887c6510536443a966c90d1aab01ac44e4d458d1a4b323f0c39d0fc2293a6a1c4cb26cd3506026874d0e9610a48774d3da8ee3782220c3e3088234c2459d2d7116534e62ef84d10799321e05085e3048d320632b84388bd713449e84441888217ac60f83d127a517ae640844107ba0f941e8838b1a92307c69f8fad0aea15ac2c78d4f1a96462464185991a8a10fc3278d47074e2cc491b93ff0f2620ec3a885ea99030f441f283dd088232046a48c1f1a7e34ec7d683a10ad6353c6a3843f23123512640d3d3183d11061ee83e507a21104009801906c615a4643842329491106a5194a107ba0f942208c81190f353c2268d4499030f4455c8437190e11c46408d49293e350a643cd41293e3552640c43708d23204a4f8d3d190d320669c8c808883528c1ee83e5088235146a4949f1a7d34e69fe8d389a7b34f49fed3fd21dd528ea5083d115720f741f285710ad60d8c1ad801129461104a52cd491a7e48b46a254a387ba0f446a58c831a7e351c91b83cb07421e442058d3b0e9a46aaa50c3d1166249446a384591a9d527e2658438a2b705548ad87608f4b17dc3d28f46836b061419b81b499e7090c0778cf2a93b0fe47d6549ba1f20a7474087911f5140fe29e903ea93340dc14852a584ba08c220ec20b012e107438c862f254a17e2a4bc2030395386e12b8e1b1d313316662845f08a63322662cccb08b23312a4ac1e70659204e2a38467102620baa49c4b51e3d52461f88706a91f2df41d552ff8da64bfaa46c4e510c9522e3678f36a9131d0ca43c2090699519e12182450032521aa29c74328a548fe117822d0ada48faa12c7431e0d21a63e48868857b0cd415e4ff18e86519a777c1951fe2146c77781cb039a0fd4a1253358a461c1297ec24301324cd297dc309253930a618686830d712c5e254854a93bb133421946d5962e30a20eac1d51e3e1d2497e89dd1f96081c29c826d02121b544ecc07100de468a36ac1092496183c92884bb0daa2076775890e8dab3c246ca862b0bbe1b54a2741d5903a3c7c3a492fd24a227742478fcb09624c346c08fd529120bf41368109020e3b4c9258193051207547848d950ada18ac88d944e83ab183c77581d525f61e8a0eac067257e27540ea89d8a9131d24783481d8e92207478354878ada15c4147815ea907199c49c53e5a9062fc24b3c92d060a259a501d2e1140549d69b390bca4a30e9c835481d9e3e0c349288fcb06121d2497e826913ba081c29c826d02122072928c06f00b212eca4390bd26ce49d240ed24b0326079c85b881d24a2521c03891a2a4a30bec78793e51fed20760c881930c1e0a3c2b8856b003636547c480711dd620744df9251131520764dd89a9137e26f440e898a93bb081c29c89dd1e76041c184927aa90f1a0c34684baa80f0464a0354858afa084a7dacfb51961520e6ef83e31c793f266ed83e31c712eae3918c0705f12ea65d48449175527962eb83cc93bb3c7c7e4806f095e081c3a48557037614e408392b083ab27744ef81d513c93f2629c8207006a1d242ab81bb1f914ac695881f2a55b2ee49568d66a90310049f48408a8ff4d9c1654f1b8b023c6a616c57b185951f64b385b112c951ee1f18cba816300a405854799c5e383c1ee8be8a8ef3aac7335475a1224a1494e54738d060bda8d1d051038d0d7e022858f06bd089e8d18226a8e3009c0d480b8a8df160c8b49368a853166c2db53dd869e21ea93dce9520c905663108158a2ef171c2fb510f8b360b5c2dc88451ce21edc114800904ed41ee82090fa9aa7289c0874c27810a1d2a610c04527b921fe00a942890e741ec78946f78e5e1bda3dfc7bf184e112461047bf88c2112c6a947a78b16443a11dc7bf0aba156c3d3823a8f7f085418087910abe3a0411d431d8afa48dc81791a4860345dc10a42bd860209cc33a86c50e5619a418e87bf10e621fc15e927b08a61bca3e1c7470c950c763e187cd063951b60ca82070a2a072a40cc825103151ae3188728833306740cc541580665052a2bc4bf09720dbca2b54699d6e4d9c75545538416154aa2bd457083d519e1868f06a8cb0c2479d5461833e3ff46719460a8c7067ca30c6d90659517e0f081c6a8bb18bc1bd841ea8b706ec0a241998332006aa2cc2031e39515e0f6848c9ffb067c7fe54558f364e7aa29c30f06991b5623b87288da31b4436a8572a8a3189c3d1544f81d6107aa26c04306c1512e3918413091951261c584bea88f11c4265922d0ae210caa22c2572509510e01e80caa883048428b84348aa31d042a8543f8fd60da23f9c02b076e1fcc1a9543d8c8e1ca288ec3a52239281e16291e2940b14dc29985350a62) (ReplayFast.packedGroup 6 0x286450f8a57153e0ad45128a89148a047c149890115b643cc3e38a30943f287c5128a7f1432292c15d8a39023e0a4c4808adb0f8e43cc5114a1f94322894149890115b60adc15c8a491466047c3e390f3143d28665128a190a7614f45268a371e2e297c15c844d153928de5128a7f057228da51dc019049128961498a25053e0a744808adb14be28fc3e38a95143d289651282a7153d28961498a3912022b6c3e38a951445286652682930a7a14ec5448f1704423dea508c5390a7a2822506cf97046507c60f8802f004a28320f8ca3b004228420f7c1f103de07940f58a18828700d40a144eb9322264c275899894332a4450c816d1481240638d872109ca1c0451285390a76541448084e709e2240a480c53b0a72541448084fd11fd45ce016912e950f14f429d8111086a2a1a572c01100320522512c53b144a2b944e4c4fd09ce2722785c8330ee62012572cae50a7214f429d89c3084a271a572c4e503ca07ac90d81ca944b28940f584e503ca0734390871b0e060fec0e591df1552110c5684a258a7228944dc853b144a139c4db49ff93fe27f42788a0093ff13f427389fe9593055c93448f989da23f427588f889db13b428289fe945f13fc27388f8945715c42b5860c944b289456483d3155228bc5128ac907b6444c5154a25a3ae289252dc04b009a296a558c00f22e528be5128ae507b22b22512c53b0a7e3c2c8f38a2f15620f945124a2f87be0f845175011893e3e0a443c4390d921c02442c66d0a161bca289c5131f9d1f6e397901088db221c3ed8885103611b2965c67b25954cce18494e326660bdc38a94f8a8e71d0ca7c9472a87b1924a1e55418bfa54fe3018572aa7b17fc30393f2aa7700cc83755398e8e195a743ce8721dd54de8e88290aa6b07447fe4e77a2ee39dc88c45bb82aa055c2dd55338e923f828f2c06123c943560cf86d921aa338c19655319f9612e2a97c73d181954b6079801aaa57030c9255529a50a1c1c58e4f8d84023e329f3c6cd0dfd496686a92591ff91e8605f810e8b7b010c87445bb8f4216722adc5bd0ab616ea8bfc59f27cd3fa67388e8b0e9609348bf4e759cea472217ac2f529e91b0e27a861b0bda1cb43618fe9110e1bc2933c4a124cd549e1f891d4aa4b0f741f18cdcaa470ef4a8b55218cda13f4379551f822a19443de4d379a6e100aa8ec4df2901546e25c83ae9f4312847d04179894a05e2a8cc0eb29a52c5e0ff8b168fe70f5c3f951618afa458282bc03120ad277632d89dca5cb1b3497251fd80521f72616c58918591e9e1f687a69e730d1479c46f5866e1bd27c7c1fb1f1d3e860fb8fa095eb07ec57a4179860a05e224ac73323f90d9e24a83669e030ce478052d983ee4b627d8c72f1f612ace1cb8ab29a6f102428c83ce888334dc2208bb2aa2f03ac3d15515895649cc18190c7106140a639d90289e6b07ec79a55138bd220ea827c205209d2dfe4058ffe90ef144443248379906322c14c8c00903320dc5bf42f5903221da179c2f505e61c5ca7c462d8c5a099a2a5c1ff0942152a7a6c4ab1e9954461848f06a9c71c7438b94e30659543e67082d0aa1b3fac0619050a18f05543bc87c502ee1d8409790c6aa1711c47f65509865a0ca49f8c5e11581205e9f8881725713fee0e280971ff52bc62af8af09f8b166c2be85b89c831c8c38c86b298c319fc2d4488d98c222347e28e4080ef00e403b55079c5219546a7550589e6142c27f8a0a9b372f1c6d781ab18652d0627184dd0d9a14ba1c8c39116720e5c6cd439187220e3c5a055039fd6071aa79d4f318a9540639a9268a9ff1cfc35954f58cf653d2a7ec68329f71cdc35a54f983c20d327dbc68305f1374e397854698c7318c62184491c8911b6212846d03ae3eda441c67511052fee38e870097cb2fec5f28dd307ba2f7a441c3031105360e29b8d82a9ef2f4ca78d4f117cd53d621292ca9d0f3a1c8d251dd840a064c8ee54f3987a112462f54f188922fc2934c1ff24d1478630e91e0a9df14f40f9847b0e514ef61008f7886cf18841b3536b8e8e3c1a7f4c80b0fb60ed49de8fe89f2b0cdc7ca518383be0cba6c1c621230535a69b5882e887b35a422a843d1b0539be32a8e6e9b530f5c6d454ed83d61ca2737c11904f30c5413c8e6f1e8d53ae0c98328809f022402750278052021c81350c98b061714864821898db0adc15a8c6ca9d33c7c29454958046160c8b48214a5a317141ea85f2a54f09f417a82f30e3a525282bc589042940f62c085f31d7a3c4a2cec59d254d3906636844b1c813f1624792d0900b080407f47fba07a0ed440287fb07d1124628281fb0e5e12447e290570a8d539e1738232a9cb08047e054e383be0d327cec4b51f3953861028f58a9bf0f5470853958c364e1a253c4a72729437619b90dca9bb079c0f081caa0a7189c20c5003a0a6400c81a442181ea10828eec32f06521c548ee8f06a9b7196c219514b8cce12948a55435896650d2a6cc2050395535e28588faa76b35fc65e82a91b6913e69da84f8a9ab1bec37c8728a9a70fc43d154d19bae38c42308c56a99f317ca66c44b1c51532e2d18681223553262e985d50e5142ee2558155060642eaa63c4fd12d1531640d92b8a6f70ce49bd46f78cda128437b4c2398da30141528c228def13f437b54c39c62315c7078cb514da3442a60c7370d71))))) (q (q (q (ReplayFast.packedGroup 6 0x5696121954f14ad568e4ab849912a54abe54f92af03e534b61ee8d2cab430e041c1915d8ace4572acfc1630d1a0c9e19381f2ab3b39a45194327864e53b2acdc06520a1566639c86feab2f28e416855958cba0b2a961c5fb0c023bec63e51d7a586475c1588c5eab27175c3d155918d0e0bdaac7c04327bd3fbe6ef8fef18793dde7bb8938ab1b1a1c17d54a388fa1ca2915c09d0491437e91594a321bd1aae39886aa98e7114c639558b82da31728b6c95722da2342ac4cd670d3e377aac3d3f30d6556166158d7f08c2359aac1ca7f0c15054e05e8152a50f1b64943558194fe1b6aabfc87f214d55f623d83a8aaf72914069557985c20a32aa7c0152a9d55de54f8388aaeb195c21b5573877e1e8a7a6c1ff1e992b563a18ad4aae32a7c1c3556f84060722ab6d2bb086531f6343872897fb324463e82a717f955ae5088232aad31ca450886870465559e1738728aacb117461f503f987e11847224c858baa1b4c2b94c23a07e1a242b942a398460a8c6428cc8aac712fc59684b6aac30dd42d446f783fe1bda8d9d1b314de2232aafc03d24a910c621884b8aabb1a7c74347bd8b321ef29a9ce3d0d3e38e2727c9f71c9d314e26591f097e7112c2308bf2973328c421b4b9197162e642248b90972f4d4c6294b8d97162e5c1ea8b8caab742bc8f84df388c2117c6f5445388ae11642298df2aab31a7c703839716dd1a1e34586870ae5555e36884e183321382aaac4771bc1554e2ef87288d4f12943534da79b4e2c5aaa8c5691edd553e00c8164aa9b0a945da554b90ca12e2aa4ca391cc5551e23d8164aa8b1abc3588728aa872b042b48ee2aa771c9c9855015873a2caa77ccef90c21364e59e90151b612cee9f986b487230e4459d8d92a02b0e5c6d04bf7a02a2ee2581cbf716062f5aa9cc13f21a5443e34f8579221d549e380871d0b523beaa82ca7f14c21842a7cc3ab08f20ec2a73c68f14c1538e74f8eeaa9ab4cfc38e94faa9930254a8482428197024c06554998d1e29faa35c6830d6950f62c6920ea7f71694a7352b1a562182a9ebca3905da4e5e53f8572a5df024c977533f8e6e1bfa999c1e903c6072a995c71d0e2a1ad297ec1c3037a07ca979c40b1d3d4b0e8eb8c009b4705940f94b3b9b460e7459d502fa2c240bc2ad5073a0e636d2958d3f3141d4abe23c8382a39715ec8e55289948a033a93dc11f0035486e085810503e53d267a49140a4071b4482651f98c2612328f3c09f03e547960cc84de8877005c21d51df8da2136a8edc12302c9475e15782b31979447e88f8210a3a71bbc3768e3ca2ff1d1425e50f38c26121a85dc68125e542d62df883ca16732d471882a51a8d41d68a08c270ecd41ce15d8c329b7f0aec6df507194720a32837c4d9209b177c1e744d789ae53b23d2c5c70f49412e7108d471a2236b47378e0ea0731b4427041f1810e07c26abd0d3003610ec05f83c383320f0c05142a398460aec1518d56852f40dc1578297183d40de61582a31a493f1e1e184dc8337066c0cb801a9ef7027c1e647cf8f9e412a7bbc9352656249a7b3d0d3021d3d7e8e893669e7b11345b74f2ba89e4f5a78bc27d26653b9e7bb85d908053aa61d0950a9d4b03c41334ea384ae321a02fc05f00b607ca74bc1e91e123654315841e9d2b01540378e9380a6225a64ec10d03e5319e19081f298c74a746714c49837207ca61fcc631892319c22d8c3e9893110c2228c4899031b3c3804aeb894a3aa256fc4ab0e664abc75290ba95b702740f94ad58d064b0a568c205181d26b64d689a90bda26c255ac3cb0792177c26f46b98d0212cc35c4aad8d1a058c94494bd0036434c0cd81f29553160c10941e583ca54e254fc1e523c92a760f2906e952b0794a9d4a9183ca45fa544c1e528792a1e0f293fa94ff0794a644a6f83ca3202530c1e529a9297e0f292b094b7079483a4a5783ca4bf252ac1e5293129460f2946a949b079493d4a4b83ca4e5a342c1e50d0929260f291d2948b079499f465783ca195a520c1e51f8d28fe0f28c9c8d77079435d4a3983ca40da51bc1e51d2528ce0f290b29463079485a4a2583ca41ca50fc1e520e128760f2904c9437079481c4a1783ca3cf2132c1e504c9225e0f28896942307947af4a0f83ca3caa480c1e51d4523e60f28e948f8f079474b472983ca1ca20f9c1e503e51c9638390688e4307948f283848a03140447c471b8e8212c4a1941e583ca1c8438d8ad08e432bac22481e48e37477c5758461147d079655481e515d62b54390871b15a10796554920303c91c8621f8aea8e3707948ef8a6f147e116456a453fa20e3b32058c1a9016114f601981091dce033a0f8cfa90052441a0f2c1e514aa285c01181f10f8e2b7c5078f67156a0e2c348912e83e307c456a453b8f2614e63a8916483e3284438d87250d6507be011912e83cb079429c853d03e2293425c8a0903dd07c60f2871b0e4a1ad20f2ca4d03ca287c0f8890115b647e455441f194be07c41a78a4d0a7a14ec771856b086611847bd41f183ca1c820f5c64f14ed07965268a5f1f4e240456d8a23155228740f881e503d6071c2c6853f0a76549c56f853923b614a41e88aad043a1f7c1608f5b150e29443a58a5b08c2286a511c0450f751c860f28a4d0e41287e0f2872183d6071c4808adb0e421c6c29c853b14c128661f190068f8f) (ReplayFast.packedGroup 6 0x4414a8b56759cce4a342455673ace624aa243ceab1cce121424385a525194e1e30e9386ace70bfc49d567185fe2422b37c0e91f3159b6093832eacd7048c1475669a9125094068525ba4b6359ab33d5ab142d360e0fb8d829883310422956659e9e1c1ab31c4090806134482656158ae25852b30cce10e014dc615b9370a0e741cc64b55658c963b949a04c038b36291a1edd56518060f6a536d20914d9597e6ec9209196d59767b5965b806a07040dd8a9cacb345cc62e56578966122ab2accb107ba32eab29d18d193d39be6598449197935267118d131c2239bc6a455c9a4ba36b2651cca32b92006ab28d2350c95328e47c812305a132866558ca3087e3282b27d581038d5936b268bd9035a2e2ab26c1af0352310a9aac63326a9592e5b0870694db377c6e68cff14da30f2601c3e11805517e0f3945e8c5b3c44316462b8836513c3158f7cac9306642714d3d9a7a4a12b23c9970606249ab22d275097137a6091801a9bc711fc23a83a8987f1a2477d4b979bc630fc22f8de8971b2e345cb83dd07c630ea818c57d20620852b21c5db078d57c69168571293d135e26b96008e171c2c7564123824e048c0f953db932e4f6c495547da8fa253aa9dc5db0799250e17f8942a4fb1fbc48d4c6fa4fa31bca9d55538e7a57c22edc5db2aa55906603944e8bbf176c2ef9544ac7f132c21a52f783ee4bdab1ece1707ae2fc2b1dc73103fa4bda1edcbd307b63732b17c2a1056e320a1accfc50afa0d62528cddb2c5e384a132ca5124e20992b1cca3f2ad558de21a888cac6b1a0c53f5621ac42321ab0fc0312c3d5496a928ba498df49f4637845d1ca5386670c83d71bd958ce39b8b3aac6336bc5f581a918b158be1eb8beca96b0f44297870b296958b6a318b6097eb2fd40d48c68ac5758146ec5629984612e2b13c72714c1589669c8728a2c70c848b182909dcf15b42b485711dcd588e25c8eb71a8642f2b10d0af1d3d2c1e2f08b07049123de27f84fd11ed2e0e0158b82ac3f00a40168b8aac3b1c7438a86b2a3e347c489d561b96c2518c89d561998ae2fa40d48daca3e3518c8f84c538806314c20456178e6e561a7e6c61d1f9958562b5860aa64f247448d8909264e231ab09cdd7241232d2b08d105083d0cee3cb87d50675581e38f841eaa7737dc22f8df09ed3004c7b44cc5998a48242295521932612644c74e95856e4822564c0151d2902c615a80b0910b126456444f186722212236c4f108d94a2e3979520a4cf07fc933514b8e56452a81ec3e320791dde0fb87769d0b168c7424df388b237ca281c26d2a7513b628184ec8f4303943d046d38da6581a7e3c03f25153b1e0fd8ec6833b06747e34c818e7a3202289c73b0a2540463999010a8e70c34a394ffb87e63feab07c4cb07d615a41e680190ad610e2842c535210921ce01288729b070d1c6c1514b8606452a81ec5c72079456e1a2915a825b065c096477782ae1ddab01c707250945ce2cd9172a46748cc2db54e38a0e240aa5ad6032ac9475e07b81f2a27b0f44a714f0d9e1a38ba639d13d1af931062278c7288a7310422994b4988337ac6f7845f188131ce22a8c72a1b7475c86d55abab56100a17bce6905ed55967088beb07ae37626f4c4472aca37a2b06c56d2c17005411856099afa359c1ef8d78a71b123c9c65607850a0caab02cc5908c238dab01c50112dd40fe39f86b49c8b0a0c1944b638e0a4f9c2934b0786460b420f8c3dd03e12bfe5b18aff07aa2c1a5b1c3e307ae2d8a6f1ce45207e378c61f55ff89f657fab00ca3114dd57fe27e84ff11f915263978d690a9157f65b48dd9073a38caafdcb6902da3162611cc230e5157e67ef8914940f0104503515d845e457411655f7813e0f22afac05f04612a364c98a8d132d56060ca9580ab4705840a94ed59daa568a251c4a1094626aaaf9d285075557c636687289dab3b5424d89c2abdf267c0bb55edab865352575c1f715d557ae09f8141003557a63758b6eab0353b40c99580abcf080c063810eabcb43640638fea9dab12a4ad1470982ae07fc7d181390e123b526ccc461089a3662af1c03f07f24bba29fc0290a7d578634385a899af36146468bbd19ae15f4766859b2271506601a9418abbf442410c55dd942208baaedcd45250a42f2ab8ca912ae1576632890c8abaf192c77291f293df0fb44f749c789e2271aaeac397163d574e0e681cf006a4142aabc37506ee555aae8c19909b9573e1919016ab9b415425c55cb83ce028c73455c9813e368aae3d05114bd5436a8681caab8b02f406195beab8718042fd864916755706197819720e20caaadfce69003607cc09382faaadf0b446078290a12b257449d892b12ae055484a4aab818e3facab745b38af62aac2d955bda28a3b7aaddcfeb1e3a55daadcc8f90289368e50b8da293fb28bc4fe84f311f528be27d8a2eab6f13fc27d88d292df25bc27b88da9eab3d54853801507115586a7c84b884f7046413d4b83805e2e0aa08c03928211a2634495609f6b3ed45d0525ba4b635e2886c58b221956d62949480a6fb1ce49be864aa2ff45fc77255b3a46a25828ddc71723753aee00780151d76087a8dec5670ada46f410f4ef787de3bdaad8c03128ed56be6cb8c3308c236d2ad6c8f925e956ae1e784d3081156a64138c5cab4f42445044d2d8bc21ca25e1cd2d1785)) (q (ReplayFast.packedGroup 6 0x33046524b739ca637c42248e4296ab2dcc5a5844516a927a64f489e109ce278ab65c71722954a867558a0893fb47449b3832b0652196c950496f92de27f2b64ce231c6e11246ec56c783fe4e52b62c19509b95b0e3678a86ad1711146ea5671858659a67af8b9693d313ec27789e89987330c9b3562f839e3d449094cc3a3a23ab2592c45b0886330a58ccb2505422c62466c8cd11ae236417a88cea98f1f541a0548380562e829aed62f26b9452e38e872318453dee2eb8f7aa0e742bc73396aa88435aac73384209ebf3d7c8884ebd92ea22ac49f897703fa452a6e5cdcb20e5382e7209071257d372e9b88cbd0572300263ace670751135e0b1868d09ae42f2632c1bf2511311675e85f296bb31d47c98c650892311251dcb5d1c16372c1cb8df6864717841918a3b14a947ee009801923f6087a368c6d109c52fce9299483132d268e4ce89b513460bd44db4bd5a98e258a5c8cb9117e62f545ef562983d255c29fbcd67089235d2236c46d27ed572e0f48328a9af22e405788e8885b57fca6b8a0087830f04216857295b73bec37f409981322b6a76bc5f51dae2aa255dcabb0f29497e009925eab3317147f35081948a4202a35c11f1491125679d8494916722cc4d4529b8d024a6a951c0132ae92c1623b96a096072c0c9518b0507322bf2951c39b073e2f6a92dc0972ac9460e713844b18b9125624a873f28d6496c8c19671120d496e24a925b2b861254acc925ba54612541e8873f1e0e59a4297925a8fb705543ed5599a6565662951c90f092a1cfc35a93830cfa19fcaa094370929460e8c184950e7e51aa6c5d2a31b221bb46c54d698e5e35a46e954b586465a2a76dd4630a49260676d89810201460e24a95ed27061cfc1358d81069a077cae58b2d0d6a4cac33e867f2a8259a48c1914f065e3d5464383ab16ae52d44a75183a6563d5c2c68a8100262cec8c182ccab9712544d0d383286d2396472833713414d860b09360a69311c49a455959b2e36941ea8db2a94356548a753d18b8e45a29b0c0f326c139d673a92049a5b34b47b751bda37a0e123c3c09b0799125624a84bf0f0d3af675e8352a27b07b4ae54495892a0ec425c929d24c9428e04d81f2892b428c24a913d07a24ab492d85d707621924323915b0c021be4b14515ba6d614ba89ed0a3071618dc89e50a3892a0294324864704da0d3478381e301a218141fa87a3122e227448888c72146247289ecd7b1ace3354a508bb8a07b42c48e893d095e711cc5794d6ba3b6319a24ad1bb092a0e2c1358747069a3b940f082f91ad540162388b969ad735ac1368637227a246c48b889d24ca244439990051afa359c5dc903d19ed44f6643913d0806243a801c71d0b5112563a3849495e3246c48b891d1106242224acb5909724a7493284948c3f0d4c57891ca892b4a746b580a504da09ac1a68f0703ea077c06893cd0c963b9454790cb065e187c482891b122e227448888c71216242479b851701ba400c24a894b062a456a30fc26d0c6e246c48b891d118e4dec30f56c1a406308a80acd672412322a6b5c48f16b1347668e90151a0510f621e8d6aa2d3160c8b48218ad7f0d8c0098a6ead7b195c219514f8596453c16949439286591ab5dc06320015ae60078386ad6f12944cb5109a2120852639cc731acd5ad607b88f8ad67246448e85ed121d5ac61ee8d72ad1b2cdc0b78c2a96b33c7c5ac47b38f6640d2b45c5e10db55a2650895f4ad0312045cc5677838a0342903cb1d240d5036091828ca1c70ff40684fdd8e8a3f725a2c39f16893de63a38ee49d8f171ca374cd786ee01925acc6b72d121e1cb4689171232246c298873516b224342d88b171b0a2ddc416926d259a3c5c9df82691216247448294750c3a438c4894b59922e1e1c48c87350a625a34b45926d1e2e242c1a18b59277e09a448e890528ea1b1430e89130ce6210440d92b906ca0eba5acc7872d12245c48c889d219a20c440d882d10060ebc1b292b92202244c1b789108f0f1adc3c3461f922e2274463891d1216187c763478784da09ac3c392cd122e2274960891b120a49cc06e8f788f0f5a041c587472d1a3c1c135967704da18dc1498917113a4b0448d8905118e14c4399834701ba0ec41d78b5906ca4a14a068cd724da3c5ca3a890b122606140ab878725712d66136889d0c960ebc772861506ca2d644885677a62659dc8e653c1922e4f0448c44d789ae07cab57c68705f1481e94e8381240e168c17c48ada35e4c0c13348a5915a22ac45296ada5824e528c5d18b15455aae31996a981ea099ab53d29d03da3c4434582f8ac1b095c91f8f17048a583412156a580765a3c09f80c100355a8e7ac81df1ea548fe12b923ead431ca4548868ea863003ca18569fa15e09ba8c1c5d90e860d34b1a918314a95a762bd85811b1d30be22a8457185d5a6e6319110ad3334f41d7568fa5ea29c408e811b2436420203ec03b2d1e01f2b4bc203021d5a560918290ad270254069569186aa0314023568f82160414ad65603ac06378277ed0c31dfa4402b46c6b724fa5a2e6bb96898d6e4c4ab43c26b25095a1615b8d5aa6c7037c9b147c7820a1f1ab41d21318fd5a065be83b0a047440406f902292870c144a1567faa8250dab3ec59b107559ee04a967984b64cda9e0c8c7278224427dfcfbf219959de340925ca20b) (q (ReplayFast.packedGroup 6 0x32148d7858b07620ea439e830910fe55fc1a4825b04b22c1c550964b2d420c84241c48303e532163078a2b04ca0b448108c67061209bc1268c850b1618342eb8f25a626530a642cf250761319e810826522a228ac3078c670b1a2df451393031df60eac39e83092b361c02633c26505a240848a88a2b0c1e321439e830908f709bc1a4825b04b2592cb14868f08f6319a642c60f14560994168902106125a1424785e706923214b5188a49e4b3da41488ce11b7e3202452c911114a243c48b8919118e02bc79256a3a16e55ba642d151145609bc1a4842101ea048ca9b8c84ad0b45d406890470521592e1918728ac5f592cb55559b8df61be45828a60ab13184c25c502184ca0b4c166858d1eae004c8d7930322a2183c39e96a31eb229540f1902104dd4fde0b88173161d4ed600890a6a4273decaa789e484cb484c1328146a6df4d9c21984391a8a097451852ed9fe6372a909cff32147372c4835021a7ae22b2131c2631f313dee7bd90a313c93bbe8ba94e125125b7413742659dde0994290c03b22ea0522132ceef22ea28ac307826f29c21cf48898311181a10e481082650a422e5a132cb9729c20c4439e8205037a1be444684b91a8a1a3413250218e7a538414782e126361b3c6408fb325f93bbe3078fcb0c1e1cf41028eef20423c84515921317f658bc53f860d0b163db49ad96cca427183ca7083110e7a09bc51591f70df25b9c9098d4509722532909d21326360b847d996e4925b261c4c7898b132224b44c25021a0420c44976536d932a264cb63898ca043517c72b81cf1456183c976820515a2071cb35826f03222a8481082e704be2982976d4e10c1d47566448e5b2b360732642d1d513ca18cc6424c99a7ee35fa642d6a9002a08ca636cc91200e35b25aacb55276a0ab41588c96980b47d44a6c3a9076201647bf48cf919e253419988e096e30be48a74a01a6da28049b74b55a76a5a146454a018d421a8c71d48af990a0cba454d5891bb5229e5aa8b709143048c1444777993231b49768c04884b226445488a1115e229c21286750eed25ae252849312d514362868a00ae330dd42424bf997f22d92505c41908361c6450557179e2237841335715872e3802b89c3710c5e1062ae0c5d50dae570498dc2e314fd36fe858931a993330dc6df8c98ae231e8c20d862f070d5bb6b76845f088a315203bc05700ed5c3e6d68db10d3a36d29d9ce370d3a38ca541c707250a4eca237c49d0ce6055c541846e9b37366c013802d1741366e6008029171d237e46f8d9aae1b3004659844d19795c2eb768e232e13113462c56ed98be38a42238e36a77347640ca96eca5332d946598dfd063a3892409c4fd102532ae7158e31088a3882653c461277132960099298985b32946168cab0af2329a7ded63d14da3ef46005707840a574ab82c0ef083d06660cc86d0aae7006c07795728cb3168c32c57038ca20a946305115992e06bc5d04c61a22a084a507cc61141d58de00980352c6d50568b89414ae031be437d8c231522465258dc73b1f9d0e4658d8390adff2a7c72356fd987a316c1ce8b0eadf730f415d8dde9417078c2ab4a01940213dc50556f98c3a18f2b71d6e3062154d6a9a828aac77017407b48df835a06bc5c748d791ba237cb1d88d68deb24e4465850b0272265c44f88cb127224a439581f90de9571e29b80df21053f063878fc08e1742f43859644aa2b08148d1534da69a30cc6da82a71a553c2e1bb91a2918707fca8a45439e16150a460c1412b8d22f64cb88c3117a220c46056f7987e308ab7ac7310c81528e32b94a2ade70b0ca3156258a9a5892584c025005e2c228a5d6270df6452ab78c69d0cdd5bbe6718e4305a128beb72943092df28bc4b753b38836106407993b2addb3d748ec856f20715b7e2388ce2a3af017c17291d6ac2311c46f0534d853e307c15c8d4e853f0a7c1508c5e9caf07a40f181c69a53026c72b4bc595ca0524734811f05f51aae2d8863f178a1aaa649d34d19260e641cf8b489927376c1cd8b6a979b0b8417190bf29da07ca467c339119d2dfe1b28b7f10cd2ec66d88b3d192e0c746d048cf866a233a5cecb9d1762324c1eb8bcd054a34a2ae5c3bd2c22572c7a1552dadbe1ca2077c0ef2a595bae71d8ddf073a2dba9cac20127295ba66e5921326b558a60918a5497f71c5c5fd4da98aae12e2492c61d0c36249258dca3b056e2c6a664c9dd2c5255c42678a4a997f32fc2248cc8979b36a45e6535ba6ba4d6ab73c25d05ca5b960e081bb03e5326e19c8c9a998735146618eaaac7b377c65e963d200d5b8e25c96e19a8a330c85e56df942218d2a51cf6d099a528c72156dda4e23a92b6dc0a30c255b662c3911504315b5e1688f5f11195b56709839d16bd5b4e6ed8e25089238eab68c69d26111f5e3eb833e8603166c18056cf9c5638c422d8dd6ad9b27a4b6456bd9df61c02649cc931a4e0a946cf53f9a126398c32ec65d216142fe0f983252cd5394e73482fa9bef11c4b5e4ccb8d9a536a652cc2d0b0e15f46fb4c9b9936401c6cf4c3f8e3e30fa496c4ef05e91b0e4cb8939126e24bc49689330cce1b0a592cca5164a332a723c4b509620e0a721c6571eb9379621b92d31731330685f897a92d3391c66048d391a6142c284896891a7238428388d299974fe46554cc19bca11146fb4ca59996) (ReplayFast.packedGroup 6 0x13ec27e89e6a10b0664294506fa7e640fa833c73511092dce3c987510ab625a64b48b72a07b0fc43688528a0670eac94284949f2f3b7c2be91389f0315f48ab85b89eef29c4b5a81449e9b38045b48cb7063a38ca79fd68321b5393e1828f4c9883123c620450da24a5052276c4ed0a19369e74f903c823b0474a2d4cc5813a458a079c0f320cd17763a0929a84c717741314cc3813e41ba642c71723653036b39909496e30c0c8634a0d84065712443c56b21bd1c2639c92c28c33080ca8646178952369a24ec49d21711266153951e88fb0d14842447b89321c221d6c2fd1c9d063e30b86191075053623d82650bce11f41378f1f16e20d2c1a4818f0b160fec1f68b7d11ae1c1c1d685d91f36483c7928bfb1902554c38086c915420534b008a71013a5c640f98a092a9e1ddc18493b8875b09bc132818f07da11f42c588d716fa0d541fd8b71069211ec78f824d075a4c4ca618147058645e48599684875b073c644904f193623e4443826700ae5a620c7cb71069211f423d83ad031e36244a683b1211a3bb20c7c47d075a28345b8834908f63c940c78f6b076128367ab943d002230320c7c47d16e20d241d6826f04b617647cd818f06120d2c13282d12b2e0c8cb2596290e0208fc19093d903e61a3cb4086a52a390eb613783ad2d5611ec78f85e726263dda1d6cb71031e0c241a5847b1cce3e5c50683ad2ad64f645138f691efe543a0c7cb7106920d2c23d8f1f04de0c4464285d91f36095c12d8cc31412063a661d4bd2b3e29246a2418f831e051c23e847b04ca0f441c58ff3198932160c7814716e2099423d8f1f08fa0f441c583111fe632146618a09198b1ddc6624c8586223fcc16f8a6da57e241a0c7cb7106220d2423e8265031e17647cd8a6d01920304ace8d88831f2dc4188826508f63c7c137847d031e330c50496ce831f0d241a5825d05ce0b9412f81f3031e3214b0a95809e4b40cc0e681911541321630396cd0e023cfc77d4669923a231c334891a96e311ec5ac8a2708fa32141698f81006a01cc02a8ac91ed6538478390332c2a1c5c5b84c8588f62d6451396311402265a23ec47b04ca0fdc642826507ee11ec4a6963d08f6591c1848349069609941f8826f0e0e093478f83f705a25aa423e85ff0c0e0ea4b80825b1e4911f6137870727b2585429483b10752465443f8f692a6e0a4485b847d1ff95aa61fe85232c2a5a8ab23cb592cba0b4ab1ec26507e209bc383847b1e3e0fdc2f393b9129a372ab18cb591516436a9dcd6b726d942deb3c964a9f7b18cca62957294db073c8198ae515411c2e9dc856b1eb911ee13290b720da42dc25782650e160a4c1e8838b27b2585413794650e923cec432868f049a3f841f8851107ee0ff4ac18707086616347de8f6b05a211ec53696529f7b12bc13794651e7609343a4829307560e24a1882d108f60e2c7de54c586e65c129bac48f0bce3dda88fc73d2a4d42de137848f0bce246c48c8917113a3ddc86690af0d4a20c41b294c512253dde48c8e59922e5ab44884bc583ce07b4b6d48d7a7224c2a45ec029223d1c2e132870b062222f4257874910ca08347f0851107ee14740a3826f2c2a4dbc483925311ae30e4476c3391239235e46b8898917b12e447688bd24be3964776826507f60ff480283aa91db099445e83f50e160c4406480c1040a39a425c868d11da06e45e28897150609748eb48ed897203241fd83fd0396064c8288d8906ee5b8c02b9630917b42dc45e8ff30bce051c25c848f1eee09bc35288eca16f22f4247826507e23fcc2f396a91eef051c6e543338666242a45ec70b0622123c13282050972058c34688bd039e32248278ae511f242ac44393772901221e7b696150e7a221a45ec68d02c63fcc132838b0bce0fc41fb85230a32585445e8f6d26ee4db4929963c917b08147f985e715a2395c85b828f0c8a4afc9b6470b9fe6099479d96c707fa0fec1fa88bd24be396486d84b9172e5614238870b2c8d22f613296c707fa3cec7f980c929c212e49ba8149023e3adc63f8943117a3ddc4cb56c7ad8e3cec25c96dd091e3fcc0a390db0bce09bc352936cadbb073c6449033040a53847838ae5154223e49ec961504de1c641338149051e003c75b8232ad9b4e44640873d14915b1e247826507e23cec7f985e716aa5aa6137870726d93fbeb2992091fdd326e82881cc91e326644718505132523be92f8e588e1712e43858eb68cd319a464d48ed91be23bc47896c711d959b6146966d051558c60e780c9039641441bb83aaa6eb073ca7080c929ba0814783961503961c5c0c7819520a210e49ba48df91be58c2385c70b09713bbe08d848c960f047c730865d0511229628f81ce84cb2c1c6028b0704ca28ac30791f50e7a22947e584af10ca5194a188f6b0df209bc1d593552d4122965838265114a12e2606cc81154122968fa8c0d1ed60eac1b7848f0bce2292606c60f0e7a28ac1028141181a09bc7b693f52d524e445fd8eef1cb60734246837720a13bbe10291510c1e495477756a9acb653e4b725685a626412a49fc975060624fa667c455199d40862ec9315202d2c1e13291511456183c81082fd160e1cec6578fcb28ca3c7c25784330d1e29fc306858b01a210945c888c718cf02bc4874b0798ce2c1c5be8c85944e0ec2583cc6720420994515860f05a2)))) (q (q (ReplayFast.packedGroup 6 0x11b20f2c04707621ac421286af096a12cc1d582fd07160c340f28147040a12741ed961527b209bc78888f902922b3400781cd26aa56021edcae5028e3fcc348863704d6191c8538e43160e4d6c1ed449d828e08140978a7f09ca06ec54f8a5f1f362c1c2368ff326b511b649c893523fe24c20f2c04707621abc25a84b3091e0eac212838b08da0d240f2961527b209bc7888b99172d07967f9826b0c8e12741b88b9703ca338cb3f84ec893b2e5c0f28de488db0c347338ff30d22179c1a4846d2c2a4f64307826f07e23c44383940d26b64db2236cff30c6e2a244ee965316ba3024588859b08da008c897916f0a4a4afc268953488db594c1e883fd15f656c4b7d9308884b0c3c02343db985a2c94453802316e6085a023c14d0c8e10941ed80470c0217ec39c846d093a0e944a68ff30c0217ec7b483110d0e29b453096cc893b0c4488f86f918f911b621283db008e1814300805727f62a2435d8a610d9a46c4557887f1ed20c44b83834904d627940d0841923ad109602384250c8e17ec30096cb0e722a241d591b12ded1096323804707b60ec430085fb0e720c441a4868714c236a21edc3db061231d402386010bf61ce421286472ded10961ed894d0762289c1688309075201640238739246a196435d8f6914a90f6e14980470c0a18042fd87390c6e0e2c32383db144e0c2443f834904d63b2487396f7097232bc7e592131ed611b42c9890f185a3ed4528961f148d0f6e1d58647008e181430085fb0e7209ac94296f707b654c406843db808e1ce432385fb0c020eac13592852dee0c241a4848f0526181431b82fd07160f6c0978e7b05864c5425c8e43195e3f2c43292132862139437c8a910712514406b8425119a252c0fc849d12be248c1a386f0893b30b47da8a51015e463c76f87930ea216dc2cd8ba919bd0f6e1d592852dee0c241ed959708da0b44acd85a32c9659c21edc3ab0612123c17e82c1262a12e46578fcb10ca37dc27288cd134610940578b90808f011c24e83a900b20f6c019807289db4afc4f3962a87b7011c135957f0692127478f83a900b2191c324894d07b6289c43f8f69062201cc53682e305c22a242958a392c9e3abc276452ba2de0a3c8e890bf26764c3cb1b43db808e289c1688309093a1d1c78f887f1ed20d24323826b214e295451c83a923a2016403980332ade0f6c276c3a92a820dc4ada43db93ca14ac1ed449d808e3da42769065008e13b4188887f06923da41d28a27093a1bd44328a6d0c8e1924171931b14923b8445b8a390b5254fa45bc6470c9245bc764964f0a591bd624e804709da09ac43f90a7074a5b8a24ec04709da0c44135887f214e191c3248349074a289c03382fd1fee0b9c16f8057155e15bc8af8a112c9e4afc37a80f709ae265c4cc88b1131e238c970872b03f2127237ac56f0ace572c82944ed808e21fc1a48f69061213b47bf8035143e417c564811d028a0654a4088651e120f6e1ed89b9137e267444189bc8cd3037407188b689db011c1358309052621fc85386470c920d247b48a270716565c16895370cd2550476489e52d4614b443283db09da597a334c6471ed2192451382d114aa09ac873887f214e0e942d4871d21624c9a236d5970d1e4e5a07ec3092931011e02380fd040a1d1c18883ab05fa191c1359285119e11b4346836f29f20ddc6a28ae50e5203dc51c90be88db0ec424783ab06ca179c25c8865244a139423692530dea19a448d48cf8756011c3a380fd04d64a1432382050622233c346836f29f20ddc6a28729147242fcb27809101ed233e02380fd0762123c2f384b9244a4bb423646f5a4a625f44b6932d12e119a6334891288db265c49c893112661cac970867308d919a6395846e81fb011c0a383b1075603f44329005097103f6023838b01fa0f447f9866881fb011c1d883ab0a5e12bc135852d22be1d1c18885e70c8e3d5447d86f524a6233c6da4047808e03f45788a05058621943a383b1075612e41ba95410c8e565a502c04710ca03f457883b107560b4450293eb040a12e41bb96a51935281607e82d1008e2bc45028c03a4be4bd2502c2d110ca180c2fe83b10756100425c8a7106ea0dbcb6592031511011e57883fd01fa0ec41d58a050586011c60195cd040a3c2a601caf107fa03f450282c3008e0fc430183ab05260ec41c58c03095e0dd41bb84712109300e1e88ce31fdd281657880fd06120b4409793270a3e3af484a891c81fb2bc430185fd07560c243a383b11eae3e9c1608f23001e0044601834904d642e499395cd114a071c28c836f184611c40bf8a050d7a22745888b9101fa3ce285cc74707620eac200886509720dd41b796c09e7324744828911122e242448d872f01ba188479c4c03a42211c491a4af187560ec43a3830922de191c48186110b1a15d4135834922be399c1498637071627b457884af244a5bbc34796a11eaa560436d8a9f29d60a0c16191db2ade4a2400e965316ba300c6044af186122bc284ac9091106246a4f6c309264d240e2ea8b0514fd19a63348906857b242c48e8909057a246a47fc90f120a242c48884c9122923ee94382e31dc10f161e295be8de327b4841448b978a122a280c3a1083513d639586f089db13b428088fb120613d447f4eef94022d544cb49eb829243a477749e793ce27ac28389e293cf) (ReplayFast.packedGroup 6 0x2464484891702aa12a4a80439187160e422a5cf1f071602ec09782fd04da246425189170e6a2214a80891302aa242418490e91d550e4603c80590f9d02ee2a58269025e0bf41368919120a243430e80bb122e12a40ff9501094e055448d830d121102ee78f80bb0a9600d401d82690082010c007812f05fa09b42478919120a2434483861d0d520c3448481552a02245c9068e4707211aa6486891b04da2464247866b0d5102ee2a5834b006a00ec13480410086004c09782fd06120c3c0a092f9017612fc90684bf04da23349938caf14de5b4a05dc26d121a2334993892316062ad48048c871c3202ea491c26d01f2243446692f91632248a2a5d069069600d401d80430022003c09782fd076209b448c8269120a1874104810f1e3a035c2a585670ada0dd4548891320ce425443296630bd62072833c91920ce245a2a5c91112320d946ae89170e6a48842a540d5acc6100c06a8728a12b09b4256860ca10b17e45045069806a010c1d54dd38dfe598c5b14b838b8e08f24bdd29d0521151eb0f8b8282eb07fc0ba87791062151c6e9873512f531862c38c60a0731a048fc50059bba37341ec8dd896370f7ca6f475794c22c6a2b2c57f0f721d5c3db88550aca21ac2f790038b5619ba7f7c07b16b13dee20c841f03da3dea7dac047212d318e6318f5e854f0a9c9224f9984ae58348304c8588f233425adc26b1eae00440098ff305822df490c858d04d22a849078f5b03be1b3c8d79463008e416c12d834b190a1ca21cdd66105a10e361cd838d16b50b9e173822e92b7255c4ad8f55918624ea742c73b0a3a181cb5e4e5da86235726c1c6512db135460fc80af0361248e61689229a6b3aec8de498785ca0b9c0f98cc3130d30de484891b1186245a45bc8b71d0a592a4ddc26d1375274625f8b769377246c4858909123a231c482891912221cc433a86c5030a05546c147639a6a11246a8406d80da1d8c8d248e78e662742256c26d201248349ec8d5c848f031cb4740bb84da267447389bb137a05540fb84ad0e6202ea121c2470486178472e4bf58bc2091a5e4c203039a04fc0a08c3097272f245c98bf4979330dc5e481ab1b75274639a89d08e231c449004f399e965874a9e933e9e231cdc0be96c3267d3c2e2479313199e4972784c60d0bae4412770cceb16da4eb465d4edb89720ddc25f4ebd87f60fe43824eaf812a41a26fbd3b31c550cc6198801a9bdb30046258c5b10fa2c3a6f2c0c71b3d36a69ec920f115d367e101950283e307c45f64d5d870a12bc1c441f1997207c471c4d278b3e4e9a68ed6ed2e153346030816494af0e5c5f044ad895a26a224dd45f14ae517c519432185c20c840f941599312263c24d8158999f1a047a54cc5a5ca4f6481c42fbacd60bea65fc4b926ae12fa650c475173131d651c94b50e512f760d48bdc8e9f01343a7443b88760e22114c59b045114ae0be852a98cb498c2dc4a6f9eda4c645374c4fa14a3b6a618d0d32dc92f96515915129cd11065f28b8d08c21102598cb31197e32821e1c529078614ba5e5d22b04cd2f0e9ad890697533e64a588a5696e7160c7f29368966b1cec37f4b31999e328258cc3511bd92bfe548838695f3164456d492392462c0a578d3a5193d25be39a8974893b2bfc24e48ed92de281226cc04d11d904b6141812c813f027c26c94ec83e307c47094ab5918e246448b890509fe4782523d66520e5283e93a8eb6940b38cc5b48e0110fa32da4f3cd5d1aca11246ac49dd80c6006a199c9070666231a4e5ce0516da32ec43e8e38934b48c428049878bb654b24bec09f07951246248891489b313641e64971939616c44e648e391be372c471496d84be559a190c09d06424714b35495fad96123241bc123106d1b5e4af8c468da71b5c369495f857237e24a5cb19053a0adc59a42bd857a241a499cb6f163e0a94598493188063bac4c548e591ca26c241bd40d263241c214bc297106d24a626995f69247347487a8cb491f72f0c5e54159931a263c4c2815912fd23b62c3889091d315f42bc857719a1233e80691648da71b4c2b948cd92364ba448648cb8b1646ba45bc1f3024633123e4c709118d1b7e31c86de8e13247428289168deb23b446346f19dc20b8ca3146bb9b3e349c1538c308b4739a48eb82fa88830a9c220452b8dfe400c56d44ed91d2273c19b89a489cf2fbc62e81a91b6513760158af889930f7c1ea8c4e893b2d4c5a383dd15f911ee06881c3251111b630085fb2bc21c22212cba117e20aec5c743db931a262c4bf89910992261a16dc0d1007631920f2cab509b9011e02381e50e6e0f6c02382db084a2a2c7b481e50e6e11b47209575111911b602382db29260c342128a8b03ca3fcc2f3848f074a1abc236826f215e372c9b6446d8c0209ac32390e7141d0b6e02381e50e6e10941d886af07560d9425a84b3091e3fcc17e830d08da051c57282db26b642dc9fc446d808e0c341d58365076212d4259848f03ca10947f982fd1b960b6e49a8931124e11b44cf867b0cf254bc41089330f92139c17a82db125209c4852446d926a24c423d88ca83cb011c3a181e507b712cca1941e5808e0794a498743061a10945458f691fe61a442f382fd071649741ed96150c1e09bc21b828d172e4afca48936c87b709ac32390e72aea41c45cb8b5d2ca6302495f84e522e6)) (q (ReplayFast.packedGroup 6 0x2ee46be8107021a167407c8d73010e1a1c5be8a072b0921a62308c2a8d0f322c014910726d116760508de8847709b411d82efa77e183a11dc23b016a01c40378107021a048c00d82ef09662b5490c42ef816a05d4038806f020e0434091801b01424d4411d82ef074e289c175838b097211a46458cd51da235ba177c07100de041c08681230036028408483a7080202642ec826d2012153428884af0c1648641778c7504b64d0a11dc0b500e201bc083810d02ea048c00d809d0142176413683a90b16154c90791af25ca4d9c24292190d0e53048978d76816b0e2c084817505d609c405a85e7144e08ea214c02906b108ee6458cd51ade2ee46bd8cf70afa00a40288085042a08ec3c88793049e1d3473887511dba16747e29165211621a4b7a40b585d605d4084838b016a4a441d38429191633545dc8d7b0afa48e43c9875114023f12214c10902ea02d494883d1157102d617581750212043408380f90716263c6be8cd51ade2ee46bd8cf70aee166c02880850b8e323405a90750ece1d3441d8edd0c9a10a42348b991ae9323601580271ace30ac5dec2c50441263e0ba810901f2322c5dc8d7b271e33da49fc71506990bae086806f127e095cb068e1d013248fc1a68ff705d60bc438a856d247a519a49fd489021201bc0868f0f02ea041c03880f9210a3cec806893f07a2263c1d38b7d2626357c67c8bbd1b0a361c646808500524eac2e3853f1e920cd49ce498f8812100c4c78eb7141248d46f096230751263e09182eb23ce006a24bc9971326125c4c75235883e0e946bb493f821205d4806893f2522243a49fc1751e764214a4483a72822424449f5221aba656e45c9500d84da043413492208aa709b41d3943b201a154a912c19b1ea542160378269045933ce6be96b1177124fe5048d7682eb0bf4a44817491c3123c842417582ea49f44858f1724c905d6134891b11c20bf49df817491c3123c78f893e82eb019c038806f020e04340848cf311c20bf41368f3b069a49f493288c7122e1c5c91291a309fa0be4097814f02e9238617e826d11c241440f98f3b1936468c0a7897709ca04bc0ba41d583aa3e4628a886499e7246c17e8185277e4fb46798f91122d33ce19b891c927f0bf42478a09095651d449f4bab99e6006cab983bf227a2eaa912c2fd00e209a4873806f1fee169486280190212159c510810d24490f0e1e194ad0a5d48ae37587aa8c1358cc304522585960b4c9db82eb1862574a910cff71eb24f6290cd54f01310b9e38e871714220b9a909c71705c641c2901c73716c52b2e7d487990ed61e443f480290b8a021c1dd8fe7017213045655201859600ec0e293888ff713dc3fd51f987da3fd28f0d2a306c51216b6584849df3175477c423f8032004411f8ea4a38b0b047a251bd8352231a8d9c3f91571463e8d2916523564b5c87751638b160fb430651578b163e22477c057142514ee2be9237072e14ea0e9c57d0a76074a3e3c293257e1f1c477513988e2580a806c3f70c1d2d6e0088b5b214d32761498a4d257d1ea60838c9c8ed302143d48769201921360428845109a2124740876b201b215487b80b9066e45da687c5770b6e40347624aff8b8e1714687498598462bfa3edc985131226644c987db11611eae87c83150f561f5419f44dd86a63c4c26e502b810e4604820902aa25f123ca348a08a24b03bc32251219b3e276610189d8a2135b9438250fb9eda122286fd0c126bd434e50484b91aed431e03588a2a17f160c88447038d9e1c0a638c35b06ba159cb5c4c4388ee55c2264cc710992310c1ec8c3a983b30741ea8c1aa1733a941375095994207ca37ecf6d0d921bf2834d5a31cb52a36014912124711fbe87d904122ed125e25581ff0e661504348846902ae1fbc5468497089a49a2833c73f0cfd3f5e1a481f29f8706bc4634901817624025e5c1e903262f2a5e6cbcd28192e4e0e78b93118d3e8e01b93d485f728cc17d4e4783ce081472381c71d57042454a4e4783ce081417a8a1e9c33061c7e14ba9838a56b258cc4cd2c0129be136807a92f30ed47ec49759066076c7eb42ff82aa0bfc933467f8d6a192c33e867f2a8125ce5b78461161d152e05d82090a96296a354c0bb02910bd617a86a88a9732240a342f585ea21942a5494797f6554a2a5c2c712810bd617a80bb0d5204fc16381c521a6152c4a0c30f12770c2461b454b841214540ea810e85eb02ec9bc86a9128209a416183090a9602ec097820905fa29c40a294b311f20ca406b80eb1e3e123c17a892112a2234449d894703ee0d1c29b92aa85eb250435482090176051447c8f1f091e03ac134830f0612139425789bb121624244898caf05ea24524b7c8e712e61cc44ba49418d520c3c18484e5025e0bf4136896f12f225cc46e9311128125be9898a6f0e6225ba537c90902aa29bc7e888da94df3e8c48b4763a1d23aac1888df502911aa605d8aef0d51152e05d8aef0a961aa673d8bc28a971aa42a580bb15de0474537838b06120c3c25f876316070714b47476384d20e2c104826d1ece043c78e937f027e04845d483290ec60d7482d89ba8ec70e2cb7593af259e233448583150ec51aa643286a8956b082452d46a98a960e2c25f830d025e0bf43544a6f8a960e2c05d82091d1a3f5493b8a25023a21948cb9146924708247b346a984da) (q (ReplayFast.packedGroup 6 0x64c583832883371064131841a82eb312c2268e06829f379c6fc844d188d049e2418728816b162c1d840a39ab636c434f8db480e309b4784406f816a0bd41168a27016a0d2c084817500ce09b44ec88c700de15bcb0a8a2b1d0a01c46e582a280e31c9cacb406f829e08b451380b5021a041c03780710146489409383092d2a0b42093c14f016a08b4513834b021a041c0378071033610a2051c14f04da042405a89d9118e08b4513834b02ea0434083806f00e2019c30780a3024e066c64e82a28337048c14782450336406a093c22d021202d4136860f0146053c513810d020e01bc038930d10ca0c441f8913d120e07cc64e819b024e0a3a0eeca311aad028e0a78109016a2764463822d144e0434083806f00e20c2416881232d2a006c0cd80a307e2237a0a7c10d016a08b40848269214e026400c9017190e09b44ec88c704760d2c083806f00e2053c17095cf05d6449441b830f050a07749e288b72afa1ca20eec22d021209a480b8c870476043485380991bc63ff42ec840103ba181c8a541dd8a5212bca74414f821a042413490a70132053c2ec9017190e08d4513810704da0b448109463247a32744bf860f13221c7c0fb84012a32061c4c681dd0f6508b611d8109016a09a4038838b052e0e941168e7b043e3b4c16089d90aea0a4c463843d190e0f1221ed5af087a139c29583e3005606a41a987e30ed2305a295cb8f09af11845f844858ca22ed221ec43d27962ecc5c58bad179e2f6c5ef81150ca2171c18a87bc887b2f7462341a5834a420a1e1c73102f108b614b80b5021205d4086810700de01c4033822d061e4ffc18684b314b6276446382a3193a048c24288a0854709b48228994845b0a5c084810d020e01c411684af0546296c4ec88c704da246448d890712261cc497b42a3816a08b414b84af04760424037807106120f14083810d194508b605a82f5016a041c086823b021210f4204807100de0d2c14b83a504d20a8c116831113b21644168852b02460f0c00d443d816a0a8c188826900de08b414b890f09720a5c1d2823b016a0d2c084810d020e21ec775843d0e4e164420f8c3f125253ba21ec2f523710a8e14b83a5047602d41a5810904d20434083806f061210f448782a31dd510f605a8309052e0e9411d834b021209a4086810700de100c151cc8709725b8478784d6852f08ec05a834b021209a4086810700de01c413683a91e3e4a1414b8309061a2ab4769868714123c3448784031a4e09141518496852f02d478f8297061e4c4c21e448b918256e2242c19b1b4510f605a82f502122764b0c88c6852f041c08680b51da63c7c343829706220d2c21e43c58806207214bc777120d08ee05a834b021a041c1d38b7d052e08ec1e283111c82122a1e2cf1f061e30da11dc0b5074e08ec14b83d116fa0d2c086810704da0c241e2858b2606122a1e2c0b5074e0c24343806f282208ec14b848507a204245be834b04d20434083807128f216742458723078a154a343c10d020e29322cec109074e08ec14b83d11e3e27642938b928aa709b49a183628917091465a82f5235a241a242c3d106960424134810d020e09b47878ff721ce107c8a8898728f10a5e05a8297061e0e9c78f9312852f02d41d38f1f28220a5c05a83a71e3e2df41a5810d020e0c4421ed4331c82091464e9520852f0c34ad3424594722f3211dc07100de041c08680b504d20e9c5be824504760a5ca08843d21220c4478f8c36887b2df4134810d020e0bac18483210853327448342ebab4a48640cd8d6b29650a5e1a5830f061a3904b0e86b3179a52e4ad2819b065908ee05a83a71e3e04245be834b01f208ec175830f0d6652e492e93c28477042403883a728223c7c11d8296848b042405a857104d201c4037834b04da50441d3856b2b0e0bac9a893190852091478f8657090a282414bcb7d052d10a60cd8a1a85d70e9c78f8109021a041c03780712626243c1f59220852f03e49e1423ba4ba122c98940b585d60a5c11d8a27016a05d4084838b177235ec6928d6f19160e940148d771afe0a94b6842eb85d605d466a4297816a05d469283650476289c05a817502120434083806f00e209b41c582970bb210a421e83a70b16154c3059617262635da21ed2ad18fe4052214c5d90142321c7a79621003642bc1f88a3123850c062eb9162852f05d467b81751ab60c5405a810d127e0cac485423b85d605d4084823b074e504414b8d7116fa361c66c8bbf1b1e0e2c647857d085248e434887910e9a3b74234896a852f08eca0883a705d605d4084838b17720a5c07c8cd51af635bc2bb805116fa322c343802921ea0c049b48087279244aa14bc3d119aa35ec50084291572322a11dc17502122ee40ba80b500de01c41c5843d021a041c084823b00fe006c47c9291052e0b34769429799160a5c904443d82ea359a11dd29101f210f46b340b582ea0424086810700de01c407c838b016a504411d859d00fe37a22ced2911ace2ee421ed69d20f908ee05a9411074a0bac0ba810d020e01bc038826d024608ec0cd81f31eb20d349ec860f0e3255cc1c48de3087908ee083810d0246042413682691eb25854307823b17560a4211dd3d92c2a25ec1c440b582ea0424086810700de01c413680b50b3a08ec95683d1119633ca11dc0b502ea042403780710476) (ReplayFast.packedGroup 6 0x2c5c516891b105a0c3440189091ffe2acc95e40b1922214dc134890501c60d1c17a82fd04da03e478f848f0c7a041c0ac88cd1b6234545f68c5b197202142c180b082b30c3c0ac4107891e01bc2578d9f1226231c09c815703ee30cc0d28b8e816b02d425680b50bce3c7c247863c816b09b418d93d9020e02d41cd820916fa271c6a9933925b50c6e08380b520120c6c2818b7d1fe60c3c48684bf1925140e0839009095b02d42f3890d122e12a431e431b816a179c51384a30d55041e05a839b041209b48a8810716fa354c7f98a271a524ce41878b5713522334528410784da183c8a882f5016a0e6c54a8209020e043c7f58d9f26723d4c256890d0666364a083c0b5063609a41a5826d278a041c52144ad816a0c6e187831a816b0bd4104839b00de0d2c134826d095a454430793c5016a140c3ce8f1f10ca12bc3ab8be505c651945e1450394562df47f9858d07560ec418489030c1912b6037839b1b3e082408780e51fd609a413684ad0f3a2df47f9858d07560c3c28192850c6a1004a4085d7128e182a31ac50300de0eac63a8cbf09721a2423b9627207912b6104806f021e039c78f8865095a4e0205ac06f021e039c1368635016a1abc2598a7f2b764d6495840b5816a0ebc95894ab14fd1e76037839b1b3e179c136863d118e123c46f879d1e16183a3cec3f718e90c6e3ce8f1f091e179c18d479d8bce430431e439b87363e9c4e0439b84da45441348d5106120c3c9e2860f14563e9c0848105014a2a542f3834b04120bd416881232d2a0e6ca9b8ce11ea642c4af1879d1b7e3c7c52b8955129e234449087fb12a135461368269278a3e9c082834b1487082412282f514d9270617a90a306960ff47e78940924b1ca463a8b05075521e63e4965e90c336cc15a8c5c8d5734941a58269061e0c2467b8f1f0f62246c17e8cf712121cc40aa86750d56243425789051226187432088610ef2206c57594f52bf2231a3d8c26d123118f64e08d25122e0c6e1368269061e0c2448c8f1f05260bf4482891112362494484834701c614dc43c87312dea055433a890d0f624124430886710be18f4257859b10361f144058f050b5e244c913903b206a4b2c2e6831b14853496354890682b30c34134949327fa0564354c6a926b52706134854119ed1aa66e5811f0d51260e4e08f2d130533e613696b319ef09b448b89051f9a2462679ce69243533662cc83930b71323e5f683e50f7a0f4471d8c8f18b6380c7198fad27a6583c1d08e25087e38b2647c3e50f7a0f4422684591c0638cc7168e250742583c1ad4b83ac1e0d8c00880132be1263e04d80ef07951ef63de8e1307aa376c6798cd91c260f4401f8e3b19ee38b47e392511d663ac41c583a10ad2263c62d811d838a046e97a811d0236323a4c7cb6b1c060134011816d1af6209c3c88e810e9a33e468a808f17061d2c1898111022a263c6a5846905223b7416f8ce899f3113471296931f36328a67bccf31c762c0c22c8c5a99e7384c1ec8e3299b3384c1ea8cd91bb509e615c81150ca209e266cc3d1157232e2653c52f0a4e12fc39b93e69947070c65092fc993b1c54b244c8fa43645c23dec7bd17d9221e2b88886991b160496844f389e63862191c715064531d603783b0972713f45c947238e46484a02dc05b2549151e1a78546832f065c72247a180de1e82633c5d91f3531260df8c48988f0a4c7054af38e3a2bca622c34f194d187e2bb861e987f081479245d38ba65702601c2932dd12f7e2c08c4497bb0f8c8c141538406054a5e6c00f29892efe2c39702976715e4b7843238e3e0c8a315c1e90c552eae0ec8fd2972707fc80e482b868a1cac33a8712876b037c0c383b51aa21dfc4018823081e1c3c4154b8b808639b25adc8c718ce2272592d65317522c924fdc7310e5a27ea597ccb92baa32b2556cb5b1ead2a5654a85d900de09a493c4a958bb23e6c54a8209021d2a5613490a894af082c1d5810f26623572527c3ab25b529366c4924e887711c421d4a31ad964fcc25e4a1b81d25a5a4f7c06f00f127662c583012209272615492088c6b174c31a49c7841201bc5108a27281e49dc5be85692ccd01d601c83a700e926462c589ee813b3e6c8cf923f013a0b947eb498f8222045c21b8e24931b008c0168b0e930f0e7c5af462f8c5e545cb89807a92ff1cec530855691231d14b2847e1809600942c08a4f073a166c3ef94771e2a1f84738863b03fa4e6c84e4873873a15ec43944c389860f6473b48739e2a001c439431d809a008c10a8891063a14ec0fe87910e624534a05497b821201ea4b5c04700f524fe01994229183013489690ee916f2c0452b8bec8f7b0f7470947b39c4611c4715479d9926566c5ab47778b363e5a343c8df118d07260f481e3039116766428a448a57300c7a282c7037206fc2958a9516b114ae7a282c70a564dac13745558ace08c2295cf451b023d1416381b9037e00ec29593f503e6184c2a9452b812a3d140df81b927ea07cc16282c70a56099c7718567251a3adc6c085539e7612e2295c0951e8a04fc163803b04be106a241c1c50e0909ce1398b2e887b07148714429a226011a20dcf0726d61c6485c441983760704b2d806f1faa49dc51242eb9b1635946b086e91ac50a8e4e489c7139d0a5e3ce909c850b082c58c855484773b2c04390fc845b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512a24dc38b00f5098e1318005144e2df45a4847b88c22dba1cbc30f0975098e1318fa700ce0e6a131cb7d04c50016187800484c7011c966406d872e013403641f1a5de486c23d4005858e07c40028c5c83e307c47ab8fa7008a098c023839b86923c7405a4263858e3d5c0228aad058207c4b7e8263186653ac60f913f182d098e16382c103e216347d38f57008a2ab4b7e8263080e0c241cd92cd119a2c4a1cdc3d11eae011400e863704d645749668b13161651dc586426384c60e6c203c3491e3a02c21cdc8b317122e1c89f8b8484c73e2c8af86d283e30b1c00280371eae3172096d5511dc500161638c5f0736115462b840707360b1c62f81f104c6112422d83e3000a0b041498c5918aa307c23883cb2c7e305c092812d1e9d101e1cd826307c600140f882c718be0b041498c1f07960c6c60b426384c60b1c5c7431b9e9e321ca31955a85c72d84a318f4e800b0b1c626839b058e317c2f381f10dd6098c5be8b8d05c615fc8c088590fca101c00296fd09b900161638c5f03e21bac2e28a3d0bce098c5be8b8d052650ac622831b1d7e00140158b94880f317c22a94d087370b1c5be8c3c85c7139422d8407039e1c14b2688fc84c7459c131803d058e317c0f886eb0582126c17187bd183a0e6c04a8ee301a615a47b790a512390e6e32886eb0afe0a4c1cd8c3b182639f418a832b0f5e2144435900326510e6e1ea8c4c85c7126c17184e504c60b1c62f81f10dd615fc1608293095a0e6c26483cb0635132651a8c11182a001460944ad807a0b0477192ef137e15a47ad8f6e89370b1c62d82c7187a0a4c1638c5f03e20f4413182e3063628f42728c4d000b1944375857f0b8a46042b28ecf10a2215c2ca85970fd2217433784490d3216ac2d6861f0006001474d83bb294a0d1418b930725d50f2e375857f0b8e45dc428832b9d021edc195439b984a314460c8367862a1e92195c65113e10b8e17182630bce459c1ff42e384c60b1c0f891670bce1c1462f86eb099226fa131c2e304c6025c01e82c71dc6033c06985691b2a525a190c03d1745098e16082e304c6025c69c832b063600f41638c5f03e21bac60b83151dc6034c4d385690a363ba218dc2c70582307a171c2c707de30f416383f318be116c62c42638bc658b47b740e790fe00f4163807306923b8c02a805303e6510c2b4819301cd07c61638c32820f0facb0d40e786123b2408483f329b206541a583cf2bae291c13740e5962a2e042308b5281c7285ca0740d5807a034a058c0d5121a039c06a80b103e23b8c2b382090e4209b413493430ad615a47a2830f007a471408291231a6a56840718b7d016a0d2c64984770e52330c07280d307fe2414488810712350396a7580e5297d07c605880d501ce448c1348d3501c62df417a80b5069608246cf810f1fd64ce42b381f10439039e07180d501622df405a80e704c6271c510856907962072131cb7d25b5039e06a80b116fa042496d40e381aa02c45be82090022006493b821f1246159c049872125b503560588b7d041201bc06a8f4506120eac1d880e300321672071c0b116fa01bc06a83b11e8a0c3c01e8105014a082405a826d01c61c1427280e501a6416c25c896f29f207cc0bf88c7122e04e444940e58e0a3f2cac492fc81c702c45be806f01aa0eac1b2826d04d23b8c9a1856b1e8a0c24187834b124a1af448289111236242448e86211ffe14dc404882a81ab082413480b100de2df417a80b5069609b46cf810f01ce0394071821d07560ec42b3848f1aba0e24a5c8dd301aa33e2071c20900de043c0728feb05ea367c13480b101c62df405a834b03e30c3c18482c10652231c4dd88df0dfe4f9c272966311fd038eaa19061021e3fac16080e5296502c617a834b04d20824058831b1e3e0b8c13181f1292612bc0718ac127e215b42b8832121961ca2190c68f28ca241a071c2f504d2082407189ed120d07c6104826906960bd4058831b1e3e098c64380b504da03e4190967917ea55141b38109119a07c21b3c0b104120c84b3c834b04d22fd4394831b1e3e551417a886505c6098c05a826d01f212ec346847713965acc28f932685c702c405a834b04d208241b382e30643004400c927706410d9e05a834b04d2082403782e300220064190c0951ecd0b8e5fa86fe84c70a4c95f826d064203941318bf52a8a1ca4171831086430c8441b431b86362504483431b85261aa2071ce57093502c607180b082b304e446340e3821202d41a582fd04d209b4482891112320d1c29b861b01c63c7c4328159091e246c31e8731020e12bc489867302ae0c6c1b2836710821af41d583f90dfe5aca1b3c77910ea2bac35388c71f96247218dcfff22b24ae2083c9190c3624347e3939316fe2d5a071c2f502120694136891904d2241407c891701c6041c48640e381f2245c0ff81a504da246430d890505fa038c2508a2c834b26346008021163d038e1c581ff01c63ffc40688030f6a20b47dc9273256e166c8188113980205bc58f40e3871607fc39a853701c60d1c1b283af091e4adc4168f0510063ee481a903b0b76023c934900f0eb6044c3a740b185ea0bf4134826d01f22414488891901c6186c6cd80b1122e1cd40ff8107121a01bc6cf88c711be139479a9223105a3c147dc85bb13e5041e0ff87350c360bf42548367094e) (ReplayFast.packedGroup 6 0x341c0478dd081cb11845ed4089824a038c3758263008a3c6404080e5001a0014149822704ee11845d683150936022213bc6eb004204540d4844d0f56118422f8d011a0a09dc67e808387ba020a13bc651099601a4264827708d258fc21980190ae20f3213bc599118243bc03f87eb216a0f32034c47100d1089e13180451e3209dc149800501c6049437580810352022418984610ca203940108115001a0b041718f9921fe09341b3804b0b363a2c3cf8227107a01fc9824367aa4a020c66e427781c6098c0228f1901021944002800d058e117c2308b9117b2023c5e885c504ee1e3c24c875d062603947cc90ff24922e9213bc5990b362f3c89c8ba481c7098c71e8045001a098c1b3804501c609dc092800501020034160803d2abe3b8c2b580cf01a20244a7584311a12117468f844b1946346a218c3151215038e0068ab91bbe10c401e80e3000a117423580bd040638dc0de8105146e5332235c43101c609dc01e800d02163e14abd847906123342218c263001a0d9e9f2890e81c7038c51d826304da00341d589ad02fa513c058427784ee01146ef4277800a115c71841259b6a18d40228d9681cb098c0718125001a0b1c55c80e4824b003455c812482d70f74765412581c604945a1800508c22ce2092c081001a038c13180050526049431586eb08c205ac55c8afd03521eac22f8b27169e023c24e8083168d05ae002862b0102118400680e302d6068c0d68ab9169e053c593827906422d1a0b5c62b0dd6049404080e3000a0a4c230916702d609dc593832d862a022213bc03d001a0b04771955f025a053c2b492ef065a070c72f966f04eb1c7c58c416b81c6001422f8b4e829f00f4b494125801a2ae407182c71621023e2658b6081030b040068081011d0116022800d1d11023e55c8d3081030b0431a8d4e80d358fc00c9446801b01a40028461001901a6006800508be020403491671b2d01a604091671bb2020403480e304c60b1c1d883ab011e04940a7408f801a1bac04083f3011e0f4400282c1052605ac13a8d310dd615e41b38cfe84eb33f41e58d2e82d73b8c2b48f6f062634c46e685c50ca21594153408f810201a407182c722ce37c41d883ab024a2d72040c081011e2df400281a917a5023e5be8d9681032df40404089a2fa0a9a040cd9717a6098c6ee80811bb5020e2e280871e624104a38408184c63c641e8800501c6167400686eb0fde113403482c108060ec41d584090da62d2c5938c53099611c420a84131496536c219963f0a9e5514218400d96fa377c6da800504c60b046a781150c562df478c808907a201a41c594a70fce008407183b107562fc40d4800d08960204041816702d60d942478ae915ce38a43c48471104211ac489408981122df4002845d1bbd02261318b7d1e3218ac034838b07a202243ef8f131bbd02263db806916fa038c1d583b1007a001431580210582353c08a82930d121d2c03f8e3b01124a1473389dd05aa09dc13a94070c9a0c4c8fd808f1b720c5468d4089811201a45be80e307560ec41318f19058238dc1f981251c2e33b4a8385c52cf904962388ee30ad610cc21b8519099e049490d925e8d131edc315804b19da01a45be80e3075600141608d4f022a0a4c73382d504ee501c326806916fa038c1d59285076238a4047c4712c223f8c219408980d22df407183ab07622ba41318f190c5600141608d4f07160a4c6fc845d1caa0fcc044804b19ea2a0cb08844b1c9102261e8811508ba39541f98e1f294e1f7c3db80210e96023404780891a461a240d1932301f23c52344ce5515ee0d9424781150896059c0b58e490f1211c4410846b118e4cd428f89c51386473c6b4462b81c62dba034c0690d1230846ef406998421a246cb80050d561a9c2bc868907a20b0414986eb0c5634c4328845f1bb20fcc6e685c506ce15940348cfe8c571aac00286bd0d4e1a24315826305822f4c369c403004215e414986eb07a21fbc6988cff0da61ee43e983408da70a9c1898f4e8d7b1a240718c2116911aae61086890d53098c6ee46a78d1230846ed4689800a11841a782631e3618ac07196eb07a21a245b788c7018e4b32344c005294e1f9c3b680e317e22dbc05b80f9259918f699182692a8518d623080048c5704e400240b387e63762034c2a7062604b2006c76d001a01a40594621998225722cec0270b3916b659f8b7b0dd62de22cec021005e2bf22a1cd991871140e10281c689bb1cd42a144c99b9233ec9158bce89372f4c0d48d9688a7114c6f98c4108ba39321c8ce171c7a0f745f840e79a6637bc6e782791a05038e073839128560c3c1a4849b00de02c4071862b095b219425f449b81ce0e4429e834b069250ac2478037043e15a45be830900ce098c17e807b00e621fc54e817f093625f4ab2969e893703cc775899d136622d41a2853701be05540fe90868723126c01b8b7d07520e44486449b806e0164891839780de01ca073c397021201ec1cb8b7d006e098c77680731c8e014c02c80e725fa4c841d44397806e087c2b48b7d04c60e5c486806f00e621fc0298055069207cc24d905f2b55126e1a48263006e2df410f8569072e2434037807300aa014c0f98f6910fe09bc7de95aa872f00dc10f856b16fa098c1c58079002e015402c849b080610244e387cf0f52134c1cb944f0872)) (q (ReplayFast.packedGroup 6 0x4fcc544873f2b0e191c33f80471472550430283f507fa032482a80c12b020edc16f85a9096e11c41bf95d100360a1c7a143b7aa9253621c7c245257d0da6a6b89b8823b01540298c4880eb0e3c5748a2900ea04745678369154e11843ce436995d20e3c5148075007e0fe48d9835d14a62b741db836914790ede29b845915a649441d08a15156e2994a104369871e28a403a8ae9023a45ec567411d889211345538a3d007e0fe408e407595b20edc5718ae90dd20e3c514844508b6114422f8acf154e2b4c51e83c714a60da450a941b24a2031c0dc81bf142e01d21b4cadd00460f5c9e9838b07422adc1b485bd0fe20a4ca2a43d780460f441f78ac70b8a19aa1e3c03f0a56308455c810500de579c8bc438f876e2ba429a8ae30afe0e3c56c845b154e0f1c529858f08be28f42288ad314ba3e2456e8ab7142a55747918a8e878f1eac2288ad308b62a9c2998acf078e2adc096c3a102590f1e2998acf0dd214dc1eb8add078e28521c7cae9076e2b8c2998acf0b0a2b4c3b68a530a622a9c1f18461147a04842878ac71a8658fc5428471054a2adc1c792088a1f14dc28745318a662b3c0748531158d1db657483b715c614cc567858515a614dc3b68461154e03a46108a5d158e0e2c55b91a115ba50fc3fa476d95d20edc5718533159e1614569857f0a6e28f40908a990dd639e456380e91a8658fc5538a8508e20f8c15083cb063629d22c2c58508aa2a9a2c2c533159e14dc0748ac70b8a0f748d087e910a23cc454c45318a6e46843fc879b0eda0f742998acf0052209c7d491170a6228f2299c449154e1614563844515b214cc21f8ad28a670fac299458588922a9c29b91a10fea1fac21f850f15a6294c6108add07160e841b48ab68a67494455c8add06ae2854529838b074248dc5318ab68a630a4c0d18b8a8a1f46843fc879b0afe509a1ebc12107ca14cc298941b20ca068c149850f0f4a3ea21e3ca65246d0ede574879f07ae0edc5538585071628a43f98ac7078e0fc43c743c78fa20e2c2248acf0b0a1fcc56385d708c228f422d8ad90996462403483c70f0e3c0c51543b787ae0e2c3cf8ae90f520e9c1d08a2915ba285455b83690fe21fb43cd87f7076e47d451e94211572294a1dbc3d107da0edc56347a995d22b4c3d483f708a22b623d4cad315d211648fa8a3c899b195c7218f6d08e6133439443d78f5e2a9c574845b15b21ee451e87a90fce2ba42c284490fe61f4c56783d7101a1fec8758471288258521c7c38f15b90f5e57485850f521f9c2248acf0fe60f5c298880d0c1e28ac7b68caf13712036324864729461fee56e838f156d1f9e3cf8a288fa71ebc5748aa70fa3115456947a98f522b1a3dcc7af15d2118455347af95d2162c3d790f115b11ebea2687ab88be28f23d4cae90f5247e455347a98bae1eac22d8ad907e21bec22487a9159e28ac26586570c4e0f1a3d5c45b15b20fc48b787a988c2112451e9189159d1e963cd88288f3f444c5538ae908b611242308ad9159e1e768bd8a3c8f1f116c56c4581805616048cd477181d6054ca2c45039792140a3aed48924c91d5e93589948e232b0c21946d796ae0d5c95446d38d3e45148b046bd98be5bf44ed4395806606f4520438d969a0e541cc838c872b1af41ca839316a11af65a28dc682f701ac0fe883110661de43b9817b03b6129a355c06f2d2110be00d842f23c91aa610195eb2a5637a416646a780be55aa344c30f291119ae2c18fe50429193681b8bfc8c6b0e9c886462b9d2e140a232c465136d167612f8c068acb25a45cb90972dd6229c1ce968b2d9115760dc95eb037e2a7a267c3a107fd09c6138812f05991176549800506990cb622e832c899319ac62f44a783fa404a24cd3f7269511ae6bc8e371e9a1a7c71940f7a28e03dc52d4453894e16c4388444b83fe07f40fb88c51f96226a218c137186508463e887d51d021e5c10982110aba000c11e429d862a0a742c186ef0b8e0cfc3e887d51d021e5c11e800304310f4e15a802d23210b4658d8e1507a638d2166c2d1000a0b320cdd0af190e066a1b3c3ef28450cb622d8c5e8643163c51042c7a77e09ba160c06f0746011a14bc0051fe50a16037937e84ef548c1de91c084c7166c14b4227800a3d120a7c023073e0d62096d44d0ad643aa092cb710ee103a61f58b8281cf012c012857b0b360e7463240e5a50a5902071c057242a01bc7bf40898d3e4692040c005044101166ce80051cf61b5c483400d9da60016002813901d20014071844d01ce01141498081024a0394230845f011200f4006812d1a0234140a792ef01a2034c0488ee30ad6486c0858ca0829f03a4022800501c611342308d01011200f4006814f03e307b40f8414f8112039c01e8ca30ad6087a096c6eb065903a60728089001a0b040a7955f025a09b485296b281cf0114149800501c6020409280e50dd6118422c845f0112003416082c71bd6223407381a3037a089caaf812d189e397ca84924301d21c7c1424227865a340a073c14f0642039a072c08922ce038c00284610d5102261318089000a038c02284611bb90226022808101c604940068005058e0a4c04480e508c211645eb40e58dd606a43d5808308c21164229888d1b9e023c6814089824a038c37580450102003400282c70526022407281a90f56020c2308f9318de) (ReplayFast.packedGroup 6 0x1974476c8dd0bf6180437c8a892d96570ca9848dd9e3e35dc2fd86010df22a24b6595c31411228e2248bba8ce30e2c33890f11f961bec37c92dd258e228c548911d2236491c2a7847712fe105c64a86d48ce30e2c33890f111474ec46bb46718ce251223abd62f0d87095c8394671871653ec87892dd29964b1a32ed2c9028e30aa32dd4fd0c1d050e65281428c3319c435f86630e561b6c92045e58ac65b622d4c03116111536017802d24dd141e77995f7079222242f281f2871f431c4a741f1a7b638b2094c11f058642aa091cb692e2a38ca069c12925cd033601f8387019a2ae40919255285e034c032850703c207b4a6e91f51f5a120c0f888f90ad215ac14984391dd20e3a28dcb6f1c0e32f418e8e3a8a0f00fc09180cd040a4a221c7c86509f60e3a091c1091572048c1c3806522261c1407c8865052613ec50241f195721614091411b8512197414640cd957200fc0f880cd02360f6e1d38eb483e3042408dc11b01a204240f8806510c90e3e7118e37071e5c220f8c29300ca034c1c380f911d9048e03280d3201600fc1c3910b222615a42b58ee90236048c0df81f107b614069ad8aef16a90f6e2418f6d071e27a425a901914161b0a1c7cdaf08d62bbc6a441f19f36296a091c11b01a6442c2b58065007e048c21c8019002e1864067412380ca347208dc14700ca034c68e910b0ad61c4421c847522e204a490d406581a600fc1c38ab91d6241dc75981f10a4e046c296854f0a9a034401f80f900ca55ec7c288dd259237b2032c105007e1c9c8cc8b3505a60b3436781232c5246a452280652b7d09e6149838f21b507c601f81f1007e0e1c80580d3157241dc7598eb10ad209e492a81c51b9606f40e18ee925fa328c28083db0a4a3d4c091851b0a0e16a470b451b8b523132283cdcb089a16a470643dba4aa07146e584e5095e141c28d8fdd279a42c41ed451b9f9607143ab905c8a0f4bf40e282d3059a0b8455891da84f307146e581bd01f209b408280bd2436272c30982791f965aca13cc1c51b96070c29284b9267e1b3c091890681a70e1c0698ab920ee3acc28381c5038606f428d827901f209b4082882b2436328c32d8ffd0246300c3ab89ca8cb702f40e181c51a7258848589695024629b213cc0d3007e07c413c412385a60b3409182e1052109e61b380d31d66141c651803f24aa474428d81c3038a41dc55c91b50e2a1c7c9e68c0304f20b34a88969484f30d3492a82450eae36cc6a68d1718ba38f413c8e148a0f034401f80d325de034c0858eb3020a425401f900b174626945a0854d114513ee5ea81e589f6141c4bb40d381a6065401f8387221615ac0f28367019e2ac4ae88091040a42520f2c195020a042c05e9095243a581c0f240d3807e0344069933124620414085809309c2574432d909491bb4afcabc90da870f0e847fa88dd070e389c1d0835691bb0e842388c70870f0e8483583a106b6159c1ae800f070e11c41ab8e2907420d5c1ad856706ba003c1c384711b560e841ab93d306b6159c1ae800f070e11c462a83a106be402c1ab93d306b6159c1ae800f070e11c46598afb1f5e1e5c3ea86eb11ba2f9c47bc1a9068123d601682b5224d237615d82b71869235602388c587ee2192455c06f0735229e67182cc86cf00fc1b348a38162521a44dcdb311271ba46d7488f81ba04047dd903a911b2e3c61e83e318b9222e83d8ec490eb160c54647b58d3a33623cec7b50f39216673f91aa909700dc75d807290874bc4ac84841840a423241fc14718bd20f61498147257d15ee2bd806c906f38d43758e3682af055c6e0482b837a030c05e8cf290530bf4a70482187422d62406c06f16b120062cd86d28ffb4fcc530478591ba235444c939511b51dd679d853509bb1d0cab143e98eea0fa44b2896311461cd426e81d911251dd640087fd0f0a1dd441981b10a8a076407f88aa89a32a0c26884d32d111fee2e285790b3620ec76787910cda52123fcc6a504dd1fde0298055145d1fd600a96ba8fe705ec2a245379d6a14dc74990968fe3160c41386e915751fb637490be8fd7008c9d047e79b66325c5e38acb1b491f4e3b3911685a30b4480247d188e2477a3e3c095213d1ee624792a08f5f0bb42d28233002e2952381ce6b2199054e08281528dbf1c0c696407580ea1b7a3d5c07520911ea603a90828f4b01d4747425180ea09423c5c0750f151e7e03a88408eb701d43ad478980ea1e22389c0750e251e7603a888e8f1f01d4445476d80ea210a36dc075107d19fe93d82f68b534c5c4c54585874e4f4a29bc055212d14d60a684be8a67563c9e9836127c61012298c1050a55143e24786b72181142e425866e87af245c8f48908878f23dc4fc850b11e90ede89b965e86ff444c39f826d0c8e3e9c1bf83b707fa18142fe867f0c06011c9f98a89078e550432d8ad5061e219453691470aca30321e3c56f04da191c39f83b70cfe011c2fe860327e62a2417e860507ea0ff41bf8fa715aa0d24187826b10ca42a41e380c92b0253ac0e586db21d25b121e3c7c70fb50ede1db830f04da0dfc7d3852114d90ede1368ab10c8e1cfc1e3437f8c8e1cfc136837f15620edc1e3d32b2c7214f424a43b784da0dfc8ba86470e7e0c3c1db437f8c8e1cfc33f830f04da191c39f867f06fe497c1dbc30d20e10dfe13685fd0c06))) (q (q (ReplayFast.packedGroup 6 0x2c407280eb069608241848d4502c61a341228413264905e6033826d05fa3c7c0ea848f118e246c48c81f70e623a9c484830902f2241a1e1c40700ce02c4134826d26a218bca08911b078a23342448309120e246c1e18918878b4ff425183c50bce33da244c40701624d44a08951704da0c4439383c509120754993480da50a49fc20f454b84da379405e882b292e065430789e52722545a05dc309041202ec480854b1cd230c2160c2c10751202e058942e8f5f16846da46fb9eea02540dc81bf24f6006ca64825911f114de2cc903085230a4429b83a300de00e403980552cae0e9c78f95c88a6f0a441d38f1f26260a441d38dac8a673e0464b42918a6600e41b0856b27be3084148807b007230849ef835d0a6604241e881cf114a0fac6e587e685233f5461992c905a60b341878309052252dc9934533a83200e41ae8533018e14da299c03927be0d7499a83610ad6504403c801500aa014cb72807b21b2034c0ca84050a663cac38c944b1fc212dc92e82a31b7518363fb839680131edc73882d71d22002411445cd90161db2210c04108411686158869f2565142e2ca85970f5512662e687aa811315e434f8089055a142a210c00521d10e5e1cb8078806f00dc7b9805713dd0fa69a584992d1907d60a6826f1e76143c39e81f50bb2175cb1a842083eb3d6479d850f03ea538439e8b3b26561adc303858b0e021394068848f04de179c38383b316b6231c1f48bf108c22f4a287d4e10b4a0da428785670c0e162c2c680d116aa2d6c5fb8bed17422f4c5d390ed00624c245f0838b248e1dea287c5a50a1e16847f7450f86d23d642d281e304de22b42ff873d0a1d16861b48f5903c216940f1826f115a17fcb5786710e7a179c51893c704ce1ca4a9386cf06ca29345be932b16aa52844b7889f125e3bf449b4573801e005c9988f6686d3169439e826f04be15cc02b85a10bfe181cab483691df516862b991511ec6168432d826500f5168618685a08ae71cf430685730ad217fc53f87af27f644c437d47af84de18342b985ff0e7a29fc5ac955504be15a412b8f5903be22bc3d78a4f16fa47d4164cc7f0592241a306c36904dd15ce2b9860d0b161bec5278e67163a196c13246fb808e2c7496d457384de097c12b873d0c0e15cc77d8a392ad2005400b880d06921c047c586fb00bd203639e86710e01169605a93be8b43053403d43698e7a16842d28a110d9e08ac1b48a6110ca20349628c36901b168439e8a110d9e15bc11583691806241a1b4c3691fe51bee28b852303411226184830f00ce0bf4244896b00de43044d5899b135e07fc47388cd1d4d12261c5848906120c3c342c067119a245c48d8adf121112268cb8c92864f29fc7cd80991542096c193437986f21bec43484891146191c40683af110e415446e871d0d09203637d886906f2122445186490bfa011c406858b22ae3c7cac38f6b209e229a451c0470b1658549ec930b0c164f3c46a88dd075e0d2c4518a8a91bb551425c46858df6011c1bc858b0d0a221cac187430299221e02380431322414ca18826b06923dda342c4890df6011c434837914d6162c4c8870b2d8a1a1478f888729fe229e50482a31c55221e1a595828d0b011c2c5868526164f3caa2814c8d0b011c1d3899120aa546c34896c505463d32244c6fb008e21a41bc880d0086162c24485fd0c8e1924316895f0d0a3db432bd04f22f118b60f081ed1cb656e2244c0470086162c4c8920f178a595c0a643798df6011c434880d0086162c4c883a106f2555c1ba8489286a1a049079615178a43ea244c34b008e010c2c584890bfa0532244c60b2d9615cc3238657110e122472d8a7086f318b432386fb008e21a432485fd07423c7c40680430b162644721826b0692229c1b8837919363dda453d1df2b0e282415189151c7e244a316c6fb008e0e842c58991241e58549ec860b1eba34f4316826e91470c3c07e48698df647d4023480d88521bee136860f048e22aa36ac0af118d19c630293bf0ce21dd47f746718c0a181c2ff93bf0df6143e59d814c86d32a047ab82cd002629520d3c8a70df6069c2ff860716760da40a683690df6069c2ff86071676148c1fb851d00de31d425c914b028e1b521b4c6fb034e17fc3038b3b0a3a437a0d3c67106d220340d388b321c62ee20d3c80d034e35dca1d850e901b069c35b88a7101a09921b4c1a70d6e35dc453836904ca01bc1d8911323ee367a1b4cfcb2181069ea7081a723ee2ae461582d32591069e0d388dd17822edc45188dd034e2edc1b488a70df621a49df826490d32f049c184cd10d123769df80d086d31bec79d9562834f229c33886fb034e2cb41b488dc8dab32fc36a407180de01c41b7935886d31bec0d38b2d014a229c7e583690406558c03788ed224247dc78e83ab278a11dc53048edaac601bc50d43699f96229c29a41a7a9c2197447693830df623f48fb84cd13ce23b447e812f29fa123c33884e5277e22cc25a88c706d2069c2a288310ef257ba47ecc2b05a62ae48de8d6508c23562476c8a70ce254c446ed3bf04ca22ca453c6f90c02570c2fd8a892d96229c7e590d2914f229c302826d16b5229e2fd86010df22a24b65864704da1bec46e88ed21c623f44818bbb099a229a481cbc112062e6c5118449176d240e5e0820f08920b4c8fb8bb691fb) (ReplayFast.packedGroup 6 0x255c4b7888483e303041ae934482bb03dc0ae830901de485c17e842909060b6a0aec1bf03723aac07780bd017615741d740f7837e00ec52d815d020a03bc90b83110f7206fc01d8a5b0a622b940298aef038a03dc5fd88af1ca50576077921706221ee40df81b91d5600ec52d853115ca014c57781c52136394c859825d250a0ebc0f840f7a16613ac715405381de00ec0ae876300a6120c0ae826d0a5600ec57780ef242e07140dc81bf034609ac6c095092992287c14e83af0aba0dbc0608097148a11fcb6280f6853b43049668b7916422dd45998b2b053a2cfa029c26d01de444c214805306eb324c486415d84da057429081bf037200ec577815d15ca296c0f6837502920aac3e1437584da0dfc2fe860307ea0c44ac68a8304d6475a0aec26d037206fc50f803b15de03bc09f815d06ea10a41e0855d153e56cc1c143c1a42e0dfc5049113038a00ec1e085d72292263c78143c18e164d121bad21706ea46fc504437589060a4c0e283750aba025c04a870b20950dd6136934f06e9057613681b9037e287c0779217038a03042ae8d8114124d3c0ae848306eb0ebc4d892cd0b59057688996ce81df057407781c52a9505760ae810502ba02f408481c50372436406686b101de06fc01d8ab50aba155c53442f7819a0eaa0aec52b00763604280890681df00ec0e280ef0836184c23a80972d8a0304066815d159a239c17b842909060dd207bc2a311fd03be473803b01ee43a407782f79b0212fa077c1b9243600ec07b81bf03e604840788429090603bc522847315de0bdc47384b305fa0b6e48d8909122e2474960928081ef00ec0dc921b037e29140f988e701ee40e424684bf08520b6c9fa91bb04dd0dd615196c885b703dca5c848c81ef06e490d82db037e29144738e7b038a11dc1a580f7097e0e8402384cf06de0dd42ed83cf0b220f0207bc03b0372486c57781bf153e1beca758a450aba05240f98e7b038a12cc47680f72d5643843908c030ace24aca26856481ef15740df803b01ee09bc20b837f286d23b612e928491cf071443248e38f76011a351c6a31235235651988a085af31fc2758bf3124e36346a782d719e122ee500891a916315e453d48ad9c7a385c65e849317e10f2e15083ca875b27dc1d68d7691573d14002936b1e8a001413691eb04d63b8c5be85550a8e1252452c0c901e10a6e34f8cbc80130a6c0044875915602ea032c3f900c9124e1ee887482af124c0ab48978b063b122ecc16119ad02762ec809c84eb1c5413a44978e3a125a20dc1e10835027e2ed809e8a8f042477640278a8e009a3fac00f0fe91fae01887ea8b47005c5e642ab84da0aaa245c48b14b50bde2d182f68d174e4488f46759852311a326c3dd159503f62b680fc8ba71adc77744fb895e2bca27bc26d13b101d631d8074876b13dc1da44ad87aa40aa24bc7171885106e0f6906880ab17642e940539f6a014c02a8015112d0bce27d96c880e701cc45280e5874e228a039c07300f609b413482f315aa12ec94e80e51fee0da49ec42f380e601eca44807300f609b47ea8a27091e179c20d82f30c2a125c45684be892f246c1698943051a1934493893727b6495a179c41b00e601ec134826d1faa289c24785e705e61d2467b42f3891e179c179441b80e6229c25642f392360b4c83889430c9a249c49b891f27b619d4b7c4073874a01cc1798a2705a601bc7b4841b0e864e0c8388a6c88370e9403982f3144e0b4c0378f69029a250c3a3864726d641c420d42f3944e0b4c79d806f1ed221fc56a814d0e8e09ac323834d214e077c0f08497065e2a24524868b1fee0bca24bd0db05a6426424b48af84ba09ba32ed38320cd106e167865c80e701bc01a80730fee2b240718f69286230fc20d4497941e125a456ca2b20da5852453c7f71d192296451806f008d228e05d807a913f5aac137488788e62a22434c6d5117520fe36a88b082ef20c441787791dfe05dc0eb81b090572c8c4954817839e238a3c3c1cf0d0d09961328ff48dbf025499e46858b0e160c71e43278d0a1cf45fd939129ba4ccc19382668d0b1cf46778f61039e4ccc36f82668c5f30bc6bb411d80661f1c08e86fa8c5347dc1bc45418a12538a287c023230913466348e4d08c237aa25ec4bd006200a45e944bda906327a254c7372a7a1ca2251c401080619c42944027ac3e2e7c0138bfe891318a431286272c164d02229c011002a2b948d1441d80de3c72209cf3b0a1d0f0e7be953b0f0e553c0f94389870a12cc1c442ab8c52189c96942998c3220ea0eac4c1223105ee397829909523c0446381d502f622720eac38b017650941c5854103a90a6617e83050532246ca44889c85331cbc254806b2526040c57a882d1066029446387cd0ee6129c0ec81db0c2e04bc14c82ab15a2433c485417b895205ec9494179a59220fa0acc737165a3fb20a9c2070a3e072a05dc0bb000a3b4c7a284068177082413682fd069609a405880bb12f605e446683c310ca10745818fc7078a243448d89192dfa2d5c3988365102e244c9b0815302b10f161738a8309a20fcca9d43c382f20bf40eac26d122e243448d891903fe114a05dc0bb02f30c3c69240bb878602c4075840724ee3f5413688cd02f243041e283090176075448384bd1b7a331c15a8c6a878b09b434241d5880e09b4466817904d2)) (q (ReplayFast.packedGroup 6 0xaae33e8660853b1fdc84b42778716043403d8b56821b1f3c1c580bb021a137413b428590f624a4775410d87162d5c05d810d050a1d041a64285871602ec142428b84da4efcb5942859e7609de1c584bf0f9d080e14482ab114107761668310808f01c4023419d9ed62d620c3c7431659055e1e8853c81e70eb435b891a818b00d41cb80bf959225ea05ad14f051501c605a826d27b202fc038806f018a4f3c2c583ab01e60fc41fe829d02ae146405541578e2a3c1c25140f384da02d406293cf0b161c7438a871f00de01c45ac81dd017e3f3c65f945701e609dc1fa818681e701bc05f826d016a03149e7858b075601c45ac81dd0e2a3f3c25c8377197e1c740ab83d10db20674101828501e62e5a142c06f155657ac33f82bc840701bc38a8fcf07a21aacaf280f38716051c1498878818b01bc0388b5903ba09b405a961527b202fc079858b0756080c14282f907ea031495d837709c10be603783ab1fd60a7465f84de850b080c03780bf01e6162c1d5807116b202d413681dd2c2a4f64a0f827707ea0a7425c836f030f061c9f4420380de02fc079858b075616340388b59016a09b40ee93d907a20e2c1f883fd050a3fac14e84b9197e11dc2718529040609a4afa82f881e701bc0388b5903ba09b405a961527b202fc30585d701e60eac1d4839b15023e9c200829d1bca14a21d4c06f07560ea43e892ba875302fc03783fd0a223fac65f86d0873701bc05f80f3075609b405a930b0c16175ca8b807116b20774b0a93d907a20e2c21d827707fa0a147f5829d097214a41bb847704d208c417cc50305f2250c5f98c6c853b01bca0e820b2b7509de20080c7053903ce05a806f00e22d640ee80bf07ee0fec1aa83a104ee2df4432806f16b212e45078feb050a03cc5f98331928635fa0eec071291103ce28193b6818712cc35b40bf84da183c05ad3bf00e301bc1c5826d01f20a5c05a80bf0412030c8a88a2b0b4a01c407584f704d20e6c2b983b1075630b4118932f173203cc37c81dd2a2e1c9c198852729262c946048b112592246c26493ac86635184b358a6c83bb09b48948d270a262372079c0b50b4a01bc1cd939117f6545caa99128818721d41fa80b50b4a4c7ca8b40bf84da01bc05a80bf14562a548238203052e54bc43a85a501de030c05e854b2252041407990512d2a1aa453640bf80de4e1205ac06f04da183c05f8f29016902fe136860f10ea444c05f83f5052e0f041bc86ab03ba2a54082810b01620ea4a8b80f306610f06136860f07fa21d21d4cdaf06660b34184966884ef09b42c5911306020fdc7f58cc483bb0ea4136860f052e13941bc86ab2c2a2a54104887507ea02d4082864501e6077413b43a989ca219427c43839b4236d459e84d9192d0a76b478b9683cb0e041c1856f2825076608f90aa83af20fc4c541cb87a2183c43d41b7875201cc1d5418780320044104806f1ecd060eaff85410859055e2c69582827b2df481940ff89ca03fc0ab94e1027a3f2c48a84e9122d055ea4681e4827b08140ca904f01de072a07fc3d111a6142407f88db09de32bc46c41339fea40a207fc3d12b6d02ae0ab88c7122e07ec2728187113a02ac28b890f16b604e409980ff03b2037498e89050e6a09ac48c413383f61dcc419829c8157061c44e81570982231c48b81fb09ca2474397901f105a20bc4198f0510063bfc436877303ae241c19c878102660f0448784f10cda04f47a0870f0d823ec40db81d9030602ac08083d7120a103c7f18910881f103c9119403009a1d4a1ebc8710f5a094a1e0c72f175642820ebc917030e055c29788c7123a407c4178eff1062206c0fd84e5027212847ca890b1e2e1b640cf906328c64c9c4848283061e05547d08067259a2d6425992e312260fac86b8678830f055c463891703f61394136820912323cd44178eff030e24740eb890702723e544858f170d124c9a0ebc91704da246439a80f9118e07ec272833925b204dc0bd8f8f1d82029448681d702fe0a148e393c1094219b47d088731025061e48b826d12321cd428b890f030e241c1e081d713e60bf49df4187a77e0c2417e83d682af231c27289150a52055c0c3889c878304dc1e0931c830f245c13689190e6a061c2508f83105e3bfc82c83c1814a0b6e9df8209017610740584157922e139429383c112321cd47d5883310c6055c2f383f121ca430c48281b18e0e24420abc4e5122e231c48a8529078224647d588330ee620b441188311036105c48b891b093e24647d5882f1dfe231c0c381fb027206c44168823100620c440d80f902ae244c20d81db0ff211cc21382db098d11ce46380a70156246448893c1118244020edcfa103b63e3220dc8cd259a12fc03d8b76882f03e40ab8913082e243496684a703b63e8220bd3ef267d055e279870d02ad0f0629485270c0a4df216dc6c7296e242a14ec4a10a8907c639b85230d6654f46774149a69a47146e54121913636d207bce31196a0adc6d640ef807603dc6c080ef21d205246fa9217038a497465540f7807603bc90b81c5037206fc07b81210182025c522870b08fe3aac1d790c106ba5b3a090c03b01ee43a4002812101de485c0dc81bf0aba28941d790c1269e0c244ad415d9eaa255a07bc0f7037e06e4755805301de485c0e2803b025e0bf40ae90c103e21574879934f12a6) (q (ReplayFast.packedGroup 6 0x2c5c4ba861683bb03ac1058ba92b7200d490641cf8d9a3cda0aec04716b10496161946a822747ac9b2410188e2079207ecbf12a9a2e8204ec1131969014e6ed8cdf15462d22023c05301fa41b404e9151008e0eb402980fd1f9604047fa8f1f09620494459827704de0e041868caf0ead049608083ad00a6011c04e80fd1e3e12c47fa8fcb01a228ac1878caf028e10cc5c8410180a603f47e583ad01a202748a88a2b008e08344328f1f195e43c41378101028e3db418487571cba09dc45994f6820301ec08092cd162104069b7936703b903f60298865013a014c07e87410c1e040435795830b161c6c9ec83ad008e0fc4137870707020b02080cf1f00a503f604e860f008e014c1d688652a660fdc4f6807b028e4b2435e409d808e24341d68053008e3c7c247886521e20a5c03d826b275e4ad4b7582b7259a2274483890503fa037418783090202246c0928908808f014c02388c500a602743a2815d075a3c7c21480470742162c04084b5121e47d41b18013041a191c07e8311059a565ca9b96a31ef6231c44e8911122a04e41da40fd813a014c13580470b161d1478f88650c8e541417383a108da03f20aec0470b16014c0ae91af20da483a0aec053075a219413593b511c503f6023858b00a63c7c43283f71f5a020425a84af22be45bc308868f01fa4c6c536409d875a014c78f8047096a219402ac3f704c9014e0298055013a011c1808a8306d20f5c307409d875a01ec02a8053075a09bc12f825d06920d2c04e829705fa4b345b588cd061e0c34122907326b60da43ed405580a60eb402a807304de057402383a911964eec01c8f691d4905761d6807b00ab014c0e7837506f228ac0ae890706920d2c14b8c0326b601543678c811cc6047c3918fb305c20bec0554379852e372c483815d875a014c187814d097e05721bac1cf00a6183a0e7c379121a014c48c83ad0bce073c54d83f506e9073e1bc890d00a624641d685e7039e0fdc1f8837584de09dc38383650801073e1a48379121a0dd4029840f039e090c82781cd0322563c1d68a4d113e5202207c053075a103cafe877b1f864eba207c48f1232179c2c583ed289a237c3c2889911b61c1c100938711910de61ba848f00a60eb42f3804706aa0e842c583f707f609bc1a490af23aa1e1446f868b06f10dd61d48375121a4d1c9a743758bce0eb4029891906ca10041d4837507da014c1d68fda8753014c1d685e7008e0d5418083f707f609bc38383a906ca2464200c89d122e244439a8efc87530eb402980470b160ebc1378f6911ae3a9461f8f6b0d0d0e6606691f50f0d07fe719812322ca3802029c053061e014c14b893a82bb43049668b6680a70a5c1d6815d00f607fc02990c116ce03dc41540538c8e192414b839906fe014c14b881683ff014c3238649052e07fc1bf881707330c34aa48bc283ff12fc0aec053052e0eb42148817008e47d4302837880a70eb4323805323ee011c03d84e505fa4b345b58b49121a227448b839903fe1fca029c15d0c6e02ac1878052858309dc486415d875219240ae82c1008e26442c583f7080254142ea868d23c246da160c15d07520c2408d415d87520a5c18882c102ba17542008047081e324c4ad440f875205742ea8401008e12fa200c58b1f49057632482970622565c1d4872912361004582815d008e26441fb852f09f612e20aed0f104ee0572200c26b0c92577414b82c1034a0c441498637075a4c4c5b38e2d196a339c6aa877685830eb416043a98c920a5c31b83ad0bf6180437c8dcb0c8e2a241d48c7d18460c44135959705ce5a8420082c180e601ec6db82c08803069450484b91c5a32d49a7877719cd0f5e31483cd87ee0fec3c343c181de051a1d6c07101750d7e19c8430864f1dd435b41f1a9c20eb41af826f061a07c4361836883e30eb41af826f11460d246c082970bce3f2c39b891903e2123c3578a7f064e13942918a611456185412d8dc5208e300c49a4327a7220c9c5e580ef039907c67e581f1199e3fd476a8c9301ee24aa1afc3c1267e4cac0028f4500f64cd41af870503461b741a484531a723bac1c78b6d16022d242568b5e87830f048cc8737234e3d2c99f87050d9207046019453266a1c149e984e5267e05f42478829090604bc39b91a71f962b94a358d3928e63bac4f18fd113a90f06a70830d1b023c4453643ad8c6e360402943a98c0217ec3fe42f785ee0eba1cdd28504ed09ceb3c864a82f32fcc0bc42038dea241a0bdc917120e24741cd890a8237245c483891d02f62432029c9190236014c9b582fd1fe2241c09d84e5122e05fe48484a11fa1014e9b582fd04d63fc4102826d00a607340e7817f025e241448b889d12120d1c06e8201094205543d44053840a3fc49b582430e7e080c455805314d9090e102884101de3d4208dc91910ca3cec186826d292601ec82a8fcb04d6081439f811b120e0ea41018243071e2524139893c84871cfc1028f3b061a080c28a824320aa524c1d683c08407080c5434243a0aa090c04b845287833ceca4983c106fe402caca43c1a57e3fcc04088fa875b145482a8ae5038a2a4c9e99093173a090e1e685df0ab1046e39f811b15ca08b499b954904850ea648e83351215046e39f826d0326303c1bf91752a12192c865811a873719b43628335211d0be69b492371c71) (ReplayFast.packedGroup 6 0x337c2cd824d0d2230b411f81d303aa376400084bd22c24c24369879104ee18dc73893d900a6111488e8dd48003011c6b38083193e0ac40018cff04ae337c12686911bb6319c1bf93d90c1e0fd4392800122c24c243c8838b04ee39c492380528003000c67f825719be09340418c2d1bb6327c011800116920e2c923827683ab000c67f8a950106327c0ea802d097a10f461e41d5808e359c0418c9f0562376c0018cff04ae337c2cd824d18ce30b48b093090da61e441c582770c6e39c49ec860f00a60fc4392924683a7011c6b3800319fe2a5439b84a90e0220a48718b5b17a502e66ef8ddd1b2e1bac0418c9f056e161c4cb96d927460b2c2b18dd50cd64d9c77584cb10f5000e0018d9680ff22a448d4003800637740238d67046a020c64f82a91bbe161c03f86dd1bb622a4a428c61177e1e4c2b0864f1a621d442dc8dd5071609dc9b38c631ebe32bc176950b29f643046eb40b380e2053203fc0031bba02cc5e98ddf008e359c0418c9f055222a403f83d10c1e09b41bf89d3132e1bb4169843d1bb101fe0418c9f000637740238d670552376ca4287910fd23a0445480b317a6377c05c83f507fa37346ec920b2232111469884c100fd02e6307837f137902ce0418c9f1bbe161c0018ddd008e359c1548aa5005247f43c887990f2e1e4c740876b10ba1f2c3a880b31c123d1c11b855f0ac6172c2e78ddb115219bc2da872d0dda1eac320886710be1ffc78283e7228221c416c830681670c4c0598083193e377c8fe87990ed61e443f480850052000c6ee80470c1e24641e880b911e645040d18dd91e760fc42768dcd29ca186c89a40b38106327c6ef91fd0f261d4401485870006377402386371bb622a421485b50b365a1c66f407fa6ce3752001c083193e171c0ea80b303a62d246cb821b021208746b382a91bb6521410887911d0208f47a3800300fe37347fd8dd90dde19ac19f83d103464dca114c65122060cac812421d83a62d2410d80b301de0eb210dcd9703aa020c64f8bd3097a43dc74087911f5e377a0e9cd9703aa074c6b38083193e0aa40118583042a1e5c3ea8ddf0dd60cf210cc79d04a9074e0418c9f004602cc2e385831b2e074c14982c3043234c46ef832b0f21074e6ef80b303a62f4c6cb80ef0076020c64f80230b8e1f7415b8791065639cc69841d38106327c0ea90f71d021e4491b8dda825717c430c85b4816730f46ed80b31692020c64f923703aa171c3c88e811e8e37343ca88550f6e365c6ef82a7089a3cc46988dd501fe197c095949f1bb102ce61e80b303aa020c64f802d0b06365c15a82190f223a0487b8bd30066171c11c823d000e3d1c738874d05fa376c5578cdf049e166c1148a7703a601641cb41d38cee376c0418c9f005a2a946e1842904ee211c76e81d30e6240ec40388090f8a1c4c329908a8167020c64f8c3d005a07542c18d67055e08643c88e8121ee3d1c5e98dcd1b2e042461e821b034606b4059850c8437020c64f8c3d005a0abc19d821883ab0c4c10d821d03aa0c546ea8ead01060b4a18acddf089a30f20eac083193e377c10e8d6705622aa43ca885503aa2f4c2e383151b2e3cc407f92011bb10c560418c9f1bbe08746b382b1120d087610d81d517a62bb461e8ddf04360c4c2268dd51d5a0c24888421b9a620c546cb41d59bbe0c4c0418c9f043630f410e8d31023e0754161828f0ade15ac6cb85e7056e1bac4cc834b15b5075610e8d310106327c01480a50b8e160c2f38aa51ace0ac410c8f2f0f221e5c3ca87e910ba21544408dd91b2e0c6437593290c3a10c49d181d51ba910c634a869b0d3e1e9210ec083193e526c6cb41d59a864d9c6e68eeb03a9086e0418c9f1b2e209c3cb87d505761bac47b4181810a060491740838436020c5e9821d187a14ac454842da912246a10ec08317a6086c2188b491152246ca1285468107020c6ee821d150230f210ec21b01063774513821d1691020e6cb821b1ace10b44838083187a207c5038ddb115215d46988ddf0ca21bac337886b1d02002487c8cdf2c1a33fa041c21b1ace365c2168907014a04bc3c38ddf059a020c2268dcd1a863752218c21b043b05b46b3421b808e001473d8ddd1e8a086c10e8c3d1bbe2f4c00880130ad215ac6cb8787010611348de8dcd1baa47bc916442d855a377a214cdc31bb609dc29b4045808e011462e841d88c238f220dc6b711750f6e1ed909e881f13f433692d5172506ae0d58b6882030e84080439988d2476202ac63500aa0e643dd840f17f1015655c91f500aa103cb864055881e01548fa84179c7638942268c5a80ab105c207802323ea0e1c0238ff5071601c420d863702ea083c20791f5008e436cb8592b30d22015220dc0230afa083c86d8edf0f261d448b2855b1ade1a7c703440f8b160d8c009840f083645bc8af84371df2221a20dc40f0b160d8c00987390bf6191cb5f95750d9a308a207cff500e2162c1b180131456103c21b441781fe243a207d41d096614d21ebd1bb207e0a6c48d417582ea37f21dac6b7140231fc4cb43ad806a50c41cb43a999c60b2a1bccb3d161e46f458042b98d760a7c6a782b918350dd612d964a86d3187473a430197c238141ee8dfa85f700540088396819f00fc06741a183423aaa173c5832bbd0a5e2a68bfe84cb562c5b64245896a53a47ce41e58402))))) (q (q (q (ReplayFast.packedGroup 6 0x11a487741af8436389c9a98a731afa04a46a640f784261e443f485d1045244646a684c102523db46be93530435002e71c800b049a095c5518cea801729c4125400780ea038c0218c210a024f4c1e8944d0ad615a42ba93df0366101411a80f71c7a38d465d8e3923fa06bc01487910f2e22f43ea80070016021419f8d17062644ec7f4825719d503de0718c2100864f7c0d9870500ea14049e983d1289a15ac2ba80f7197a32dc65c911504720c4c19f87d50fb2215c43785f70ac611143378cb30d3e16f47b696f3191508e60718c210086140403a93df0e0a06cc07b8cb7222a32f49e9944d0aea15ac11a840507a23d3c63d83cb0fde1114641801f196604a458f8a672d3503de9e9804327be3084a2685750ad608d420283d10ad24da47f380290f221e5c2e387d501ee38dc71d8d19035e22f419f800700160c4c7f4913b04ae33b207bd3690f2e1f543c8874d27a60f4476b86371fce158c2af944d0ad6318434882390c4203da11cc043025a3d747b6846909aa42242178049047238cc70085b106d908e60d78340846b10141e88bf117d62e845f68bef155211143c8879517ce1d3442a812d1eba3db42fb8be108d20ef42b190ef18c22c044058bf68367010c610850127a60f44a26856b0aea4f7c1f781b31c7a3a0c71a8e15046a345c10987910fd2446422284c1046f3db4713423580864f7c71a93d31c7a0fbca26856b0ad21114a1c8e2683674f4c1f7804327be1c1403a8c210a020f44a26856b0ad215d40d98cbd07de32c465b83d1046a31ec11b8445196508de1f79438846b0f2c2618e77190632cc260812928fe07620d9caa91dae1e5442a85f70ac6171470b82351c2501d60218c210a024f4c1e8944d0aea4f7c1488b3d1b6a36c464b8db327321e5442a807503661c146d78237178e0fbc7508da4846f36c46d98fe70ac63b5c11acc610c6e1a4431041b387a20fe41f58bc72b32369203acc21192e010c2808291167a36c49cc879510aa1e643b587910fd2008c9ef8db31b6a2a5c9e983d1289a15ac2ba812f0dd236bc1fc83eb0fce2f1c6d285110926348404394031d963db40fc8dab098a193c0d990c90efe165c03a421d97de385465d8a8d03464eda10dcc610c9e2f9c63080290ac6193c3358e26829f38f45f88e172b3232f2071c0e3083503de71d8e33088a3892071c04701c6010c0408f1f029e246c1ae90c12e1e0f4407b8ce71c6232d47168e2f0dd6199476b87fb0c6e383c31083eb0e0907568e98836829f011cb0e933f0d223c7c040814f03aa086c07b8e31196a38ac3768bbf12720b0c6a3421b9daa084634087430d6507566d68db508a236ba0a7c04306c215ac2b3835d0d22020407183f903aa0a4459e8c971b5a36c40a78cda83ab011c1e88e4103aa14644518f6d042252a485d8df502c255ca0eac047075a05148bc8df50421038e20d804306c2159c0ea821b1fda0d7479c869107a2038c04080471762084407783f91e9a15443e442118d22084478f8ed4843749c4a549675061616f2108c0f71c622d9c65a8e2f17d2008c37585e516e50756021835d07a2106c0408047044a246cb8781d51e3e430407b8e31196a38b47178be90d321a4c3758b731dae171c2e185b11a22094412b892083ab106c021835d123603bc1fc8ebd1bee3c7c3e441d396d61a7c59b411d882a0f3a083c5c7065502e60238cbb0dd6320c1e58c7b04ae51145978cad009a166445885bf0b8a3a64658913b020e47c41898cb7081644543eb836a81070ea42de407f96da57a459e40539f523b3471c40338e8e09ca001c0011bba020c64f803317a64da43cc876b0f2239c40e98919185a376c0018cff1b2e014c61e849b092637346438ea31e9e093466f83131d160f4c00385ed28e1014e0298d9700fe00046ee8083193e00cc5e993690f2e217425e8c2d1bbe22a437580b908524e8c5df86b71baa5b7c69840539b2e01fc0008ddd0106327c0198bd326d21e5c42e87911ce2074c48c84bd1bb6000c67f811d058634c46ef86eb0ca22efc5d985ab1bae43246e68c87063648a4029411d920e01fe0418c9f1b2e0adc6ef4053800601fc67f40338066365c1498083193e0aa415a8d67078230f2019c00319fe376c0418c9f00662d249cc87911ce2014c2f18083193e00046ee8d9700662d240118dcd023a449c6ec411d9b2e00046ee8dcd0b8a04741e881d50106327c0018cff0066376c5a493990f2239c402985e11bbe4cfc59a8211160630f42268cbf1ba908466eb83b1218107560008ddd03a65aca08ec083193e00046ee80331bb62d249cc879510aa3cc46ef4053800633fc5608e9900a500ce0018cff012a000408480330f8e493408e81a3187a365c0ea83ff037a070c50b8f69003507560418c9f00023774616800319fe0fcc7a78dd906261bbc1e94053849a014a0e9c26b0c6e00040018cff190e1d1c325967b000237746e685c50106327c5e98eeb28dd01fe126825700a50006000804700fd000602381d3265600020e9c047270500066ed8083193e011c6b3800319fe319c00087432152429c6438729097a00543d194ab1b8609dc2d08dde8003377c0018cff04ae337c1268691008e359c54a8ddb0106327c15880011b122a8425e916126121e441c58e711d6a014a000c0470d6e359c0418c9f0562376c0018cff04ae) (ReplayFast.packedGroup 6 0x7546c090ab03ca011c18686af15ca321446a81f32dca0654204953b26b624c20f2d42503ab3c1c10280ed008e06cc88481f32dca06440ca84bf09720e841bb887b081257ac4ff8a031c6d06ce23c84b881db081c3a488e701da23e479d88652a663f7c02396e5070e3214174830915ca54ec40e40ed9e760bd4a9983871e7603bc02387491fbe06cc13780ed01ea0f2440e41b39e76011c3a4805d036650248f6864a836712bc44840798716563c03c81af9e7612fa03cc38b16b200d403c805904ed063603581e4824b000c003800b018603cc09287051e765384055412594d60bd417e937d233205f4097889d04de0d2caa994b7122a0494485818d26ba0d0c48392c50612246c4848a4703fa12940aa95c71221030e2c580c31f5a18148fb8bfb00e2011ca7d814c81872df402380c3074e106a061d1f710ca011c5ac8083808e0e84889858b1f5a01c48fb8043010605342fe862d0972257cb6589eb0cae51fa041c99123ee011c061932b0106136c0ea418f8c0a0626038804703e903ce07980470146246c023818f0d6d03ce079891b2e1e06240408c971b66160c1488b3d004608543c8874d01e6246c54b838b074204a46d88da11b6a4d6c1c1853b0cca16648d586990d2618e4864883b1fb2170c2e6418985222d646ad8291167a0e2c1d08db11b422df464b80230f5d04862bb8e9d217d03ce48e8db10d220a4459e838b0242325c01180f3075e0d6466d87371852399a079c291074203ca090c08129a903ce3488bb08017001c001800b01e60624090818f96fa0e9c59e9113178e007c0238d5b074236846d8838b0f5e325a0c4c003000e03cc1d083a700161b740c784b3096a06bc0d991f503121974995961525762df40eac2a308d506ce00581d4831f002c0c781af808e07520c7c003000e002c5be804303aa01c40a6818f26d64eda0c7c6dd029f4dac0bc40f3801603dc079814583aa224c6da40f7808e106a079c1d51b65002e003800323ee002c0a280f7010203ca07bd1f71c5e03dc70a80e91c4e10fc71e40f7a3ee32ec7178db301ee1b7402183b3029e2fbc1fc81c5031e03420a7d1f71c7a15f491c87930ea200a4570838b0dca1b8434e90310a16156a0a2c003000e002c0a28081083505168fb86dd01ee051403383af029e02e42bb8043043606bc7b883eb01d215a47be821d03822a7c0d986eb197a38a45f8802305f21e443db822915de05cc6bf4229997a4d746a7949b230a501c68c831305aa3a7c732836f0915087678f852e843702e402181a322f24e240d986eb066e32f4714850f1a9d06ce6da843f1b5506be45686eb178e36942498c96831f14bc2969179286232742fc414f80860fe4a4e81c50ad214bc29696770bf207748bd94310e2a3bdcb244145a3ee01fc037965c81ef47dc71c80e39b621bac71d40b99b5a1bac71840758b8e3432005c003000e01d407186eb01720e841d3848f23ee13941c58043025e01fc5738e3b1c0e15dc0a28fad293a3dc41e88bf11c2e007c0058cbd010235fc07b8697234a3a1c426867b1a32098c7cc8cec81ef17140438859081a1b9c37186eb01ed0516001800700ea038c3758e3b0aee0e847038ae7074e47dc03f86e70dc602e424784e5071604bc2c78cbd00464acc18e853b0d2e18e407bc6db1022119a071c0b900ea0e841d3838b167a36c46d085770b3236d4071858f192e008c9cc92b30f22198ca89853a81c736c4021949d1ee236942e280e31a5604a40518bbd0a65038e5e38db51b6215dc328883b20fe1e440518fa91e46325a05cc043052607642808081052901d68fb8db300ea0a4c0ec8d4d054238f203ac3a123ee38141d38b6d1c722b841c5807507a22ae40668cbb1c7a23a41099297256614ec37086e50cc61a4c3c8818f0f5501d61d091f71c0a38e41d3838b008601d470a8f7107d6163c0668cbb1c7a4a5c33392b280eb47dc71c80750af238f203ac3a123ee38141d38b6d008601d455c80cd1976002c5f74075874247dc70283a716da38e402183f917de002c65d8075177a353203ac087003e013403a81a30a32445c3b3874d22a643bc1cc8e2680eb021c8bc80751c4e0cdc8a987d280eb45e40a28e27022219543aa400b809a409c54681111d71001e0018043289a4f4c9ef8c210aea15a42b583d10a0201d400381d507f20fac05c8e3d17de32ec71c8e150426021c54687910a7e068c19b8e811ce21edc07c8f47053a345c5b6800b01c63534a318a73046d038e0218129043a076205cc1d50dd632f45f88e17115a00a432681a3066e14447b68e29230a4e246a74007800601d40718043184214049e983d1289a15ac2ba856727be001c1fc83eb029e03dc0d78ba1197232c473c85c5010e102c798885110ae1fa442e83bb09823db4659864f27461a4434f8427191604a440584bf163e22c428f8e5d003e1e3405c8c76835f000c07180431842140403a800727be4f4c1fc80f707a20fac0a784e5289a15d4247812f15521e443ca87b7101e21542fb85630b8217142e18c61158a384c34886990d3e1a4c6b9879f0f1e04a440a88251a7e12ec231811908d229cc7fc842a81ef010c9ef93d307f230841e883eb029e51342b585690aea2fbc65d8e391c2a084c54680870f22068c29f874d1ce21edc07c829d16da03dc68b800b062606bc0968f5d1c0a)) (q (ReplayFast.packedGroup 6 0x20c6be89a126a6246a022c081011e39ec022408f9cf60024040800307c600ac002826b0c6e4184006808f0b8e08dc5ef408f982e118468c40379f4609da004c037001239ec047400997ee0022047cb8f09ae030a01ac0350c1900de0048bf7006e030c1a7877b17e200dc580804717de2e84061834f178e3ccc15b8e950f220f4443d8eeb29ee350c0478bb5020e2eba01bc0471742030c1a788a3178e0e2c0378bf11d2a118443d965d171d002607e8009001a030c1a784bd17e21184a7b8b8f006a43a4149830f025900265f680c317e203f406c8be9069e2ee40048ba1006e2e9c08c910f176a11845c7811f058a419208cc38b224609da004c0c317e200c4158916121da1e445f083a502e2542c2388ba70012338c5da40fd81b22fa458080fd02322ee40b68b8f018605cc5f5845b17e105ce5f680c3069e1dec5d08bb9178e0aa48c987930ea2156c31b90ed17c22724a7b83d12dbe43ac03482cb0ae215ac77a8609132d05c6a7880c2823303f408c412d808e2fbc5d0899705862f1c5da86eb1b0504660618b01004a0d3c3bd8bed17e2011c5f78ba1178e0adc37590310ac25b6207ec0c3069e2fc407e8119171e1084a7b411988c2030a07ecb01177205b45c7891b0082030c1a794f721d236048bc40d997e21154061cbd301122fa40618b8f17e203645d08587104e1e4c3a8817102de2ee4580827317da1ed45f040d996fa2f4a061cbd301122fa45f880c3177203641908173160103665e380c317720ab40448be90d42002c003838b174231842b08f8117d9030e0058bd3000e030c5f7857f178e02245f480d917420adc109879710ba10fc5f385bd05862ed43288bb317d903665358bd281132f4c07e80d91742163c7918bd301b22e842c780fd17e2001c1d08be1074e2c045f68bc700162ee404490ad090903f65c78bd301b22e841908b01010205b45dc40d9841e2f4c5f680d901fa0a4c0ec842481fb2fb406c8bf1053e2f4c12a82a1171e166414a800681b32fc414f812d17ce193c2c3820f17a62ed407e811904aa2e3c003800b01862f1c1d383a117de084c6308b0117c21e4434c8023009a21f429d874d230e46143ac81fd0c7243bc0c5831701b211f2096cbf10b0e083c5e9842317da0a7c1518255171e001c09680c3074e2f845f78213160216643c88793004621f4150874d0ea2463caec8bb485470a4c2de842485432fc45f6829f17a609545c7812917ee3e0214fc38b000e2e3c413879117a6161c2268be708be2fac07490f117c62fbc2e282a1116e0a7c1e8925085433aa42388ba719c6166c8168bb4853f0e2c0038b8f17a6117c5f590f117de209c2268be701d22f8c2e2879510aa3cc45e3425597e22f4c22c8be9089a117c5f38beb04aa2fbc1fb805484ab2f4c12a8edf0f2215f422f8beb01d22f8c2e282a117c23aa45d3859b053e45ca150cedf0f2215f42cc92b3053f199441d429587422f82139d42d074602ea131c0830c1d09560978d9b00420c84580408384aa01cc041838b04c6162c54d90f1289a1e1a131c26304ed020e023827316b22434041805484e7098c1d5890c84c7011c1398263052a09541d083a5092a020c8af80631aba456c13982950106011c12a826322be0e941d0849500c63574b0882f2852b09540238263163a0a5424a80550b1651341e6429d80f2051a131c25500e65a1c3248255008e125402a83ed04c509ce12a80470c02181439c85fb070e09cc3138295092a018c8d89568852b01cc12a427384aa18141c3804704e601cc24a427384aa1804aaa91b11511098ea2881e30699095612a8a2702b909561318083008e0954169826d1809095602385d2829f15f4ade40838bfa180c04182550c0a011c0a7408384da180c0418273008e12540db83a5144225341694273810606dc32486470c06011c2d38e6727ae0b2c40f82cc810709cc02386b7074e524c1fd83f70c0a2df4041878684e718141aa804716fa4dac9db817884c709b40238fee84ab011c83742519dce34da057c0af11d5092e1f580e906ae4a6211fc4610892315211ec23d053e1efc15c423d8a8630ca11cc6eb05cd08deb7584612df908d6001844308b60cb471490eb147508a61e88067073e08a41c38301045b03a436b422987a251e407483571c41087671384451c69086e5d08cbb07ca32da103cc0103eb118465e41e59c0a4a1467541d580de0e2c07c9007163e4a0c63c41cb9f8215220d9c4a1081d053623a81f301a615c45e5410f9c9603b62d8891a80f3043c0768269250a01e40f481ed00ba0414075850305ea53840a684b917e64a74198414d8e8652ac35a410f81da043c07781c5037e06e401d852b00f22a7c048855d24f643a49b5826f29c25094783825d0e2a5a9c8f282d6821f043c9b58079021e5384076826f04ba4fd412c96a7045a05ea087c0ed06ca39ec1a58079021e035c272814d04de03d413093f5099a24645e18401122e244409496d30c721cd496f414d8696011c135814d1b022b94772963a829b011c25c84bf08e20e847bc85910c964cec5779210821f322403cc0ed040a01e407781b9284a06cc0f94079840a23e40769229021e07543a1873d0e8e0d2c0d981f314665b940c880791db657aa03cca932156072c0f28079029a585479f892a83cb10244b382eb137d075610288f908ba) (q (ReplayFast.packedGroup 6 0x3a4b86409d806e020c02c8009013a51ec005937d12390276041803704d600844748637013a001c005838b0bea214c3a880b7a2ca50a4656928518f1027601b8c97010601640228b1f004223a431b839d1e261f8c42a8ec31979016601b8059180201dc645808307ad01de077968e80b300dc097805900ee081c001407787f2033429e809c80c31d1c92d4059806e32dc02c8021010600dc474826d0c6e32f403b800306ce32c40308447196501de22d8cbc80c31ba42e283d908b617bc00188530ea24594a14855b195a31e434e8ea9196901660418037279a09b41c5805900c22c7c95a839d073e0d9c0038cb518023f1c65b8447196611c453e856b2ad9018602c838b282d016601b826d04ee2cbc65683670726414c65a880b26d60f6a010c0370106008465d4037915600da010c083016e041c05b8083004235f403080590006083c13683a700ee001c9a990db2cb233aa05bc083004235f402c80030afa09b431b838b000e317401680b716da01dc71e880119d502de04180211afa01641c580072b15008603080590006020c0728b6d004604641c59295000e0e1c1e88021157e1e643b5800909ce01ac05b40218106016408c838b000e3174030800301ca2db4061802119d50466041806100b2000c072810796da008c0308059000615f410780830c6e2afc29d87931c0a1d441d09429000e33ac0838c5c80c3020c8dd806129fe246a030c0831c5e1a7471e4059810646ec03082fd00b247343518e2e80b3083c030811905fa01441a7812b092a01641d28a1282570144041812b07160e744778b6c8257018401880830c6e38f49a9902e80c3014410780830c6e35f4095812d00c23814557853b16d904b60418d7d197604acb43806082570e2c1ce88a316d901860418ceb00a200c431b95b10eee0f44149853d07822db40308c5c8233020c702834f197609dc474863722ca213c3cd9056820f020c4748cbb1c7a020c31b882708c21e4c001875122ca38142268ea91c4d030e033838b252a0e74a8580031c4e019471a84451c7900860418067004218dc2cd806107164a541ce800300ca38d471e82bb088a053c7138691020211c48bf40618106008431b80610eed02b61a78045010618dc6be8c2b00160172029c3d1008a00dc31b812f02da0fa464583870a7635ba00ac0090c6e4da43c987510b0616dc2af946f07ca0144022800300ba002c02983d10c6e156c34885b70b264594a14804504d6020c8dd816f011637fc919830103fe08c4117848901d2005416f95db2c4a12e2045d285070e339a02ec00926d21e4c3a8879510aa1e443a68583005204842fa85f116d60f4464787bd0abe171c026836b25e63452029c00926d21e4c3a88583008a09ac31b8b0f18b614eca148c4b250a302a028c34f008a09ac31b800900a20f8ca378a190b8a171cb6a8c87259d01460288045010638e462e8b6d073a01740298061856a36ca029cc5d069e00249048bdd08ae0f4477a887b00d238ba028c051069e011413580830012014c24a839b143238f202ec05d0011014e028834f008a00dc13580092dd60bf40978589010618dc029851a80a30d3c022826b010600240288061092a246c942827714324982030c051069e00dc0418591008a09ac00480610716324c13b937d097e2fcc25d8745058611c4908864a80c3020c31b805300bb16240418637247228643c98e390a723812029c58906ca48e450c87931c7252bc0f24051869e00dc041859123764f34a1b873f207e1acc31286271f0e014c1c4805100c201741c59007145e4f72029c083286e188c3128691069e00dc2c880450c6e09dc04592f100a60a944998d4b0a7634ea029c34f010618dc004805324121e4c7e487510ab5022e01b8691008a112494c405187124d240078aef055501160228037010609b431b80090e8e0d2443f8ee50066014465c8e391a2a36c401485c701161e1c62d82b5237a45a40e383d112521ef2045c02904da01ec1c586371432002c85f4051810609ac3a3864b0c2a09b403d838b1dca019c01b8637001223a4045889d00a200a401580ad018632ea045c083006e23a413587470c961854136807b07163b9403386371b360146482889d12220d1c33481fd1302223c3b78f05100621c41298411285216ec2e88051108a022c3ad40fd825620ea022c045011f0e2c5374045806e09ac04186370012023c07e834f199a51ec1f18fc920ae1e4c3a8804481fb023c00183d1010646ec92891cd1175023e01b826b0012023c041863701fa00ac08381191976322c5ef855f053616ca08ccb552411041e8038cb881fb020c31b800301fa32e471c946f0b8a321c70940fd81fa15f40148abf0f2a1e4c42a8751285216dc2af85930be63fdc67540fd997615dc07e88530ea24594a088cac81fb32ec76580d9990e32c2061c5770006001c00583a30bea233c656408f806e09ac04186370012030c0148cb9011e31ea061c0c318f6345c68a857d157e3944a3740c3811e32e47638e38811f023c65d8d0f0b26166c7fb8c78811f15f491c87950f2621543a88ec5008b4594a1481e4806f09ac041826d0c6e002404780450642000c0158f1b07c600dc2c087e310aa3b14425832100062f7c2af91cb1a2900de190826d071600da022c045010626841358f3b16b204f425f408f808a) (ReplayFast.packedGroup 6 0x7c004800700d6017200fc04b069e001c0388e39071600bc00f806900d603e49a98e3d0af201b44108e04809709a4025834f000e002c1c5802f003e03e40428d15190e384c04e80ac810b012c1a7800700160e2c017801f01f202149ce809d8afe38ea042c085009601ac052937f069e001c1c5802f003e010c07c83d1191e0f943a78e33022230c40a38ab9276d012e1a78007001602941c5802f003e01a407c857700960274056cd2107ba1714821409d80d6082413482db1e3a260a025c01f01f2012c2cd806128020b543b2884f24da16e2034c069191602dc0388d7d1af615dc1c5806b166e03e455e80ac80d302dc0388d7d1af615dc1c5806b16b22cdc07c8b7d013a000c1d58cd525060f44639960900d2326205bc90d1af61ec4a4480ec813b5224112809d1af502b6a44809d99aa01ac59b826d01f209a44669285075635bc5be929f191501be2f4829880370e2c035826d19260434903806f0d061fd432d801b1fda17743b88159194e060cafe401b80de09b41c5806b021a196c34187f50d22481c07592c705aa4a747db971126fe056c04b8a0d0036035401d92b519525bf453c82af0f2e1f2c183406f871601ac0d78c9280d701bc05d948900d5023e13682ee80eb09a4942406b9e7601bc25f807500de1ec407690c11c5900be03a802f2912246c0e98b6e805f00bc5be8b1f04120bd40588b3d161e3c7415a890706120c3c484891b1186245c43280651e3d00be0358075005e1d7459b402f800624340388f1b00d601d45b687b1041209a417a80b1167a2c3c075880d1e3a00bc1138b1f03aa085415a85ed0f2e04e4a63406b80ea01ac18493bf121a2474038807e81173794a9c95e680d701ac03ac06f121901ae0358b1f1e8a2a4c6cf837880d72cf403582f5161e0ad4483406b967a487c59b40618ebe427202ed68f048e02f42ae82f680b303e477040538212044a028c23f299d011665d95a91c7900860928020806f0f046e54033a15e244200ac01501064df2014cf3b122d005604180151c72038c48e401584d60052010c00b1239005602c80210c6e0184022805100060054003800b0716017200ac05900c200240288083006e23a491c87930ea2000c02280210c6e01ac1e88029161e14ec625838718ae0e7ca028015015900a60308009004201ac1f283d10c6e020c01b88e900b2014491c879510aa05ac3c987510f223a040018029008a01d485f803321ee48bc1a186c500a62d7c5b480e916ca045c61380e106ae0e2ca1485b70ab616542cb872b0431014e0108061001201640288083006e23a491c87911d0201ac01990f7068648bc03a83d10f261d443ca8855000618dc29d8053073e023c17e809d0116166c12780fc813b0e2c030800900420f941e8805900a2020c01b88e924721e4c3a88003008a18dc180822d03fd023e1c580610012008403583e507a201640288083006e23a491c87930ea2000c022863707d20e1c18081ff1ade5564125405380b20184028800300a60082019c3d100b201840288003006601140108637165214ec68583871a220e7c029407580c2002401083e500b20144041803711d200cc91c87930ea2000c02286370abe171c2db8b291a260e2c29d822880d70164030800900a2020c01b88e9006648e43c987510f2a21540018045004218dca378ec50bea01ac2af8b290b6e14ec1cf8d0b1a220e1c1f58d130dd23462035cecb112e3432030c03300b2008401b826d0c6e0184035836700ea171c047829305224dc41e08b54811f055c8b5407580b20084041803711d218dc68c8d0d0b8a0a4499482b722aa216a035c06100d6000c02c8021010609b480383d107aa24fc06882d1038a0272030c06b0066018403a808f00060cb4b02408f806e01d40d2808300b20084136863706ce02dc60b8d191a2634342e283d90fe101d602c8021010600dc474826d0c6e023c001800700160d9c07980b90b8a01d205cd0bf0be2008c42d8b6f0f360adca42408f80b200c401080830c6e023c05bc5c7028a42fa047cd191a260f7c374861e80c32c0c01b81a500d60164010808311d218dc6e5939f0f321e543f28855011e000c1a98c8d07a2018404ec00313ea118470b408f8042016401b81a51b964e7c3c98751010618dc032855b02425c3c03f86eb017205bc62f406b806609b41c5806b06ce023c7e3838b069e001c01b81a500b2008431b809d016e385c71b8b6f15fe0f64a4a40b78576117c6898b6927a20e7c1e880cd1c55027601b81a500b2008431b8c5f189a31642e287ec80d7027413b838b0042505c96785c700d5027613b838b00b2505cb7582b7275d01ae02c80030062008431b96eb04724eba019c08300d60254019406b80b20084041803711d218dc004804500a2000c91c87950f2621543a8816b00d601742db800b0abe17cc6438c4d16be014e00a805280d7321c02c80510716001c31b8083006e23a4010800924721e5442a816b000601146268b5f013a14ec6fd838707a236940d4806b251d02764c38e0e80b300dc04e8c0103ea00dc64b80590012027460081a90106011458f801f04d600844748637000602dc597839f196a0e1c1e8888b0476036463d40b7800600dc64b808304d600844748637016e212442a80c30dd632f2061c03700b2002404e8083004218dc2fa821b2caa)))) (q (q (ReplayFast.packedGroup 6 0x50e041961502424f3c907966d027b3fcc0238b55240e09dc4c440b59fe6011c09080830ce2181c5fd813d0d923bec36780b5051e004c00c90010456018209ec73d0e0104b6023827720f24b1a095c083008e03a2090c121008e3cea090c119091e020c02385e71fe631fc9b64119808e2d640238119144e0ed208cc12102560a341448083008e3c7c00081192c2904ae023807b16b104860898083297602ca08cc6711901044e0238b590163011c03980b08223020c03040d18b624e2a02ad3bd2199010606880088003043413180470222020c0048113091e011c2f380e912320004a3e89631f7e0102000c2630226015400083e1023220a41a880ac8233011c0d38d78822f08d4afe411384c6044c00480470d6e538450080d981b226f2089c04702235384031410d8106183c04181888217020c305930b2b2504261d290ae820f49cc41887c509561ccc18181550ec209c4934410580a2000a06ec34701ba1e2204cc25901324bf412840ff8a3a3f2c03140fd92da55aa07cc5a90fd60a5a007c00f1cb1033e00780ce81e7003c41540eb801e1fe2074c00f064d039e00781f081c7003c0a140e1801e067206cc00f10d1035600786de81a3003c0eb40cb801e5a7a063c00f0729030e0078534817b003c22540bb801e2d6a05cc00f0a5502de007933c8163003c7f740ad801e22ca051c00f24bd02760079080811f003c558408b801e0e3a042c00f23d501ee0078f6880eb003ca214071801e032a036c00f259901ae007917480d3003c9604063801e0342030c00f04dd016600788be8097003c44e4049801e22e2020c00f116900c625b8b58805f397c783402580d601ea00fc54716b100760238083001e09bc00e8c6704b6007c0cd87a306ca3d3c95380471e762d6424780831232179c44e89171212433441888331036218c33c863f12261a940c388cc803f011c00780831e764dd45ac401d808e020c79d8b59091e09bc48c85e72d56396200dcfc70e09003e007806b0036089c203401b801e011c00d8cbb00d62c7c136820904d202ec1a580b105ea3c74600816f196a00741e880ff2d66033465b8af1012e34e437f401d803601ac58f8c01001e011c78e80eb02de32d464b890f0f42379446389a5035a000c6548cb7078a075200dc269001e02ec00d8105003e0a4c00e8583001e0bf43d880f9071600941b29285005e008c9d4821719d21e4431d834b06120c3c058891b06de3abc2d588e11226334c484846f03d62962012c01b020a003c03583af07560bdc06389a50161007e00d801f001e0524483401d801e011c00e801b0526218400fc3c1001d007600d800f008e007462e8077001d0076007804700d62db400e816f1c5d0076007804700d603e410789cb003a1074001401d801e0e8405d401b801201ac00d834f003a367c00f96fd237a4eba00fc0090036003c023801d00d6367c4638a1909cd007617a800e803701ac007801b0042367c055920d0161006e0108786801f003c035801f003601d41d5401b921a0094007801f000600742c4804101f20e2c1ce810d1cce018ca228fed2a522c7400d8d151d6e0f441df90f524f600ec0044025801e007c01780750219003e035804116b2003c0128b6916063fac017801f0f6204345b5807901da02ac105804a804b003c017801f0091003e00f803104ee0094020806b16b201e40a3806b16b2003c00f82cb2dbe5b4a025c1dd2dfd0126001806b08b65baa018c02519d2007c001801d0b1203e455e4025803e000c00e8589006201040358b5901f20e74012806d01ce339403c801f000600742c4804100d6003cb47814700120a4c50c920900b20f440474025803e000c1ce801d0b1201a407c83050d3e4eb4676401d801e007c001806900d603e458f8025256a32e4024801d18f101260358b590082012403c8e670b4e012c87585710ad65a3c9bf88428097003c00f8e6f000501260078cb9003e30b4001806b163e00945ac80f9075632b4036919d15650106020806b003e5bf400f800300d201ac0b6847a8083243402083d100d609a4007801f000601a407c838b00e200bc654816d250657cc6054041851601a4047804a801f09b413482c70082003c034826d0c1e5acc025404180d2281c40f856704d2521ca44871702be499200ec0610606039a007c00f010a0f4400f800300d203e478d801d02da010478a9283009a302c03a8c4a808301a400e816d001e007c001806b16b23c6c247808507a203e40208a93103e022c8bc809d1c7a38ec3f08ced1e2a09a40248554813b007c001809d00d21a7c216409d8892389200ec085005d003e13693bf27b201c4b0a858d0c16175c8828085003e000c03580f9043e3b8c7f9800f003a4dfc7f58503070a36a44728db1167a028c2bd8da0810b4efc042801f00d20e2c086806b192608241348f1d250a3d1404e94890975027697d809c810b0e2c00f8069021a02149038381013b061c932408580d6159c771808504123c72042c7b100d601a400f838b0ace207cb7e816d16d603b4086856d1dc6087c008826d27b2167cad096630e86308a032c88d08c24f9200fc08500d62d6406681052bce019400f8069118e57ec9df8f3b0e11021600f806b1fd6492c3c38f3b015501769e491c8809701ac132401f803e0024085804b020a23e4855404b869e) (ReplayFast.packedGroup 6 0x216c4c6879b01ca436c55440fd98ba117c71a40ed819a0fe4889821d019a0fe41f783d12e161ba407685c50cd602bc4c640ed888a3832022cceb008a462c71c40eb8c360da2074c0ed0029039e3838060802b005448c40dd802a5aca06dc01528f9033e2cc8577246e14ec8a18790819713e429484d0818718bc05840bf81fa099a05ec095019d0236046878a8163000c59b8321166e02bc6bd8c8b0162001c1c583a31ade16645008b551f0102c66bb8c2b08b235fa057c3a7004900e61d38039114e3a342c280bf27c10166057805880b70c2475b827f25f6058c34682050282016c0f98191032a2774b2286ac814f14147d5882f10da3bfc41687cd10721cbc1a190dd21a206140da86c5063e029c379865102a203743ad80db03010226031800880f71b54004401b803657b406580e929a9006e1878737003602c49f3933f23323d2c99586cf0d924fbc2478ad500f6020404480b3180624b2044c01b016201ec99f932b01022b54788883d120d01ee00d80b1267e4cac1a48ad527de332c8cc86cb0e0a1cdc9f3807b078602cc0a392c929e501ee044801b01624cfc995834927de332c8cc8f4b096a1b3c382873727ce039c03d80c30166041420c849d13be278c4f089d7017a3b62061c01b0e6e02c49f3870523323d2c99f932b0d9e4fbc665834901ce01ec25a80ea80f7030c0a38b1100f60bec0d040c3818606f47558b1081cf022400d80b1267e4fbc665838b0e6e039c7a28af90b2603fc061814681ff1a445ae81ef2ca5039e00d80b123323d2c25a80e701d7100c90140e78112006c058933f27de46647a586cf0e6e4f9c0598ad5091e24b2044c01b01622b54788933f27de332c8cc8f4b0e0a08f40a3841900f20eaa00dc12b267e587401280eb02561c14073873715aa3c4407f834f1842006c000883d07d603cc0448b6d16be193458f40ff82562b5478880e7028e00949a680f312e6000a075c12b267e587409587050a3a12c4095933f19961c1465786cb01fe153c01280eb01ce051c8cc873715aa2c4478883c301e6110404540eb896232bc3488c2120da0e1c1ab87112531038e836835a81c305a444a40d1827606ca065c0b129a9018600a8060818f03bc0a540c3810e120a05acf3b002d02ce04393348163524c00b40879f96005a041c5d70a0d01260fb817680830e2c36b400180022d8a018c1c3018d005e00b80410062020c25980b28063010402384dd010e231c01881fb03f20122018c031010e1f2404189190bce02c44d589af1362199c0e540b1808200c404387c9091e020c2f380b112e227344e786671c7502c648c80ed27150106043804701c20104023815d144e0b4a043c0411b02021c08980b0810f020c02380c316b100c60238f5903c6000439e86070ce2005cb5e945d006101060008017010e17fc303804101960dec77d837d016a020c39e80e31309032e02090af022102d6020808301d5021e020808301d600aa00bc01701a2021a00bc01701060344a1e858d26164f6430585d7016a01843839716816b005c05a8b7d036d02d600b8a27096e057200ec7031009005e06880832c2a045c25c8d81016a5a3c023810b01a2045c25c80832656005c6c0852927060004a188a71003a455c1d280cb290100763a196390039045e08580470d6e044e04180b28217005c21984b70002042cac783f71a39042e0588047052600041e882d31662324c904800681c718cc03040d18002063c06884b90225034600086070bfe011cb1940318106011c20940178002020c0238061002e3f8c20940178106018400080d1008e005c0588030802f020c030801700023f8c071808327b246540db80731bc20072071c0832c2a1e9c2c593cf257503467f18040802f03440098f570002145c041961501a2005c7ae8ce3008e0b3c04340d18002145c04193d907ee034407180b100c23f8c8ca40e382ba034600085170106585421b83f1008e12e499584e303be1d0c1a640b5808e0b4a00bc00107e23ff428b808327b2011c0098019002e0664b24858d0e3a021c86294a0810f046401580410106183c06583a1010e0dbcb0a80611fc61c1c21983f1172d021e08c804101060a74065402b808e020c08c802b2706098cb0a80410162044407a94d3010e5aac907858b022e2432043c0470056010408890af030e3fb2015c1190056021c06880b500e65baa05ac1190056021c06880b504c5034613180410b160fec1fb944d0392042a05ac48f000609dc22d8449097e12ec28f87b2810f00ac0238087016a03442c6822304425baa068d0db18fe076407196ea816b011c05a90db18fe0764071812d05624ad205ac0470b1a3c841118221258e0accb7e40878056011c4cb8f3b0106046424785e7123223c40688992805700ac1319533097e0462015c02b10ca276c1e38e368057020c48c89fb04c60f44020840b07ee0ff41f88003001226bc4ed802b008e179c6bf8ae71c76385c2d78697010e0d4c3ef87e90772172424c40419fe6011c5aa80b50002098c7e58063008102d602381210232020c05a96150286162c001813d01664e0c99584b319c605143a18a3e827b02d40a1858b0006020cb0a8121027a07440a2ce6100a104f60a1858b0279050e04196151fe6048430593cf241e59b40a2814321e2513454d8816828b020c05987432c69)) (q (ReplayFast.packedGroup 6 0x13a007c01f00060e2c02684f900c60f440038529076d000e030801f007e08140c98841003a000c31980f5215e1c1c4b092fd092e589423c84b68007013401f8841003a007c10280071b4e003c00987491e76000c4fe8104800712ec1318031000e000c047806b01f2064c05280591c36096cacf92fd255e05341889547231a0374149837500462db2007c48f002a0374007401d803e081424780a50192030401684b70c2628cc06b80150096007448b403f80c6014c7f1801f007e0134003870707e6219448684f92bf9014e0298365014a0054463804b122207e48114053803e001c160403f801a014a00fc01f0326024c91d8b5900ea077c0f3809d033e00fc3c18055003e067c0c9804d03be079c04e8f1f00ba14a4033405d803e064c049923b016e0ec201fc04d003e064c04981df03ce027403a81e900c200fc38f832504ce017420f80651ccd017600f81e90326077c0f3809d00c6024c05b923b00ea2d64026803f0e3e0c94030826700aa1c7478f83d100ba3e7c032cf1714d9017658e92bf271a0e34b094055861e29b201fc01f033e024c01f806103d2064c042923b16b202fc31991f300c602dc07b94e907fd00fe00f8193012648ec1a58b58803f00fc5ac801f040a3aaa00fc01f007f019402c8091007e078c0f6809d016e3c7c02a804d23a20172032c227007e019403e8aed0651019e27c90c122da043c00a406580aa015c48392ff061200fc04280a300c20d240f9816500ca4744197871d0e3e099c733877c80cb00fc051808500aa015c4838309069207cc0b2834b00c20b3478f804d01aa0c8cb3d83750482049c240841f24b2017698980ca80af0a4c95f831105c23f5a01fc03f00ad016612c8060807f00fc030825904860814755830900aa016401683f9000a324c1d8895a80b300fc030824104864bf407782cd00d60c240478165017a59ec1a5800501ee0c8c2c88c22807f03bc121820529d642c438f8061044e015c1848197007e099c02f827525fa099c24391da807f03c401f96d680af241c11380ef1b9501563a18055061e015c10280592c3a42c202cc06107823d14483967b04b209e202bc055061e0f047a280a3061e241c3a1867480ab1d0c783801e80a3436c1698906809b1b3c39e8009002e1bfa020c227069601041a4968f091e005c04280a3014a0184027804d0156522a027d1d10db2067cb3d82590e521bc4aa381f2809b0bf446384f90096013449d8906809b005409b835f00923eac4e740418012004c014c02928ca4c9a016c19311ce054a014c009002605e2013c02702623e3a013cfab105e3bfc10080a7026a3e5200cc0190049004e79d88651e3e009c00480130a22147c1228025061e051c10687490962332402880290005009e00480130a22147c1228025061e051c01380299842372c96480f3161d009e0128009000609dcad7802712e5004ea498691004a3c7c258802918420e1c1ae835706b6004c2b58437253100a678f86af00120c3c4328025121e011c106874900523e4401680c7044e0104aca8ef115e24dc407940418bbe3ba2016ceeb08a654ea014c047028e14b40318eeb099600b2013c0f311a20ce44d84009a0da3c7c00480271f96051c487803900c6019400140098082009c7e58147121e00e455c8007001240a401493670e224afc25780588053001c00480271f96051c0148ab915f60e1c020890f00725c3420b817500aa013479e8b0e809b01340279237019e1e446a080a92601015694c8e2716ca38a433280ce809f317471e844d1c4d0106487802907160d4400180e306ba0e1c2b58013008204cc21c402d97222f740014029804a003478f402780722cd48368fcb00c621942728caf0d9e009c78f9465283a123c4d1807b0095009e00d86cf0d961c748368fcb00c632bc149873b004e29c49e994192a7609247758f3b00c2036c0458e7b049a2062013c01b059a4d9c031800901b202b400a85b1082d006603380b1001a35dc0618455089e00d46c6400d809e0054006848f00ce244402580df00aa00a2006c00d00320f441d283a7071600b40139007000500b617d834b008e00641d38aaf00ae4fec2ce8729009e598a013c047005a32a41e88409080600d41d980270006325c63c8cbb195a00241a987df0fc61d34738876900ba4812027c10900c1006629e83a5074e0024039890f10f63bac01a862b0175000639e94e11e760002008c087040a1cf4a9780b3233205f4b21809f2a76168c0088019012e026ca8a970515ca0dbca888a5e8073011c05a402d818a32f40168003000e32d422c8c00805b0314103402398ba2b8470a8e391c0a35344e58edf009a04543c8874b03fa059c027808c800f0d3c06683ef07a2444c0038e171c7a171401680b90072002c65e8b6f004619aa016c00718be444c71e80cd07f238dc1f78e17005a32f447a8db4805b001c62f8081064235fc0b68b6e800f459c066834f005a002c09280772d1e2d540df81b9000e017cb528998800f5a3c1a78007001603341f7803907f2018449c88651b024fd4b5285d9097100b606683f9005a300422f8cb6805b03341f783d107f2444c247868501da03f4072913715ae384462c8e3304261714016879122d619ac31c80af01ce048c7008f4d0b32168403740e781ce0402072c6e908be31342e28ea10cd6) (q (ReplayFast.packedGroup 6 0x231c000890b1fe2246c0018309120e0cd47274003801600240038069001a231c7f8891b0006123c000890b0d8a081400a8fab105e21b40028f0700c21c5c38c800f02c64a7475b817b00460a04b06825d143a199c06984f526ee42f431c891106ca4d8a007c0070972000e00680090016231c000890b0d8a0d0c00a8fab105a200c418881b0e5a000c7f8800f1236244c95c867306ca1b6c30d803300c1000e00680090016231c000890b0d8a00547d588310f8a206c41a872d0716242400882fd0942000c4898679006e03ac16e4011a84a2d64932801880072424108891b020e0c42000c205002a3eac41688030326000c00e81cd025e000420c8b5905fa47fc489817f001f0054848930f06ca4404488400d800a2472005c005123a012c0d180070012001400a891701561c2400580151f5620bc4368831102a1f043bc81a30716242c006891b0022241c10192d9026e003a008c743061e1ae448990d5092100369bd8883120e3c5c4844007801201840038f1e801300240068025002a243448b88c70156012c0368735020606ac0c6400d80120014486811b1b020082004c01300422432002c005001a006c48d8009003e54bc002890d0022018400a890f122e012c48a9273105a200c4bc81b0801b02ec0444005816600140148009122e0c3c48d8309020e2422002c8c70056006c48d84ab0012005c0068d770e7a00147ac855321be078427f8139202230ac024800114e21bf40528cef1e6e4ddc8268404801b246c01584ab002a1cd4013804b06860614006402b8012245a014c009002e00a4a458523015500a605992c9028e0ccc61940278012005c055948b1215003e250866d01a21bdc17f928b08ce1afc2c08a190fbe0afc3db827a801b43344178eff09fe41640ed80fb01c1002e19b8026800b145c0e74001960600ac00282fd0016006c00085528017001417e8f3b005614bca1284b90003000493240058056001479d800d005a246c8698001001624f40838962801700ac002800f005a3cec8698001021a1394247812f25220d3c00581250051000679d8035001a0004297814100b600c42b38038805b3cec0164005801a0c3c0178005001900be017800e805b006ca12852e8057003c01780ab001e00d40158079291d00ae006851f1b0212e4015851928fe00b4018cd81253a42f42d3805a805b00346c0851f186d002e1a7800a805700346c0851f000b001449d4029928a3f444bb400f8052003c25b8187097d00a600784bf061e0032007c0131e76008400489b1006a011c036807e801b003c1a5802d028e2b940078e7b0782011c014800d120e4d6c094811f0e46102420183ab005607040dd85190bb60b8408e81f2805b003c73d8907005a07649ad402f800e0182016c147001e0f040238029025e00b400484af096a2fcc7c8886527ca13944de8465136900b600782fd0052123c097802d0966245c00a873524d22b544cf402d921e003c02383c11dd6051c00783c1008e00a4008802c801f051c014838b001e538401d8bf31e76005c018802f140e076493e8bc11b2235b450c8c908063051ca70802900c2001c0bd4029805200c401dd425028d00c601486af0d62051c5728e7b1146241c0368ad5167a252c015d0b7160d00a625f80090056003c43281470a3e4f4c014802d97e64f92014c9a9004300a41c5802501d22daa00fc38b1236007c012802100530e2c0364023802a012c48b891d0cce190a010d0c113a1001e00384b5001254cc0144007896a00241068865000e03d485783730c661c1c1b8802103e63cec93896ab2c5e008c28a817880431d2404f84d30e3a2d8405f8f3a800f21943a4820d001212bc25a8263000e0034487803107560084494891b123a199c1c8402196fa0d3c106824d001200ec01e80dd00420114016403d84ae097412f805f03e600f411981650ace44ca01ec1f3227a28741728043059100ee4328749041a58842f5803b04ba097c35381f305e21ca201dc20d001200ec1308959111207cc01e954e80771d242f5803b041a00241338f270e5207b42b4857101061a3c01ec51528ca05e201dc56d0c622844793403187423bac14285eb152255da011c4b5095e02841718f4f2c4a09f432c4007800e12bc3a4800f0062018c0518877004500c6a368fe1006100e61b18cbe806f0d1433d876c804f061439685050f02009a016c03916d9007e34880e8803b000c568400f801e0f0448380b9003a047c63f401d959a003eb4780ef284a04fc03081b911ce03bc102803b01e203140f98b59000e558425f4003803e000cb47803b040a03bca12802f11ce071425c8061023e478c8ee80f1012a184c519400380063b8c01e8f450ace3c5c00780850c7a01d40388233065e024438f826700c1003e0018f45059a0a0c1138f3b1e2e3b8c2b58569007a007c4208d811e0e1c540308fb31eca4bf40b084b88007007c003800f000600740168f91006301ac011c43502090076028801d061e00dc483401d800612e400f400380a2003c42081930006007c25784b30046241c18892bf00ae0a1c03088a50039008e00f8003095e0144023800f108208140038061003a1a9406480c10c2628cc04c819701e10076030804d003e01ac047801d0a49003e0078f3b0026010400f400f80c20214051801f001e014400ec3490696) (ReplayFast.packedGroup 1 0xe245c00684fd0096002c0048007001a231c00280010006003c6c0817a801f242448d81070579000e004800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33888 : (runProg 6 (evenMask 217) (s33888,get4 s33888 0) p33888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h84 h86 h88 h94 h96 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u12 := (R (R (R (R (R Z4921 u20 20) u22 22) u76 76) u84 84) u86 86)
  have u42 := (R (R (R (R (R Z5201 u20 20) u22 22) u84 84) u86 86) u106 106)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z5813,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),(R (R Z7046 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2790,(R (R Z7778 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1265,Z6412,Z1265,Z1265⟩,⟨Z2231,Z7219,Z2231,Z2231⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5186,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R (R Z6724 u40 40) u104 104),Z1398,Z1398⟩,⟨Z2362,Z7447,Z2362,Z2362⟩,(R (R Z3226 u94 94) u122 122)⟩,⟨⟨(R u15 Z619 15),(R (R Z5319 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1812 u97 97),(R Z6883 u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2547 49),Z7673,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u81 81) u84 84),Z6040,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2029,Z7101,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R (R Z7818 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4771 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1295,Z6536,Z1295,Z1295⟩,⟨(R u42 (R u12 Z2255 12) 42),Z7251,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3087⟩,⟨⟨(R u65 Z441 65),(R (R Z5212 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,Z6759,Z1490,Z1490⟩,⟨Z2390,(R (R Z7487 u116 116) u122 122),Z2390,Z2390⟩,(R u127 Z3255 127)⟩,⟨⟨Z669,(R (R Z5353 u22 22) u86 86),Z669,Z669⟩,⟨Z1846,(R (R Z6910 u40 40) u104 104),Z1846,Z1846⟩,⟨(R u113 Z2633 113),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,Z6152,Z1064,Z1064⟩,⟨(R u42 Z2140 42),Z7132,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7836 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z4822,Z282,Z282⟩,⟨Z1316,Z6596,Z1316,Z1316⟩,⟨Z2295,Z7279,Z2295,Z2295⟩,(R u63 Z3126 63)⟩,⟨⟨Z502,(R (R Z5244 u20 20) u84 84),Z502,Z502⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z6836 u94 94) u116 116),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2454,Z7607,Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨Z710,(R (R Z5396 u22 22) u86 86),Z710,Z710⟩,⟨Z1905,(R Z6981 u122 122),Z1905,Z1905⟩,⟨(R u49 Z2701 49),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),Z6260,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2156 42),Z7158,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R Z2961 u122 122)⟩,⟨⟨(R u15 Z317 15),(R (R Z5072 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1370,(R (R Z6645 u40 40) u104 104),Z1370,Z1370⟩,⟨Z2345,Z7356,Z2345,Z2345⟩,Z3184⟩,⟨⟨(R u79 Z556 79),(R (R Z5279 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6860 u116 116),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2515 49),(R Z7639 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u79 Z743 79),Z5554,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,(R (R Z7002 u40 40) u104 104),Z1942,Z1942⟩,⟨(R u113 Z2744 113),Z7754,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5858,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1976 u104 104),Z7058,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2800,(R Z7788 u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1282 u81 81),(R Z6448 u122 122),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2238,(R Z7226 u122 122),Z2238,Z2238⟩,(R u127 Z3061 127)⟩,⟨⟨(R u88 Z391 88),(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1421 96),Z6731,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u42 Z2366 42),(R Z7452 u122 122),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z630 15),(R (R Z5330 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1817 u97 97),(R Z6890 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2551 49),(R Z7681 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z6075 u40 40) u104 104),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2099,Z7108,Z2099,Z2099⟩,⟨(R u127 Z2841 127),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z251,(R (R Z4779 u20 20) u84 84),Z251,Z251⟩,⟨Z1299,(R (R Z6544 u40 40) u104 104),Z1299,Z1299⟩,⟨(R u12 Z2260 12),Z7255,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3095⟩,⟨⟨(R u65 Z450 65),(R (R Z5223 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z6786 u40 40) u104 104),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2397 u106 106),(R Z7580 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z688,(R (R Z5373 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1865 u104 104) u116 116),Z6926,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R (R Z7711 u94 94) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨(R (R Z1074 u81 81) u86 86),Z6184,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2144 42),(R Z7136 u122 122),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u88 Z2900 88),(R Z7842 u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z291,(R (R Z5058 u20 20) u84 84),Z291,Z291⟩,⟨(R Z1335 u94 94),(R (R Z6604 u40 40) u104 104),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2319,(R Z7286 u122 122),Z2319,Z2319⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5249 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z6841 u40 40) u104 104),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2478 u40 40),(R (R Z7614 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z719,(R (R Z5411 u22 22) u86 86),Z719,Z719⟩,⟨(R Z1919 u97 97),(R Z6987 u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2712 49),Z7739,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3832,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6276,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2189,Z7163,Z2189,Z2189⟩,Z2978⟩,⟨⟨(R u79 Z334 79),(R (R Z5084 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1377,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1377,Z1377⟩,⟨Z2350,(R (R (R Z7380 u40 40) u104 104) u116 116),Z2350,Z2350⟩,Z3194⟩,⟨⟨(R u12 Z573 12),(R (R Z5284 u20 20) u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1786 u33 33),(R (R Z6865 u40 40) u104 104),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2526 113),Z7646,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u79 Z748 79),Z5577,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1948 u40 40),(R (R Z7017 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2755,(R Z7758 u122 122),Z2755,Z2755⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z885 u17 17) u20 20) u22 22),Z5992,(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨(R Z2002 u40 40),Z7069,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2804 u86 86),(R (R Z7799 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1287 u81 81),Z6476,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2243 42),(R Z7237 u122 122),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3071⟩,⟨⟨Z406,(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86),Z406,Z406⟩,⟨(R (R Z1444 u76 76) u84 84),Z6742,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2376,(R (R Z7469 u40 40) u104 104),Z2376,Z2376⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5335 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z6895,Z1822,Z1822⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z7687 u122 122),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z6100 u122 122),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2125,(R Z7118 u94 94),Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R (R Z7826 u40 40) u104 104) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4785 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1303,Z6564,Z1303,Z1303⟩,⟨Z2274,(R (R Z7265 u40 40) u104 104),Z2274,Z2274⟩,Z3116⟩,⟨⟨(R u12 Z460 12),(R (R Z5229 u20 20) u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1499 u95 95),(R (R Z6811 u40 40) u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7590 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z693,(R (R Z5381 u22 22) u86 86),Z693,Z693⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6960 u94 94),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2664,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z2664,Z2664⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z6204,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2148 42),(R Z7149 u116 116),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2921 49),(R Z7848 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z5063 u20 20) u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z6632 u40 40) u104 104),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2329,(R Z7292 u122 122),Z2329,Z2329⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5269 u20 20) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u42 Z1723 42),(R Z6845 u116 116),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2501 u104 104),(R Z7620 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3320⟩,⟨⟨(R Z723 u94 94),(R (R Z5415 u22 22) u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1924,Z6993,Z1924,Z1924⟩,⟨(R u49 Z2719 49),(R Z7745 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3598⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨Z1235,Z6312,Z1235,Z1235⟩,⟨Z2217,Z7168,Z2217,Z2217⟩,(R u63 Z3019 63)⟩,⟨⟨(R u79 Z343 79),Z5112,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,(R Z6672 u122 122),Z1387,Z1387⟩,⟨(R u42 Z2354 42),(R Z7394 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3198⟩,⟨⟨(R u12 Z581 12),(R (R Z5306 u20 20) u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1797,Z6870,Z1797,Z1797⟩,⟨(R u113 Z2534 113),Z7658,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3394⟩,⟨⟨(R u79 Z755 79),Z5704,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1958,(R (R (R Z7021 u40 40) u104 104) u122 122),Z1958,Z1958⟩,⟨(R Z2775 u22 22),(R Z7763 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z889 u17 17) u22 22),Z6012,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z7079 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R Z7809 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4751 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1291,Z1291⟩,⟨(R u12 Z2249 12),(R Z7243 u94 94),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3082⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,Z6751,Z1456,Z1456⟩,⟨Z2383,(R (R (R Z7473 u40 40) u104 104) u122 122),Z2383,Z2383⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5339 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1832,(R Z6900 u122 122),Z1832,Z1832⟩,⟨(R u49 Z2597 49),(R Z7691 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6128 u94 94),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7127 u94 94) u122 122),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2860,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4795 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1307,(R (R Z6576 u40 40) u104 104),Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z7275 u40 40) u104 104) u116 116),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z3122 u116 116)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5234 u20 20) u84 84),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1519,(R Z6829 u94 94),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7597,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,(R (R Z5386 u22 22) u86 86),Z702,Z702⟩,⟨(R Z1894 u33 33),(R (R Z6975 u40 40) u104 104),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2671 u20 20),(R (R Z7722 u94 94) u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),Z6244,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2152 42),(R (R Z7154 u40 40) u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u15 Z302 15),(R (R Z5068 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1350,(R (R Z6639 u40 40) u104 104),Z1350,Z1350⟩,⟨Z2341,Z7341,Z2341,Z2341⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5274 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1757,Z6851,Z1757,Z1757⟩,⟨(R Z2505 u104 104),(R Z7633 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3325⟩,⟨⟨(R u15 Z732 15),Z5542,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,Z6997,Z1932,Z1932⟩,⟨(R u113 Z2733 113),(R (R Z7750 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3863,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1260 u17 17),Z6328,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2224,(R (R Z7181 u40 40) u104 104),Z2224,Z2224⟩,(R u63 Z3036 63)⟩,⟨⟨Z353,Z5160,Z353,Z353⟩,⟨(R Z1392 u95 95),Z6713,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2358,Z7429,Z2358,Z2358⟩,Z3211⟩,⟨⟨(R u12 Z589 12),(R (R Z5310 u20 20) u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1801,Z6876,Z1801,Z1801⟩,⟨(R u49 Z2543 49),(R (R Z7669 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨(R u15 Z760 15),Z5785,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,(R (R Z7035 u116 116) u122 122),Z1968,Z1968⟩,⟨(R Z2779 u22 22),(R Z7768 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5816,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1973 u104 104),Z7047,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2791,(R (R (R Z7779 u40 40) u104 104) u116 116),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1267,Z6416,Z1267,Z1267⟩,⟨Z2235,(R (R Z7220 u40 40) u104 104),Z2235,Z2235⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5189,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u12 Z1404 12),Z6726,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2363,Z7448,Z2363,Z2363⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z620 15),(R (R Z5326 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1813 u97 97),Z6884,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2548 49),(R Z7677 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u81 81) u86 86),(R Z6060 u94 94),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R (R Z7819 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,(R (R Z4775 u20 20) u84 84),Z244,Z244⟩,⟨Z1296,Z6540,Z1296,Z1296⟩,⟨(R u42 (R u12 Z2257 12) 42),Z7252,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z3091⟩,⟨⟨(R u65 Z446 65),(R (R Z5213 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z6761 u116 116),Z1491,Z1491⟩,⟨Z2394,(R Z7488 u122 122),Z2394,Z2394⟩,(R u127 Z3257 127)⟩,⟨⟨Z671,(R (R Z5354 u22 22) u86 86),Z671,Z671⟩,⟨Z1848,(R Z6916 u122 122),Z1848,Z1848⟩,⟨(R u113 Z2634 113),(R (R Z7702 u94 94) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6156,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2141 42),Z7133,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7837 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z4825,Z284,Z284⟩,⟨Z1317,(R Z6600 u122 122),Z1317,Z1317⟩,⟨Z2300,(R Z7282 u122 122),Z2300,Z2300⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z506 u76 76),(R (R Z5245 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6838 u94 94) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u40 40),(R Z7609 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z712,(R (R Z5404 u22 22) u86 86),Z712,Z712⟩,⟨Z1906,(R Z6982 u94 94),Z1906,Z1906⟩,⟨(R u49 Z2705 49),(R (R Z7734 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z6264,Z1171,Z1171⟩,⟨(R u42 Z2158 42),Z7159,(R u42 Z2158 42),(R u42 Z2158 42)⟩,Z2966⟩,⟨⟨(R u15 Z320 15),(R (R Z5074 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z6647 u40 40) u104 104),Z1371,Z1371⟩,⟨Z2347,(R Z7361 u122 122),Z2347,Z2347⟩,Z3186⟩,⟨⟨(R u79 Z557 79),(R (R Z5281 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6861,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2518 49),(R Z7641 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R u79 Z744 79),Z5555,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R (R Z7009 u40 40) u104 104),Z1943,Z1943⟩,⟨(R u113 Z2745 113),Z7755,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z5865,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R (R Z7061 u40 40) u104 104),Z1977,Z1977⟩,⟨(R Z2801 u86 86),(R (R Z7795 u116 116) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1283 u81 81),Z6456,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2240,(R (R Z7231 u40 40) u104 104),Z2240,Z2240⟩,(R u127 Z3062 127)⟩,⟨⟨(R u88 Z393 88),(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1424,Z6732,Z1424,Z1424⟩,⟨(R u42 Z2367 42),(R (R Z7454 u40 40) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z632 15),(R (R Z5331 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1818,Z6891,Z1818,Z1818⟩,⟨(R u113 Z2573 113),Z7683,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z6076 u40 40) u104 104),Z961,Z961⟩,⟨(R Z2109 u33 33),(R (R Z7111 u40 40) u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2846 127),(R (R Z7823 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,(R (R Z4780 u20 20) u84 84),Z258,Z258⟩,⟨Z1300,Z6548,Z1300,Z1300⟩,⟨(R u12 Z2261 12),(R Z7256 u122 122),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3096⟩,⟨⟨(R u65 Z452 65),(R (R Z5225 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6788,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2398,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2398,Z2398⟩,(R u63 Z3265 63)⟩,⟨⟨Z689,(R (R Z5378 u22 22) u86 86),Z689,Z689⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6931 u122 122),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2652,(R (R (R Z7712 u40 40) u94 94) u104 104),Z2652,Z2652⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),(R Z6192 u94 94),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2145 42),(R (R Z7138 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7843 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5059 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6608,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2326,(R Z7289 u122 122),Z2326,Z2326⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5253 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6842,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2479 u40 40),(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3317⟩,⟨⟨(R Z720 u94 94),(R (R Z5412 u22 22) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1920 u97 97),(R Z6990 u94 94),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2713 49),(R Z7740 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3842,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6280,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2211,(R Z7164 u116 116),Z2211,Z2211⟩,(R u42 Z2981 42)⟩,⟨⟨(R u79 Z335 79),Z5105,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R (R (R Z6652 u40 40) u104 104) u122 122),Z1381,Z1381⟩,⟨Z2351,(R (R Z7381 u40 40) u104 104),Z2351,Z2351⟩,Z3195⟩,⟨⟨(R u12 Z576 12),(R (R Z5301 u20 20) u84 84),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1788 u33 33),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2527 113),Z7647,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),Z5583,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1955,(R (R Z7018 u40 40) u104 104),Z1955,Z1955⟩,⟨Z2756,Z7759,Z2756,Z2756⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z886 u17 17) u20 20) u22 22),Z5996,(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨Z2015,Z7072,Z2015,Z2015⟩,⟨(R Z2805 u86 86),(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1288,(R Z6496 u94 94),Z1288,Z1288⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7238 u94 94),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3073⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R Z6745 u116 116),Z1447,Z1447⟩,⟨Z2377,(R (R Z7470 u40 40) u104 104),Z2377,Z2377⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5336 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1826,Z6896,Z1826,Z1826⟩,⟨Z2594,(R Z7688 u94 94),Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z6104,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R (R Z7121 u40 40) u94 94) u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z2852 127),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,(R (R Z4789 u22 22) u86 86),Z269,Z269⟩,⟨Z1304,(R Z6568 u122 122),Z1304,Z1304⟩,⟨Z2276,(R (R Z7272 u40 40) u104 104),Z2276,Z2276⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z465,(R (R Z5230 u20 20) u84 84),Z465,Z465⟩,⟨Z1506,Z6813,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7592,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨Z694,(R (R Z5382 u22 22) u86 86),Z694,Z694⟩,⟨Z1871,Z6961,Z1871,Z1871⟩,⟨Z2668,(R (R (R Z7716 u40 40) u94 94) u104 104),Z2668,Z2668⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z6207 u40 40) u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2149 42),Z7150,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2930 49),(R (R Z7850 u116 116) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z5064 u20 20) u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z6635 u40 40) u104 104),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2330,(R (R Z7300 u40 40) u104 104),Z2330,Z2330⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5271 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1735 u33 33),Z6846,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2502 u104 104),(R Z7622 u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3321⟩,⟨⟨(R u15 Z727 15),(R (R Z5417 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,(R (R Z6994 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2727 113),(R Z7747 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3601⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,Z6320,Z1236,Z1236⟩,⟨Z2218,(R Z7169 u122 122),Z2218,Z2218⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z344 79),Z5137,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1388 u95 95),(R Z6688 u122 122),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u42 Z2355 42),(R (R Z7396 u116 116) u122 122),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3200⟩,⟨⟨(R u12 Z585 12),(R (R Z5307 u20 20) u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1798,(R Z6873 u122 122),Z1798,Z1798⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7660 u40 40) u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3395⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5775,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1959,(R Z7026 u122 122),Z1959,Z1959⟩,⟨(R Z2776 u22 22),(R Z7765 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3719,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z6028 u122 122),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨(R Z2025 u104 104),Z7097,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R Z7811 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1292,Z1292⟩,⟨(R u12 Z2251 12),(R (R Z7247 u94 94) u122 122),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3084⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,Z6754,Z1465,Z1465⟩,⟨Z2384,(R Z7478 u122 122),Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5342 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1833,Z6905,Z1833,Z1833⟩,⟨(R u49 Z2598 49),(R (R Z7694 u94 94) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6132,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2135 u97 97),Z7129,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2870,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z2870,Z2870⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4797 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1308,Z6580,Z1308,Z1308⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7276 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5237 u20 20) u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z6830 u94 94),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7598 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z704,(R (R Z5387 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1896 u33 33),Z6976,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2672 u20 20),(R Z7723 u94 94),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),Z6248,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2153 42),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u15 Z305 15),(R (R Z5069 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z6640 u40 40) u104 104),Z1364,Z1364⟩,⟨Z2342,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2342,Z2342⟩,Z3175⟩,⟨⟨(R u79 Z550 79),(R (R Z5275 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6853 u116 116),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2509 49),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨(R u15 Z735 15),Z5550,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,(R Z6998 u116 116),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1261 u17 17),Z6336,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2225,(R (R Z7195 u40 40) u104 104),Z2225,Z2225⟩,(R u63 Z3037 63)⟩,⟨⟨Z354,Z5161,Z354,Z354⟩,⟨(R Z1393 u95 95),Z6714,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u42 Z2359 42),Z7444,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3217⟩,⟨⟨(R u12 Z590 12),(R (R Z5311 u20 20) u84 84),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1808,(R Z6877 u122 122),Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩,⟨⟨(R u15 Z762 15),Z5788,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1969,(R Z7036 u122 122),Z1969,Z1969⟩,⟨Z2781,(R (R Z7769 u40 40) u104 104),Z2781,Z2781⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5828,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1974 u104 104),Z7048,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2793,(R (R Z7780 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1268,(R (R Z6423 u40 40) u104 104),Z1268,Z1268⟩,⟨Z2236,Z7222,Z2236,Z2236⟩,(R u127 Z3056 127)⟩,⟨⟨(R u88 Z382 88),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u12 Z1410 12),(R Z6728 u116 116),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2364,Z7449,Z2364,Z2364⟩,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨(R u15 Z621 15),(R (R Z5327 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u97 97),Z6886,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2549 49),(R Z7679 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z6064,Z917,Z917⟩,⟨(R u42 Z2084 42),(R Z7104 u116 116),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2837 127),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,(R (R Z4776 u20 20) u84 84),Z247,Z247⟩,⟨Z1297,(R (R Z6541 u40 40) u104 104),Z1297,Z1297⟩,⟨(R u42 (R u12 Z2258 12) 42),Z7253,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3092⟩,⟨⟨(R u65 Z447 65),(R (R Z5214 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R Z6763 u122 122),Z1492,Z1492⟩,⟨(R Z2395 u106 106),(R (R Z7571 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3258 127)⟩,⟨⟨Z679,(R (R Z5359 u22 22) u86 86),Z679,Z679⟩,⟨Z1853,Z6922,Z1853,Z1853⟩,⟨(R u113 Z2635 113),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6168 u122 122),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2142 42),(R Z7134 u116 116),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7839 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z286,Z4872,Z286,Z286⟩,⟨Z1322,(R (R Z6601 u40 40) u104 104),Z1322,Z1322⟩,⟨Z2313,Z7283,Z2313,Z2313⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5246 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6839,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u40 40),(R (R Z7612 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3298 127)⟩,⟨⟨Z715,(R (R Z5407 u22 22) u86 86),Z715,Z715⟩,⟨Z1912,(R Z6984 u94 94),Z1912,Z1912⟩,⟨(R u49 Z2706 49),Z7736,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1174,(R (R Z6268 u40 40) u104 104),Z1174,Z1174⟩,⟨(R u42 Z2159 42),(R Z7160 u116 116),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u42 Z2968 42)⟩,⟨⟨(R u79 Z328 79),(R (R Z5078 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z6648 u40 40) u104 104),Z1375,Z1375⟩,⟨Z2348,(R (R Z7363 u40 40) u104 104),Z2348,Z2348⟩,Z3190⟩,⟨⟨(R Z562 u76 76),(R (R Z5282 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,(R (R Z6863 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7642 u94 94) u122 122),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3359⟩,⟨⟨(R u79 Z746 79),Z5556,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1944,(R Z7015 u122 122),Z1944,Z1944⟩,⟨Z2750,(R Z7756 u116 116),Z2750,Z2750⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3688,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5960,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1989,Z7062,Z1989,Z1989⟩,⟨(R Z2802 u86 86),(R (R Z7797 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1285 u81 81),Z6460,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2241,Z7233,Z2241,Z2241⟩,(R u127 Z3063 127)⟩,⟨⟨(R u88 Z396 88),(R (R (R (R Z5198 u20 20) u22 22) u84 84) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u96 Z1427 96),Z6738,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2368,(R (R Z7461 u40 40) u104 104),Z2368,Z2368⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5332 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,Z6893,Z1820,Z1820⟩,⟨(R u113 Z2574 113),(R Z7684 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z6080,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2121,Z7112,Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z260,(R (R Z4781 u20 20) u84 84),Z260,Z260⟩,⟨Z1301,Z6552,Z1301,Z1301⟩,⟨(R u12 Z2262 12),(R (R Z7258 u40 40) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3097⟩,⟨⟨Z455,(R (R Z5226 u20 20) u84 84),Z455,Z455⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6790 u116 116),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2399 u106 106),(R (R Z7587 u94 94) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨Z690,(R (R Z5379 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1868 u116 116),Z6936,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2655,(R (R (R Z7713 u40 40) u94 94) u104 104),Z2655,Z2655⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z6196,Z1129,Z1129⟩,⟨(R u42 Z2146 42),(R (R Z7145 u40 40) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2912,(R Z7845 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z295,(R (R Z5060 u20 20) u84 84),Z295,Z295⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6628 u122 122),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2327,(R Z7290 u116 116),Z2327,Z2327⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5257 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z6843,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2492,(R (R Z7616 u40 40) u104 104),Z2492,Z2492⟩,Z3318⟩,⟨⟨(R Z721 u94 94),(R (R Z5413 u22 22) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1922 u97 97),(R (R Z6991 u94 94) u122 122),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u49 Z2717 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6288,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2212,(R Z7166 u122 122),Z2212,Z2212⟩,(R u42 Z2984 42)⟩,⟨⟨(R u79 Z340 79),Z5107,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z6656,Z1382,Z1382⟩,⟨Z2352,(R (R (R Z7382 u40 40) u104 104) u122 122),Z2352,Z2352⟩,Z3196⟩,⟨⟨(R u12 Z579 12),(R (R Z5302 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1789 u33 33),(R (R Z6867 u40 40) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2530 113),(R Z7651 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),Z5619,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1956,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1956,Z1956⟩,⟨Z2767,(R Z7760 u116 116),Z2767,Z2767⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z6003 u40 40) u104 104),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z2016,Z7074,Z2016,Z2016⟩,⟨Z2806,(R (R Z7801 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1289,(R Z6500 u94 94),Z1289,Z1289⟩,⟨Z2247,(R Z7240 u94 94),Z2247,Z2247⟩,Z3075⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z6746,Z1452,Z1452⟩,⟨Z2378,(R (R (R Z7471 u40 40) u104 104) u116 116),Z2378,Z2378⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5337 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1827,(R Z6898 u116 116),Z1827,Z1827⟩,⟨(R u49 Z2595 49),(R Z7689 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6111,Z1023,Z1023⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7122 u94 94),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2855,(R (R Z7828 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4790 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1305,Z6572,Z1305,Z1305⟩,⟨Z2285,(R (R Z7273 u40 40) u104 104),Z2285,Z2285⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u12 Z470 12),(R (R Z5231 u20 20) u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1507,(R Z6817 u122 122),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7594 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z695,(R (R Z5384 u22 22) u86 86),Z695,Z695⟩,⟨Z1873,(R (R Z6964 u40 40) u104 104),Z1873,Z1873⟩,⟨(R Z2669 u20 20),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R (R Z6208 u40 40) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2150 42),(R (R Z7152 u40 40) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2932 49),(R Z7851 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z5065 u20 20) u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1341,(R (R Z6636 u40 40) u104 104),Z1341,Z1341⟩,⟨Z2338,(R (R Z7336 u40 40) u104 104),Z2338,Z2338⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5272 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1751,(R Z6847 u122 122),Z1751,Z1751⟩,⟨Z2503,Z7623,Z2503,Z2503⟩,Z3323⟩,⟨⟨(R u15 Z728 15),Z5512,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,Z6995,Z1930,Z1930⟩,⟨(R u113 Z2731 113),(R (R Z7748 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3602⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3860,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1256 u17 17),(R (R Z6323 u40 40) u104 104),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2219,(R (R Z7171 u116 116) u122 122),Z2219,Z2219⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z346 79),Z5153,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1389 u95 95),(R Z6700 u122 122),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2356,(R Z7397 u122 122),Z2356,Z2356⟩,Z3201⟩,⟨⟨(R u12 Z587 12),(R (R Z5308 u20 20) u84 84),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1799,Z6874,Z1799,Z1799⟩,⟨Z2541,(R (R Z7667 u40 40) u104 104),Z2541,Z2541⟩,Z3399⟩,⟨⟨Z758,Z5777,Z758,Z758⟩,⟨Z1960,Z7027,Z1960,Z1960⟩,⟨(R Z2777 u22 22),(R Z7766 u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R (R (R Z912 u81 81) u84 84) u86 86),Z6032,(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨(R Z2027 u104 104),Z7099,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7816 u116 116) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,(R Z6512 u94 94),Z1293,Z1293⟩,⟨(R u12 Z2252 12),Z7248,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3085⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z6755,Z1470,Z1470⟩,⟨Z2388,(R Z7480 u116 116),Z2388,Z2388⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5343 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1834,(R Z6906 u94 94),Z1834,Z1834⟩,⟨(R u49 Z2610 49),(R Z7695 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6143 u40 40) u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u42 Z2138 42),(R (R Z7130 u40 40) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2880 u40 40),(R (R (R Z7832 u40 40) u104 104) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z275,Z4813,Z275,Z275⟩,⟨Z1311,Z6584,Z1311,Z1311⟩,⟨(R Z2293 u76 76),(R (R (R Z7277 u40 40) u104 104) u122 122),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3124⟩,⟨⟨(R u42 Z478 42),(R (R Z5238 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7601,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z706,(R (R Z5388 u22 22) u86 86),Z706,Z706⟩,⟨Z1899,Z6977,Z1899,Z1899⟩,⟨(R Z2673 u20 20),(R (R Z7724 u94 94) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R Z6252 u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2154 42),(R (R Z7156 u40 40) u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u15 Z308 15),(R (R Z5070 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1366,Z1366⟩,⟨Z2343,Z7354,Z2343,Z2343⟩,Z3177⟩,⟨⟨(R u79 Z551 79),(R (R Z5276 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z6855 u122 122),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2510 49),(R Z7637 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3328⟩,⟨⟨(R u15 Z741 15),Z5551,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,Z6999,Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R (R Z7752 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1262,(R Z6348 u122 122),Z1262,Z1262⟩,⟨Z2229,Z7215,Z2229,Z2229⟩,(R u127 Z3045 127)⟩,⟨⟨Z364,Z5164,Z364,Z364⟩,⟨Z1394,Z6721,Z1394,Z1394⟩,⟨(R u42 Z2360 42),Z7445,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R Z3224 u122 122)⟩,⟨⟨(R u12 Z591 12),(R (R Z5312 u20 20) u84 84),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1809,(R Z6880 u122 122),Z1809,Z1809⟩,⟨(R u49 Z2545 49),(R (R Z7671 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3439⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5807,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1970,Z7041,Z1970,Z1970⟩,⟨Z2782,(R (R Z7776 u40 40) u104 104),Z2782,Z2782⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z5853,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1975,(R Z7052 u122 122),Z1975,Z1975⟩,⟨Z2796,(R (R (R Z7781 u40 40) u104 104) u122 122),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6428,Z1273,Z1273⟩,⟨Z2237,Z7223,Z2237,Z2237⟩,(R u127 Z3057 127)⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z5194 u20 20) u22 22) u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6729,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u42 Z2365 42),(R Z7450 u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨(R u15 Z622 15),(R (R Z5328 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u97 97),Z6888,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2550 49),Z7680,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z6068,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u42 Z2090 42),(R Z7106 u122 122),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2840 127),(R (R Z7821 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,(R (R Z4778 u20 20) u84 84),Z249,Z249⟩,⟨Z1298,(R (R Z6543 u40 40) u104 104),Z1298,Z1298⟩,⟨Z2259,(R Z7254 u116 116),Z2259,Z2259⟩,Z3094⟩,⟨⟨(R u65 Z449 65),(R (R Z5222 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,Z6783,Z1493,Z1493⟩,⟨(R Z2396 u106 106),(R Z7578 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z685,(R (R Z5362 u22 22) u86 86),Z685,Z685⟩,⟨Z1859,(R (R Z6925 u40 40) u104 104),Z1859,Z1859⟩,⟨(R u113 Z2636 113),(R Z7710 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R (R Z1072 u81 81) u86 86),Z6172,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2143 42),Z7135,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u88 Z2889 88),(R (R Z7841 u116 116) u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z288,(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86),Z288,Z288⟩,⟨Z1328,(R (R Z6603 u40 40) u104 104),Z1328,Z1328⟩,⟨Z2318,(R Z7284 u116 116),Z2318,Z2318⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5248 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6840,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R (R Z7613 u40 40) u104 104),Z2477,Z2477⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R Z718 u94 94),(R (R Z5408 u22 22) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1918 u97 97),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2707 49),(R Z7738 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R Z1181 u95 95),Z6272,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 Z2162 42),(R Z7162 u122 122),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u42 Z2977 42)⟩,⟨⟨(R u79 Z331 79),(R (R Z5079 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R (R Z6649 u40 40) u104 104) u122 122),Z1376,Z1376⟩,⟨(R u42 Z2349 42),(R (R Z7378 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3192⟩,⟨⟨(R u12 Z567 12),(R (R Z5283 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1770,(R (R Z6864 u40 40) u104 104),Z1770,Z1770⟩,⟨(R u113 Z2525 113),(R (R Z7645 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),Z5558,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1945 u40 40),(R (R Z7016 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2753,Z7757,Z2753,Z2753⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5968,Z864,Z864⟩,⟨(R Z2001 u40 40),(R Z7067 u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2803 u86 86),(R (R Z7798 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1286 u81 81),(R (R Z6467 u40 40) u104 104),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2242,Z7236,Z2242,Z2242⟩,Z3068⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1433 96),(R (R Z6741 u40 40) u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2372,(R Z7467 u122 122),Z2372,Z2372⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5334 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,(R (R Z6894 u40 40) u104 104),Z1821,Z1821⟩,⟨(R u113 Z2577 113),(R Z7685 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z6096,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2122,(R Z7117 u122 122),Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z7825 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,(R (R Z4782 u20 20) u84 84),Z262,Z262⟩,⟨Z1302,Z6556,Z1302,Z1302⟩,⟨Z2273,(R Z7262 u116 116),Z2273,Z2273⟩,Z3107⟩,⟨⟨Z459,(R (R Z5227 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6807 u94 94),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2400 u106 106),Z7589,(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨Z691,(R (R Z5380 u22 22) u86 86),Z691,Z691⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6939 u40 40) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2658,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2658,Z2658⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1142,Z6200,Z1142,Z1142⟩,⟨(R u42 Z2147 42),Z7148,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2920 49),(R Z7846 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z5061 u20 20) u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1338 u122 122),(R (R Z6631 u40 40) u104 104),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2328,(R (R Z7291 u116 116) u122 122),Z2328,Z2328⟩,(R u127 Z3154 127)⟩,⟨⟨Z512,(R (R Z5268 u20 20) u84 84),Z512,Z512⟩,⟨Z1712,Z6844,Z1712,Z1712⟩,⟨Z2493,(R (R (R Z7617 u40 40) u104 104) u122 122),Z2493,Z2493⟩,Z3319⟩,⟨⟨(R Z722 u94 94),(R (R Z5414 u22 22) u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1923 u97 97),Z6992,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2718 49),Z7743,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3596⟩⟩,⟨⟨⟨Z174,Z3849,Z174,Z174⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6292 u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2214,(R Z7167 u116 116),Z2214,Z2214⟩,Z2987⟩,⟨⟨(R u79 Z341 79),Z5111,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1383,Z6660,Z1383,Z1383⟩,⟨(R u42 Z2353 42),(R Z7387 u122 122),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3197⟩,⟨⟨(R u12 Z580 12),(R (R Z5303 u20 20) u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1796,(R (R (R Z6868 u40 40) u104 104) u122 122),Z1796,Z1796⟩,⟨(R u113 Z2531 113),(R (R Z7653 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u79 Z753 79),Z5701,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1957,(R (R Z7020 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2774,(R Z7762 u122 122),Z2774,Z2774⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z6004 u40 40) u104 104),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z2022,(R (R Z7075 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u63 Z2808 63),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1290,(R (R (R Z6505 u40 40) u94 94) u104 104),Z1290,Z1290⟩,⟨Z2248,(R (R (R Z7241 u40 40) u94 94) u104 104),Z2248,Z2248⟩,Z3080⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1454,(R Z6747 u122 122),Z1454,Z1454⟩,⟨Z2382,(R (R Z7472 u40 40) u104 104),Z2382,Z2382⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5338 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1828,Z6899,Z1828,Z1828⟩,⟨(R u49 Z2596 49),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6120,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7123 u94 94),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2859,(R (R (R Z7829 u40 40) u104 104) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4791 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1306,(R (R Z6575 u40 40) u104 104),Z1306,Z1306⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7274 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u12 Z471 12),(R (R Z5232 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1510,(R (R Z6822 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7595,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z697,(R (R Z5385 u22 22) u86 86),Z697,Z697⟩,⟨(R Z1893 u33 33),Z6972,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2670 u20 20),(R Z7718 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R Z6232 u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2151 42),(R (R Z7153 u40 40) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2952 113),(R (R Z7852 u116 116) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R (R Z5067 u20 20) u84 84),Z300,Z300⟩,⟨Z1343,(R (R Z6637 u40 40) u104 104),Z1343,Z1343⟩,⟨Z2340,Z7338,Z2340,Z2340⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5273 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1754,(R (R Z6849 u40 40) u104 104),Z1754,Z1754⟩,⟨(R Z2504 u104 104),(R Z7626 u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3324⟩,⟨⟨(R u15 Z731 15),Z5523,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z6996,Z1931,Z1931⟩,⟨(R u113 Z2732 113),(R (R Z7749 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3603⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1259 u17 17),(R (R Z6324 u40 40) u104 104),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2223,Z7179,Z2223,Z2223⟩,(R u63 Z3031 63)⟩,⟨⟨Z349,Z5156,Z349,Z349⟩,⟨(R Z1390 u95 95),(R Z6709 u122 122),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2357,(R (R Z7427 u40 40) u104 104),Z2357,Z2357⟩,Z3203⟩,⟨⟨(R u12 Z588 12),(R (R Z5309 u20 20) u84 84),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1800,(R Z6875 u116 116),Z1800,Z1800⟩,⟨(R u49 Z2542 49),(R (R Z7668 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5784,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1967,(R Z7028 u116 116),Z1967,Z1967⟩,⟨(R Z2778 u22 22),(R (R Z7767 u116 116) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z6036,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z7100 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),(R Z7817 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4770 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1294,(R (R Z6532 u94 94) u122 122),Z1294,Z1294⟩,⟨(R u42 Z2254 42),(R (R Z7250 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3086⟩,⟨⟨(R u65 Z440 65),(R (R Z5208 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z6757 u40 40) u104 104),Z1471,Z1471⟩,⟨Z2389,(R Z7485 u122 122),Z2389,Z2389⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5346 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1838,Z6907,Z1838,Z1838⟩,⟨(R u113 Z2632 113),(R (R Z7696 u94 94) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R (R Z6144 u40 40) u104 104),Z1063,Z1063⟩,⟨(R u42 Z2139 42),Z7131,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7833,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z277,Z4816,Z277,Z277⟩,⟨Z1313,Z6588,Z1313,Z1313⟩,⟨(R (R Z2294 u76 76) u106 106),Z7278,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u63 Z3125 63)⟩,⟨⟨Z491,(R (R Z5243 u20 20) u84 84),Z491,Z491⟩,⟨(R Z1525 u22 22),(R Z6834 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7605 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z708,(R (R Z5389 u22 22) u86 86),Z708,Z708⟩,⟨Z1901,Z6980,Z1901,Z1901⟩,⟨Z2700,(R (R Z7726 u94 94) u122 122),Z2700,Z2700⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),Z6256,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2155 42),(R (R (R Z7157 u40 40) u104 104) u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u15 Z309 15),(R (R Z5071 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1369,Z1369⟩,⟨Z2344,(R (R Z7355 u40 40) u104 104),Z2344,Z2344⟩,Z3182⟩,⟨⟨(R u79 Z555 79),(R (R Z5277 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1761 u97 97),(R (R Z6856 u40 40) u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2514 49),(R Z7638 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨(R u79 Z742 79),Z5553,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1941,(R Z7000 u122 122),Z1941,Z1941⟩,⟨(R u113 Z2743 113),(R (R (R Z7753 u40 40) u104 104) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1264,(R Z6408 u94 94),Z1264,Z1264⟩,⟨Z2230,(R Z7216 u94 94),Z2230,Z2230⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5183,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u12 Z1397 12),Z6723,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u42 Z2361 42),(R (R Z7446 u40 40) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨Z618,(R (R Z5313 u22 22) u86 86),Z618,Z618⟩,⟨Z1811,(R (R Z6882 u116 116) u122 122),Z1811,Z1811⟩,⟨(R u49 Z2546 49),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5810,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1971 u104 104),Z7043,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,(R (R Z7777 u40 40) u104 104),Z2787,Z2787⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33888 ok33888)
