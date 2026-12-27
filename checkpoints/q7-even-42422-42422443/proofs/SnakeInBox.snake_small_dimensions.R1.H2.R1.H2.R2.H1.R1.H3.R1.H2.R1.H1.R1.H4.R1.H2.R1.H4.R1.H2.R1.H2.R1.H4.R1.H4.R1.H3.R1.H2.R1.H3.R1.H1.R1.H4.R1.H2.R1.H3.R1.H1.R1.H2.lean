import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s12208 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1098989367538319434) (lf 90119) (lf 90119)) (lf 68723839311901) (lf 3359035) (lf 100059853537332)) (node (lf 13758505101) (lf 112713499443340) (lf 3539321) (lf 8053751872)) (node (lf 3959660571) (lf 876647) (lf 8322187331) (lf 16375513183)) (node (lf 1548459) (lf 112434676557187077582389332) (lf 7527109337371195686940) (lf 101167015591986))) (node (node (lf 4630618117) (lf 1614019) (lf 3211591) (lf 112157702848564)) (node (lf 1140957193) (lf 102158438002440724053245970) (lf 918823943845543952) (lf 112157702914124)) (node (lf 10478020867438799912972) (lf 7315726437) (lf 918813493921480720) (lf 945830694444744712)) (node (lf 837769598262853778) (lf 13872496543863466033208) (lf 918820093944234012) (lf 107764756545596))) (node (node (lf 13355835527) (lf 15637995717) (lf 3408215) (lf 117656066375732)) (node (lf 12013756563) (lf 64327135043605) (lf 10939269160) (lf 981897976786665550)) (node (lf 1269911) (lf 1908841) (lf 79173159223312) (lf 909804096448970764)) (node (lf 1499191) (lf 1007735) (lf 8321925160) (lf 13556875338))) (node (node (lf 13624254603) (lf 8634058123378647646346) (lf 3178861) (lf 102262903570490)) (node (lf 1237139) (lf 189124053770324) (lf 102265521045562) (lf 117655798153302)) (node (lf 1035923583015338118) (lf 7584211023) (lf 837755296490520604) (lf 882786896731209748)) (node (lf 1531963) (lf 3490065) (lf 113258019799080) (lf 9002857885863061717048)))) (node (node (node (node (lf 1138821) (lf 127550597431384) (lf 1138821) (lf 1138821)) (lf 532543) (lf 3408193) (lf 112155286831156)) (node (lf 5301985295) (lf 13893189774) (lf 3391869) (lf 117656066375744)) (node (lf 10537361547) (lf 1925349) (lf 7526974222785304559632) (lf 111057050468426)) (node (lf 1433647) (lf 16443654372) (lf 918820090991345692) (lf 127555295051826))) (node (node (lf 13221568645) (lf 1613893) (lf 3195211) (lf 963883575726948404)) (node (lf 79724123619464) (lf 981902380672499858) (lf 89619862257680) (lf 963882478765523020)) (node (lf 12684861595) (lf 7315693637) (lf 981863889644191760) (lf 91268860657676)) (node (lf 64325255864371) (lf 8389615723) (lf 927827293467426844) (lf 12617187388))) (node (node (lf 1122313) (lf 15570878660) (lf 3277145) (lf 8053981236)) (node (lf 1220629) (lf 48934106587159) (lf 95668450885678) (lf 981902372551442516)) (node (lf 2214830097) (lf 66528037642281) (lf 7896134284241535614992) (lf 93468420816916)) (node (lf 1515577) (lf 14093861976347205419070) (lf 113254932676648) (lf 16375513176))) (node (node (lf 13624369291) (lf 5167996941) (lf 3457393) (lf 112157702848576)) (node (lf 14429642899) (lf 12765696389844703002650) (lf 10939760704) (lf 9396019212)) (node (lf 57727112241161) (lf 1657386792662171752) (lf 85769423487004) (lf 9002956945263654748180)) (node (lf 103366643826858) (lf 3227927) (lf 117655261069352) (lf 945859281747066940)))) (node (node (node (lf 1204359) (lf 11806208975238779568160) (lf 3522881) (lf 119852807749684)) (node (lf 11745222795) (lf 7583948817) (lf 3539325) (lf 8053981248)) (node (lf 12550627467) (lf 1925351) (lf 79169132494864) (lf 134148203937855)) (node (lf 11745452175) (lf 8121147447) (lf 981870486714056732) (lf 107764488110136))) (node (node (lf 2617319431) (lf 97926681115943859833552900) (lf 3211601) (lf 113258019799092)) (node (lf 5570224147) (lf 64327403610195) (lf 837759151358033948) (lf 981897974504915022)) (node (lf 12684861581) (lf 16443547845) (lf 819734301314039824) (lf 107761535320076)) (node (lf 33538930286613) (lf 8255266907) (lf 85769960718364) (lf 111063828348996))) (node (node (lf 1122439) (lf 1663051) (lf 3490139) (lf 100063611715638)) (node (lf 83418980840616371454885892) (lf 103367511432038389123694614) (lf 95668451278894) (lf 119854284357716)) (node (lf 352291) (lf 15638249700) (lf 79172354080784) (lf 107762072190996)) (node (lf 35737953558569) (lf 3227907) (lf 7516717096) (lf 6936804525309719674918))) (node (node (lf 9887797105876965343236) (lf 7315497029) (lf 3277173) (lf 963883575726948416)) (node (lf 12416376969) (lf 120410617757850) (lf 113260637093966) (lf 11409285162)) (node (lf 10920940896786378440712) (lf 16309182643) (lf 918820090991247388) (lf 103365233573926)) (node (lf 35738222026805) (lf 3490079) (lf 8322416680) (lf 9003056046445689634876)))) (node (node (node (lf 872488965) (lf 565315) (lf 3227973) (lf 927853678659469364)) (node (lf 13892968591) (lf 184725470298128) (lf 3506559) (lf 927853681478058060)) (node (lf 33537050976269) (lf 1990891) (lf 79172353720336) (lf 101164197019656)) (node (lf 1425552) (lf 66528305946681) (lf 7600977378459460927516) (lf 12348751928))) (node (node (lf 9597689991) (lf 14430101703) (lf 3162451) (lf 8322187316)) (node (lf 12013707411) (lf 64327135158293) (lf 89620667564060) (lf 963883577471844430)) (node (lf 221207) (lf 108203214782563847118569510) (lf 963849490866372624) (lf 134149814779916)) (node (lf 11363464596172608782356) (lf 1711436586065756268) (lf 4295393320) (lf 134153572876356))) (node (node (lf 5033271307) (lf 113813212455051) (lf 3309923) (lf 102260219052090)) (node (lf 1237015) (lf 66526426882133) (lf 8053612596) (lf 8322416724)) (node (lf 1368103) (lf 68727060930637) (lf 963849493148254224) (lf 9932996628)) (node (lf 66524816023605) (lf 3326217) (lf 112155823800360) (lf 7453331383668640809016))) (node (node (lf 10537246859) (lf 13758980293) (lf 3408249) (lf 113258019799104)) (node (lf 12349259924) (lf 14631403676) (lf 7516880931) (lf 14093639762)) (node (lf 10994736881380117200906) (lf 68727597867061) (lf 981870486713958428) (lf 97867943788586)) (node (lf 68723570860085) (lf 3309867) (lf 963865983540953134) (lf 9002956972751445442630))))) (node (node (node (node (node (lf 155659) (lf 1098993765584666706) (lf 155659) (lf 155659)) (lf 68723570810909) (lf 3391803) (lf 918834384642424884)) (node (lf 10537246853) (lf 5302214727) (lf 3187075) (lf 8322187328)) (node (lf 6107144219) (lf 942187) (lf 10939760752) (lf 945863680263340100)) (node (lf 1400973) (lf 112434528969722038816768052) (lf 837755300114546716) (lf 103366038880306))) (node (node (lf 4630683653) (lf 1630403) (lf 3227975) (lf 112158239719476)) (node (lf 10035172900632860393480) (lf 120410953375891) (lf 927831143100301328) (lf 112158239785036)) (node (lf 86322065875085) (lf 7852597349) (lf 927820693310439440) (lf 9002956938666584981512)) (node (lf 1089971177395601554) (lf 13872496543862660726840) (lf 918820094212669468) (lf 108864268189756))) (node (node (lf 11208417415) (lf 13356277897) (lf 3424599) (lf 119854284357684)) (node (lf 14161240211) (lf 12544308436063486623764) (lf 95668450787374) (lf 113257751642190)) (node (lf 1269903) (lf 66528037642343) (lf 918813494458548240) (lf 9002920912068589207564)) (node (lf 101717107957927) (lf 1007727) (lf 100059853537320) (lf 14093582418))) (node (node (lf 11476787339) (lf 8634058124478159274122) (lf 3195245) (lf 927853678659469376)) (node (lf 1237127) (lf 1794139) (lf 102265521143866) (lf 117656066588758)) (node (lf 1035927981061849222) (lf 7584210991) (lf 85766202261532) (lf 9002893894868871446548)) (node (lf 94905178124558541550665754) (lf 3277077) (lf 7516880936) (lf 882806689282687032)))) (node (node (node (node (lf 1204357) (lf 134148204101720) (lf 1204357) (lf 1204357)) (lf 516155) (lf 3440961) (lf 113254932676660)) (node (lf 9731956875) (lf 13893157006) (lf 3416479) (lf 119854284357696)) (node (lf 12550643867) (lf 1990885) (lf 702640712344371216) (lf 115455096979538)) (node (lf 11142328850567594852366) (lf 2007268) (lf 927827290380304412) (lf 11946262578))) (node (node (lf 10000375941) (lf 11953940565911115702338) (lf 3244363) (lf 981897974504865844)) (node (lf 1543675923) (lf 1089988771729391762) (lf 89619862323216) (lf 112158240014412)) (node (lf 103914386137229) (lf 7852564549) (lf 79172353818640) (lf 97865930522636)) (node (lf 33538661834773) (lf 8389615707) (lf 963856087936303132) (lf 127555966140476))) (node (node (lf 1188959098322862084) (lf 13289160840) (lf 3359067) (lf 8322416692)) (node (lf 46732801187861) (lf 103367511432038939215151174) (lf 918829992434565166) (lf 117655261069396)) (node (lf 4362346525) (lf 13282196226605860044900) (lf 927820696129224720) (lf 97866467393556)) (node (lf 35737953558581) (lf 3162371) (lf 5637668904) (lf 15570141288))) (node (node (lf 1155085) (lf 59928551710789) (lf 3482023) (lf 112158239719488)) (node (lf 14429905047) (lf 12765696389844702937114) (lf 927853684363739212) (lf 9932890132)) (node (lf 57728185999369) (lf 7852679251) (lf 85769960357916) (lf 1098959680724205588)) (node (lf 103366643761306) (lf 3490077) (lf 119854284357672) (lf 9002956967253887303740)))) (node (node (node (lf 1204363) (lf 1441187619047702584) (lf 3547567) (lf 7516717108)) (node (lf 13892706443) (lf 7583932433) (lf 3359103) (lf 8322416704)) (node (lf 14698111115) (lf 1990887) (lf 918813493921382416) (lf 127550597431391)) (node (lf 11745419407) (lf 7986667575) (lf 85769423683612) (lf 108863999754296))) (node (node (lf 2617368583) (lf 1026932878448541828) (lf 3244369) (lf 119852807913524)) (node (lf 5570453523) (lf 48933972369429) (lf 89620667170844) (lf 113257214541902)) (node (lf 846763051944411276) (lf 7047274567) (lf 819734305072136208) (lf 111060070252556)) (node (lf 64325524332597) (lf 8255135803) (lf 85770229153820) (lf 115461874925636))) (node (node (lf 1122437) (lf 99740291233317385855918146) (lf 3318163) (lf 927841586850152502)) (node (lf 10537312403) (lf 14430126278) (lf 95668451344430) (lf 119854821228628)) (node (lf 1368227) (lf 7315742795) (lf 79172890951696) (lf 115458653700116)) (node (lf 66524816023607) (lf 3318163) (lf 8053588008) (lf 9002857875967457067046))) (node (node (lf 9887797112474035109892) (lf 5167947789) (lf 3309941) (lf 981897974504865856)) (node (lf 12416360585) (lf 1794253) (lf 113260637323342) (lf 12617244732)) (node (lf 1333122668064743432) (lf 2007157) (lf 927827290380206108) (lf 11140792358)) (node (lf 35738222026781) (lf 3162407) (lf 8322482216) (lf 945863679793578052)))) (node (node (node (lf 1409359877) (lf 581699) (lf 3260741) (lf 112155823800372)) (node (lf 7600842263877932630150) (lf 1728595) (lf 734172510832263184) (lf 927853681746493516)) (node (lf 10478020867438799962132) (lf 1990851) (lf 79172890591248) (lf 103363220307976)) (node (lf 1466419) (lf 66527500640313) (lf 918820091528314908) (lf 127555697705016))) (node (node (lf 10134560903) (lf 15503843527) (lf 3342675) (lf 981902372551442484)) (node (lf 14161191059) (lf 64327403610181) (lf 89620667629596) (lf 963883578008715342)) (node (lf 221199) (lf 15638257863) (lf 981863889644290064) (lf 7231952416195958210572)) (node (lf 11363716799950966136882) (lf 1711436586065756220) (lf 112155286732840) (lf 13288276038))) (node (node (lf 5033517067) (lf 129207314800843) (lf 3424615) (lf 102262098100282)) (node (lf 5838659591) (lf 1549304248486510676) (lf 8321925155) (lf 8322482260)) (node (lf 88859811084653856798556166) (lf 13429788193594314408036) (lf 963849493416689680) (lf 134150351650836)) (node (lf 66524279119913) (lf 3178765) (lf 112157702848552) (lf 846777890921480248))) (node (node (lf 86321394720901) (lf 112713566560397) (lf 3424633) (lf 117653516222528)) (node (lf 12349259912) (lf 778331) (lf 10939662420) (lf 778328)) (node (lf 12550791339) (lf 66528306045013) (lf 85769423585308) (lf 101166478721066)) (node (lf 68723570860061) (lf 3359023) (lf 95665028497454) (lf 9002956974950468698186))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9003056058540317540434) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12685107357) (lf 3350935) (lf 918836583665713204)) (node (lf 7526974222789667537028) (lf 7449731147) (lf 3219847) (lf 981902372551442496)) (node (lf 6107389979) (lf 106994141370981130044981282) (lf 702640710196887568) (lf 107758515585092)) (node (lf 1548429) (lf 16443654372) (lf 837755300651417628) (lf 107764085456946))) (node (node (lf 9463472261) (lf 1663171) (lf 3293511) (lf 112158508154932)) (node (lf 9731956877) (lf 133605092909203) (lf 89619862028304) (lf 112158508220492)) (node (lf 10537361557) (lf 7047258181) (lf 79170474770448) (lf 1098953083654438920)) (node (lf 1089973376418857106) (lf 13872496542763149099064) (lf 927827290783072284) (lf 111063291478076))) (node (node (lf 13355901063) (lf 15637995657) (lf 3490135) (lf 119854821228596)) (node (lf 14161436819) (lf 12544308436063486509076) (lf 819750800632234030) (lf 113258020077646)) (node (lf 1237135) (lf 62129454243881) (lf 918813496874467344) (lf 76973062422540)) (node (lf 828762948696850582) (lf 1007711) (lf 100063611633704) (lf 134154512400466))) (node (node (lf 13624270987) (lf 1679437) (lf 3244397) (lf 112155823800384)) (node (lf 1499287) (lf 12765696389844703002698) (lf 113260637044800) (lf 117656066654294)) (node (lf 31338833174537) (lf 7584211053) (lf 918820090991149084) (lf 945837291514511380)) (node (lf 94905178124558541550600218) (lf 3293461) (lf 8053751848) (lf 9002902924058358759484)))) (node (node (node (lf 1335429) (lf 516151) (lf 3473729) (lf 5637668916)) (node (lf 9731956871) (lf 7583948877) (lf 3441021) (lf 119854821228608)) (node (lf 12550627475) (lf 1876163) (lf 702640715028725776) (lf 115455969452114)) (node (lf 11142328850567594819598) (lf 8121147495) (lf 85767544635420) (lf 134152364916786))) (node (node (lf 13221601413) (lf 11953940561512599404548) (lf 3293515) (lf 113257214492724)) (node (lf 3422724115) (lf 1089990970752647314) (lf 89619862355984) (lf 112158508515404)) (node (lf 10537312397) (lf 16443580645) (lf 79172890689552) (lf 101164465455116)) (node (lf 64325524299827) (lf 8389615675) (lf 981870486714220572) (lf 12617351228))) (node (node (lf 9740061023700435124228) (lf 15570878600) (lf 3391835) (lf 8322482228)) (node (lf 10182981046450943836164) (lf 103367511432038939215151126) (lf 95668451049518) (lf 117655797940308)) (node (lf 4362346513) (lf 13282160193960349040680) (lf 963849490866536464) (lf 101165002326036)) (node (lf 31339772813353) (lf 3187075) (lf 117653516058664) (lf 134155988795496))) (node (node (lf 15944059559941) (lf 42336231399437) (lf 3539313) (lf 112158508154944)) (node (lf 10134659209) (lf 14698569931) (lf 112161125695564) (lf 945837291984273428)) (node (lf 1333096278779019272) (lf 7852679219) (lf 783712102706954268) (lf 9003056024455457079316)) (node (lf 102816283967642) (lf 3522845) (lf 119854821228584) (lf 1044938474623008828)))) (node (node (node (lf 1335435) (lf 1441187619047702560) (lf 3178821) (lf 8053588020)) (node (lf 11745222791) (lf 184725470298188) (lf 3383707) (lf 8322482240)) (node (lf 14698373275) (lf 1892547) (lf 927820693310341136) (lf 6789032397843495747592)) (node (lf 96218677297294) (lf 66528306077785) (lf 85769960554524) (lf 111063023042616))) (node (node (lf 2617434119) (lf 1630279) (lf 3260753) (lf 7516880948)) (node (lf 10134659219) (lf 64327135158341) (lf 927831143905607708) (lf 113257751412814)) (node (lf 270363) (lf 7047274535) (lf 918813493921579024) (lf 127552744914956)) (node (lf 64325255864341) (lf 68727732084845) (lf 85770229383196) (lf 13154058308))) (node (node (lf 1187977) (lf 99740291179273090748661770) (lf 3514795) (lf 918836583665762362)) (node (lf 10537312389) (lf 14430126230) (lf 95668451377198) (lf 119855089664084)) (node (lf 1400995) (lf 7315742763) (lf 79173159387152) (lf 9932832788)) (node (lf 66524279136297) (lf 3178761) (lf 8322023464) (lf 9002857878166480322602))) (node (node (lf 86321394720907) (lf 7315496973) (lf 3252619) (lf 113257214492736)) (node (lf 101165137297544) (lf 1794205) (lf 113260637388878) (lf 13154115652)) (node (lf 1400875) (lf 66528306159701) (lf 85767544537116) (lf 127554489745446)) (node (lf 68723839311931) (lf 3424553) (lf 95663149285422) (lf 9002956971651933814852)))) (node (node (node (lf 4630585349) (lf 614467) (lf 3342661) (lf 963882476215304244)) (node (lf 1187857) (lf 50033618231379) (lf 837759150552727568) (lf 963882476215369804)) (node (lf 10478020867438799962124) (lf 1990819) (lf 783705505637187600) (lf 127552476479496)) (node (lf 102816619585683) (lf 13872496543863466164312) (lf 7896125283639350624284) (lf 12348915768))) (node (node (lf 11208302727) (lf 13893165191) (lf 3490133) (lf 117655261069364)) (node (lf 12013723795) (lf 48933972254741) (lf 89620667662364) (lf 963883578277150798)) (node (lf 778267) (lf 15638257831) (lf 79172353916944) (lf 828739304498331660)) (node (lf 93091568025198314593337364) (lf 1711436586065690684) (lf 7516618792) (lf 13556711498))) (node (node (lf 9597722763) (lf 8043708269824413548682) (lf 3178857) (lf 918836584202731578)) (node (lf 5838921751) (lf 189121973370964) (lf 102265520652346) (lf 981902374564741206)) (node (lf 88859811120685952352403462) (lf 13429734148749317144652) (lf 79172891181072) (lf 846758099712180244)) (node (lf 66524816023593) (lf 3260685) (lf 112158239719464) (lf 8560136028093227171896))) (node (node (lf 9731940485) (lf 13758980237) (lf 3449251) (lf 119852807913536)) (node (lf 12349243528) (lf 778327) (lf 8053751843) (lf 15570108511)) (node (lf 11745452171) (lf 66528305913909) (lf 85769960456220) (lf 11409227818)) (node (lf 35738221977629) (lf 3391797) (lf 95665565368366) (lf 111057922883658))))) (node (node (node (node (node (lf 1106053) (lf 1098993765584830546) (lf 1106053) (lf 1106053)) (lf 12685099164) (lf 3375425) (lf 102262634922036)) (node (lf 3154255887) (lf 13893189830) (lf 3375485) (lf 117655261069376)) (node (lf 10537361555) (lf 1892581) (lf 702640711002193936) (lf 107759388057668)) (node (lf 12617859212) (lf 2007282) (lf 837755300919853084) (lf 11946098738))) (node (node (lf 10000343173) (lf 1728707) (lf 3162443) (lf 113255335444532)) (node (lf 9731940489) (lf 1089990970954113218) (lf 79170474893328) (lf 963882478497087564)) (node (lf 10537361549) (lf 7852630117) (lf 963849490866274320) (lf 81373255860236)) (node (lf 33538930286643) (lf 8389615731) (lf 927827293198991388) (lf 115461338054716))) (node (node (lf 13356032135) (lf 15637979273) (lf 3211609) (lf 119855089664052)) (node (lf 7748434236364146507923) (lf 48934106587207) (lf 837765199141748782) (lf 113258020143182)) (node (lf 10335993998) (lf 62129454227497) (lf 927820693713305616) (lf 1098955282677694476)) (node (lf 100617260679318) (lf 909407) (lf 112155286831144) (lf 15570108504))) (node (node (lf 11476885643) (lf 7315497035) (lf 3285391) (lf 963882476215304256)) (node (lf 1761431) (lf 12765570287405265141786) (lf 10939662400) (lf 74774039224328)) (node (lf 57728185999399) (lf 7584194665) (lf 85767544438812) (lf 8560235087493820203028)) (node (lf 846779546229620890) (lf 3326229) (lf 8322187304) (lf 9002920938456868274236)))) (node (node (node (lf 1138823) (lf 516143) (lf 3506497) (lf 117653516058676)) (node (lf 13892722831) (lf 5302231057) (lf 3506557) (lf 119855089664064)) (node (lf 14698111123) (lf 1876131) (lf 819734300642836496) (lf 7248535640)) (node (lf 11745452199) (lf 8121147479) (lf 963856087936139292) (lf 103366441533496))) (node (node (lf 13221666949) (lf 11953940565910645915652) (lf 3178833) (lf 113257751363636)) (node (lf 5570207763) (lf 48933972369477) (lf 783715955829489692) (lf 963883575726997582)) (node (lf 12684861589) (lf 15638241477) (lf 79173159125008) (lf 103363488743436)) (node (lf 64324987412501) (lf 8255332443) (lf 85769423847452) (lf 134153036005436))) (node (node (lf 1188972292462395396) (lf 15570862216) (lf 3440987) (lf 927841584031465526)) (node (lf 10182981059645083369476) (lf 103367511432038939215052822) (lf 981880387217866798) (lf 117656066375764)) (node (lf 319523) (lf 13282196222757368004648) (lf 981863889644453904) (lf 103364025614356)) (node (lf 66524279136309) (lf 3219847) (lf 119852807749672) (lf 16375513196))) (node (node (lf 42333143965709) (lf 59928551710733) (lf 3178869) (lf 113255335444544)) (node (lf 12416376981) (lf 14698504347) (lf 113255335444515) (lf 81370236518420)) (node (lf 1333122668064743462) (lf 7718199347) (lf 85766202359836) (lf 101166210285606)) (node (lf 1548349) (lf 3359007) (lf 8053981224) (lf 1098981670956761148)))) (node (node (node (lf 7158066364012550996100) (lf 1441187619047669792) (lf 3195205) (lf 8322023476)) (node (lf 13892706439) (lf 184723188580368) (lf 3441023) (lf 927853679062138956)) (node (lf 1286173) (lf 1892515) (lf 79170474672144) (lf 91268592222216)) (node (lf 1433745) (lf 66528306077753) (lf 85770228989980) (lf 115461069619256))) (node (node (lf 4765048839) (lf 12027736546106338197510) (lf 3293521) (lf 8053751860)) (node (lf 10403094675) (lf 46734814781461) (lf 89620667334684) (lf 113258019848270)) (node (lf 778273) (lf 6912794663) (lf 79170474868752) (lf 9396125708)) (node (lf 64325524299797) (lf 68727329366077) (lf 100059182432296) (lf 13154222148))) (node (node (lf 2885787659) (lf 120410416455883) (lf 3162467) (lf 927843783054721082)) (node (lf 85771907383428) (lf 14430027926) (lf 8053489699) (lf 8053981268)) (node (lf 1466531) (lf 7181262891) (lf 963849492611383312) (lf 127553281785876)) (node (lf 35737953542185) (lf 3293449) (lf 927853678659469352) (lf 7305757431078695960632))) (node (node (lf 9731940491) (lf 59928551661581) (lf 3375481) (lf 113257751363648)) (node (lf 10067542152) (lf 1679517) (lf 113260637421646) (lf 13556768842)) (node (lf 10994736874783047434250) (lf 68727597867093) (lf 963856087936040988) (lf 11140956198)) (node (lf 33539064504349) (lf 3162411) (lf 927837186387722286) (lf 1098986069003272260)))) (node (node (node (lf 1409392645) (lf 680003) (lf 3162439) (lf 981896874993221684)) (node (lf 1140973581) (lf 102158438020456222141603906) (lf 89619861864464) (lf 981896874993287244)) (node (lf 10478020865789331144716) (lf 1876069) (lf 79169132593168) (lf 9127690248)) (node (lf 133602945163411) (lf 13872496543863466164280) (lf 918820093407363100) (lf 134152767569976))) (node (node (lf 11208351879) (lf 8486466157489704943750) (lf 3359063) (lf 117655797940276)) (node (lf 14161207443) (lf 64327403610133) (lf 102265520603176) (lf 981897976518230094)) (node (lf 86441664369572614215221262) (lf 15503777959) (lf 79172890787856) (lf 7748542315054057996300)) (node (lf 11363716799950966136852) (lf 1711436585663037500) (lf 8053489704) (lf 127556905664586))) (node (node (lf 10403029131) (lf 8634004080183119200394) (lf 3309929) (lf 918836586887086138)) (node (lf 10256777044238822162438) (lf 189124053770326) (lf 981886984287633466) (lf 981902374833176662)) (node (lf 100617059360903) (lf 13429788191944845590604) (lf 85765396955164) (lf 7748515297854340235284)) (node (lf 1515702) (lf 3326221) (lf 113255335444520) (lf 846777892263657528))) (node (node (lf 10537279629) (lf 13758931085) (lf 3506553) (lf 7516880960)) (node (lf 1269787) (lf 778319) (lf 8322187299) (lf 884831)) (node (lf 12550758539) (lf 68727329169461) (lf 85770228891676) (lf 134151828045866)) (node (lf 68723839311925) (lf 3424565) (lf 95665833803822) (lf 1044946171472969802))))))
set_option maxRecDepth 524288 in
private def p12208 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcbc105464985da1d821c1c395057e0e0a198c33104651916016841e82f30d540bc436f825a2032059c36f0166087a317c0e701ed188e045808d002d0f861f0818a83c704041d681e28c2b0e3c1d040c3820e04ca05fc0c3017e051a303c3ab077515f61d584968a5b0264145440388061022082c3b30209124e1d583bc871303ac16b434587da0472168c3df08390b3e16886230c920d14296828d0c5e0b3c03f8492868b0e24168c2f7059f19241a286230afa18540a5864d04020b44167828d06b218bc24b83ad0756181c322811503d601540c18828868b15f430a814b0c9a08041a242d18c9a14b42be86150296135c2048459081e0fac202820105a20e2631182930c910cb619683888ec7073c08e863f87d6103a31bc17b030d126608084988b7f041c0848016893307ec24c44d9804201ca26bc201039d12661d681e4892f073c1de846f88b2102203ec0d508dd01de03e8077002d1256015808487db0fb42484105820a0baa237c0d3002d0ea60a280f6874f0cf401e8160868f0cf40b042cf859e0bdc32682cf03de15f430a814b068b122c207840507d6102422c82d0860b040c172c3ab05d50b4617986450c6e040c1d582e902360ae41dd42cf8c46192416782930a590b3e2df86490c460b3c326835903de0a34317808f05120a2c12882390c7e0bd4322863707560a741de82e5080a123a167c6150c9a0d640f784d909ae15f4103848b08161024206844308b2116c1df83bd07820f0c1d483ab074e0da43228293051a0d141a381150a5a18bc182808f051611bc0a3823504720e0c06c863f059e0ac4168449380aa20a2245c14b039d0f861f0840e891303f407281de88db1044236448582060eac241c29d05d111f619e881c80770eac1744039807200ec0a3447584720b5a238c0c506e20692235c0070022035a234c3bb064e0ef210cc219101d0896112882c88cf1d7c3b1445585f6211a229c01b105d114617d87f687a7016c1e94413841e20fa1fcc219104d0a861ab882a842f086c1fc418b8412085a0bbc20f0315056e0a88176829f053c0ad415d829e05720c6c20f0319095610e825484270824109421184120842116c219045908ae10c822a843f087c1504237843608da14fc21f053d0b9e17d82e685d70bec17542e585f60b92208c413082104fe22a813e887b115421e43eb88aa0faa202c45508a10f8622a83e087bf10141ef43d9880a0f6221bc453086d116e2358468867311f419c43ff88fa0ffa221c47d088511662458488889b122c22644038916100a1fec48b07f90fbe24a83ee87a312541e8444b892a112a21fc495087d100624a840088af119c238444988ce1122219c475086510ae23a842a888f12142234431890a10c2182c48306090f2e24183ca8873120c21c43c989320f221f8c49707910fbe24983c88673116c19c430588ae0c121f4c459060904fe1f8813e87a30fbc09f40df87d2037a002c3d100090f2e1e58004841700bc20f41e38416078a0f2c20b03c90ba617d82e885970bf416542cd85fa0b32168c2fd05a10b3e17e82ce84a70874129481d82a6210a119c2210465089e11388448fe70cfc4124765844a208a3b0c225103908c610c8230863700b418d4263844a098a12ec22504b90a9e11382a682c7054c0b141a182ae0682154c227055106960ab81a4847f088c11f425f844a097a130c22504c10ab611382ac88e7088c3b041a382ae068a216c02f08590fd623e83f4888b115422243e587ca11ca3b0c047067e08fa04ac0950122005a117c219045d05fe088817e8ebf1d8415882bf05761d7a3b0c76505720ad43b047658eca0b043f942ab844e0aaa425c14b03e6040408d43ed88260fb23fbc10507660a7417441c581ca071223dc47d08f51fd619e83508ec71d8c3fb82b30fe90aae1b882aa9093042403c813285570314155484782060a741734233805a08ca0a0c14101e9211605d82ac908700f40b14841844e02ec15543d788be114c1eb483f810e063241ec379077505e60a8805702f120ee21083da906f039c16a43d3843a0d5c1e988369073050407b483782a2016c0bc43e588a60f921f3c40507cd085619f8214906b023c144483386c6083c043818a9063015c40c482f857e033a416c19500ca026412f482b80b605da414c08f0151209e00e822c904b070c10a482380c209721fdc49507f5208607380fa82c3054c0b0421582a6085240fc09905112076030826083470dc406281a2902b0c1440a835e903700ac09580d69033006413a80a100e1205e182881588c2120c22b481386a60d72408c35506b9203e116835f0ca31064232c47508c90fde1fb848308291716076814684630cac01182c104610c6e18d830b046709fc119442781d60b521f1c46707c502de213848307b502d605b80b5028d109622984248b87120c213441f844208ca1e6c3cd083d10b6110842c8843120c1fb43cf879e10a21fcc333046d0f3e1e7842087a709541e983f8885b0cc411943f38172035a1e9c3d308590e2e24183f2869f0cd41a7438781c6038400b4215808e058a0e7c209042907361c5830b070d06a60d481d90396075c2e241a9835219440e685d28353073c0ed85c2834f069c40881a90f5d05fe0bf81ea834f203c0d981a70f1906a60d4878290231e3c407c79f035a1e02406c02b01ad) (ReplayFast.packedGroup 6 0xbd4118866f0d6e1acc2d2869706b204f2118c23905e601cc38082ff05b6095c11883590d8e0df4318423185fe1c040398257044e08c433c86c70bc20f1c09b81dd08d908c617f870100e608e417982db04ae0bd4113823084af1b141bb86c284630f1c17f813706ee0d6433b85a7027b0804429407388ea08e438082ff05fa01cc35d86e50dc20bcc353829306b2156441a82ed0e1a209c38740738e0204f41bb823900e60bfc17e86bd05e61aa416e883504ae0a7a09ec2ff05fa1abc11c82f3044e1c041e2813d026e0bf433d869d0d961b3c14983590a9a023c41a828b05da0bd4389870f0b56090412282010e0e1b9c1f6823104d90b761bb82dd05261b8a12bc257083e00bc17682df057e0ae438542df8dde0ac4376410f821e005a14fc29f05760ac41768702853f1c1415a82ed0e1508e617d82fd04721b7c17e82fb04721c0436e83770d9108e638082df04720a7a16fc2d70eee0a7e17f82fb0d620bfc17d829e85bb156c1bb85588463105421c82c104610b6e34d83770d310a7e35f83770d810a66176882f06320a9a14bc18f008d094e0cb804684630a7c37c42278e021bfc1b3832305fe1bec1ca8227052a10c421b846308be0d2c180835c844f1bfc38082270dea1bfc13a86e904ca01cc3224227864609c411386fa813b00a420f407380e60c24380829704621bfc1b382db04a61bdc3b081850de60bd412986f700c200b417f808503060274378829906aa10c4231835a84a70bfc1338253052a10c421442db86ce0bfc132827b052a10bc2e182530ded08c617f86ff0dd20d9c13a8295086a112417e82310df50a5e039832f0df901ce03986f484630e5416f422785fa0aec1ca822b07c60b6a039c7010dfe09c418f8073082a10cc1154073887201cc15a829e80e71bfc13885c304a60c2c18f8073044e08ac118841a844f0aec113423188920bf416e82278e16089c38440738dfe09c42e18253052e0c2437b86f90dd60b041188023083a0f9c1ef84530dd20edc42c86f3023206dc0394859804608640c083550de10ede21083b70de60604378815b107706240cc4297852e10ce15d86fa852f027418f829704e21bfa14fc2fb05fa0dac14f429785fe0a5c219822a84a70bfc17d835304a520c62308382904b02ec00b435b876e0c9c1ad480d8ea206bc3c247b186ee1ec23f1c6a50c360de435144338866106230ac14d0c2a062a3bcc3ab077111d611c84750eef051414540b780e202dc4124775847214b2395c727035e1caa223c4470ef11cee406873a8e7b03540698095028e042403e473b859e17941bf85f28cb3054c0ca41f983f207fc32c44dd829a073a1d2c1dd074909be137818a867f03940e3432b86521372136c01d0655011e19f804681a30344136427384e609c413a873a84e71f8c139873c8ed305540c3417182e20fd4205474181e2051a38fc4670ebe0af4157876888db11b40c5471d84ea099c3a04717906220ec0ad416b82d61c7a236c46d06d10db602d836c82d71ddc0b487ca82cb059438e871702ce1c620b2c85902d605943ba48598ede05a43cd48578e361eac0b48770874b0d241d2485583e62152391c38701f5143615782bb0e450dc61b8850c90ab04043b143a5874a062a154c0bf0551214e1b4846d039d21460a280a885970e3c165484f8756040c17443ed87da0ef2324c1f90ca90e9632483a4909b1504101851e8fef009404246158c921852286c0c505590ed61f783b50739005600a81ff0402141200ac50d03fa14ba006c00d002a02123c5c0070fed1d663ac81af0f15161e0f881fd03fe161a2dac1fd03fe16d202fc05f00ba051a423c1cd10150e860a58201042219241bb83a0908b06dc3e4484383ea20fe1d6882386ee0eea161c37f01960b0a406c37d06f2179a274c2d709d20b4a356c6ad06fa18923e0c3ab02061ede1dd83ed87da046a3d8c37f059d1d261bf83be8023004c008809a81d703ac0e340dd81ba0b32399c7570f9a06bc3c444e981d20ab209ac47b073d04860a582010421047e08f81350241138e0218162888f06bc3a4426d8f6e1cdc13687c0808f011c0b0426f8c920e8a135c379088d041e19b83a281a303443d8826f0e61034613b826b0e6501ce068800300e5031e08380c684330ca410c44dd8042208a195c2bb0655135e194880c87070c841c141e383f6078a259c14b09ad0a860a882a0896312cc25884e303e612f2258c1f5040212c2259c4dd09d207ec259415b80ae0d540ad432b865608ba417c2ed04c120b605a80d6905705ec0f040418082051a3c3c75503561e1a414c1c303bd0f561c583d4904f0ac4366444786fa1b6201bc283006d053e19a803102d2053a168c2d104590fc605c81a4866f11ec1f84037806e0cdc11b4005800a105e215882487c7111c20b41eb88de0eea0f0c11503d505e60f0817887bb0f8c1ee407180b209bc0384819800220621c1c35306ce0e0a412c05906a609bc12a482384ee08b2113c2ed044d207610886490741203e26b83d1080d1d8e0a58762901b09ac1a9835e8c931044240445384fa1922212c0bb06dd0d3600580130109013602683d7069902060408198879f0f3c12a43e9884a0fa21f2c05700e10e0e133835c86db0d5c12a40ad815a06bc1b683e508a50db619181af06da0e0a3fbc00f010918fe31f811a8c9b)) (q (ReplayFast.packedGroup 6 0xac415f87528923124440282b30ed9124615882bf0ecd043e29a82910cc501a6087806888831f0c3aa82b90f9106b622086090ae208043124081835a0202220c4410cda080c2c4444183fa1102173c10305cd0bc609481468183043c17840bd817a0302223c4470efd0c6641783190689057619a815c891f123c149828d0a45123e295828f0c590e4e2eb85db0522144a0e9c02103a50c4e189839288df167c1a485a08283109c1b8814088db0d242c241ab8f0a1d440d587a085f7052c17d4151801a0542228c27d08a1100e176827906120984009830b05590ade0a482b685f70bec20142238406088a234c81f008d0796335866d06ee19920b8c84902e1019e0f2828080b7016c3be406380c6019a233c46708d2076422985dc88d3171c0ed866a88cf16ec229860888c31a0c101858c818303040a34263801a098a22fc7870f5101a6034825c88a7075c0ee82ce87ab1e3c3b881670f550f3e1d581ea828305040754385855609ea0e9c0230e4d06a60d481d286af00ac416404d82d2013202dc7730f761ef401bc35700b60a0c1e78036816b071400b80b501f1074e0e982cf03ba0e120f6c14501f104360868147017a07b212cc259051106be3cf8781035e1d320d1c1a305a5013e1ea804e872f114c1cb87f107321fb21cbc39707361fba229c7e10fba0e543ed4437824e051a211c7a505061e8a1f2c0f100bd01360188335009906d60da87ae870f0e1c0a343db8172005a0b8c1c501f1048e03480650b89015e1f2805707b504460b8818a819f0d4c10e832706d6205c4094071803e033c038407d8222043400b4039805603b402f807d010a048c01c441784c602a21f4c0e5028d0206040874e80fb078c02f802b00fa02121dfc377077d0eb604a81948087010c01f8146869f0c8c1a74231905a048c0a341d3835216dc16781d30b71040608083ad04610d4601b8283082e108a19dc24b06760d421e3c18f030d0e4e185835086030cec11f4257891e1014246844304ad019e03387408283011c1c44045838a03da020c0450081025e0a0813280f7025c00b407580ea01ec0e2423787d208da00dc01b009d08861108300821f08840874151844205421c3c2210b7d0c5e110873c861f088439142638442188a03ec22100f901de1108076838b08841c340178442005a0aac72b0e7104de1b387328217061400640618402181a016c06100590256110818902160252006c1c5001a04dc258845f03c504de09b810b031212f422f8198826f078c0aa8453097604dc13184b68103119c3c1406b871e0fba006c1c5022e12c400684c100d612fa006c00d021606240aa8081030d00361878153062e05540068187014e0d4442b426386ee1eba035c10102aa01aa0f1c83b021501ae0358762838b055c0aa81e880d701ac0c3410b8216065c0e241cb829a062a0e2c15702aa054c0858195028607b40f182f70962055c0aa8153021606540a181ed0396098c1c981c509f60a442784393896a0a4425c41c58216072c0e28503052213da0e2c10b03c6072c0e28393052213921c9c48b081211641c9829109e90e4e42183770c0e0bcc26f4263893e126c25684a509561274245846f1085071625881e304ca139c25c8503038a13820f2c2f304c5078e08581e3032e072c0f283c684db071c0ef41e5851a0a4c25141e38216065c25084ed0216072c14884ea8397026413640dd872603720e2c3ad0202052c2598855092e101c204840108b20794234813d827a056a085c1370992135408584af0296080426181c5081e101c1f5840108c2133c21b84c7040e078c0e58467835e1eba230c4c902960714204845904020eac41e84d28397212c264410b8216130c26481d909a5042e0e5840908b2134426a84c30992042c26381f505ee132c1ac87490999072e26a84c90216131c0fa8212838b13240ff815702a608440e481cb038a1312085c15702aa0814085445f82aa114e03f8186886f045421b42df80520b7a228c12d00c2125213dc75f08ce1c7c13d41eb83d6084a226c085092a0094317444183fe168a21bc15702aa07b2006c00d0ed110d621a81ff03fa16ca21ac639040215d2219c79305061e52201c2090206203a12bc29d02730b3409c803a81bb037412b845081bb0a7406e42ff84020bfa1bfc40703150ade31f84dc8237052c081811a83cf100c0f1410b8216079a09ec421027909ee3b582b71005088e065837f0f6d0886110822304f609220d6c4330eb606b43a54433835606dc3c6442f901a1ee21f6c293051a14521f1c0eb018a109a1eec7b50f860adc3aa43cb812201a40a343c789520a3c27943c58eae06ac3c443bb8f360e543cf43b78a22074c287438583aa18021adc0e509c50d1617682ac863b080c1bc83be862b0cc4099431184fe082a186c1a7059d05860c981608603009c41242ff82061d8a17ec7e30f621ab216fc41f04860c2c27442dd84d21ffa16dc71d0e8a09a43fe429f86220c241a8427b862a0c341a8426d82aa19620a8c5bf0265015e0a880570795033e1ee80ce805b09ec016808484af11342204227844e03240e4823981ce03e2089c02701ad043e089810e84630d141dd4227877611bc1084073839a01ca0e7c4910822073a04ec249013a093209ec461102104de187831d070901ce11c8073044e0f1c17f813705e6) (q (ReplayFast.packedGroup 6 0x12cc33e400580ae00d4132840b081211ec22c800500b20a4403582f30cfa1b4c3ba80a880d70bcc358405985e61b42002c40908b2103c20283eb080e0154039810307560b944278251103e08c400284f90cfe1acc104820100c20a1424983ef071a033a002c29b02920a44277866f0402046c17f857d013e007c057883705f6001406d86ae80af0bdc02a850b0aa61554179854f0a6e12dc02b80550aaa142c02a805880af0eac081814b081e10241f5840508b2046c08e82e505d20ef441e80af00e100d617b805504ca01ac28585550aa2129c28e821d06c6022429b84b705e612cc2a7840f080e0bec17f83eb07f6046c0bb818d003e02ac01a805680d70bdc039826505e601b403585b10b5e16342b685b30b5a0a440a683630756169423a85ab071e159c1f781dd06fd01ae036807300d61a0c36c85ff0db61b541488087016310d424540878d6e11d4367838f02060d8c0438149081e101c202813f07f60fbc41983b307a60b9c2f382c90692055a035c06b0da219f4369829109661ac4205840908ea11ec22c80a98d920e3c054863280d705240368103075601ac27c85fb0cfe021c10082ff096615f415b82fb0142102c2078409019203641fa840508b203e417282e900c2072406785e302da0cd40b9406d8412083c2fa406b85220eac0a4807300da17f42fb85f508ea0804259857d0bf2101c1b2806a80db10d40438103029202c435a84fd0d0211d424582ff0afa0adc17d86cd081e01b405580db080a001417240b18756040c0a480b1080e121c25980df907a1832058c363010e0eac1fd844b07a20fbc419841305ca0ba41c7839106da00d4058842b01bd087602a85470aaa0bcc2a783ab043a11d42a6421d80aa154428e8363041e15542a982f70a1601cc1c783ef080e01662598536800b087402c8004801709e400540f586aa03d200dc03100360e541eb822c820f08341c88106845b05a41a741b38ac211b42c1404b814200641ec83df1032012a0b0c2750e69002e201841f0012002c18c403980aa00e2023c0e700be011a070c2670f7d031e07080c6807f00fc0b040f5865203d2023c0470899024e2868092819b0e240d94021866e0e7a001c22d083a0f9c01080030199086e1b3828304ce0e0c23181f788620a520f9c32f046507ae02a81988347068c15541e789221f1a0dec0f105e1030e02a81e30266030c264883881c7038c1ee41b786ce1e6a0cbc1b1059d055e0ee826e82a70154284413b83ee04ec2c081f10ae104ee0f981fd0c090136050804c82730a1c14482430751031e06980c6826b060c257409f8276027c08e412b87760e6c1cc87cc81c7038c15e825881c71ecc159875081530de418e81d906ce0e7a052c1030905023e1ce847f088a101409c408d847a093a010c02105a21362045c1e7096501fe09580fc80ef0a8c17c404d86ce013203ac6350c720d6430d406786260cb202ac055008e01dc03380d501a6022c03a807e8117214407d4077808e019c07780d501a601dc03fc1b71036098a03bc41702a6055c1364067808e01fc1d480a8808f065c0238067048e01dc07d804700ce091c03b80f7005e0fcc2358347067d019e02a808d008e092c03b80f7074e019c1ab80a880cf01dc07b846b03be032414f831303920d04045808f014a0c040e381e907c6066c033834501a206b417e80e3059e1894304821303d6102c1e0813481c706f41ff83fd0816123423c82130cd619b441e83c1073d011e02a8047011b01dc07d4047849e01dc07b802f07c209340cb804700ee02a4046824f01ee00bc045821b04d901de07080e300ee21421f0c0a510590f163ac87ce82170f143d54077821601da191c3230f960c9c3e6432386460c843e743db81ca03da1d3c3a708d10e2623084a083470e240d1431780a2011212cc2af0ea5028e0a683e1014508f6180824a84771fbc3f482b90eb908de11d828a82ff06740bf42318d6a154c14886d68437055c1ed41f5843608da0dbc02b046101ee12c823d00f503ae1b882a7055a03ac0c980be836b0c5c0cc41b38c4a18240fa8604836306dc0d881b50e9d06c60d981b10eb506de3c7879f036e1d32264c05300a2005a263c17b07e10cee19d824e83c305ec0f044c5812a0662261c1dd03aa14c20d0c0bd034113063d488450ea9043e0878668897f0a4434c449b89361f14159875a897b12f4149828f0d8512f62ae828d0a9512ee25d8293051e1ae225dc557051a152225cc2b3057e1faa0bfc17f002d01ee03d828a84b3005c03d8258856b12742a8828f0d65024e39282b50e4101ee049807a83ef18242c481f70ca90cfe19f81de86bb03ac1ae8426896f14dc2aa82010a1512d614886788963028439741f983f21a0c0f88660895f06540cc44a98d4a19940fa865c83d3109c0ef41e183c20dc40f4435d86e2078423840f589520d7204bc097010601e40e280f4895b05342be40dd8c06181430e80dd0c3d1256096849489570054426850684c3019413044a98ca208b2252c4770739128e00e8718806f1e4c3bd876f006e1e52187c05f010904ae017830e80eb04ac0068074876f0edc28d447381320652234c04704950b4e2348472842b109c10a82d2834b02f40d244a18c9219b2230c1f103fe197a21ac43508c2183224fc7e50faa1f9c01b87d2893b0a3414985468937) (ReplayFast.packedGroup 6 0xa2411f409b805e029a01ac0350ea20afc3dc409182fa0eb203dc65303a219da021c07b00aa154402085af029219fc31a81fd01ae075c36c80430292084420783eb00de027c051407b8db2015406b867f0aa2012402085af029218d40fe81d70422103c03d806f008700dc17980ab008501ee1f5811f0192003a038c005006d010e02c86d0807b05ec23940378cca01542a1814d01aa062c203840100821a840cc808505221a5c04c8063103e08dc35282ef04b600dc112817502f6126432e403980a2014c04d403783260fa40214025806e009402a8041007201ec0f68134804b009402a833d00820d6c187403780aa078c0cc803702fa0244020819508fa02e41f480cd040d00de03880550332078c01b803d0326014c05a4037848e027406880370082021204ec24500aa0664296829f04bd00de08b807100aa0664122824701a2027401b84670182060439787d70fb21f7c1a887d08183045c1038186806f01c402a819902f6091c068824508ce00da04ec1ef0c6e04ea038c24500aa066429681e3048e01241a081c90082014c028829f002e097c068809d00e20e4c087811102b201540f1833f018a030417c4105812a044a06bc0d7008215a206bc0d70bd201841c785e305b2015428c81490b7a0df42e881fd03b2207206bc5d100c2035c0ec85bc81af041402a8519029217442f885e306ee035c2f582010242103c1f5811f00de0bcc2ed41058bc6032c2de40d784020eac11387c081ab17640ee86a281a7108441840b9878e0662053c0b9012a035a04bc095012d017e0be805e800f01540f18006812b0154069836f025e049406a8095030d01ee053807a803f074c00f40f980aa078a04fc149013d022608c808881db06dc3ce4061808217bc2f985d30ad6080402a851b09660a4c20784090bba0fac202845905e617942f6884f02360ae403040eb87b6077a072c799057a1d3206fc14b029a141206ec6110c2e213c2b740cf86d60ac4163821e803f1cc400f87508117053402c406380820be202cc1cf0c0d003600680ce8053018c1f28186801b014407880f30486015401481cd0332077c296800d038e02040c7848f030e09fc02c400d808200340cd81a302fe011415a80050b361a94087808b0cb9033e1238029008207341cb80d9019e035a06cc397032d033e05c830c819b0144029807c818f07343d8875a809b0064190804c81870edc261851b0a7e0744299409d85020344042409b81b20542043c27101e90216043859d0b42026c2d0856508de0214043859d071e0e8c24084110b1202140e5815281370b642cd40858b1202142d0408780aa142404384750b3102160ee856481070604239405f80be061a00dc1690035015e3aa82c10f9100ae015805680e701cc083402180e6008203cc073076901d6039813e80d701cc1e440438086058a02dc325045d015e04280ef00bd01163a784b90475010617a804500ae039c178805b00ae20dc0a1805701ce0b5c020805503c606d402b82a500aa18bc02984c480b70114097805708ea0154317823900a207a41568013013603ac0ef4057808a015417b8057025e04c40e6805b00d60ea40298075083e0c2413082db0272033a03ac0d104f6019414c406b80b6011409781cd0252081417b83e903420aa413d806b01fa06a41218799035e0b3c14580ec80d7011409483e903bd016e02a82f7008a07bc03a812f039a015c102800f00b606f40c08199032611cc15a405b81f2051407281a1035206ba007c48901ed001e003800f062d015e022812f039a081402a82f700ae0bc407c80f7039203340c08199032611cc048825d00b60e1419f405b848e090c04e830b05fa0a9c3ad81e700b60acc3fd87f90436201a02bc045025e073417b8205028a03940d081df035203340d782cf0c3a0b6406e4045818604b402a8199039a031c02a82f705ea030c0f1808300f2071421b809903260114028801700d607240ef83e3038e015c1c282b5019b0bf406f40c785ea030c17b805503c6020c03c81c5086e02643b28109032601140288017024e01ac18a81050636090c15380c700ae033424784c1019e0ad2066c0cd05fa127a067c0cf097904260c180c2819f0b6425d40c3818601540c380d301aa049404ac19900aa078c04a817d019d041617a82f705be18ba061c1330212030a076c2d90c5218f4146861c80eb183431c86330a4a01d425640df8d3e1a9433284a9079d036602a81e301aa03b41c340cf838a051a058c123044102ae31a826b0dad02a6193879e81131cb439a81670e51021e148859e80f70f943fb407780aa0c4c263819880e305240a580550a6901b603b82d480d701540f1817080b3188430c82910a41015e0ce81de806b0aec15e875a800b015c01a82f7000a16c42d7858d052205342d2877505e616ac2d6838f00b2062c0ee856680b316cc1d5858d041201cc20383ef06ca10d424b400580ae00d402a81e305ee099400286d909fe1b6c28082910d6e1dd429682f3103e026413c86cf046a1b54128838f02060164205840f081a101422d82eb020a0f0c1d883af0cc205ec086847300f605642f3805306920cec1b48339063e205202cc0b10d0500160028059096619fa02cc00500ae0a44259866f000a12cc02c8681075600d417b881f04a20c142258487086a037a02cc00505e6)))) (q (q (ReplayFast.packedGroup 6 0xbdc14880210896121c062811d013d0086003809905ee02bc01283ab009e0d24427829b084e02d4061820d072201cc01082b101890096012868908ea0192012c065000e026402786830d2a0b641c7834905e61a3c0208597002e11dc1ce837d006d005e14e82d9087e112c1658455046a0944143401186ee19ba003c00704ca018a003c06101ce001c008805c800f013c0308027008a099400b847500820094079800701c20d24060828f0ce90116410800103b600da00bc061008a00461768836800f039c23a862f000e004402983cb00da005a022c061004e099402380e7009e0174012804506921a4c0218377039a1f3a030c061004d017613280f700ba03ea030c0610526013c1a480a3015a03141ac82d906ee2024033880a80c31a4c0208593018201bc0a486870086009c16c837701d2196c03f8185039a1d1a027c04101ae03642b1804f0526171a027c0610baa172c1bb82f30b9e035c06c82910b9211d42e6838f090a0b64027406b878e07aa02cc1a7006d015606b8113023100de03582cf008201540a68071006e192c31e80430af611d43d882010c5a0164321828f05e61882038c38f008200dc32580430af60b641d0845301ad015605c8037859e015401b8071020a042405b8359021a1ec416c884680e300dc02a80b708ea045a02ac037021204343d882f7023a01ac02a82f300b20242027c257089e1de423d804e806f01c401b806a80e301ac020820905e601c414881cd000a01ec323863b0af21ec41c782d90966202c205840708f601e203dc14d00f6136c2bf8641071e0a7416c808303161854205840f06ea0dec221847b080a0b3416583a3014a036c1a183b103e9020e22985c080f705343d8808b040215dc16c83a50abd01c6148829308ea18c430c806b05ee15cc03882f30c5501c6259840908b208041d588230c4d00de167804105220a4c3128619010a06b423a84b30c3a102c204847b08b201c401b407986ce0d9403c4071871e0efc3d882d9009f0d9c1ce4031829e00c40274051810607aa026c2910ced009e05586910526008e179809880030124000879d04e20144013874d00460134194822f08321194114806701da0924038818110221dea038c0d70f3a012400080270e9a008c026807103060a5c3968089000501c63ce80f50ef501460268081009a1e6409580708007008c1948002804f1e74026804900a2009c03380ed008501461388000804f01ec024800106520134115841908ca106c22b841508721e7c02880270f32135c1af8795060602c41c080a70f2e04ac3c080b3058e09143c9407b8f3201ec05d812b059d02ee0268081800a009203dc79f00920004194804d0456106c224879906f20b82026c04900f600043cc82af009a1e5a038c043019e0a4c03840698086046c03840658d2612d4051401180a6014403487410022019406f407b81ca0002022c0e105ba1cd2014c081005211c403f8370805302040d880450052037a022c0bb033a011402b81f8808b02ec0cf8045008207ac03d8187000a044205dc1df036101fe41581ea80031e4438c8001039a1e64123812a80031e7438c80010f2a02ec13c812100fd02ee121852d03d50006123835304ce03b43cd8321048609442198793066607dc1a5842908ba09541e68001042d01fe35584bf0175017601580d100ba09d402e807f0c9a082c183810105ba00bc0798041072a01840b5803f1059040621682691001017602e802b0e6d017601580d10c9a10b403f802b01c2082c02e82670616010c3a182b1072a1cfc0908475108101fe01582da801307ac004807e8133010404285c70202199c334866d0cd60e3c1a4803703ca0b64031839d08f2116407c8655022a043c233879903be02641f4410188ea043a032c0650e81037614d883680d7041c3098291008218343058613020e11d430782cf071e0a4c30482f30c220b6414e81cd0c2e03741d587b104ae10141dc871106ca01aa01cc1bd007103e60fd883e808f0104023402b812a00aa074c1fb020101b6074806c801f02540074099813207aa005c00b0f41022604483d481bf03e4264405580aa037a008c0550021033607c80cc816303e4058402b80aa00aa04bc0f9012d01f607c807c80ff03e403f412180aa12f2087c055021d030e02a80c2823b0154255411b80aa127208cc055072501a607c8068822f0154247411380aa0fb2016c0550059005602a8014822301541a6410d80aa1492084c0550a5d041e02a851e820b0154293401781f2005a06cc0550a21035602a8516819f01542a940c580aa14da060c0550a7902ee02a85448173015429540b780aa148205ac0550a6102be02a8506815b015429c40ab80aa14fa051c0550a81024602a8528810f015429d405d86ce0582026c0bb0209012e1b380868037075c0ec806080171eb4006800b049a002c3d5801b0e5e003438d804d0ee2094c05c401b80160034126833100ba1ebc3d587a9001a1c6c3a780d9003602b43b887f30f05002e12081f30f461ea4006871b0e5e12c40488279001619343d3874f015e019c3d7804b0876033a048c0190f4a108c05b407b832205ec0d2401380f607540ee864e8013004c004809080af126c2204035806a015c3da409f86ee181a04ec32b07f21c5202ec27f06220c1c02a812d08a212543c5805d008e) (q (ReplayFast.packedGroup 5 0x540098373002e06ec0cd833e8027035c0798181006a004c06a8829052201442ef4015801e0724005800503de084c20583ff07ea00dc078804902da056400a83730376066c1364015839200140f7821308160fd4024816d02b20144079803500d1003e0e4800b000a07bc109840b07ea06040f5818900a600dc07982430a5a077c00a8265039a0c8c00e80d70046070c007401d809205cc034805703460f14223815506ce04f200ac1eb048614b402a81df03d6072400281ef0426102c1fa818100a603c4024816d02b2003c0e34003801603c40f5805f01be03cc01b8189000a061c0c8817b0e8202f405f80ff0216003400f81ab00b610541c584390216117c00282090392077c01d81c100721e0c397874f0ee21eb43d382130006057405982c9081e052c0198074801b00ec006400f8042081a005c00f0015004e0aa842f078a111c1958415040e10840bc400b81d603240f58189000a004c01b81c903be03bc00e8015001500760f7821308160ffc0dc819b038d002e42b800b0e3600740184015800a07fc0fe85b5002a161c01e82910b51004e0758013005e01aa009c42500560854009402f83d6064c0ef83e902be081c03e802f049d00ee0f881fd0365009601281ea8073002c3d682770e5d00c63d5871b00621dc2013c33d007e0d5a012c1890061008e09b83c4804306741d6401783261d0401c80cd040d004e009827d05a5004e13f824880130cbc3fa8013048e0022009c013048e03aa009c32f01361fd419f4011831e0592003c005003600da002c00501821a4c003868b0756010c02080170b25001e0038022800b001c04c804f004a004423a82f3000a010400980210d1a1a142c8834906ee0e3c16c839d08fe0fac21e8027053600dc0e681db0196080c3cc80c7058a047c07980a10125009e161803680430104002801108ea009402780210b1e16541c782d9053a0d241bb808e804300941d5804f000e0264008847505e600140208013002f05240818223006d004e0568087015602bc1c782d9002e0d241bb84a4800b001c00280988023004401280070132013c00986710cde0bdc2c5867706920e3c16c8377073a11fc1798405090a19ca009c011000e026417b8025009e0a4405780c5015602b41a4838f05b20ddc1ce847f080a121417980868023004402680aa8023004400380990026001c04c82f30522021a009c2f30ce50046003809905ee0094010858b004e004406e884e8023193c1c8804f00260d24012844f08f600441cf402780420094003809905ee162c0818427053600ec225848705c619bc0a080f9013e195c0f781e080430d8401280070132) (ReplayFast.packedGroup 3 0x1cea009c35d0119004623981ea801705ec0f54003800e002c00180010f361e7400887910306128c025877a801707ac0c480030016000404b879b0f3a00440c1802d0ef61e5406982a08023000c3cd81eb00021c640058187078e1cb4008876f00320092005c0370016000c000800f80360012006c00503d6006c0c4879d0ef61cb4139879102b60fdc04e400b8302061401b81eb00060624002801b0e321e743bd87170e59000e0208037001603cc0018185039a00a2001c00b01e207ac002803701e6003c1e3805f030e000c06f819102f602f405f810b001a038a007c00b03d6001401b81c903de084c20583ff001e))) (q (ReplayFast.packedGroup 2 0x6040c280a900190046001801100ce0024079803501010046075809500060054075800903be005c00c8183002211ac0094019800603ac00a8017030e01dc19f4017804e01aa00ac1ef01d603240e4803700060014109840b07fe06e40cd81df01de071c0f780c9000a084c20583ff037e0fd41a0815902de) (q (ReplayFast.packedGroup 1 0xe008803701fa0034008800300ce01640048005001e0c4c3ce878f0f220fc40ff84a304e2002c10c83550ef5003601b800300220024007879d00ce) (ReplayFast.packedGroup 0 0x4400180070001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12208 : (runProg 6 (evenMask 217) (s12208,get4 s12208 0) p12208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s12208 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7817 u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1516,Z3589,(R (R Z5510 u90 90) u96 96)⟩,⟨(R u86 Z289 86),(R (R Z1973 u104 104) u118 118),Z3864,(R (R (R Z5736 u96 96) u106 106) u124 124)⟩,⟨(R u15 Z621 15),(R u49 Z2514 49),(R (R Z4671 u106 106) u126 126),(R (R Z6231 u18 18) u82 82)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z2986,Z5129,(R (R Z7215 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z42 1),(R u113 (R u65 Z1695 65) 113),Z3644,(R (R Z5556 u90 90) u120 120)⟩,⟨(R u40 Z366 40),Z2107,Z4014,(R (R Z5799 u106 106) u120 120)⟩,⟨(R Z697 u46 46),(R u49 Z2542 49),(R Z4817 u90 90),(R Z6869 u108 108)⟩,⟨(R Z1282 u90 90),(R Z3094 u64 64),(R Z5163 u124 124),(R (R Z7238 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1847 100),Z3718,(R (R Z5576 u90 90) u126 126)⟩,⟨(R u65 Z449 65),Z2156,(R (R Z4210 u84 84) u96 96),(R Z5831 u126 126)⟩,⟨(R u79 Z747 79),Z2647,(R (R Z4858 u96 96) u126 126),(R Z7011 u108 108)⟩,⟨Z1341,(R u63 Z3237 63),(R (R (R Z5234 u84 84) u90 90) u126 126),(R (R (R Z7270 u18 18) u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z1922,Z3810,(R (R Z5692 u106 106) u126 126)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z4502 u120 120),(R (R Z5860 u120 120) u124 124)⟩,⟨(R Z966 u84 84),(R u63 Z2814 63),(R Z5061 u84 84),(R Z7132 u108 108)⟩,⟨Z1447,Z3397,(R (R Z5291 u84 84) u126 126),Z7642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7846 u108 108) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3615,(R (R Z5533 u90 90) u96 96)⟩,⟨(R u15 Z320 15),(R (R (R Z2027 u104 104) u111 111) u119 119),Z3874,(R (R Z5742 u96 96) u126 126)⟩,⟨(R u79 Z646 79),(R u113 Z2526 113),Z4759,(R Z6611 u108 108)⟩,⟨Z1129,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z5139 u96 96),(R (R Z7224 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z65 65),Z1712,Z3663,(R Z5560 u90 90)⟩,⟨(R (R Z401 u80 80) u104 104),(R Z2131 u106 106),(R Z4038 u120 120),(R Z5806 u126 126)⟩,⟨(R u110 Z707 110),(R u49 Z2547 49),(R Z4821 u90 90),(R (R Z6901 u18 18) u82 82)⟩,⟨Z1292,(R u63 Z3126 63),(R Z5171 u126 126),(R (R (R Z7243 u18 18) u82 82) u108 108)⟩⟩,⟨⟨Z141,(R (R (R u100 Z1865 100) u104 104) u108 108),Z3729,(R (R (R Z5584 u90 90) u120 120) u124 124)⟩,⟨Z459,Z2193,(R Z4326 u96 96),(R Z5838 u106 106)⟩,⟨(R u15 Z760 15),Z2665,Z4877,(R (R Z7038 u18 18) u82 82)⟩,⟨Z1394,(R (R u63 Z3247 63) u64 64),(R (R Z5260 u84 84) u96 96),(R (R (R Z7286 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z238 65),(R u40 Z1928 40),Z3829,(R (R Z5722 u96 96) u120 120)⟩,⟨(R u79 Z551 79),(R Z2318 u46 46),(R (R Z4550 u96 96) u126 126),(R (R Z6035 u18 18) u82 82)⟩,⟨Z980,(R (R Z2881 u24 24) u64 64),(R (R Z5070 u84 84) u120 120),Z7162⟩,⟨(R (R Z1495 u95 95) u125 125),Z3425,(R (R Z5300 u84 84) u120 120),(R Z7718 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1627 u24 24),Z3619,(R (R Z5537 u90 90) u96 96)⟩,⟨(R u79 Z340 79),(R u40 Z2040 40),Z3879,(R (R (R Z5750 u96 96) u120 120) u124 124)⟩,⟨(R u79 Z658 79),(R u113 Z2530 113),(R (R Z4773 u84 84) u96 96),(R Z6685 u108 108)⟩,⟨(R u88 Z1158 88),(R u63 Z3025 63),(R Z5143 u96 96),(R (R Z7228 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z91 1),Z1737,Z3690,(R (R Z5565 u90 90) u126 126)⟩,⟨(R u1 Z421 1),Z2139,Z4142,(R Z5818 u106 106)⟩,⟨(R u110 Z717 110),(R u113 Z2575 113),(R Z4827 u96 96),(R (R Z6907 u18 18) u82 82)⟩,⟨Z1300,(R u63 Z3138 63),(R (R Z5176 u106 106) u124 124),(R (R Z7249 u18 18) u82 82)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1871,Z3739,(R (R Z5606 u96 96) u124 124)⟩,⟨Z484,Z2215,(R Z4358 u120 120),(R (R Z5844 u106 106) u120 120)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R Z4886 u106 106) u120 120),(R (R Z7043 u18 18) u82 82)⟩,⟨Z1399,Z3321,(R (R (R Z5265 u84 84) u96 96) u120 120),Z7332⟩⟩,⟨⟨(R Z270 u22 22),(R u40 Z1936 40),Z3847,(R Z5726 u96 96)⟩,⟨(R u76 Z599 76),(R (R Z2347 u111 111) u125 125),(R Z4622 u106 106),(R (R Z6175 u18 18) u82 82)⟩,⟨(R Z995 u24 24),(R u113 Z2958 113),(R Z5106 u90 90),(R (R Z7177 u18 18) u82 82)⟩,⟨Z1501,Z3465,(R (R (R Z5311 u84 84) u120 120) u126 126),Z7731⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 (R u1 Z1669 1) 49),Z3635,(R Z5551 u90 90)⟩,⟨(R u79 Z346 79),(R (R u40 (R Z2055 u36 36) 40) u48 48),Z3885,(R Z5794 u124 124)⟩,⟨Z688,(R u113 Z2534 113),(R (R Z4781 u84 84) u120 120),(R (R Z6752 u18 18) u82 82)⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),Z3087,Z5157,(R (R (R Z7233 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z115 65),(R u100 Z1796 100),Z3697,(R (R (R Z5571 u90 90) u106 106) u126 126)⟩,⟨(R u65 Z440 65),Z2146,(R Z4178 u120 120),(R Z5825 u120 120)⟩,⟨(R u15 Z731 15),Z2619,(R Z4853 u96 96),(R (R Z6916 u18 18) u82 82)⟩,⟨(R Z1309 u18 18),(R (R Z3198 u46 46) u64 64),(R (R (R Z5224 u84 84) u90 90) u96 96),(R (R Z7256 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z201 1),Z1901,Z3773,(R (R Z5656 u96 96) u106 106)⟩,⟨Z512,Z2245,(R (R Z4415 u90 90) u124 124),(R (R (R Z5851 u106 106) u120 120) u126 126)⟩,⟨Z917,Z2767,(R Z4892 u124 124),(R (R (R Z7051 u18 18) u82 82) u118 118)⟩,⟨Z1407,Z3359,(R (R Z5278 u84 84) u106 106),Z7635⟩⟩,⟨⟨(R u86 Z281 86),(R u110 Z1955 110),Z3859,(R (R Z5731 u96 96) u126 126)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R u110 (R Z2399 u106 106) 110) u126 126),(R (R Z4661 u106 106) u120 120),(R (R Z6211 u18 18) u82 82)⟩,⟨(R Z1048 u22 22),Z2978,(R Z5110 u90 90),(R (R Z7189 u18 18) u82 82)⟩,⟨Z1507,Z3524,(R Z5488 u106 106),Z7786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7836 u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1519,Z3591,(R Z5512 u90 90)⟩,⟨(R u86 Z290 86),(R u40 Z1978 40),Z3866,(R (R (R Z5737 u96 96) u106 106) u126 126)⟩,⟨(R u15 Z622 15),(R u49 Z2518 49),(R (R Z4726 u120 120) u126 126),Z6547⟩,⟨(R u88 (R u86 Z1105 86) 88),Z2989,(R Z5135 u120 120),(R (R Z7216 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z44 1),(R u113 (R u65 Z1701 65) 113),Z3645,(R (R Z5557 u90 90) u124 124)⟩,⟨(R Z374 u24 24),Z2122,Z4018,(R (R Z5800 u106 106) u124 124)⟩,⟨Z702,(R u49 Z2543 49),(R Z4818 u90 90),Z6873⟩,⟨(R Z1285 u90 90),(R Z3096 u64 64),(R Z5164 u126 126),(R (R Z7239 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1848 100),Z3719,(R (R Z5578 u90 90) u120 120)⟩,⟨(R u65 Z450 65),(R Z2159 u46 46),(R Z4314 u90 90),(R (R Z5835 u120 120) u124 124)⟩,⟨(R u79 Z748 79),Z2652,(R Z4869 u106 106),Z7015⟩,⟨Z1369,(R u63 Z3238 63),(R (R Z5236 u84 84) u96 96),(R (R (R Z7278 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z1923,Z3811,(R Z5717 u96 96)⟩,⟨(R u79 (R u76 Z543 76) 79),Z2295,(R Z4510 u126 126),(R (R Z5861 u120 120) u126 126)⟩,⟨(R Z967 u84 84),(R u63 Z2815 63),(R (R Z5062 u84 84) u96 96),Z7136⟩,⟨Z1470,Z3417,(R (R (R Z5295 u84 84) u106 106) u120 120),(R Z7650 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7848 u108 108) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3616,(R (R Z5534 u90 90) u96 96)⟩,⟨(R u79 Z328 79),(R (R (R Z2028 u104 104) u111 111) u119 119),Z3875,(R (R Z5744 u96 96) u120 120)⟩,⟨(R u79 Z647 79),(R u113 Z2527 113),(R Z4761 u106 106),(R Z6655 u108 108)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R Z5140 u96 96),(R (R (R Z7225 u18 18) u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1733 u36 36),Z3665,(R Z5561 u90 90)⟩,⟨(R u1 Z408 1),(R Z2133 u106 106),(R Z4042 u124 124),(R (R Z5814 u120 120) u124 124)⟩,⟨Z714,(R u49 Z2549 49),(R (R Z4823 u90 90) u120 120),(R (R Z6904 u18 18) u82 82)⟩,⟨Z1294,(R u63 Z3127 63),(R Z5172 u106 106),(R (R Z7245 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R u100 Z1866 100) u104 104) u108 108),Z3733,(R (R (R Z5585 u90 90) u120 120) u126 126)⟩,⟨Z478,Z2210,Z4334,(R (R Z5840 u106 106) u120 120)⟩,⟨(R u15 Z761 15),(R Z2668 u36 36),(R Z4881 u124 124),(R (R Z7040 u18 18) u82 82)⟩,⟨Z1395,Z3317,(R (R (R Z5261 u84 84) u96 96) u106 106),(R (R (R Z7290 u18 18) u82 82) u118 118)⟩⟩,⟨⟨Z247,Z1930,Z3830,(R (R Z5723 u96 96) u124 124)⟩,⟨(R u79 Z557 79),(R Z2319 u46 46),Z4590,(R (R Z6103 u18 18) u82 82)⟩,⟨Z990,(R u49 Z2920 49),(R (R Z5071 u84 84) u124 124),(R Z7166 u108 108)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3456,(R (R Z5304 u84 84) u120 120),Z7722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1628 u24 24) u64 64),Z3620,(R (R (R Z5539 u90 90) u96 96) u120 120)⟩,⟨(R u79 Z341 79),(R u40 Z2046 40),Z3880,(R (R (R Z5751 u96 96) u120 120) u126 126)⟩,⟨(R u79 Z659 79),(R u113 Z2531 113),(R Z4775 u84 84),(R Z6703 u118 118)⟩,⟨(R u88 Z1161 88),(R u63 Z3037 63),(R (R Z5145 u96 96) u120 120),(R (R Z7229 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1763 u106 106),Z3691,(R (R Z5567 u90 90) u106 106)⟩,⟨(R u1 Z426 1),Z2140,(R Z4146 u96 96),(R (R Z5820 u106 106) u120 120)⟩,⟨(R Z718 u80 80),(R u49 Z2597 49),(R Z4836 u124 124),(R (R Z6909 u18 18) u82 82)⟩,⟨Z1301,(R u63 Z3140 63),(R (R Z5177 u106 106) u126 126),(R (R Z7251 u18 18) u82 82)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1892,Z3756,(R Z5630 u124 124)⟩,⟨(R u76 Z486 76),(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z4362 u124 124),(R (R Z5845 u106 106) u124 124)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2706 49),(R (R Z4887 u106 106) u124 124),(R (R Z7047 u18 18) u82 82)⟩,⟨Z1401,Z3326,(R (R (R Z5266 u84 84) u96 96) u124 124),Z7352⟩⟩,⟨⟨(R Z272 u22 22),(R u40 Z1937 40),Z3848,(R Z5727 u96 96)⟩,⟨(R u76 Z605 76),(R u112 (R u110 Z2376 110) 112),(R Z4638 u120 120),(R (R Z6191 u18 18) u82 82)⟩,⟨(R (R Z996 u18 18) u24 24),Z2965,(R Z5107 u90 90),(R (R (R Z7183 u18 18) u82 82) u108 108)⟩,⟨Z1503,Z3498,(R (R (R Z5312 u84 84) u124 124) u126 126),(R Z7754 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 (R u1 Z1675 1) 49),Z3637,(R (R Z5552 u90 90) u106 106)⟩,⟨Z349,Z2083,Z3978,(R Z5795 u126 126)⟩,⟨(R Z694 u46 46),(R u113 Z2537 113),(R (R Z4782 u84 84) u124 124),(R (R Z6753 u18 18) u82 82)⟩,⟨Z1235,Z3091,(R Z5158 u106 106),(R (R Z7235 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1797 100),Z3706,(R Z5572 u90 90)⟩,⟨(R u65 Z441 65),Z2150,(R Z4182 u124 124),(R Z5826 u124 124)⟩,⟨(R u15 Z732 15),(R u113 Z2623 113),(R Z4854 u96 96),Z6972⟩,⟨(R Z1310 u18 18),(R (R Z3200 u46 46) u64 64),(R (R Z5226 u84 84) u90 90),(R (R (R Z7260 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z1911,Z3787,(R (R Z5660 u96 96) u120 120)⟩,⟨(R u15 Z530 15),(R (R Z2263 u36 36) u48 48),(R (R Z4417 u90 90) u126 126),(R (R (R Z5852 u106 106) u124 124) u126 126)⟩,⟨Z940,(R Z2775 u22 22),(R Z4893 u126 126),(R (R Z7052 u18 18) u82 82)⟩,⟨Z1409,Z3372,(R (R Z5282 u84 84) u120 120),(R Z7638 u108 108)⟩⟩,⟨⟨Z284,Z1957,Z3860,(R (R Z5732 u96 96) u106 106)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u63 (R u15 Z2417 15) 63),(R (R Z4662 u106 106) u120 120),(R (R (R Z6215 u18 18) u82 82) u108 108)⟩,⟨(R u86 Z1051 86),Z2979,(R (R Z5112 u90 90) u120 120),(R (R Z7190 u18 18) u82 82)⟩,⟨Z1510,Z3536,(R (R Z5491 u106 106) u120 120),Z7807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7841,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u86 Z1534 86),Z3613,(R Z5523 u90 90)⟩,⟨Z295,(R u40 Z1980 40),Z3868,(R Z5738 u96 96)⟩,⟨(R u15 Z634 15),(R u49 Z2524 49),(R Z4754 u90 90),(R Z6551 u108 108)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z3012 u106 106) u124 124) u126 126),(R Z5136 u124 124),(R (R Z7217 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z62 65),(R u113 (R u65 Z1704 65) 113),Z3649,(R (R Z5558 u90 90) u126 126)⟩,⟨(R u88 Z382 88),Z2125,(R Z4022 u106 106),(R (R Z5801 u106 106) u126 126)⟩,⟨(R u110 Z704 110),(R u49 Z2544 49),(R (R Z4819 u90 90) u106 106),(R Z6877 u108 108)⟩,⟨(R Z1286 u90 90),(R Z3097 u64 64),(R Z5165 u106 106),(R (R Z7240 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z1854 100),Z3722,(R (R Z5579 u90 90) u124 124)⟩,⟨(R u65 Z452 65),(R Z2162 u46 46),Z4318,(R (R Z5836 u120 120) u126 126)⟩,⟨(R u79 Z751 79),Z2654,(R Z4874 u124 124),(R (R Z7029 u108 108) u118 118)⟩,⟨(R Z1388 u95 95),(R u63 Z3239 63),(R (R Z5245 u84 84) u124 124),(R (R Z7282 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1924,Z3813,(R (R Z5718 u96 96) u106 106)⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z2316 u46 46),(R Z4522 u96 96),(R (R Z5862 u124 124) u126 126)⟩,⟨Z978,(R u40 Z2862 40),(R Z5064 u84 84),(R Z7158 u108 108)⟩,⟨Z1471,Z3418,(R (R (R Z5296 u84 84) u106 106) u124 124),Z7704⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u63 (R u15 Z1572 15) 63),Z3617,(R (R (R Z5535 u90 90) u96 96) u106 106)⟩,⟨(R u79 Z331 79),(R u40 Z2033 40),Z3876,(R (R Z5745 u96 96) u124 124)⟩,⟨(R u79 Z656 79),(R u113 Z2528 113),(R Z4767 u126 126),(R Z6667 u118 118)⟩,⟨(R Z1154 u24 24),(R u63 Z3023 63),(R (R Z5141 u96 96) u106 106),(R (R Z7226 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1735 u36 36),Z3668,(R (R Z5563 u90 90) u120 120)⟩,⟨(R u1 Z414 1),(R Z2134 u106 106),(R Z4046 u126 126),(R (R Z5816 u124 124) u126 126)⟩,⟨(R u110 Z715 110),(R u113 Z2569 113),(R (R Z4824 u90 90) u124 124),(R (R Z6905 u18 18) u82 82)⟩,⟨Z1295,(R u63 Z3128 63),(R Z5173 u106 106),(R (R (R Z7246 u18 18) u82 82) u118 118)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R u100 Z1869 100) u104 104) u108 108),Z3735,(R (R (R Z5586 u90 90) u124 124) u126 126)⟩,⟨(R Z481 u12 12),Z2212,(R Z4342 u106 106),(R (R Z5841 u106 106) u124 124)⟩,⟨(R u15 Z766 15),(R Z2670 u36 36),(R Z4883 u106 106),(R (R Z7041 u18 18) u82 82)⟩,⟨Z1396,Z3318,(R (R Z5262 u84 84) u96 96),(R (R Z7291 u18 18) u82 82)⟩⟩,⟨⟨Z258,Z1931,Z3832,(R (R Z5724 u96 96) u126 126)⟩,⟨(R u76 Z593 76),(R u110 Z2326 110),(R Z4610 u120 120),Z6147⟩,⟨(R (R Z991 u18 18) u24 24),(R u49 Z2921 49),(R Z5095 u106 106),Z7171⟩,⟨(R (R Z1499 u95 95) u125 125),Z3458,(R (R Z5305 u84 84) u124 124),(R Z7724 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1630 u24 24) u64 64),Z3632,(R (R (R Z5540 u90 90) u96 96) u124 124)⟩,⟨(R u79 Z343 79),(R (R u40 (R Z2051 u36 36) 40) u48 48),Z3881,(R (R (R Z5752 u96 96) u124 124) u126 126)⟩,⟨(R u79 Z660 79),(R u113 Z2532 113),(R Z4776 u84 84),Z6719⟩,⟨(R (R Z1181 u95 95) u119 119),Z3085,(R (R Z5146 u96 96) u124 124),(R (R Z7230 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1765,Z3692,(R (R (R Z5569 u90 90) u106 106) u120 120)⟩,⟨(R u65 Z434 65),Z2144,Z4158,(R (R Z5821 u106 106) u124 124)⟩,⟨(R u15 Z726 15),(R u49 Z2598 49),(R Z4850 u96 96),(R (R Z6914 u18 18) u82 82)⟩,⟨Z1304,Z3182,(R (R Z5191 u120 120) u126 126),(R (R (R Z7252 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1894,Z3763,(R Z5654 u96 96)⟩,⟨(R u76 Z496 76),(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4366 u126 126),(R (R Z5846 u106 106) u126 126)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2707 49),(R (R Z4888 u106 106) u126 126),(R (R (R Z7048 u18 18) u82 82) u108 108)⟩,⟨Z1403,Z3351,(R (R (R Z5267 u84 84) u96 96) u126 126),Z7443⟩⟩,⟨⟨Z275,(R u40 Z1940 40),Z3854,(R (R Z5729 u96 96) u120 120)⟩,⟨(R (R u76 Z612 76) u80 80),(R u112 (R u110 Z2378 110) 112),(R Z4642 u124 124),(R (R Z6195 u18 18) u82 82)⟩,⟨Z1023,Z2968,(R (R Z5108 u90 90) u106 106),(R (R Z7185 u18 18) u82 82)⟩,⟨Z1504,Z3510,(R (R Z5457 u96 96) u106 106),Z7758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u49 (R u1 Z1678 1) 49),Z3641,(R Z5553 u90 90)⟩,⟨Z353,Z2084,Z4002,(R Z5796 u106 106)⟩,⟨(R Z695 u46 46),(R u113 Z2538 113),(R Z4806 u106 106),(R (R Z6761 u18 18) u82 82)⟩,⟨Z1273,(R Z3092 u64 64),Z5159,(R (R (R Z7236 u18 18) u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1798 100),Z3713,(R (R Z5574 u90 90) u120 120)⟩,⟨(R u65 Z446 65),Z2151,(R Z4186 u126 126),(R Z5827 u126 126)⟩,⟨(R u15 Z734 15),(R u113 Z2624 113),(R (R Z4856 u96 96) u120 120),(R Z6980 u118 118)⟩,⟨Z1311,(R (R Z3201 u46 46) u64 64),(R (R (R Z5232 u84 84) u90 90) u120 120),(R (R (R Z7267 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z1919,Z3793,(R Z5673 u106 106)⟩,⟨(R u15 Z531 15),(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z4470 u96 96),(R Z5855 u124 124)⟩,⟨Z943,(R Z2776 u22 22),(R (R Z4901 u120 120) u124 124),(R Z7123 u108 108)⟩,⟨Z1412,Z3376,(R (R Z5283 u84 84) u124 124),Z7640⟩⟩,⟨⟨(R u86 Z285 86),(R u110 Z1959 110),Z3861,(R (R Z5733 u96 96) u106 106)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u63 (R u15 Z2420 15) 63),(R (R Z4665 u106 106) u124 124),(R (R Z6223 u18 18) u82 82)⟩,⟨(R u86 Z1052 86),Z2981,(R (R Z5113 u90 90) u124 124),(R (R (R Z7197 u18 18) u82 82) u108 108)⟩,⟨Z1512,Z3564,(R (R Z5492 u106 106) u124 124),(R (R Z7810 u108 108) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7842 u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1549 u90 90) u96 96) u126 126),Z3614,(R (R Z5530 u90 90) u124 124)⟩,⟨(R u15 Z308 15),(R (R (R Z2024 u104 104) u111 111) u119 119),Z3873,(R (R Z5740 u96 96) u120 120)⟩,⟨(R u79 Z645 79),(R u113 Z2525 113),(R Z4757 u96 96),(R Z6563 u118 118)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R Z5137 u126 126),(R (R (R Z7222 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R u113 (R u65 Z1705 65) 113),Z3661,(R (R Z5559 u90 90) u106 106)⟩,⟨(R u88 Z391 88),(R Z2130 u106 106),(R Z4023 u106 106),(R Z5805 u124 124)⟩,⟨(R u110 Z706 110),(R u49 Z2546 49),(R Z4820 u90 90),(R (R Z6884 u18 18) u82 82)⟩,⟨Z1289,(R u63 Z3125 63),(R Z5170 u124 124),(R (R Z7242 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1860 100),Z3726,(R (R Z5580 u90 90) u126 126)⟩,⟨Z455,Z2191,Z4322,(R (R Z5837 u124 124) u126 126)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z2660,(R Z4876 u106 106),(R Z7030 u108 108)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3244 63),(R (R Z5259 u84 84) u96 96),(R (R (R Z7284 u18 18) u82 82) u108 108)⟩⟩,⟨⟨(R u65 Z237 65),(R u40 Z1927 40),Z3823,(R Z5719 u96 96)⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z2317 u46 46),(R (R Z4542 u96 96) u120 120),(R Z6023 u118 118)⟩,⟨Z979,(R u40 Z2871 40),(R (R Z5066 u84 84) u106 106),Z7160⟩,⟨(R Z1494 u95 95),Z3420,(R (R (R Z5297 u84 84) u106 106) u126 126),Z7711⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u15 Z1573 15) 63),Z3618,(R (R Z5536 u90 90) u96 96)⟩,⟨(R u79 Z335 79),(R u40 Z2034 40),Z3878,(R (R Z5746 u96 96) u126 126)⟩,⟨(R u79 Z657 79),(R u113 Z2529 113),(R Z4771 u84 84),(R (R Z6683 u108 108) u118 118)⟩,⟨(R u88 Z1156 88),(R u63 Z3024 63),(R Z5142 u96 96),(R (R Z7227 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1736 u36 36),Z3689,(R (R Z5564 u90 90) u124 124)⟩,⟨(R u1 Z415 1),Z2138,Z4130,(R Z5817 u106 106)⟩,⟨(R u110 Z716 110),(R u113 Z2570 113),(R (R Z4825 u90 90) u126 126),(R (R Z6906 u18 18) u82 82)⟩,⟨Z1298,(R u63 Z3136 63),(R (R Z5175 u106 106) u120 120),(R (R Z7247 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R u100 Z1870 100) u104 104) u108 108),Z3737,(R Z5600 u96 96)⟩,⟨(R Z483 u12 12),Z2214,Z4350,(R (R Z5842 u106 106) u126 126)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2671 u36 36),(R Z4884 u106 106),(R (R Z7042 u18 18) u82 82)⟩,⟨Z1398,Z3320,(R (R Z5263 u84 84) u96 96),(R (R (R Z7292 u18 18) u82 82) u118 118)⟩⟩,⟨⟨Z262,Z1934,Z3842,(R (R Z5725 u96 96) u106 106)⟩,⟨(R u76 Z594 76),(R u110 Z2330 110),(R Z4621 u106 106),(R Z6151 u108 108)⟩,⟨(R (R Z992 u18 18) u24 24),(R u49 Z2932 49),(R (R Z5104 u90 90) u96 96),(R (R Z7176 u18 18) u82 82)⟩,⟨Z1500,Z3460,(R (R (R Z5310 u84 84) u120 120) u124 124),(R Z7726 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1631 u24 24) u64 64),Z3633,(R (R (R Z5541 u90 90) u96 96) u126 126)⟩,⟨(R u79 Z344 79),(R (R u40 (R Z2052 u36 36) 40) u48 48),Z3883,(R Z5789 u106 106)⟩,⟨Z671,(R u113 Z2533 113),(R (R Z4777 u84 84) u106 106),(R (R Z6748 u18 18) u82 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z3086,(R (R Z5147 u96 96) u126 126),(R (R Z7232 u18 18) u82 82)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1788 u36 36),Z3694,(R (R (R Z5570 u90 90) u106 106) u124 124)⟩,⟨(R u65 Z437 65),Z2145,(R Z4162 u106 106),(R (R Z5822 u106 106) u126 126)⟩,⟨(R u15 Z730 15),(R u49 Z2610 49),(R (R Z4852 u96 96) u106 106),(R (R (R Z6915 u18 18) u82 82) u118 118)⟩,⟨Z1307,Z3195,(R (R Z5222 u84 84) u90 90),(R (R (R Z7255 u18 18) u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z1899,Z3765,(R Z5655 u96 96)⟩,⟨(R (R Z510 u90 90) u106 106),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4413 u90 90) u124 124),(R (R (R Z5850 u106 106) u120 120) u124 124)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2719 49),(R Z4891 u120 120),(R (R Z7050 u18 18) u82 82)⟩,⟨Z1405,Z3357,(R Z5277 u84 84),Z7634⟩⟩,⟨⟨(R u86 Z276 86),Z1943,Z3858,(R (R Z5730 u96 96) u124 124)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u112 (R u110 Z2389 110) 112),(R Z4646 u126 126),(R (R Z6203 u18 18) u82 82)⟩,⟨(R Z1046 u22 22),Z2977,(R Z5109 u90 90),(R (R (R Z7186 u18 18) u82 82) u118 118)⟩,⟨Z1506,Z3517,(R Z5481 u106 106),(R Z7762 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u49 (R u1 Z1679 1) 49),Z3642,(R Z5554 u90 90)⟩,⟨(R u40 Z357 40),Z2104,(R Z4006 u96 96),(R Z5797 u106 106)⟩,⟨(R Z696 u46 46),Z2541,(R (R Z4815 u90 90) u96 96),(R (R (R Z6762 u18 18) u82 82) u118 118)⟩,⟨Z1277,(R Z3093 u64 64),(R Z5162 u120 120),(R (R Z7237 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1817,Z3716,(R (R Z5575 u90 90) u124 124)⟩,⟨(R u65 Z447 65),Z2152,(R Z4206 u84 84),(R Z5830 u124 124)⟩,⟨(R u15 Z741 15),(R u113 Z2636 113),(R (R Z4857 u96 96) u124 124),Z7010⟩,⟨(R Z1314 u18 18),(R (R Z3203 u46 46) u64 64),(R (R (R Z5233 u84 84) u90 90) u124 124),(R (R Z7269 u18 18) u82 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1920,Z3799,(R Z5679 u126 126)⟩,⟨(R Z536 u12 12),(R (R (R Z2267 u12 12) u36 36) u48 48),Z4494,(R Z5856 u126 126)⟩,⟨Z960,(R Z2778 u22 22),(R (R Z5059 u84 84) u90 90),Z7131⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z3380,(R (R Z5285 u84 84) u106 106),(R Z7641 u118 118)⟩⟩,⟨⟨(R u86 Z287 86),(R u110 Z1968 110),Z3863,(R (R (R Z5735 u96 96) u106 106) u120 120)⟩,⟨Z618,(R u63 (R u15 Z2421 15) 63),(R (R Z4669 u106 106) u126 126),(R (R (R Z6227 u18 18) u82 82) u118 118)⟩,⟨(R u86 Z1057 86),Z2984,(R (R Z5114 u90 90) u126 126),(R (R Z7201 u18 18) u82 82)⟩,⟨Z1513,Z3566,(R (R Z5493 u106 106) u126 126),(R Z7815 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12208 ok12208)
