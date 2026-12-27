import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 900818891184701456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 1135043453861691432) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 14966898758) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995733) (lf 8855247886883911794712) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 1135017069340753972) (lf 2040033) (lf 2040033)) (node (lf 16712130793) (lf 115457848393736) (lf 16712130793) (lf 16712130793))) (node (node (lf 86321931657363) (lf 837765199141748782) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723839311931) (lf 837755296490553372) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 963882483865796684) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 11140726822) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 136352529055808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 123151745122344) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 120959097626716) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473723) (lf 1098989367538090058) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 7600977371862391160848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716465226540220432) (lf 109963645501484) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16443662515) (lf 1004418176765280294) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 981868287690801176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439131) (lf 918834384642506806) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 13153894412) (lf 16846250203) (lf 16846250203))) (node (node (lf 6641530511650192507012) (lf 107214463828020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570745373) (lf 837755296893321244) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821469) (lf 1080983770759037018) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 127555295051826) (lf 17248952545) (lf 17248952545))) (node (node (lf 516111) (lf 1008918477656555596) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 918834384642424872) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 990866691188293640) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 837759150552727568) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 7526974227183351070744) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482323) (lf 963882476215304236) (lf 16443482323) (lf 16443482323)) (node (lf 136905641320629) (lf 990899676537126980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 10939269160) (lf 1187857) (lf 1187857)) (node (lf 4362510361) (lf 8855355973274968883224) (lf 4362510361) (lf 4362510361)) (node (lf 53332555816989) (lf 963880283903017018) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 1044938474622779404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 84122774184073) (lf 927841589735833654) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564847) (lf 963880281889751068) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 9150593979034708475980) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 127556637229126) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1117012567442522202) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 131948912050216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980517093) (lf 12818448396) (lf 16980517093) (lf 16980517093)) (lf 3539279))) (node (node (node (lf 1122313) (lf 878297595049787416) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 1080947480969150488) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 7600896326860307644468) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 134155384815696) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 102265520603180) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 85764860084252) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 1117004865827602496) (lf 16980353243) (lf 16980353243)) (node (lf 974911) (lf 107762072190996) (lf 974911) (lf 974911))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 12550627475) (lf 12550627475)) (node (lf 13758963909) (lf 8855419025868775440412) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 9150593986731289870426) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8117450201319434911804) (lf 3490079) (lf 3490079))) (node (node (lf 1008894837687255184) (lf 9150269686876188377104) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12249052440094493458444) (lf 981897974504865832) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449731119) (lf 945837291984273428) (lf 7449731119) (lf 7449731119)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 918813493921579024) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 109963242799148) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974505) (lf 1826896) (lf 1974505) (lf 1974505))) (node (node (lf 11476787339) (lf 89620667007004) (lf 11476787339) (lf 11476787339)) (node (lf 134153036538034) (lf 7527091320773662916632) (lf 134153036538034) (lf 134153036538034)) (node (lf 2039961) (lf 9298077846437966217268) (lf 2039961) (lf 2039961)) (node (lf 1153058410315284712) (lf 8117414143935113560072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 109964250431534) (lf 10537312403) (lf 10537312403)) (node (lf 33539064438813) (lf 981870486713892892) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 1117004871196672076) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 103365502009386) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 112163609403468) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466154191170060422) (lf 109962840096808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 122604673400840) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 1098999263142838352) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 1351112876580225036) (lf 8043708236831480463376) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618214931) (lf 1135009369000722476) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 1004418177033715754) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 981891931620196380) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 1134990677303099416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1116992771199598646) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 14093533196) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 1008905283517022260) (lf 5838659603) (lf 5838659603)) (node (lf 139100905971869) (lf 8855274910680699322396) (lf 139100905971869) (lf 139100905971869)) (node (lf 942183) (lf 1117015866312949856) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 111063291478076) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 1135019269370642508) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1116992771199516712) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13355992209000575352874) (lf 122605478772748) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3162443))) (node (node (node (lf 4764917767) (lf 109964250185744) (lf 4764917767) (lf 4764917767)) (node (lf 1966254) (lf 9297861658262689251352) (lf 1966254) (lf 1966254)) (node (lf 2007237) (lf 1008926169741606956) (lf 2007237) (lf 2007237)) (node (lf 16980582645) (lf 990900776048754758) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035389081661512728588) (lf 112161125400616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120606745) (lf 8855364980474223640600) (lf 8120606745) (lf 8120606745)) (node (lf 68725987057741) (lf 112163608428608) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224522429) (lf 990899676335603724) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805780629) (lf 1116992774085738550) (lf 10805780629) (lf 10805780629)) (node (lf 614467) (lf 1135017067730141212) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8265105228598277226574) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 14093533264) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 1117015863829921888) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 113263120072744) (lf 1679437) (lf 1679437)) (node (lf 1135039063198040268) (lf 120952655151116) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3260753))) (node (node (node (lf 84122371432583) (lf 837759151089598488) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929061900174174208146) (lf 83567179038744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650839) (lf 9297996781644673400884) (lf 16577650839) (lf 16577650839)) (node (lf 16712130743) (lf 1044956066809110620) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 13423370284) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 837755296490520604) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1117005965339246656) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 134150351650836) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 13423370304) (lf 14698373275) (lf 14698373275)) (node (lf 13758931077) (lf 9150593952646429409308) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 8117477222917199183932) (lf 3375405) (lf 3375405))) (node (node (lf 1368227) (lf 79167790317584) (lf 1368227) (lf 1368227)) (node (lf 14832738501) (lf 1008923970718318632) (lf 14832738501) (lf 14832738501)) (node (lf 16175194287) (lf 1099000914557960212) (lf 16175194287) (lf 16175194287)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 918844284810657808) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1135006070465789996) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 14967079004) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 878300893853155356) (lf 13624500363) (lf 13624500363)) (node (lf 134153036538004) (lf 9150404799263056248856) (lf 134153036538004) (lf 134153036538004)) (node (lf 1794139) (lf 9150566944242804670516) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 8117513223126915891208) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537345173) (lf 981880387217866798) (lf 10537345173) (lf 10537345173)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 1080977173689270350) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 115460130095146) (lf 8657969249) (lf 8657969249))) (node (node (lf 990895282853224602) (lf 119860190535770) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15638012103) (lf 109963242799144) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 882780300131205128) (lf 136904835915977) (lf 136904835915977)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 8265105194513416765456) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 131948912050220) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867109) (lf 1004418177570586674) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745239183) (lf 1116999920441557020) (lf 11745239183) (lf 11745239183)) (node (lf 8120623157) (lf 981894680130830360) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956933029675210) (lf 8043744286519220420662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619388) (lf 846767993437601804) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12282175639) (lf 1116991671687995444) (lf 12282175639) (lf 12282175639)) (node (lf 138551150198940) (lf 927827290380304412) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 8265069198701746569292) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 134153036005436) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 1117005970372755534) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1008908577555300392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925291) (lf 93464864047116) (lf 1925291) (lf 1925291)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 837753097467265048) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 9150395804158429397038) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114357) (lf 122609103142986) (lf 16712114357) (lf 16712114357))) (node (node (lf 87970662170760) (lf 131952334995496) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120508441) (lf 8265123213309972791320) (lf 8120508441) (lf 8120508441)) (node (lf 12839492374438441861196) (lf 123158724870208) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445872513900345000124) (lf 990902974870536204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 107214866481210) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 8265060165114212745244) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9298167932724164952142) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 120960372670546) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 136352864600104) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554170441932) (lf 1004393986301149204) (lf 138554170441932) (lf 138554170441932)) (lf 3277139))) (node (node (node (lf 110511187435657) (lf 918841536568459288) (lf 110511187435657) (lf 110511187435657)) (node (lf 3557187605) (lf 1080947480969183256) (lf 3557187605) (lf 3557187605)) (node (lf 1761481) (lf 1080962874132135988) (lf 1761481) (lf 1761481)) (node (lf 16577781943) (lf 81372987424776) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 119857706909740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 927827290380107804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 1117012562409111616) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056431) (lf 8117477200926966628372) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521677) (lf 113262784528448) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 98959536521256) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 122605479125012) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1098981670956695612) (lf 3408175) (lf 3408175))) (node (node (lf 30239724216359) (lf 918813493921382416) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523106831) (lf 1080983764853276712) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 14966669354) (lf 16040911023) (lf 16040911023)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 1008916277358231568) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843418129) (lf 927841584031383596) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 16375513183) (lf 7718199347) (lf 7718199347))) (node (node (lf 42334217707533) (lf 89620667170844) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 109961363849240) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 9298167918430513791028) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 11140382732) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 1116999921649516590) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311901) (lf 8043591149838238384156) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600452128) (lf 1008923977697722454) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050865) (lf 103366038880306) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 131954818441328) (lf 270351) (lf 270351)) (node (lf 13490495625) (lf 1116991671687872552) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 1004413776705437704) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 13221568645) (lf 13221568645)) (node (lf 11745452175) (lf 702645107438092312) (lf 11745452175) (lf 11745452175)) (node (lf 1810643) (lf 113263120072748) (lf 1810643) (lf 1810643)) (node (lf 13724936101522781798452) (lf 891820484734795844) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 95668450738216) (lf 11745222791) (lf 11745222791)) (node (lf 3691323417) (lf 1135017067461705752) (lf 3691323417) (lf 3691323417)) (node (lf 9224371956382669815962) (lf 1080966172667019322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 891816085010481164) (lf 16980599029) (lf 16980599029))) (node (node (lf 7896026202252887867526) (lf 100066497396790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 1116978477548437532) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 8265123241897275113548) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 120959433146436) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 1117010368419266646) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 113254932676648) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 122608700391436) (lf 15772246187) (lf 15772246187)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 89620398538776) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 927825091356852248) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248672326) (lf 9150404814656219037748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513076) (lf 1044946171204460618) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570224147) (lf 95668450738220) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550600218) (lf 9150593950447406153752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 927853678659469376) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007735) (lf 91269397528596) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 10537361555) (lf 10537361555)) (node (lf 1459208065340948484) (lf 7896134290838605381660) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16443580645) (lf 8855446079352376918102) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 134155988795496) (lf 3522845) (lf 3522845))) (node (node (lf 15100813469) (lf 684626310882066448) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 1008918473160097832) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 1004411578487455764) (lf 7584211047) (lf 7584211047)) (lf 3539287))) (node (node (node (lf 900803497552822404) (lf 963877532842246168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094074901) (lf 810731500105793560) (lf 4094074901) (lf 4094074901)) (node (lf 16711950551) (lf 981894682009878580) (lf 16711950551) (lf 16711950551)) (node (lf 66528440393833) (lf 103363220307976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931263069331474) (lf 136350381572140) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1548349) (lf 1080949679992406044) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1135030259721961536) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 103365233573926) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 123156241842240) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 13422133288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 107764958093380) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 1044942872669454404) (lf 3309875) (lf 3309875))) (node (node (lf 100617059360903) (lf 1116971880478474256) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1117015860944044072) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657386792662138960) (lf 13154902084) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 7527082309176361648144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 819754091852234796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974511) (lf 13556768842) (lf 1974511) (lf 1974511))) (node (node (lf 5033271307) (lf 1116999920173121560) (lf 5033271307) (lf 5033271307)) (node (lf 134702859460787) (lf 9150395792063801491480) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843353) (lf 8043699249423435006004) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 120955406614536) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516071190675) (lf 95668450885678) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064504365) (lf 85766202294300) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 981896882375311436) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 120957419880486) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 138549404860480) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 131948911886376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454227497) (lf 127556167467103) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 990907372917112912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 8265060158517142978576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298487312) (lf 927843783054671916) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 1008889885857677336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139083) (lf 927841584031465526) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 13288128524) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 109963243708468) (lf 1237015) (lf 1237015)) (node (lf 103916399665309) (lf 900822190524940316) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101304993) (lf 1117012567778066522) (lf 15101304993) (lf 15101304993)) (node (lf 1157563659344281824) (lf 134152364916786) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 86441664369572614215221262) (lf 1008918479804039244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 927841584031383592) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 89619861864464) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 8043483061248158040088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810629) (lf 1008918473160097836) (lf 1810629) (lf 1810629)) (node (lf 16980549875) (lf 1044942872669577284) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 13086752808) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120705077) (lf 9150503878454858579992) (lf 8120705077) (lf 8120705077)) (node (lf 68725718605901) (lf 1135017069743407162) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 1098981670956531724) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893333) (lf 981884785264377910) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601568) (lf 981894680399265820) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 9298167931624653324364) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 13556645962) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 136347495432232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175112397) (lf 14965932044) (lf 16175112397) (lf 16175112397)) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 878300893584719896) (lf 22541666230281) (lf 22541666230281)) (node (lf 6863008549520194945170) (lf 1116976278524985368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650899) (lf 8043618184630142189620) (lf 16577650899) (lf 16577650899)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 10939269164) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 783712100156768284) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 1135019264605519936) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 9932767252) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 9150566931048665137180) (lf 15369576645) (lf 15369576645)) (node (lf 7986815079) (lf 9298167939321234718810) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 8560172059089269456956) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 702640709391581200) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 1008919572671741992) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194347) (lf 1004418175557320724) (lf 16175194347) (lf 16175194347)) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 927820693310537744) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 918833285130780716) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105585) (lf 14093639762) (lf 2105585) (lf 2105585))) (node (node (lf 13624270987) (lf 107212853051420) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 7600878297068635340824) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950489) (lf 9150512901047276126260) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 909801896888844296) (lf 2056315) (lf 2056315))) (node (node (lf 12147925139) (lf 918829992434565166) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860077) (lf 1008892084880769052) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 963883583377424462) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 107763548586026) (lf 8658034801) (lf 8658034801))) (node (node (lf 846764701413228692) (lf 113263120072739) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486466157489704943750) (lf 819754091852234792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1004384089891045384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 164930771066892) (lf 8265069165716397735952) (lf 164930771066892) (lf 164930771066892)) (node (lf 12470512453668972421186) (lf 13422297132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1008895937198424092) (lf 5301985295) (lf 5301985295)) (node (lf 4362526773) (lf 918844285347528728) (lf 4362526773) (lf 4362526773)) (node (lf 120410684874907) (lf 1135007169977516086) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 14764703756) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838921751) (lf 1008913530995081268) (lf 5838921751) (lf 5838921751)) (node (lf 103916332548252) (lf 9297996768450533867548) (lf 103916332548252) (lf 103916332548252)) (node (lf 942187) (lf 1135030264822464608) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 12617121852) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 981897979403911246) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 1135007169977434152) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958123) (lf 1564684) (lf 1958123) (lf 1958123)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 918823943845543952) (lf 4765048839) (lf 4765048839)) (node (lf 16107552912) (lf 83565836828696) (lf 16107552912) (lf 16107552912)) (node (lf 1613973) (lf 1135026961187029036) (lf 1613973) (lf 1613973)) (node (lf 139104933028021) (lf 1044943972181205062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389081661512728584) (lf 113260637044776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4362412057) (lf 9150512885654113337368) (lf 4362412057) (lf 4362412057)) (node (lf 53332555702301) (lf 113263120072768) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980549853) (lf 1044942872669356044) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268876937) (lf 1116999922186387510) (lf 10268876937) (lf 10268876937)) (node (lf 680003) (lf 7600977378459460927516) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 8265123242996786741326) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 14764703824) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 1117015865977405536) (lf 4362346521) (lf 4362346521)) (node (lf 44535388921925) (lf 119860189937704) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573144292) (lf 127550328922124) (lf 138554573144292) (lf 138554573144292)) (lf 3162451))) (node (node (node (lf 110510650499207) (lf 107212584779800) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273685835922) (lf 109961363685400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 109963242897460) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 9126903816) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 112161125400620) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 85766202261532) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305037) (lf 981902372551442496) (lf 15101305037) (lf 15101305037)) (node (lf 2105583) (lf 846758099175309332) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 112161125400640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 9298167905236374257692) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 945859281344397372) (lf 3391789) (lf 3391789))) (node (node (lf 1400995) (lf 810727101253877776) (lf 1400995) (lf 1400995)) (node (lf 120960038027460) (lf 1117010363385823272) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943823) (lf 12819152934) (lf 16040943823) (lf 16040943823)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 927851484065415184) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 100059853537324) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 15570821224) (lf 7852679251) (lf 7852679251))) (node (node (lf 909820593553129611) (lf 819744752848519196) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 9297978751853001097240) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 9298140896832749518900) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 9932275724) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190661) (lf 1008901984982138926) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311925) (lf 810733699129049116) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 1117005970708299854) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 120957688315946) (lf 8657969217) (lf 8657969217))) (node (node (lf 990895282651873428) (lf 119860190797914) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490512009) (lf 918833285130780712) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803301) (lf 1004410478170505224) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 8265123208911926280208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 136347495432236) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867061) (lf 1099000916571226162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 1134996726765027356) (lf 13892722831) (lf 13892722831)) (node (lf 4362526761) (lf 1008916277895102488) (lf 4362526761) (lf 4362526761)) (node (lf 8191345281055680184474) (lf 109963645550650) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 846770192460890124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 1116999922052169780) (lf 12282159251) (lf 12282159251)) (node (lf 1135011022429913244) (lf 981870486714056732) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925349) (lf 8855365009061525962828) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 111063828348996) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 1135020366734786638) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 1116994970222805032) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 122607492284428) (lf 16040943819) (lf 16040943819)) (lf 3375437))) (node (node (node (lf 13355786375) (lf 1116982327450206224) (lf 13355786375) (lf 13355786375)) (node (lf 32439284441139) (lf 83567179005976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 918844286823923758) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 945866978798223434) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 136350381572136) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9150566928849641881624) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 131954818023488) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056891) (lf 120952453726220) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 109964250529850) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 8855355975473992138780) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9150666037728258162766) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 127557442535506) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1135039058432458864) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 138551887888424) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573095116) (lf 1004400583371014164) (lf 138554573095116) (lf 138554573095116)) (lf 3342675))) (node (node (node (lf 684626317392527492) (lf 927831143637172248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852171315) (lf 1116976278525018136) (lf 7852171315) (lf 7852171315)) (node (lf 2040023) (lf 1116991671687970868) (lf 2040023) (lf 2040023)) (node (lf 16577650871) (lf 91268592222216) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 119859854393388) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 963856087935942684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890863261) (lf 1135026961187029056) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 990873288056635412) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 117660831105088) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 100059182366760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 105013293342740) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 909834882237677636) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952419553314) (lf 927820693310341136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 1117012562409111592) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 14966734898) (lf 16040714415) (lf 16040714415)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 1080973871396290576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1008906378532012076) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 16376389748) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 107212853215260) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 918817891968090136) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 9150666023434607001652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 11408850956) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 10537312389) (lf 10537312389)) (node (lf 33538661785629) (lf 8264952078723155656732) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450695200) (lf 1117010368754810966) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 107764085456946) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 131954818703472) (lf 778273) (lf 778273)) (node (lf 128106595131529) (lf 1135006070465789992) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 122604673957896) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 89619861667856) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 702645107706527768) (lf 16040452267) (lf 16040452267)) (node (lf 1728709) (lf 123158724870188) (lf 1728709) (lf 1728709)) (node (lf 13724936103172250566708) (lf 909834883244310596) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 98966985670696) (lf 13892706439) (lf 13892706439)) (node (lf 8120623145) (lf 7600977376260437671960) (lf 8120623145) (lf 8120623145)) (node (lf 1810525) (lf 1116994970222854202) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 909830483788398604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 107214598045750) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 1134992876326354972) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 8855419052257054507084) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 127556503011396) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1008926174237950042) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 117653516058664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517099) (lf 108858027065356) (lf 16980517099) (lf 16980517099)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 89620398571544) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 963853888912687128) (lf 100617462112403) (lf 100617462112403)) (node (lf 12617996332616565440534) (lf 837768491032854580) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 98966985670700) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648939) (lf 9298167903037351002136) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 981896874993221696) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 93468420816916) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 8043708243428550230044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 846770193803214890) (lf 3359007) (lf 3359007))) (node (node (lf 10805780625) (lf 6641512492847125954576) (lf 10805780625) (lf 10805780625)) (node (lf 51132727140365) (lf 1080976068271767592) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 909808494965243924) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 900803498022609030) (lf 981891931351760920) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7852236853) (lf 900818891721572376) (lf 7852236853) (lf 7852236853)) (node (lf 16711868617) (lf 1008916279774150708) (lf 16711868617) (lf 16711868617)) (node (lf 70926621122665) (lf 107761266884616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836929063844724740) (lf 136352529055788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738222026805) (lf 1116978477548240924) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353181) (lf 1117024657037197376) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 123158389325888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 112155286667304) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 122609103093823) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 1098986069003206724) (lf 3326259) (lf 3326259))) (node (node (lf 127005875364007) (lf 1134986279256391696) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 1135030259721961512) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723024) (lf 13154115652) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 9150395787665754980368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 837768490630152236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 14966931530) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033287691) (lf 1135014318682636312) (lf 5033287691) (lf 5033287691)) (node (lf 134702859460757) (lf 819738699360550936) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040009) (lf 8265060178308352278580) (lf 2040009) (lf 2040009)) (node (lf 16712114409) (lf 127552476479496) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876947) (lf 107214061174830) (lf 10268876947) (lf 10268876947)) (node (lf 33539064504349) (lf 109961632120860) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1008918480139583564) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 127554489745446) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 138551552344128) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 136347495268392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 134155384815679) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1044950569250865232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 8855355968876922372112) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1008908577555300396) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004400584847409194) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 1080947480969347096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733373595) (lf 1008906378532094006) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 13556596748) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 109964250480692) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021045) (lf 7600896313666168111132) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 1135026966287581274) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 107764756545596) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1080976071694614604) (lf 1319067) (lf 1319067)) (node (lf 58829979623499) (lf 1008906378532012072) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960523) (lf 1099000913752653832) (lf 7449960523) (lf 7449960523)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 107212047908880) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 8264843990133075312664) (lf 16174669969) (lf 16174669969)) (node (lf 2007261) (lf 1117004865827602476) (lf 2007261) (lf 2007261)) (node (lf 16443662517) (lf 1004413780866187334) (lf 16443662517) (lf 16443662517))) (node (node (lf 18143082815497) (lf 13423108136) (lf 18143082815497) (lf 18143082815497)) (node (lf 3557105689) (lf 9298077831044803428376) (lf 3557105689) (lf 3557105689)) (node (lf 51133398229021) (lf 8265060181606887161914) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050845) (lf 909834881834975244) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268893321) (lf 1008906383028650038) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 1008916278163537948) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9150666036628746534988) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 120959835799626) (lf 3522833) (lf 3522833))) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 138546787123240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980517069) (lf 115455096930316) (lf 16980517069) (lf 16980517069)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 819744752580083736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273753084066) (lf 1134990677302902808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650887) (lf 8264979113515059462196) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 1044950569250971730) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13086752812) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 810733698323644444) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766861) (lf 1008919572671742016) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457138689183988937637950) (lf 120956211920916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 13490495621) (lf 9298140883638609985564) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 9298239996915272777818) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 9002893916859104002108) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 702640711002193936) (lf 319523) (lf 319523)) (node (lf 13758980293) (lf 1080977167783411752) (lf 13758980293) (lf 13758980293)) (node (lf 16175194343) (lf 1004423673115541524) (lf 16175194343) (lf 16175194343)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 1008885487811166224) (lf 7046766601) (lf 7046766601)) (node (lf 44535523155985) (lf 1008905279020367916) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248952553) (lf 14966997074) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751380) (lf 8264961083723387158552) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711753881) (lf 8265105214304626065460) (lf 16711753881) (lf 16711753881)) (node (lf 8389615707) (lf 8117477194329896861704) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657349) (lf 927837191689322542) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570860061) (lf 1080949679992438812) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 981897981886939214) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 111062083518506) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 113263120769102) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490512069) (lf 837768490630152232) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004648) (lf 14966390792) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8855364976076177129488) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 113254932676652) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 1004413779524010034) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1008913529384468508) (lf 9731956875) (lf 9731956875)) (node (lf 3691421737) (lf 927851484602286104) (lf 3691421737) (lf 3691421737)) (node (lf 138003407855771) (lf 918844287360794678) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 15570108428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 1116991671687872547) (lf 10268893331) (lf 10268893331)) (node (lf 138551150198964) (lf 109961632284700) (lf 138551150198964) (lf 138551150198964)) (node (lf 876579) (lf 1117024662405972080) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 120958896275516) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 102258876825640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056427) (lf 778252) (lf 2056427) (lf 2056427)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 9597689991) (lf 9597689991)) (node (lf 16107552912) (lf 810731499300388888) (lf 16107552912) (lf 16107552912)) (node (lf 2007189) (lf 1135030259721961516) (lf 2007189) (lf 2007189)) (node (lf 16712114405) (lf 1099000917913403462) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956873) (lf 119857706909736) (lf 9731956873) (lf 9731956873)) (node (lf 8120705065) (lf 8043744270026546003992) (lf 8120705065) (lf 8120705065)) (node (lf 68725987057693) (lf 117661166649408) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549821) (lf 1098986069003108364) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805780617) (lf 1135007172595253302) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 15570108496) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140427) (lf 123158724870184) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957100675276) (lf 134155384815628) (lf 131957100675276) (lf 131957100675276)) (lf 3195219))) (node (node (node (lf 84122371432581) (lf 109964250251288) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482805) (lf 927825091356885016) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 918833285130879028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 74772159496200) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 113260637044780) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 109961632088092) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 1008923970718318656) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 8117450179329202356244) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 112163272884288) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 9298239962830412316700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 990895278289190972) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 79169132494864) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1135024762163740712) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 14966636582) (lf 16040943791) (lf 16040943791)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 963880281084444688) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192781) (lf 109963377033260) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 15570108511) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 24740957921293) (lf 24740957921293)) (node (lf 3691405351) (lf 837753097870065688) (lf 3691405351) (lf 3691405351)) (node (lf 51133398278171) (lf 8855446060660679245876) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 882786895388639244) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 10268876933) (lf 10268876933)) (node (lf 35738221912093) (lf 900818891990007836) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555735073) (lf 1135020369217814606) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657838145) (lf 127554758180906) (lf 8657838145) (lf 8657838145))) (node (node (lf 990895282853224596) (lf 123158725419104) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 128106595147913) (lf 981883680853491752) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 891787499385962504) (lf 136905372803273) (lf 136905372803273)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 113260637044803) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 138546787123244) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 882808887433527356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 11745222795) (lf 11745222795)) (node (lf 4362526745) (lf 1080973871933161496) (lf 4362526745) (lf 4362526745)) (node (lf 9224371956933029675162) (lf 927843783054721082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227422780) (lf 93463857414156) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 1135014320561684532) (lf 12282159239) (lf 12282159239)) (node (lf 138551150149788) (lf 1008892084880932892) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990885) (lf 9150512914241415659596) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 13153992772) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 1008923975214694486) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 13422297128) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 122608163454988) (lf 16846250187) (lf 16846250187)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 1116999919636250640) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 109961363652632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 8265060175009817395246) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 1004418179181199434) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 138549404860456) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 9298140881439586730008) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492372788972978204) (lf 136352864600128) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056879) (lf 127550328799244) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 918836589504331834) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 9150503880653881835548) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8265123247394833252438) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 127558113624156) (lf 3473693) (lf 3473693))) (node (node (lf 10805813401) (lf 1135043458626453624) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688525) (lf 927853678659469352) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 882786897200971796) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 7379382255801213173892) (lf 927848735823216664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538661834773) (lf 783709902341521432) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761433) (lf 1135006070465888308) (lf 1761433) (lf 1761433)) (node (lf 9150697582724241866934) (lf 93467615510536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 123156241842220) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 981870486713860124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 1080987063388209216) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 1044916484390387732) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 119857706909760) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 102258474057768) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1826879) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 8117477227315245695044) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 1008885487810969616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1135026961187029032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 12819333180) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 1117002668415320080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716473473078771788) (lf 1116992771199516716) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16846332147) (lf 1004400584578973734) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000833945388945089052676) (lf 109962102800412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135801968418967) (lf 927825091357048856) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 9298276004821570879540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 11945787404) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147990677) (lf 819754099167117364) (lf 12147990677) (lf 12147990677)) (node (lf 68723570810925) (lf 9150395794262824747036) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 1135024767264325718) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 11946033202) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 136352865214584) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 100059853537320) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 945830694914506760) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293509))) (node (node (node (lf 107762072748165) (lf 89619861700624) (lf 107762072748165) (lf 107762072748165)) (node (lf 11745419407) (lf 702645109048705048) (lf 11745419407) (lf 11745419407)) (node (lf 2007251) (lf 136352864600108) (lf 2007251) (lf 2007251)) (node (lf 139104933028083) (lf 122608700489796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 100066497314856) (lf 13892968591) (lf 13892968591)) (node (lf 8120623129) (lf 8043699234030272217112) (lf 8120623129) (lf 8120623129)) (node (lf 53332555817037) (lf 1135009369000771642) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599005) (lf 103359462211596) (lf 16980599005) (lf 16980599005))) (node (node (lf 1677893641) (lf 109963377926198) (lf 1677893641) (lf 1677893641)) (node (lf 1564859) (lf 918844285615964188) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 9298140910026889052236) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 1008926176385433690) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 119852807749672) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175161549) (lf 111057050353676) (lf 16175161549) (lf 16175161549)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 107212584615960) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 981868287690604568) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672278) (lf 900822192135553076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 122609640030288) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 107214463729708) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 9150666008041444212760) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 1008918473160097856) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 97866467393556) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 8265105201110486532124) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007269) (lf 9298167937122211463254) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 7453367414664683094076) (lf 3440927) (lf 3440927))) (node (node (lf 15100813465) (lf 684626312492679184) (lf 15100813465) (lf 15100813465)) (node (lf 51132458639373) (lf 1117004865827602472) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1004413777510744084) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 900803498022609028) (lf 1008895936929988632) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7852171285) (lf 7527082313574408159256) (lf 7852171285) (lf 7852171285)) (node (lf 14430052505) (lf 1080973873812209716) (lf 14430052505) (lf 14430052505)) (node (lf 8121131113) (lf 111059801817096) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182836931262867980292) (lf 138549404860460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026797) (lf 1134992876326158364) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 1135043453861691456) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 108862791794726) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 131952334995520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 113254932512808) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 122609640030271) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 990902974870585418) (lf 3359035) (lf 3359035))) (node (node (lf 819750800901554310) (lf 109960826814480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717199) (lf 1117024657037197352) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323209296) (lf 14966882372) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3260777))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 109960826978320) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 98960341893164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1564752) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 89620666974236) (lf 5033517067) (lf 5033517067)) (node (lf 103366241173652) (lf 900819991233216536) (lf 103366241173652) (lf 103366241173652)) (node (lf 1646745) (lf 9150503893848021368884) (lf 1646745) (lf 1646745)) (node (lf 17249018089) (lf 134149546344456) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516339626131) (lf 109962841055278) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 927827290380140572) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1080976074177642572) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 134151559610406) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719763613) (lf 112163609141324) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 138546786959400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044900) (lf 74773166129160) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 1044956066809086032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164930771066922) (lf 9150503874056812068880) (lf 164930771066922) (lf 164930771066922)) (node (lf 63228026216531) (lf 1080966172666970156) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 846770194809847850) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 981874339434151964) (lf 5301723147) (lf 5301723147)) (node (lf 1107989974220062870) (lf 1116976278525181976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139035) (lf 1080963973643763766) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 655372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 927840490224205876) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 8264979100320919928860) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 1080987069293920352) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 108864268189756) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 1117004870861127756) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 1080963973643681832) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 81370235961356) (lf 7181262891) (lf 7181262891)) (lf 3260743))) (node (node (node (lf 4764852231) (lf 109962102702096) (lf 4764852231) (lf 4764852231)) (node (lf 1425552) (lf 9150287705672744402968) (lf 1425552) (lf 1425552)) (node (lf 1810581) (lf 1008923970718318636) (lf 1810581) (lf 1810581)) (node (lf 139104933028069) (lf 1004418178912763974) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361882121) (lf 13423370280) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120606761) (lf 8265069170114444247064) (lf 8120606761) (lf 8120606761)) (node (lf 68725718605853) (lf 9298167921729048674362) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050813) (lf 107757508788236) (lf 17249050813) (lf 17249050813))) (node (node (lf 88520954912905) (lf 1008913531129298998) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 1080973872201596956) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 8043744299713359953998) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 127556905664586) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 112163608428584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980418765) (lf 122609640030220) (lf 16980418765) (lf 16980418765)) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 878301993096364056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8929043885775664726162) (lf 810731499300421656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 9150422829054728552500) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 13423108140) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 819740897712603164) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733389981) (lf 1080977167783411776) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105595) (lf 127553281785876) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 13423108160) (lf 14698111115) (lf 14698111115)) (node (lf 15369609413) (lf 8855446047466539712540) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 9298276025712291807322) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 909830484191166524) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 900805697044971536) (lf 417827) (lf 417827)) (node (lf 14832738507) (lf 1117005965339246632) (lf 14832738507) (lf 14832738507)) (node (lf 16175194319) (lf 1044916484390510612) (lf 16175194319) (lf 16175194319)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 1333122667058085896) (lf 1116971880478670864) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 62128917192783) (lf 1116991671687872556) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 14764728412) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 878297595318222876) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 8855256894083166552088) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 8265123228703135580212) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615675) (lf 990866690986868744) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339658901) (lf 963865988708352046) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738221977645) (lf 1134992876326191132) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827031) (lf 1008919579651211342) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 11409162282) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939732) (lf 113263121031246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 98960341893160) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 1004400582565707784) (lf 136905372803303) (lf 136905372803303)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 123151745286188) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 122607492530226) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 9731956871) (lf 9731956871)) (node (lf 3691421721) (lf 963880281621315608) (lf 3691421721) (lf 3691421721)) (node (lf 138003407790235) (lf 1117002670965456950) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619420) (lf 16375513100) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893319) (lf 1116991674574110772) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 918820090991345692) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106994141370981130044981282) (lf 8043708269816829296716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 127555966140476) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 1117005968225271886) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 109963645501480) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925323) (lf 1826828) (lf 1925323) (lf 1925323)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 1008895936393117712) (lf 10134560903) (lf 10134560903)) (node (lf 1966224) (lf 819738698689347608) (lf 1966224) (lf 1966224)) (node (lf 14832672917) (lf 900818893197967406) (lf 14832672917) (lf 14832672917)) (node (lf 136905641205941) (lf 111063492853834) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715081) (lf 123156241842216) (lf 10805715081) (lf 10805715081)) (node (lf 8120705049) (lf 8265105198911463276568) (lf 8120705049) (lf 8120705049)) (node (lf 68725718491165) (lf 119860189937728) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980353213) (lf 111056043720716) (lf 16980353213) (lf 16980353213))) (node (node (lf 720660063086346376) (lf 102265520652346) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 8043699236229295472668) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9150593980134220103758) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 16375513168) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 1135030264486920288) (lf 4362346513) (lf 4362346513)) (node (lf 44535388921869) (lf 131954818023464) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573144268) (lf 14966489108) (lf 138554573144268) (lf 138554573144268)) (lf 3227987))) (node (node (node (lf 110510650499205) (lf 918823944382414872) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094074931) (lf 1008889885857513496) (lf 4094074931) (lf 4094074931)) (node (lf 1843415) (lf 1008905279020466228) (lf 1843415) (lf 1843415)) (node (lf 16577781975) (lf 990866690986311688) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 117658683621420) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 918820090991149084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 1008926169741606976) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 909808493958610964) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521685) (lf 113260637044800) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 12818571276) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1044938474622943292) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 109960826781712) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1008926169741606952) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 11409285162) (lf 16040911055) (lf 16040911055)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 981894679593959440) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395921) (lf 918834384642424876) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896947) (lf 15571083368) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 878304192388087836) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691405335) (lf 9150422813661565763608) (lf 3691405335) (lf 3691405335)) (node (lf 67626206978123) (lf 9150593965840568942644) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 81369229328396) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957909) (lf 1116988376039227438) (lf 12147957909) (lf 12147957909)) (node (lf 68723839311917) (lf 7527082315773431414812) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695248) (lf 981902379933450326) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 134151828045866) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 123158725681248) (lf 270363) (lf 270363)) (node (lf 15638012101) (lf 1008905279020367912) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1004411577682149384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 878285499884830736) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 112163608428588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316468) (lf 990895278490615868) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 10939105320) (lf 13892706443) (lf 13892706443)) (node (lf 8120705079) (lf 1117002668952191000) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029609626) (lf 1008908577555349562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824769596) (lf 846774590507466764) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429905047) (lf 837769597188259894) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1080949679992602652) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 8265105227498765598796) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 115461874925636) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 1008923977362178134) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 112155286831144) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 107758515421196) (lf 16846250155) (lf 16846250155)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 878287699444989976) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 918817891967893528) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834326425623) (lf 819754092523339828) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549813) (lf 990902975072010314) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 138551552344104) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 8855446045267516456984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 138551887888448) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 134148203872268) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259950268482) (lf 9298077833243826683932) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1908965) (lf 9150566962934502342742) (lf 1908965) (lf 1908965)) (node (lf 3490077) (lf 134155183489116) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 5756068777307456864272) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140421) (lf 981896874993221672) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211051) (lf 1004410478975811604) (lf 7584211051) (lf 7584211051)) (lf 3490135))) (node (node (node (lf 900799099506311300) (lf 963859940656201752) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 6715425574329711493144) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101255881) (lf 927851486481334324) (lf 15101255881) (lf 15101255881)) (node (lf 2039929) (lf 97865662087176) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 131952334995500) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 1008892084880736284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 1117015860944044096) (lf 16980353229) (lf 16980353229)) (node (lf 2023663) (lf 93469628776486) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 119859854393408) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 4295327784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 105015977697340) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 990899676335702084) (lf 3162419) (lf 3162419))) (node (node (lf 88859811120682653817520134) (lf 1080943082922639376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644899552838074382) (lf 1080987063388209192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723048) (lf 14966816828) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 1135017066924834832) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502292496) (lf 102258876825644) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16443662547) (lf 1004413778718703654) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 109964250284060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968320663) (lf 963853888912883736) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 109963377115190) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 12616957964) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925125) (lf 98966985769012) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810909) (lf 9297969746852769595420) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450596896) (lf 1008926176720978010) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 120958225186866) (lf 17249018081) (lf 17249018081))) (node (node (lf 778267) (lf 138551888470140) (lf 778267) (lf 778267)) (node (lf 1044945627757707400) (lf 109963377033256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 1004418174752014344) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342661))) (node (node (node (lf 1105927) (lf 783715955024183312) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 900805697581842456) (lf 16040452263) (lf 16040452263)) (node (lf 1728661) (lf 138551887888428) (lf 1728661) (lf 1728661)) (node (lf 16712114419) (lf 945863680263340100) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 102265520603176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362510377) (lf 8265060162915189489688) (lf 4362510377) (lf 4362510377)) (node (lf 68725987057755) (lf 918844287629230138) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598973) (lf 990895278289027084) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330320810210796666888) (lf 109964250497078) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 927851484870721564) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 8855446073854818779212) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 13288210502) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 1080983768276009050) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 123151745286184) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980467917) (lf 122609103093772) (lf 16980467917) (lf 16980467917)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 783715955561054232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 1008889885857480728) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 7527109350565335220276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 127550328922192) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 100066497314860) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 9298275989428408090648) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853197) (lf 1080976068271767616) (lf 14832853197) (lf 14832853197)) (node (lf 974959) (lf 103364025614356) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 8265123215508996046876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876165) (lf 8855446081551400173658) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 882808886426894396) (lf 3473695) (lf 3473695))) (node (node (lf 15100813457) (lf 8264825971336519286800) (lf 15100813457) (lf 15100813457)) (node (lf 12248998395249496195084) (lf 1135019264605519912) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960527) (lf 122605479264276) (lf 7449960527) (lf 7449960527)) (lf 3473755))) (node (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 8264952076524132401176) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843401) (lf 1117002670831239220) (lf 1843401) (lf 1843401)) (node (lf 16712130805) (lf 9127460872) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931263069331460) (lf 810743601377476654) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026781) (lf 810733698323677212) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 927853686846767180) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 111061815083046) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 131954482479168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 119852807585832) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 115461539487826) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1044946171204337738) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981531652258) (lf 810727102059282448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 1135039055815114792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200673872) (lf 13288333382) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p28119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9640187e48fc7205c3f147c7902e1f1a3d6c8170f591f1640e87c48a5f206c297472590361c923e5c81b0f951b9641786e48ff320cc37247f790621b923b1c82b0dc916a640085a88a5f1fdc29747618ff214ba0d1c76103451d7e3af81a28ebb1d8c0d1475b8eba068a398c75b0345002e398800a8e5b1cb400547258e4a002a16bc33905ad0b6619c82d88937141424d44598a0e116222ec50708b9116e283845a88bf141c22f43f78a120fda1d5c34907550ebe1a483ae87530d241d4442f869610ba28dc5030a35145e28185168a33140c28c504383d6410a81ec50d207940d60e99034a0570cf48154fb98a1a3ee2809c1e92025403619e900c9fcf18ac7f34fc3868a3f0a7e9c3391fa53f361a68fcc9fb314347ec4faf89d23eba121c3410485101e2888406843707ac10d421f83d6087a10ec1eb04390db61a6836c8963143425843c786a20f1a1e0c35107810efe1a883be9f3f07b47cf44018a2210021ffc51107fd1016288840485470cfc15142a7867e0a9a154c33f05510bde19e82f685e30cf417842ef867a0bba101c1e9040507fe0f481fe840b07a4102422183d60882131c1ed04c5099e0f68266886f0d4c21b41fd83d207f21c4c34f071111b6287846c85430cfc15042a5867e0a92135c1ed04d509960f6826484d307b4134422383d6088a1c5c34f07150e1e1a7838687070d3c1c14385869e0e121e1c35107850f161a883c49f53179c7d444b98a1a12e225ac50d096912ce28684b2896f143425b4f9b86a23e6a292c50b0a4940ee1a7903aa00707ac801419583da06523d4c33f0f511d3e40c874e840315ec100504f9ff20d72826c0d717511dde3bb881b102218da3b3c8190ecd1f5e3f987d6a09718dc824c35d208f1e7440a504589d6325a821c2390112087a820c74b102940fe2dd85c10a9940f60b38fb884831c0412081bea07701742bd838a817302e405a802686bb0d141ae50398a7e00747ef5037867e19a409882a4a06b140c38a851a944310545104a87a06a2a1c52a82b5173d2a1e1658a86a06b2a6464f82b9176940ce0e282ff02a605fa818c167015a06fa817c5570b391d663c98758a037074c80d502d83b6053a815c69b05e1147e281851ea05315c42ce50278bca178c2a65025867e04c41505023a046409452982b7149d409616782bd1739408e16882bb059a2a12810c5710b31407e028803700e52ea61a2803501f63fe41ae4a9197522a4280ecaa7152e0bf4539501b8a061c5428d90199faa3e92179c33d05e532a60d281af029d2ea665482cb056a2ea2654cbc3057232a2548ca9114c60acc5535017a022404a80ac01900e5404e0288202a02315e42ba870084ab079c12a500f83aa053a806c69b05e52a1e54382b31531402e01b814b00f14026051823485eb0cf417a5007867a1a6c17a500582ba0642801c5b901220882800c5530b193ffe2f885ed0a993ff65088b3d012a30da7d0c55306b93dd61ed83d9079e3dd262ccfa11ffa3ffc62b82cf18b13ffe15a82bd18e53ff67d08a8314ee0adc53c479d8fce1e723a5c7e70e953fee16886369f930d141ee81751f863f247fcc79f0e9b1e143a64ff78a7614f43534ff58a6614d43534fab8af63eaa7f9c5570ae21a5a7f8c5dd0e650d0e383833703a60c5c1a14fef8d2e1c5c3804fed90361dda7f5c1db1fd302cc0684fe781de10da39bc7370f2d0d6e017835a9fcb0d3c02b80bd071508060f4805d047e0802510c41b081e28827f1c7870edf20b43b741ab835606ec0684fe18fd61d4e41187528d2f1a5c34a854c9fbf07a41004fab83d23eaa7eec5590c9216627edc1550939100e28880bd08053f6634e843309693f5e2ab85af0b993f563c787f18fe61fc27e9c69302ae0b5a7e8c33d0d46178c3804fcf8a1a0cf435287009f9b00ec1b64fcb8c921b420cac62b01de099a0c9c193034a06527e4c27701aa03f2650c2cb0572328239bc81d0e6d3f1e11680c104953f1634d870086af0d141ab435f868a0d7a3d4c673026e0a920a3c7a910361e520a0c147028206fa7e1c555006a0d7a7e0c6070c021c027dfc0d701f93ef60e381a30a361d6c41687e89f770d2c30980d7085d1d2640187489f731a6425a407d83d639d203dc07d001a01ea7dbc6810d0e1c02070c3510b7202441e140df81c2037c0df4fb58eee206c40844038be6100a7d9c131029d3ec609781be8fa3144420147a190361ea2393c7270f411ede40587b68e571cac3e847fb8b1a1ca639487fa8f471ca43d147b18f5a205c3e7472f8e5e1ec23b2c81b0ec91d0640587408ba7075c0c645cf8ba614cc2e7412f826a04cc013412d825e04b40134faf8d32057c25a4fad81320f827d5c05d04053ea628683b3080506860d0819d0d1e0b6435a8fa78efa20b440f4fa5866e0d0a399c7ef0e6620242fd4fa39f460b0c15582bf17513e8e7d18ca9055a2f0a7d1c2b1058e2e727d0cfa11f460b241588a849f473e8465482af154d3e8616182ab05822a427cfc0e30c42099a7cec1a7035e06427cdc15b02be0f127ccc5510cfa18d27cbc1a9036206427cacf971f2909be795826f1e393e567ca8f309f2f09ec1378f229f2b09cc78c4f939a0a106c5084f919a4e105c50d4f8f85820b0c4414f8d882a102c6874359868a0d627c5cf8b1f1a00ac7494f8d9ce23e2e01680311cd5) (q (ReplayFast.packedGroup 6 0x44360ee8c73062a3af2885c7dd0fd542b60ec89318e4242b2496c7850939175e0ec84f321bd00fe0ec870903ba24cc4978931125a13cc0c98191200a05440af815902b6319c64883010d1e3e9475e87870f121e343be880310123f4c16c811b089610fc04080270d6217ec7af8f6b007e155430a85d70bb200cc06e872ca17b3e940c087570f1d428e05280c8a0e741cc85e90a28e8b176c052874484bf07e412f8026a1c3054c870510982b2056c013502183ba12ec25e9020a1c30c348705107837e0a64121475f8e821d7a882c7dd0f79440e0e881dd0146032439f87410ede1fbc28e86d50e0e08cc64e82110426319c880c15d200d43fe40285faa1fb1c2418b90d6a1f7120c03d47618e2a1d8287cc66b0e0143de1d190f58bc20fd2879c69f05e643c63128700a11b17841194761a11a0d0a397c72f0ec143be0ee84bb097e40868108190a1db028c2ee8744a15f0c6485750eb81460322874c6f70485439e26687070a39439618a8c0ea1c7054c870c68f05b1437e3908524a1bb16c410e50db8e1243667d286b510061e2286bc1cf01321d0a86ac10d0202009a869cfa9076602ec05b84b3086a009a842c71b210943460e9907ca19f046c0c650cd8e2641ca278c71b09e241ba865c76f0e7d43260db814ea18f1a4c1d1849ca18b04bc15350c38d4a12e2860c13105491d0e7d28743019142f62ee9073a126203c2fd4fcb8d6a1d663ac882883bb07747e585c520e542ee0ab869305b141ce0ee8fcb20a2325c17c8c8720e60c9c639871503a6420c3c787f10a3e074c84187890ed6303c6338417140a0914628821320c60f6c11447558eaa0322839d051192e321c58e84cb20e53f2e8288c9705f232743838c7303a6423c64e9051192e077485d8c871f9628142088c8b217a12fc6488fa9017a091a85fc15709393f2e85d8c87066a32748288c97126624bc0eb90bd097612fc7e58c90a17b0be4832d05120c942ee6398c9d20a2325c17c90b98992406a85bc131054d42d61be854ca16701447ef50b18e4241b2857c7091f4942b62778524a153057c25b50a78bb60fd2848c57b071142260d880d0a0eb1a3424e41dd83ba41443638722a0cf1e1441341dd85f2326c848907503ba0c9c27e8c7320ce1c4c64b81d31f4a1e3c3c387f10ede093c7d8cc7303a6326c3898c0f18ce4224124851f0682075c0688933125e103c63f8c8b00d601bc28885f30806101480183b70486009c7d581591f61428e2ed90a318a1077664d9075212231cc38982f9163a424c0ee8c97038a423458e840f191613dc83984c119221a641d984b702d20caa5ccc3b3096d0776848907509e22e64639852503ba429a83ad09119360be464e8705066a427c64b8c7303a63e943c68809215241f425d84bf1922057c83a50ab83aa04440c65075993a1c1419686a50bf612dc2ed90749f973f2c63f50a998e6326c5cc841b081e31fc5028c8b03ae3fa403890a785962a0a852c3b70125428e64590a18766100a406c80d0bf5068634786b50342207c3b78232a13f07642798524a13b077c84dc4eb0a4942661d9909782d21a9425b4ff38d1a3fca84ac8270fe2146a848d09118fd17fe849878d101217e62ff86d50bf1424e0e2908aa123321c64d82f908fe325c388841518e6074c847d083211b1e3c3f8851ea1171c4c7d25089814202c462885dd042608ca3a1c7430f1d421e0e987151f4a1e24113c76b044d421627a9066a1071c547d250818806092a83fcfe1030141f638a8fa51faa147283dc5c5193541e60598fa8a0ef054c0c050758766322a839c2f920c541c634c84b6901f1e44407506f83be1492836c1df20d713b429250698e821fbc28f480d901a147a833c1d90a493f6e7ed851ca0cb325c831d01b18e5418634786b48bfb176c2fe505f8a3a20363f8880c846b178411a505d8ae2404a82dc56f0b391d563a08754a0b31cac3cd505787a63cd282ac5f5049d414e40187eaa0a311fc63f50318d1a1ad2810c15f1921405e39887e8809b013402781be9f97057c7e580d1031a02b4057811b0212009a804c7071fe7146c7edc7eb10061ad2396c72d0ec13f2e0af836100d601bc0c683eb02120ee40134fc98aae16627dec1a30ff11d1606485fb0e8a203a7d0c5e708092a4600b80729067155482548318aae4082417c707105b133428d482b824e2082411c0ef0c5609a2120c341048120862818fbc903b07a480b481b8a1a40c240cc02f1f41205e19d90089027408c548480b83d23fca1adc34506b51fce01a8fc88fcf14147ed47e18e2e3f2a119c33b04650ec61a483b08a3b140c28e4373868e0dca1bcc34706f107de0f281f683e707940f941f583ca07d211ac33b04690eb61a483ac84af079c12b4793806a0d62216c34b08590dd61a3837486ef0d1c1bb442b869610aa24ec50509390fd628483f48ebb1e4c3ae47918f261e423a2c7930e89068e3f981a28eaf1fcc3ab47b98fe61ee23dfc7f30f7d1e163f987e08e871fcc3a1400b8f0a002a39ec7850e791ce63c287388ef71e143bd472d8fce1cb239dc7e70e75202640588088ee7202c3b9476d90161db23eac8190fa916a641185a89007208c41047dd90461f723dac8230f691dfe411877e8ed7208c3b54763905a1d8a398c82d0e611f6e41687da8f7720b43dd477d905a1df2400c8031025) (ReplayFast.packedGroup 6 0x44be8978b8aa2bb0114033515b8a86196204fc081013d45663eb87f8a2af169c1d651558e561e9a8a9c5090156068a80bd0171a1e103450c51518af60174102514f8d5218e28a6c56506e5452e230914980a60e2289ec16d2279451e1868c1ea28b0cf419f80ef81de18ac13551438b5e17228a0c39b227f00e41b6513d8d520cc27fdc33d06824372408c61501aa44f412a87791fda1d2c4088ffb01f544f615c82bb227703ec8208636a27315bc1c451378c3203742165135900218da899c6150c6d44c63048248a25f44bc15982b914f144be52682b5171d44b633e803ea2570cfc1a0912980a207f2893c3390d1e1d8a892c7130e87073c3a15123a246449468784131431449620d840f1425448e50d8d110822349a878c62921e1448604b81c30301447e390906ea23b190c3298ffea1eb02ac87a511b8cba049c22f511983ae064288bc043005e019c39b8358a22b05a435284b499371c1c64d5113815a02bc013415982b60564888c06d00d2009a887c1530d1e0b5a886c707097e1472880c4bd074610247be50a383a2104485150ff86c21142871c3210426438a879c1270cba1172499c4cf126529b62078a6c92670c3449950ef825e009c12d82a4a0ff34b42078d12992f071c0aa84c120fe146a625c1c7099a325a584cb09189613045874b09897e133458445fd8b0a17f2872c13708d9292625f8a4881d303b407481be96cb132426584bd16c942ee08e818aa16b0644802815b044128de0ae8323031528be85a8a37081228ba85ac417081a353a852c7090d1a130c86c5083867a05740df4f9f8176179c7cf4c9d89f2433c64e8026a0fb17cc05e8404a0f7056c05b90a4a0e70bf410990baa0d30b648318fa4a0cf074c10982fd0d26055c841906585b2418e3bf87888437086c1af50538b62087a828cfe30465411619391008edb074c84147698d2642fa114c21305fa08a43b4876d0ede1e3411986d51f49405e204841714252e660ae900c8e8b13dc34c83b31732171c25881b1086616fc85a84008b431d8c87f459f8b3e14c42d041158e2207443a24105820a0454013475f8ebe03227edc1d120d2032a7e5c503024e405c28f426584ca058c1314e898aba19620fbc04303ed09960ca8e8904c93e5e07a81c102fd3a2631484b4993b0564084818c84a7094c7e94c9b8a36414c35941a18426068264bc7071fb5324621886ef0969322e1a98351096531fe1dc8167096d31ce00c81208f830ecc607475d8eba1f02633c163037d303e37386eb163b12dc502c1b10fa11d663ac81809267054c3478fcb03011d6e3a7875a925f1a343f390670d691cb602185670e59086e2c681dd8e521e5a01fc1dd163a418c01f821b140a075c6398c0f05fa4014633421b843624bc64e421b963a418c64d8fb10436325a497d045007f00fc58e81d720c60774499892f18fe321e0c98f9703224194068403f963a418c64d8fb1192e281401f821b193900fe5028c87035200fc6394c879d12281201fc03f163a418c64d8fb1192e0744841878f0fe210446458417190e3ea464884bf20693a2664d803f163a418c7d88c970822322c2f38c7f03ba24cc49781931f2e06448778ebf080a05640ad80c706fe009c01b8e889f63076486f4c9b99363ec4502905119162c740eb906303ba24cc4978c7f1fd2064c0c89065806e01ac8845051807e103c8285063963a418c8229064a0c72c74831906589f63272831cc73163a12ec3849063192e074c86c868d09c63242831c4ef163941166398317181d3d6e19e90f29b8300dc026802698a30dec1ff4b1da0a231cc58e8c51190e132c8224c5198e62c748728c51193a41ec7ad8b1d007e103c63f8c8b20c613046e05021899a406a7add0211eb612ec6398b1d208b439483150218976327458e8c73063241927d8c03f083641425ccc69917313d6e2768c969b8332441d9836107d5314658e8c7315070714857878f0fe2133481a4931901217da10dc03f082e444201fcc73181e370482281d703ba00fc64d824518a224c4802819118ce056c17e821304363d6a01fcc73208a00fc8428c9703a6303c6e081d703ba17d4498900518ce0bf4868908320421e3c3c38c870fe21dbc7d84931a0e600fe6e0904503ae327483e8c97007e24c464d403f993a41f464b8c731b8241140eb81dd0bea173c279803f03263e5c0e58a8301a141f66398c0f0ec3074c3b0507389f64112541c14b150541166079045190e2c7404d910ca0d7077c38d906aa08b2c746079045062a31ca822cb1d1b8241142788c97038e31cc83e84c119221c542e290731935411658e8c9d208a321c64e81dd181e026c1908ebca08b411458e81dd181e0c847b684cd20a3414464b5045963a443c0e39044a21f2c7488790e72089443e3fa8791215e31ca881c7d50fd93e7e1bf84049b83443c8898c0f03ba24cc4978c732206064c88a8dc31d7a370417e8c6702ba1a6c179824f0e321b443108f9f0c0640fc3388700a22b28146078099190e093c2e29112a207443c8899085192e1c5450281d1181e077425d84fd09d241f428e8c8705fa1fbc04c8c670e82440c0ae869b05ea03246288217042a02941e284031915444e6078c9d18e60c5c50281cf221e07743b08ebd192e02640ec8c8709e600fc2928721193544462e28c86a21f303c5028b1d012a))) (q (q (ReplayFast.packedGroup 6 0x31c50b40099c2247546fe80091c0a0f740198e170aa60d1421f850f0a02144404180a71afa399c033881900161e543cf87970e4e1d943d087390e7a1ca41d783ad018a125c10680411c8e40ec7108567008607dc0fa91170b1a162c32f85dd024a19ec24c40418aca01141f9804106f1029e1ee803322ee02060a3835e80cf385c2a9843f1b3e46cc1af8e470f2a1e841d683ef1cb90026004843f1c1901062c680670cf219ec8ac90f28017154c02080c2801314ac2938e1123aa37f41ee80331c2e154c28785010a220d7c3ca879f0f961cf40948d7b1cb602a46cc800b085e002400380d901b602042ef80a71c3e40ec1b880c502e2030e061820d22e105c63ae83f4818b0f740198171018a02721b8c1bd035a031c1f580d1073e2842053c7950eca082c8b681f6810314342888fda801735ec1ee80330aa60d7c3cb87290f2a1d9439385270a1e14042888691092a002c8c58e452076387c021820b03ee07d488b858d22e2162c32f85dd024a19ec06180c51f79002e3488d7b07ba00cc2a9835f0f2a1e7c29683450a02029c1b8800b01020fda1b8c50b0a1e0fac69b400b8a1e1444214837100163914021903b1c3d0fde2ef8d7b0a1614041f58d05090a350433c867b0b521b92053c5df092a1a441ee80330aa60d7c3cd88010f3e1cf43ca87cb0e4e14ac25f86350cf219ec3b187f90fd21efc05383f708aa115c8ce40a78332029c691851e88ab1efc0d1851507e902a68ea81291cb635ec7088dfd07ba00cc70b855306be1e6c40087950f961c9c296852b0a4e0d1428086ab0d2212548d98e450eb6177c8ce842908aa115c05483eb23be12fc31a867b0ff2068c28a8e50a3bf142c68284850cfa35028cec52b0a4e46721b8c42906e21c92691c3dd00661304691475ba36639140a580611af6142c280851106e60ddc22b804707d639446988abb0a2a1d6c09f51b38a1e14448d946ab87ba00cc2a9835f0f361f94400879f0e7a1e543e5850d0a2210bc00480d30d563f6e1f58d2e9a47104404e4129a3aa04a470d46ab80c200dc0a5867d0c6a18dc355826d024205b404e84d3082202947ed41298a5638446fe83dd0066385c2a9835f0f2a1f2c249842f01b610ac09480d30f42020c1d5879b0fca20043cf873d0a02348c01b814b0cfa18d431b86ab04da04840b6809d09a6104405281d10a3e1fa46ba87309a4738446fe83dd0066385c2a9835f0926020c3cb87290f3620043cf873d0a1614348ef8d8d1a3e19f429585270c6a348c2c68489099a478455851df9c2237f429583dd0066385c2a9835f09261e5c394852723be412c2c68487090a14341628ad2a3c3018c04e51df8cfa385a24cc499092e3ef28eec05100f10396287850d01c9476e0718268a3b316c42e551d78e2220328eac44d1b9d460e2499182a02b004480a4fbf8b5e0f1a025c04b0ad20dda56dc61315b63efa5adc50d0a220fbc2498b5aa3a70f9c8d451d1808e1c928e7c677091d47362878511239945ae298916a962f321458b84c119054736029838f070928a606383ef1451472e1e9835ea393150c21b51c7a30e1e7a8e2c50d0a22470e04885b9078d470631082688e931d243cd8358958310242078ac095932aec20a8ac8a37f1b5428e40a9814e02a439251bd872603428ddc50f0a1a46ba8dcc2db065546de2608abca0830f741af4adba08218e2568c11d031929265248adb15a2133456a4adb8982131c56d508d815642328dac1b5215546ce1c991a2a0a302ac2f09050a363074c18b90d881cb039421b47fd90021ff28d7c3531fcd46ae01a8da8a353143428891a78b5e0efa8d1c05307091ade38386b6a33f1a940b482f4a1b31c2434690d8a12301748485089864a4032524ca43149229127e2c7191f8939de0ee858a8f630694844436b8e3e41ba01dc03900760044007842506ca0da48d18613235639c406b836b04da39dc13f8e7908863a0c0ba87b104d218a48cf8e7d078a12d47cd8e7f07b62cf28cfc039007639c42218e830c2600a41d083d5233d1ec6741842505b6445473a83c51cfa124c2d3842f0f6245da1b5c039007639c406b861306d20dac014800f234e39f41e28491085e1f4c3a68fbf02ea3a0c27085d0a34f00e401d8e710052469c8d451ab807200ec8d580d71ce146ae8d591a2a35b08dc7ef51ab807216bc2d186131cfa46ac3e787ad235245de04183d522ed46ae01c842f092646a62218e829cef39dc13b8e70a34f020c06b817507aa124c07e87470f421f2c1d791a58a5610ba8d1c0391d0d46862b78386a33f035c73f8e7d1d06020c0ba8493085e1f4c3e7873d0f5a1f8c04e83ab0822134a8cec42d000e0de28cdc27f02e63efa8ccc6990961465e2d885d0a32b16c42e65193846e414a8c8c66f0a99463e2d783c2a31b16e41e2518b8aca01141bb41f78ace07da8c4c7d3230f1d3407d51858ce6439285ec1c52179460e06e8619085d454e8a987f8a30316bc2e8517f8602301a8bec319185145ee29a85430ba145e633e8636a2ef124c1d751698aca01142c5806508260dda6f5cdeb225606ac8b451758aca162a8b9c341049145c6017835d0e6e01928b7c439096d45b6106802f0f3e1e5c39c872900ce0af4800516b8a7617428b4c341048d459e0c48330a2cb17d42e651638a6214ec2e6516181c609aa8afc6510d11) (ReplayFast.packedGroup 6 0x2c065808aff05fe3012580c31105f62c02913c2a5054604d47ef522582ca087a911c2a9035e0bda910c433076612c290fc5ab0b9548760ae832304b20bca90dc1e903da0a8a90cc56b0b31485e2b58596a42b16ac2e645eb8bde17aa909c4f320dd484618f8b02a41f10cc691520d82d20cc2315c1ed06a618ac2a6520b90b621742a648fb91f223ec2a6520984ba0a922b2c7070ac9481e0af818c8acb132428b4519838e14643f5809b0ea61592882c089043d1ade8639105219d18ce31986b6a1530b3c5c746b78e0613240e686b689d313a4854520585b60872901c70d0a3d480609b82a89bcb144c20b8de4a12b070438184cd0d6f425435b4fe18996025c7694d539fc2354a8ffc4cb17b547f63868bfca3f33b9c8fc8f58a3f73d3c77182771e393b5e76a867d1dad47e613b8f20a3ef13ec368507784b242226b4c1af0551354e0e3830920ed35166a98d69081235128fac7110a3d47ce3888516a3e3136c25b51ef86521b428f6c0eb037d47ae218848ea3d304dc15341f581d607d28f3c4f9215547962078b808eb305543ac9030a3c710245ed4333866612da8f0c2db0519477e51a805d0be62b6a0eec1dd06ad47565558cc9059e34228e6c2db0661472e247843908d947161688aa4974f29845e082b5174d33d6027846c99cf295407a8aec99bf337c67a840919cd46b60b482f6946b01747ef4a2d945a28d42048a24866705a40af83328ad3016c233838883eb0b7413440658ad207d403251a9801e005c03c51a58cbe04947de51a180a2013c15442b1856230741558c3283c307840df5179801e45e28cec2e104410ac615882c31825466e06f8120a31703a421b5183822e0a4239bc02f0e6d30a61ca805323411cde032873706b50c1e183831305f630a2183cc1f060e30d28bcc01700e945de017804301b2030e0618064a2db075c0c5516980a60e1a8accbff062e2f0273bce7706bd45065e2832115d5445e06a852ea21f2e1c570831916ed16a638485a8902309f44084fcb839a3f2a12fc1ed04bd43de2a89178822b104c08a481da25620725acc56b16b124b6075892c8ebb071c3ae456589821592873c03323953f1619e8fc4a1cb00c48cd50cf815643da863c157218d42be27c90ce8f8319cc3e0504b862a424a820c30d221d40a60e290ae9ff3071c8734819868a20627f3c0b31f413ebe2868fae9fb73f6c7f3896505fe22ca7f3c301063222527edc94f13060c3444c4e87865a391619a8e1f82ba0bda6f8c55306b537965ea841117b1321e0eb8c869ba3014c1c9900a9b531564342839d205135f62b5856d0e0135ee2b891ac9ae3156c8a04d659a3e285c2088d0c9a47057c25a4c9784fa3a1a633c05b07092db60d781a703192d662d585570a992b6e2b98386958b015c0df4a2983ae02bc0df492d836a06cc43cd0f104d121de0f4834f0af61a5a3e0c43d21c91d76260851a8eb721dc43c854c8e7b07140e781cb13ad13561e88493230613543f187ce8e6b140c2838d5a8bd717ac2a646ad89b20ecc3e086ab8a4a06940d484b70de21f42348c08f094a0f1233cc1db103644442efc50d18cd16a6261868d206242944138197125916960eb8fe88acb05542b2417f838e05fa2c5c1d1082244322b2c1c7030114be30a82548a5b142c2868d1f16861334692452784ee37ca28ac36100f1126625f8ac4815311240548dfc88ab188432c40f79ff203f2054c57f0152145422a8553008200d406b835d0f3e1e5c3a687290b1a126407b82c901f9145622a85530afe36bc004803101ae0d743cf874d093203dc16280fc8933111424acdaf02ea38421bcc55d0b620de222ac43d1c1910be2a185ca88531c3464b43f79c2205dc6fb43f3892646948bb43af8276473a1d3c40b17c50a1613f82848017143c288800a86f31b342e5428582ee1ab456d41f78c920cd20fac1f501871d9439a40418a1e144402040a9889a00246d4409f83ee2db2004c009238a46a41f28dcf015237c4061850d0a2216bc1e3801700fe003c8d483e50792385c6fe80c50f3e1cf41bc809f013a08940b685530a1a14442d783c7003e003c6c68df7029604841368281050a37cc70d86150cfa412a1bcc0c11b1a052c03940c381860dc60638e08818746a428883e50792385c28780c31c1237f41af87950f3e1e5c39387390e5208348b480651c02010c81d8dec869307741af4257803e04820fbcd65098235aa0b8c48700ed051e06e825682530fbc02540dba39a380206cc5670086082c0fa40c58aa60d7a061c5531bf902a60198dfc80130024053c4471b9d019e2d882208083159c2b2800b9bda40ec70040099c2e143c28891d5001237946ee8de90aa2002c6eb803320821e5c39480670082376481d91b31ba2362c105867d200101066f48de51bae154401990410f2a1e841ea8083035a06d40c6804107560fbc6ef404180ce154401990410f3620043ca8727069235c428785010a1a124c24b8de306a63f9c6e981e70c2a010433c867b0a5e16941d387f90fae029c22c845d00920dda053c50b0a1e14446a484c116b1019e28785110ace15946e8903b1bb1010630a82730c6d002e21d8de3092606f40d6850d1bbe01040338dd9239a362c068800a80cf143428883ef1a1901066ef81bd035a1434288838d073237646c580d11451002622580088017)) (q (ReplayFast.packedGroup 6 0x9222b5d2c70ad60aec1668c9e8ad732bc1598cd4848315ac690927d250216ac37f86f10dfa1bac37b80cd019e180c124906d0482497c2f885f3028a01b40a58069216e06fc76c91ed13fe3c1c31584b123ee15d49638f4d168f34a416692828aeb4b1c9738209168e34a478042418de21bf437586f723524b74409848f248e47a409b91f70aea477c859824108da10c40b54d218c024a825a3c5851a4e34842608b4693ff0d4404789ff23db195c1464f078a6a1954148828d064a47b276cc6cf0d960a426a2d2af1a8a4b846704d45859a0b4454d463b8e1a146a2b5c603250218ec32b856a8c770e7493e456b8c7615ac7e4463b88fe4a1c12485f124be4a0406780cd073216ac03580710d9e11c431d85c71a8a4a14921828c9a8b01c4972463ba50201c403580cd019e497c12485f308e20ca452282f907321aa413685d525ca4a148ff863b1e9a337c96f92791a8918ee1048f011df63c1c76c92df0c754b9e1048f02a3ff2f948ff52858dfe1bf437b828101be4a12972c6f725c70a9c40952878de21bac94352e185962b0a96fccdf059a2f9296ec011003201e296dcbcf179a10545e352d98026006c03c4adb80a62b6a96bd00307d54b5678782251d4d4b4e02892aaa5a30f4476752cf882a1cca5becb7d17054b0e75383cb1d49412674c82251ded18ee2aa8035209218ea5f2cbe5074f4b0c20a83a6a59b0b3456c52818c064a028f9c1df1fd11cce388873323e54ac69588e82a59715d40ff4ca5994a0ae45514ca7994e0ae455252c98e22417e82f85faa58f2ed45e882b7173d4b165da8bd1059e29528f2d01b17f12e8652b8bb7056a2e828f1cb771496030e1678b84805700ac0614be597ca478c5fb4b7da3ca2df2961cbd9081e2f52594cbc9179a103c5e74b27964e2ca2960caf9257f0c545c15281a502077c12480b101a14af65df8af7062a2e0295dc1db01a14ade5da8b79062a2bb2407c80f21154a0695b925f254249f42ea82490be64ab49405235a46a2ad2919d2331a0d203e407928aa2af021c8ab52b9961a30c2785cf0b044a3a8281ed03d231d47fe17c83292572291495d929523fe2fda95dd1d7219a2efa95cca3915ee2be457881cd081e475a95bc6f724be3d841538249016203440ed92b5890a204a73ace6b044a39d2959cead04163a62958cf5504163c0a5d4c0d70aaa2ea27acc5551eb14abe52b8bdd059e2eda609c2cd0576304a956d2ad1d0a082473952ad841a081c78252ab8aea3f7a954c575047e3f7a8bbc20b22ed4a9e3098638a54b39e4797820b1df14a8e5e4840917994a862b5929f8aae166a94ed185091d4a6e5e38bcf08162f2294ccd09059a3322928c2ff24a13e367c68d04a52f2e0480d8b76a52b2fdc80d8bc0a52733241658aaaa52339fc1038f00996f32dc73f528197a22ed45e78bc9179a1c3c0e99280a51f1024688525f847e092292bcf1504163bda65bcf4d04163c024ffc1ed13fd308601a88329653308459a4b2396462cb46158309196529165228b28984332dc1848c2e96472c8c18a82ff18412c8e58282fd164549460a990bc984f1c4492f480d8e2207344064b29a4ae4942586cc27161a0bf4594525f882a20327c6cf8d1a4d219e433925ea50733449418cd2932313044c8528d915e13044df5233881e33fa433c867059e48ca945c7130bf54a2632b92878da2111c14851f786521bc437591f6a50b0a8c09c5283881e332a940c40f101949fe16782b710c9423e0e98c258e2a423a593cc25164e0bf4585527d8dd61bdc93dc64b0d1149e638985f7244b203c8454c27862a0bfc6134c25862a0bfc6124f69a05648948064f61834e06dc06844598cba11627aecf6107ae0f347ae4f619ed20f2c7b04a45a4ae072c0e28a44998f331c1808319164d331e66382ff16d547b68f6826aa0ff072c0e28a469a5341fc694525fa4be220a096c1af036e024c09652778822332a93ac3a31d9d3f2e0aa8fcaa4e7208c8c25271823a064a75fc097098a3afa416c703105948ee283865d1f79438691d90e099f31c3c67c4d4d881a35324f2c1cb03822792937c5ab0b912cce25f8b32a4db074c28f526b90061aba4ffd1ed004d276e4ed89ff141e0b244ee49ff85820b0c4f049db807e27fc16789daa4d3405c5085267821e403a932c1a50a49498e1bf805e828f18540a352618322111c0c5524d932e49344c74867a4660adc4334cf98e0633e292fc981056a252a91ad235156547b637f86fd01ce47b292ecb35196e0c3467c525b8982336a8b7d16f097149660598400a4af074c0e381cd147949562b98382a4a72cec2608cf29f1f494c7c7803f059e218a929c92113020b2443552519546070459a524f859e0b0c53d4cdf99be493c672840b19b9493e207841519b1493620489889bcb133c2638d3893e737944f9840913e102fe006800f017d098e07582dd04c5492e1988286a4930e7c23e838aa45b04b49168026a48f096484481af054949162129114a48718ac22851ef8cae47ba920c97b12da10244b8523f89de447a27ac4f5223d48f6871923b9f4e418291cc1230551320e26484bf190520862608155104148de3eb878ea46b103c556520f89c6483a919c86b057a24ea918c8e911ce153217dc2fb16e948be2b5859aa45b040c0a7522b83a2104428f5229858200fa8fbc65723ed) (ReplayFast.packedGroup 6 0x2046208e650f320ea42cb92170ade13421d4c3510f3235fc28083a903c303040f047998a0626542d141e18bce078426843a99afe181c1d44365988202042d784d309be128c1a8850107860d9401083d91b9635bc2d18fc109c21722269c4df0a12140c23784711a1e13842d78c410b9231041a885af0102129423784431c8611c428189950b4635e4271847308ea14042f384d309a203040f0c46707f607822d1c56d0cd61532269c4a308de110c6bc80811c8611c423984750b5e0d4462085e707521ba482d84d1a4ba472a1d4c5e70a02140c6be87010cd611942a68fe7109d0d96284850308de34c2043c237146902061b2808707520fac1e48e19010236dc71d91f50f5e1cac21584391c7d02061b2808707520fac1e48e190aa20d5c3ca87cb08564bfc04085a287530d941e48e190aa2310428485050a0616bc1f383a906ae1e543cd87970e4e1f943e2914d083a17d426984d11c91134e70c855107920d5c3ca87cb08561e5c3e283e709a636043cc8d471cc5134e1e485090a0638642a883570f2e1f1420e85f50f361f942d78c410a0a13463d684d0875338641b2808707ce16bc1e48c410a0a140c6db8e410f4a38e43e78d9107521f0c3e487cb0fca10ac2698dd51c7d1e9628485050a0645343d387a50fca1f1c62847cf87ce39046bc83c90a0a140c6a38e3f08561f3c3f184d302ea4bda6a3c0530726141428085070a06118470591a30a7a0ecc1fd8d55086e03a4241801125e9314620e84d10bea1eb635485ca810f0d941e483e907ca021a3cccdc907523682043c0871c310ea628485030f31021e2828503089610ec04387cf085637147318e531bc247d40ba87af0fca134a043c5090a0a141c28187ad075236f41d5808700fe36c482980670806425c6a5846f1a8d0ea63f187ad0a0a140c8fa8e572206376a1b2c365075130de2d685af09612d362d7854c8f471f1c3d2436586ca110c70743659c323104283850306ca0db41c6847f087611c469b83db1b8a10ac3e687a3229a36ea1b2ce19169a10ac1b283db087637121b2c5031a020d942378d04969b00e462087cd0f4645345a68d87071a36525a6c7cd0f8a14242818dad07b61e66063841e87530ea46fd4081806602048fa43a987520f646d645a38872394a1d8c6030e010ea66208e190a12141c2818c3707621e6420f841d018217d42e692150b4616bc70a83a9012a3ff45a58c51169938562828503210a13a469c43a98aa214242828dbd07521e8497d47998aa21e62705c39322950ec670c85510a12140c2e785f52601021e2848505010e169c1d84e038b9a17442f387190d321c0433591909b3b09f487b4d8786da44fc6c3803b1b3931062af8c409b3b10ec6ce47ab8f8a1eaa6f7c053071e01e2620cdef1bf530de2838503188230dc23b8c429bab05d421f8dd49bdf386470a93031bde0f641eb8dc89bdf153c284850506ae1e5439387a1229a380c1d083ab00fe021c6f74dff8a0a141c28193069bdf14242a783570f2a1c9c8a685330a0a141c6ff8e0b1bde1184110821f212e100c6a34e039bfe153c70193051c17382c215905906ad4c1628285070a061184680930507664c1e68b847f1aa94c1628485070a06342c23f8d489a03141c2818d0108fe34da981ce190a9e36b401992f90872382a980c79908394bfe21c8dc4a3eb142428291f4a5fb1424282849f1cb20f2c1ad87950f420eac0418dcaa5f71e541ab4e158aae385297cc35d20b210aa3ccc79906ad4bde6e88dd48857184c2828507085535ee0288d7aa5eb077c03a52f38abe0e6489f52f188fe2f628a6c5090a0e4532977c5f50182093a8fac0830755440e0ba84d28c33186412a445fa3ea440c22f52698e22147280bd269202e34142088cfea5d70cfc3348700a31b02448c6459380ba4baa2c7c5930b1e1532976ca7b00c62802975c57b070d189e77082771e35188e31386230e014ba62af836c9f4f3e9c16c47998f8e1e62973c61d0c361c02972c1c3064202540c052218d3a4882970c69b05ed4b7e0e792c7862e3e92957c109023602e2950c1cf05fa3e9211ac0ab04694a1e2ab8596a50b1994331854ca5030dbc83e527d8e3a40fc331863d0d11497e1b7845ea4bb06dc20252438e22074420d851ea37b17140598fe70b4a014c8de85e70fa216ec7cd900b241f075c8b686cf0319482601083c4a3ff075c06851bd9fce02cc0eb91bc987b30ac1668c3ca3ef15dc38051f19afa165a86ac10d02020d0405c81bf02b643528f6c1e9048547a68018242a1d343a4154405780ae0e128efc1cf1f4945fe2a285370b9532068bf8c6b062e32028bfc30f063a335a892c5db101d441e088818e91cf239c4748026a1eb14c429d85caa0d3104c8924c05980a45fc608475983860c8404a8758a0a316b42e54d6b8c921a223dfc5930b1e1a5a0ccc2fd04261c4c2ee87bf046606640ce90688f7f1dc43b7877f0f0e0b640cb908a81ff423487a87bf0ee903e6828876c815302a470b400381fe000c07c4d5f833a0fd2546c2cb05662a32663ccc724b92d9e6af8d6b098e2d9a869c1db021e05640c54cf98e1a33e24f2c1c913c941b634c91f09e0f19b49044d298d3a483a274c69909d1349e33991e8946b15ec51a4b99864e2e6267ac341220d32be64590d2993f014c67a49ff8cae0a422bac5f30bce)))) (q (q (q (ReplayFast.packedGroup 6 0x428285070a0635544db89b5033e148c6ae86430d32194c2f58b1d0776153439a85030a0e076400085231aba14146aa819f0c9b1a640d8843d0969148e0cf81d90a06141c4da89b70a0a3554000864d1ab21a742919221076615742f58a050dc5148e0ec85070a0619346ac86a91a6e106451880b30a46076428185070c9a1aa42828d5500021b5e1dd855d0b911a7628285030a0e35542f7869d076634dc20c8d1914620df40f0469d8a0a140c2838d550dae0002326c6a9033e07642818507136a26dc2828d55000215743268b5d1a52057c37187a30d3a14ec000855d0ba11e8e2f385030a0e06a439ac40506fa3462371c42b0a9a0eec25b469da15e32ba326c19f03b2140c283864d0d3a1b7689e85070a0614146aa80011c6e133c69b83b30daf10f41b2469d8a06141c00081d90a0a355435485e702da1b8c2ae819f136a26dc84b9099077645ac2a6419f83b2140c28385051aaa13842718d5d16ba067c326c321188d067e00081d90a06141c2828d5509c2138c3268b5d09be34dc6ae84bb0c5e1b740cf86d70d66209c3ab9121146202cc34e46e38a0e140c5ae8d5d0a0a355428086450c364b9c6468fcf063e0cbc6bb464d83b2141c28185051aaa137c69b84e11aba000425d862f0dba1b5c6ac84190d5e28c441280b31012148c5f486e30e6a19348a146e38dc61b5c2c285f683b307643ccc445000107662378dff20de1ab43cc81d91a011e66283847f1429076629281a503b21e6404b800103361b5c283847f087a3ee488a8d1d126633023ccc50708fe2d02395c5050a0e33ac1678acc8d5720a43c88fa48d3b179c3e8855d0d960f9c8c041bb837606dc28087010d3a0d3c1c0837b0002140c4ca855d08551a7623684a907fd18c64fa841917ed148e3e885230bce49ba2d1c5ef070210122cbc3510aba2d32291c55d00011366390914282c7058c013449f83620fec25c4479a4121532211c5af07890dd60db846c86cb12c425986f1140902060b490c280030d9400085090a0e140c2118375010235246a8843109c24662040c3650a0e140c04084790b2d020623a8473188200041b2847106ea108c28191eb01021f441ff81b1069e12cc24f84e1139902061ba836523d6108c00080811882140428186eb0de21bfc2f384b123e2110c26f84e10a46350a1bac36506e9108e1b285050a06108c2388d1f06ca108c23885090a06343c620800106ca108c238850309b20ffc1a78995093d1366620800108461aa437885e7086212c426f926e88470d9400080811882386428485050a0e140c4db8d551a9226d42cb84851ab618c426c86f10bd610cc21184b90362100226cc5070a060d942cb89b50a1235242828d55136e00040408c411c321f441ff81b1071a0df421184d9086612dc2d6854c8b2f141c2818d1906cb11fc1b244d18e361342291ce590796390a26cc0811c320e441c984231c864bf46d1436588de136426b836489b311bc28285071a2e000426c8c0f0d55136623785090a0e342a268c4db24ca41b224fc3ff0fa211841c081b1097210ae34e86a10a990f8e2f387d0800310ac237849f0102372c284850307c60004040849f1cd20f6c69885051a720eec4d08d8308560d4462085011c05127e21583e30a06127c2388d04893f10ac1f18c41093e0f5c1ed83510a0236dc6b784d0893f10ac1f1800106a231042808d81093e13461cb836d001e004c2d7918f1c060f1224fc0011c820f646e4442b8a06141c2158d190a06141c2158479890e12145678d5b0a0e140c1678cec8857141c23f8ccd0902120c68d82cf155d0f8e1d483b30a0e0f8c28485031a9211fc284850707c60ea41d98d0a87c711c41d4846f0a060ecc2848d0e875337fc23783759bfe11c425241e181661012000c5050a0e140c0f0800106ea13ac6aa43758a12141c28184d907663522000c1e101023864283850307520f8c24f800106ea165426b84871ab62fa41688ace86eb0ea470c808107c6127c7eb8001884614242838e4b1cca11e41cc8e430aaa4be4215800106e911e673284231c9614242838da3008a10ac1bad15506e9108e1c683930722368c7218e65005e155497c43e383c237fa1d4c1e10a0e140c1d484d71a310ea60f083658a0a141c68b41e18102310428285010a0616bc0f0836508460f8c1df83c5001e022c238836d1c8635e423c84050752148c68f44798a0a140428186eb0de2179c8f884791a3d0f8e1b280810a12141c28183c907c6390c6db84d107220e7471c8d91018e011420f87a306e913460f085050a0611bc68f442386ca07842d78081188206c404783c5078e0f8c721842309a2179c202838109a711cc2ce44d1894a11e490b85970ade1012252c5050a06347a211cdb70a0a140c23b839d1b221ec421143f98dee0fe423643658872111c1b24423818e28ca1d4c46707f606fa1b2ce1903c20f9c282850306ca37141ec846f1a710d962aa842b0e561e6c1b283d900660d7a1b2c5550f32369a0f0c46f06ca386462085af09a6137c25283510a121404281844708ea11cc271847109c20ea421587cd0f8a13442fa87a50f4e35cc3d689a10846168c0f047ad87b2369a3d3c4d31c320ea42aa87988f4b38641d484470102134c2aa8de70f3300d497c44d1988217221d4c47109c611cc23a8365094a128c24f85af06a2) (ReplayFast.packedGroup 6 0x71c383896d099e032c482835106a625c4920851d0fd21fac3dd8803219e25dc040830d12a135e61a783511aad22d692c8970819735e48bf824501951ede1f087b7116935e60658d831af225dc35784e51b0135e66bc889b1afe25ec26081c71ab625c406589211b02360e122897e9b0314dc2a2916492431714490897e9aff41ac0654d79819609148bf80cb048a14dc2a2834d06a2173427e83ea9abb138c6aa4a3386a20d4c4a980811325270e1a78353024a049c4a38969a30a26da490c5db0fbf1c44207905e8f6f273c26089c28eab3d5c1398f1e8d5f0d441a991988973176c8eb43e187c2131c26689bc87c322b425f88a88197356c4b884b9019625444b6835306a202044bb83a3108a10344b48ece81971abc4bd88451ab625c425c896d081a032c268898481970f84357897b108a356c4b884b912da10340658fb11136025c2678ed287c31abc4bd8845097225b4276898507c2070c277889a87c312ec6ad8971081a02941f0889b012e1d5449043e18976356c4b8840d09ba25dc1d190c70fbe1edc1f04921812e28ca3d9c34f06a6197c32e893b230a25ca357c7b312ee2484357870709c22612357c8451ab625c425c896d081a248425d81d11aba1abc28e4d5d908a12e44b4896c8f67248425d884503a2356c4b884b912da103405283a30f660f861f08969813223923d9c7b30f6e1eec3f791bf07e924866ad8971097221144b6840d06a244044bb8d551fc2226a25cc0cb118625ec4b488451ab625c420884b88d5f1fbc3a090a2897307441a683530b8a23944c287071aba1fac40184b9113635544bb84bf0d1a40c4357831d0c5e24846bbc11d08a112e626684b89abb3fe48868d5c92d3356c4b888450196230c4bd8411097617144728985097213e444d44b983a21c1c28e87eb0ea60d441a9832125ca1d64625815112ee1a2c25c48c389d60d341a883ea89a325b44228351210a134444d8977012e49d226ec4dd1aa90c3618690608197211406588c3090e25a2065c97f1ab625c420980a5019635ce4bd8d7188fe25a2065c1d101961d043f792429ab717cc6ad4d6f92a21a346b5c08112ed35764bb8d551135356e1a78351017a101a461c84510d6018c4614d59869e0d442f384069aaf179c1ff4d5582be322a6a8d0a3219642326a5c5d722fd352612c863e9a8f47841484d3783aa481a694c2d1059a2aa268ec19302d5346e2ae85cc9a330044007818302d5345e36286bd0e0134061f387d099db0c348704ceb854e33962bb8673229105060a0818c999b103c5e44cc7860241825cec7171ad5189e3138f3c855f0b041578b9c8b5716ac2d6870099830b245c74cb1977a2eb48638bb899233d74646cf6d1ebe0f7475e4c518a66456a623c63d0c8e1532620c2c11785303e2068ce496bb10345f14b4d816602b41e14b419d5a05d477340f781ee0d7a56ec0b307c52b5e1d1809b07c12b3e0e384c10a392b3615d8c56959307449014003a09e000a563c67324011a8e35182f68b7302442dc821e8e971d2c0014ac3a48a1172560c669216d2abe17f90929467054c1868180946349cc3d449eb949a01c44f54a1587d235c2502c50f21f1277e878826a939b104c40749b5813642f24d0c61301ae44ea499c23d1fbd11ae235838a90e30b74135486f90de2b5c55f840b158d21be5608ac885e706bc179484f814a41a2414c4bd07462092413c66d054d209628e910b09391f9617f909302a641923f1d0f51f911f3e38290608f9b154c8b847c984263c223e3c7112486106c7f847c392da25ac01347af90e221bc01347ad8f5a48a456147ad858618661678a7c81bb037430c47a78f4e415c7a147a7879e0f6479947a587b20f4c72745238a8e148a3d1cfbf07d51e662a98f588e6b0b348e2472b95ba0b2c67d46dd874616a236bc2cb15bd1ab629d85330b311aae2a085390b3117262a285370b911a760f591ec8c7f19a4152425b84b60a8230fd1090315168e0e581cf13bd14261ab904721ed1406304859a89b3439c82392a6894b044403c449f8aae18242e543fd882a49a21fcc55f22850ea651a80bd0b250dd626681c7193507661a085f10e0100060ec80010a12141c237847f1a150d962b78382863f136c7dc416382ce058a0ecc5030002142468785030002142428384711a9106ee36685d0833f1aac35840018002067c341831f075206ec37586e70dd2140c21e844503b2445425a8d2306a20eec0d781b10aba1b0c1b284750b4615340f481ed139225e4154927e86cb140c18f8cc70a0e2d7436e8d5c863f0ea4356819f0e361c8400084d70dae303a0ddc19f0002188418f81bb0e3e11bc37485050a0e355c283850519d61cac15b90c1196106ee281831f0a0a067c37486eb0002187c2838d5503760dec252431f8002187c0cf86eb0dce07641d98799222a348c29a80010c86136400086430c8a141c28183651aba34dc5ae8c8d099e0c7c1978e3686cb000431f86430c8a140c23a844906ca0cbc6638e3507ae38da1b2cabf190a0b246a041d987fe127c3e841bb86ea10120cfc79903b206ec28285031a3e11c40cf41bb833e06ec21883648377067c0ec83f903620ff464881ba87f30ecc1dd819f0002168c1fc861d0d321404291c5390ba114062cb800087f3067c2808431096a06bc0d983f90e021194202419f83b2)) (q (ReplayFast.packedGroup 6 0x146c3f5880311ce2604818437581560dd4243889e86eb25cc055811707c2121c203842706ea264a213c34d06a6114429b854509be1742203c4cd038e18bc64d868f0d1a28ca1f0c0ab033b121c4cb40ab8d6e06741f080ab0f6622b21f0c3e10156101c8bf424d90aa26c4051824c880f11fc203884908fe48fc44f440788fe21b40608d79003a005403a898f06a2227c27784dd023a175c4c989890746130c778813d1d1902ae0ce80ab139e0f8646188e5135102ae0ce88e507c221fc4e589a3080e21444b8891509a226b405585e1084d101e20384271136271c6bc89ad0bc225c448a44278e0607044e188b5069e0d441a98427137a137c64584b102a206bc377868b08da48ec4db44278e0607044e188b5069e0d4c282868d02aa068c8d287f9128e19744b44407814a028c42243e18a6e15141a683510ba213ac1f5419d87c206742668707038e146c3fa8791205203fa1bac4cd0e0e071c7f9419d87c21c1c1ba8025003a008c1a6801506a6101c42b811d08a212ec27c84e30f5e21ec346842710ea10241d185170fd21eec3ed90cf20ea21840ce90a711021b8412288368dc31c1c28b87eb0f6a3eb442e44279106140c2a485370a8a14fc1a783511ab6218419d886d08e213443ad88370cba074428d87c30fd1101e1f08375069a0d4c4c288b1023a114425d84f909c6269c4e08407137211c44ce4407839a1c1c28d87e90f761a3409384070dbe1b84330894b084e26c420488290746357a213c1cd0a06356c268891910aa028c398815712c60c8c12c828a880f1c1c28d87ed0faa1a343f48503069e0d4422e8427080e26c46ad891906761f0e4908762880f09b420483a3069a0d447c08eef18423dca1bac37507c3275444282d111ad0dd631787c3088a0f8420380cb0fba222c1a88353063213341ba82cf0d161a34258887a8fbb0d441a988b1063213341ba868b0d1a12c44e044078f8611141f0862f0a260d441a9840709621edc07f90350fd6200c44788b113820c643ee488f911e0b3c42b488f86321f74167887a880f144c2038c8b0f6e18bc345837512e6222a203c6f10d161bbc3838503069e0d441a98151035e06c42368407112e133442b88b1111e229445181cd0676049c32e88f2912f1a2c317837501fe0c6442b82cf11610f8631788a90e0e144c281834f06a20d4c26683e110ae22c40408c8b0962073444b8151035e06c4377868b0de20ce4203846d11462294093865d11e6223c4b8c2cf019523ce2f0915291531c1c1a8835311520c844b88857010225fa454c35106a60dd4345868d09622704454909510f51f0e31785370a8a1f0c6aa88f3097e27044c2887a91e723cc4bd903501fd25ee6aa87070fd6200c4bd80ff062e0b3c3ee89c092f7355443d868d13021aca479cd550e0e152429b85450a7e482c4bd88f2930b0b3c07f4981862e03fa1bac3751936073442b497f915225ee0e6868d0a3625de93587ea92e70c6407f497186420c2c44b496d819621824a8c5db139924ee1a78351081e49644c749218baa0ffa482c0b3080d23962a283c90a6e174245ac3370676032c48a489b8bb61774422c9ad1ab62452415c711081e176c3fc87f1159d1f9e27b87ae89df13bc44f47dd8d1a1c2435947c389f217423dec1b50e011dde2aa86150eee0372399c66905451b4e0ae82ee810b02148e846b78a6e15142e846af8e0e2082179c25905460a8437782f2849b356c48c412b897a1ada07fcd7112f609340958985004a0074011801509a225c407f87c30da61abc44d81c712411abe3578023069a13f43d146d38256261400e8015004a008c12684d101fe1f0c357834d09761e8a357c4e50d5d13461a7835124b103fe095898501fe25dc186c4e10d5d03fe6b883c9248225c44bd812b130a032c48284bd0746433c35b87bd0f7625443ee87e9061a226c822821101fd0c363f386d3159d0936065824d0256261400e8015004a008c18685c50f850c3618684d112f6211441581d1019624141a8835311ca02648758d510e7e084c3dd8951219e35aa268c4d1025613b44c244d18792211409589850d5e25dc6bc873312e225ec20684d090d70744064482b883610444bf830d9af225c2095c30d0256226c3d9c34d06a2172627c83ea861b17244bf87b3061a35e4920430d8f6625ec4b685c912fe04ac44d830d1aaa25dc399c3511af244044b8430d92da1ccc3d9897b09921c1c28b87b312f613242e4897f0e0e04ac44d830d019624143f487eb0f76200c86786b512e20be46ac81b103524982399c12b1136138c4bb45c98f6625ec2e484bb105621ac06589050bba1cca2e4c5f50d520d341a883eb0b9121ae1a78351081e22d2415c0cb120a177442281d108364b223d9c12b11361aa46a5812b113613bc095889b0d523ec42e4412b825635ca186c35106a61a3c6b7412b861a04ac4c087030f66032c482833b06a20d4c28181c7099a146c3f487f10ff2449c6b7430d819624141a783510baa17841ff8970825720ac240897b0e0e0c344bb847312e6032c482833b1042049c095886b127619a481c90b69057032c482834f06a2028c05588b510890c362398973090225ec2668707061a032c482833b069e0d441a9808109be25442588c8b02a61bc40d8840712e202ac244882b10d50c366b886a90b920d3c1a88d5712f6) (ReplayFast.packedGroup 6 0x93a14bc1ed03d60bbc17881b10de21a72064c1e903d617a439082430352426a050c4790f6e07a40f587c30d6e1efc2f48243014206c40db87c70a8e00841e187dd052e032447180991d9e0e8c4ba906d0a4503262a38021078607b40f581cf06a622dc04c90fd0192235439f874120da4b843dd878d119a22fc1d192a10daa0fd21a9c1ed03d20b3415982cb054225242458864852f07b40f481eb109a23b44b781cf01320d4c19b90fd0e7e1d044d9877d0f1a41b497089ab12ae14140ab869325420bf43af82d70e1e0a5c4d7873312811f763ee847f13191f7620687c788fe211a35bc5470a721ada3e1c47f130d1efe29c85470b991ede05e85f30d3911e612488d90fba242c3db883f013211e475347b78fba1f0c3db8913223e1b3c29147b788f21f7448587c7120600842a390d10996132425e888d123624448de83c309d111e600a87dd12162364481854b0a72151c2a085230f7e244c38a8417081220fc4868add237a11e444684d101361eda3eec7dd049120462ed840f25151f762e2891b1022244426889010d1e1f0c196884509ce057c48187090f8e1f747d2878910061e2c3ea90ab023a217c483836110aa18bc358485588a211c42428425121e43cc48b4811908a246c29c8547102212fc48985d70b95204648d89030f8e2042428c4c721b12116446891b0f860cc4268891112061f1c2638811a1b21f7648181cb03a61f7442f47c3908a22343e388d91022211444687c711b21f0c485809b1d3d1f0e3df89130f86246c424c5c504911f0e3e389030eda1e244018715108a22340f681eb099a10a43e1868b05e121163e385390a8e07a412388451092246c24f85cb0a46180c2eb88b912264a9406688511f52340448884bf1e5921464228849048e148c010890709f20d8488c815f0f4521261239085122609242e291bd1216102448648458f8e3caa41bc1d3101d1f1e46c890305fa0c5c187890112361f1c47f48298e0a1ac2408c83f012a3a7a3f6c1ed0fcf045c14647dd8906244a268c16909a11f1e0f681eb064a40aa3e1c901111a1f1c3e1891a8f8f240444682ff09e2406c48947c3838a0bfc34790da8f7f11fc48347b79216244c4468901099649423dac5ed0485043600a81db021a444c06847b3802a1efc7e047af89f61dde19492708ebb0054869475b88c24242341c0350aaa204232cc2370491152633f86830e0115166958b45098e347a29fd09119ca42da29bc327031d146601c807689df26444ca44dd9d7a3db40ba8eea89a307b40f586a505ed10a626686b4884f04dc33991ca87c315541ae419d83a2106c87640ff8c121a2200ac0ff002a0674244886c86a70264064435187de3d1a1a7c71724f50d3630492ac865f09cc3bb430d8de21b42126c32303ae401207fc0ff0596231c0cec485002905f633482a682571c1c28d40cb8dde1b42055c155098a0c544da4025832e3e9a011c4090255005607f8015004602ac4e5402380460054065824d13622154012841b1af22742065c0150046215405280cb1396104401240cb802a02ae23f899c804b0cdc00a8025110602ac18689c1069e0d4c38a88671f1e461427789b91f9622c2011c0150196008c4e540cba0d602aa011c0150a9214dc2a2853f11f6032c00a80251106073407f871524da008c80c40cb802a02ac1a7835124b226c4207840913a217144d34025802a109a011c01501560c3c18a803f09de22c200ec40f097100560be8483033a0cbc0be80ab004a0074011801507c210a442484d111ce032c48487c70b8a266a065cac90fea1e4438680cb25421db44a98315056e1a6c44f834d243a24fa268c84915921fbc3a081d1061a264c1a8898911d2026487589091ab649d44c74429890e05f21f0c4871092104420d898f1af2266a197c0ab02fa120c1a78351090e0cbc92c924d0b8a265c49d899a865f05f42438483132e05f40558487065e249416180fe869b0b0c492432f861a0d341a9865709de045c07f8451097613dc24389891326227c012801d0046005447383150a3105f6055830d004a00740118015069e0d4426e8659130a218c43d885707c221fc26086e10fd61ed40be8241065e10a43d784d1120a21d2268c5490a6e151429f8ad7241510a6055834d06a213dc1f5432f804a00740118015069e0d4426892590f5e21d42e2840f110105f6186887b10ae1b843f58753038e13040aa8657004a0074011834d002a0d4c41b832f02fa10a407984170fce1142197c5490a6e151429f832e885320dc186887b10ae1b843f78741038e152429b85450a7e10a490590eb062a25b21f0c98507c11c0e38d906e8dc31c343ae46b7848a173232cc0ab1f1e13be27d834d06a6195c6bb44dd84da3e3a268c417081220dc268887487c311fc436432f812a482a055c0ab065e24d44ea83e1059222121f0c3e1065f02ac1978f8e88db0b14168803e865f02ac19780ff06260c5c46e432f865e03fa1bac15d24c10cbe05585490a6e1964241802506a20d4c1ba80811aba09a41978f951256408444843758a9214dc0558659069a0d4c1ba84bb0f6e04442284375a036272c161892a815702ac2418374880f1c1c96f8fd524550dd6055837507c3121c4cf437587c2101c1ba4427890e2672203c40703a603fa203cd5d01561c1c012801d004600542438993097e))) (q (q (ReplayFast.packedGroup 6 0x25404d884b0b8a092a0a0c0a1045a091c1d184bb0282447c0f14141893a0e8c1a6869d02fe028424584f3042605040f144f3912a13344ae448b913213344bc41418d3a12741d186b50a460d34245817f01421c240a087870ede1df4846907912ae438c450449d891605fc05081eb0f92148c050834d074612ec11685390a8e172c2eb895d0b4e057c88c82468747148c1a6849d129e0e8c245869d1e5a13cc273895d12b6074c86c449d891605fc050842983d61f22012c68f0e12331c01290da87470e8c2458f2c87470e8c26f8522874705fc34e848b069a0e8c0508899114e2254346821320e6055c0cc87830f021df445787850ee61e1c24e908d0c2e0e8456e88a087470d34245869d02fe02841d1897512b61c2491e43a3869a122c34e817f01421a340aa83a3129e084c87187830f021df43ab87850ee6207c972849d0f9e210c1d0897d15ba42344b743a389160e8c34e434d89161a740f681eb09a20bbc1a6815d0d6610a44a1847911251ad635a84cd0d6d10a6359869d03da07ac17781a505e21b9c345815d09a2122c21490db038a0acc44344298e1212ec29281410f12200c21486b5914e12fc45544298d6a10a435bc4c713751ace1a68939091602840f488c103e23be2245c69d02fe07b40f583170642122c36988988d3b05fc0f681eb13061a7417e831512ca1b4c459469d82fe02840f588d50d3a07c44a6834d0f92259234ec1e91df1185e38491df205220e2272c43b09610dee050822d048d08d60f087a282ff08d40bf80a1045a222412380a1045a48fc124423582fe1394050822d0a9614e42a3854111c623f445b888911c223d438483010eda1e1c3b78583048e185c11a88ed1fce1a741bd92308d3b169400d854107260e2230bc1eb1e1207b40f480a103e2237c47a85030462449c32d82a28bf7196c91c45a792ca12fc4ad458b83aa441a0a0c1ed03d23e943b681cb119e050443e417f89ca05b47ed88fd0b4e07b447188e111ea1c24814868f02a613343c787870f121d5c3be880302fe162c82045a791fa13940b68fdb014208b40f688e311c21c24814868f0f1e1e1c3c487570efa200c8208583048e447c25d90330b171acc07982770c5e0a3c46d4583814208b412444e591fa07b40f582ef02ba2224272831911c516060f888b689cb07b40f582ef02ba13442724515838a436a272c8e311e2222423cc4c70747071486c434d83da07a40f582f105de1bbc6b442d9842623e214bc1eb1e11050615990251289028623c8141069a028414b8515082220ea14bc7b7048a232c20788d081430d340a08479014220ec12280b10d3a22dc46088d10baa1bc40e98297117e0bf4407429789a20a5c16c88cd05f2221c26090d086a725d41d1896a814302840a088c08143028423c8141069a4bbc1698515014a13941a981d118491396169871503d207ac2f48243116e06c40d482fd21a21d0c86b84bb012a232444385c5032203260c6811d065902860a0847901420be414b88be814311e40a0834d09ca14540f681e903d643443b6878f0fe202842f488bf048613440d888cd25c2162c46a40a1814207b429c854712be13440648b990b9514563db88ca89cb07443db81ed09ca43444a8895709a226ac26084bf11422e644d944e58f6e0be414b895711c204541fac1eb044a3c3a1a6c1410142233a0a0c141069a094e3048252869b11e40a08245069a211c242824510860b34429434d88f21edc0a081e907ea02844ca84e5069913be970832a89cb050423c82450036004c243807287eb10444c6896f0596121c43942539e9a07a41fa414182821efa0f1c5390a8e172a0a0c24f0a72151c2e5814109a211e4058869d01421edc12081e30ebe0cac129896f12fa25e42078f2a84a711e4058869d0dee07b40f482bf05660a8c48e41e389ca075c0af8faf087e06320a0c47901621a7437886fd0baa02843db83410a7200842a384ef03ae034416c81e3129e25bc4be88e312ea25e4388840f0bf620142e5877d048213f448f87a30606094c0a086b71271078e23c80b10d3a1bc427782d903ae034401085470f6e07b400d85390a82004c0f184bb0f46172c12083610b3601e408881930d9a122428a91f91245145605084790f6e07a45a383f584123c020a0c01b0026050428a42d983da07ac70f41e388f202c434e85d509de1e341fa8713066e0f243db81e30f86140c0e987bb0eda49e441a89ab12ae1e3c3c385810b06055c34987850efa1d8c85f8fd305b2185c8ab85a70e5d1f0e2a385390b96028423c80b10d3a090415f892887eb028423c87b705f20a5c1fa87bb11ea0bf44ae47bb83a61f7a3c6c4790f1a0be414b83528f1b02844e281d3137e11e43db802121b2274c4cc84fd06c21e8a277c47901621a742ea80a10ebe1e3427787bb0f86406c4e247c3838a11e4058869d0baa028493c85852036265424289c88f77028423c87b7114222ac457840f21a113be01084790f6e028425d87a306c213bc44e478d814211e43db896f12fa22644ba8979081e13040e392c881934a344e240a188f2028406480b10d3a1bac84e475f85f20a5c39f88e311320c244a7473f8e7e222417f88e08e7f0bf418a88948d6f07b40f481eb035e06c4874448b91c6260c185894e87eb23b417e895686a723dc4be82fd12bd032623c80a10192) (ReplayFast.packedGroup 6 0x34da064c0c90036152c29c85470a820ae415d920b091223e207cc3b30339032600d80c911be238c05182cf11f103262a585390a8e150446f807d2415028e0f681e90e6501f60f681e92049006e1bd80c903d2006c15980f9255a01c44b3401b819207b40f4902506f6006c0f580a31dee01f4038893c8147008c17c80a1042624dc09f832309a2224c4a184791271006e06480a1045a028c12586090026006c0f481712559028e06484890192050403881ed03d24094011854b0a7215042ce81530b06028c301832b066a3f1423a8674863f13941f54141819214e40f48541255a18242cd848d0b31032607c80c8827f008c49b8325129901f6103807c81f3028411691308193004c00d81e9255a01e405080c904264ad4050822d03da07a42a081eb0e660a8491381af0dde0bdc4b082d110d103260f481eb1dee082478a40a38036004c051813f01f201e40a0836109f2075c011802107263f9c3d1815f09a2032216cc03306b10b566f582091c25054e0f48ded0412385a07cc2d5027e03e40f6903700e2075c05080cd02a607c449e4153814207a40f58ef71bda084c0a981452105054e0a9894e85ab04fc03881ed03d240942b5429783661ef209fc1e9027e4ab212dc0b31a01094e2bb846a846703ac438423183a6168a117c13304b508a61f283f88003000472f40b9802a08b405080b8844f137c65741a3838220b20bfc0bb24c505060518522827f028c2a3849e81f303e485688f481f3028c01182f901f2238c0e9876d0f1e1fc447e88e10256134425f88f081f3238c16980a300460be480d84bb03ae008c47e832d097e23c408e92068147008c17c80a101460dec27a91bd01f2084c47188f511da074c3b687150f1e1fc428f8409069903e61bd84f503da2e6401182f9129e25740e98c2503da2e648de84f50b8a08ba051c0a1045a091c011832905f2028427a91bd0146050409f88e301f223b209fc02309ea46f419480a3027e050615f8978827f46f401182f9014204fc4b7908d044e1dc209fc02305f2421a051c02305f20284494891f01f2249a011c0a1027e068c21481410b06028c01191bd107a421447a817f11d6105c09f8f2a80470504051854702fe00841e184e90346028447588ed11e2008c84288f483470dec2c181a30b8a05020d1c7bf03da07ac0a0902b12aa04fc05180210a8e13d48de895d078608bc4a784e912b612f4868413f827e05fc0518141034642141bd81ed03d640ac01085470b0646f41e184e9045208be4ae895708122552114c54700420f0c05081eb04260bf4786835312dd05fe0a080a1045a212209fc13f0a9614e42a38541246104fe1bd80a3028205fc47584fd22321ec40f681e900e222dc42d813f158e0ae446f413f90b60dec051814102fe23ac27e91190f62018409f88ee82ff028c0a081a3210a23d41bd8415081223dc8de88ec827f049c05181410346421447a81cd03da07ac81588e100020dec050833b03d213f488c8f9d0326057c07988f1027e1a4c3a785c511ee177438887f70cb619840bf41a381460dec0a0822909fa44643d881ed03d640ac11788e10346057c478869309e223d438885031f3a02842ee833b0a9614e42a381e90a82168432d82a911be198432f88ef11f611ec0a080a309fa064c051801b00261292114c1a30bea1efa0d1c1a3045e22da0d1c1a303da07ac0a0902b04520d34117c1eb25a908a605081eb11ee257c10983f51d69068e29c85470792094c2e6419d81661f420bfc2a911bd054e0f681e905661ccc49b41258e220672051c1ed03d6050481580a3112a028409287c9111104960f681eb028240ac051873f1131028e1178141014642c42c140a3814607b40f581412056028441e817f1081028e118822f03da07ac0a0902b05aa054c05185c512aa13b475f40a382a60a5c118822f0452055428280a10386028c0f681eb028240ac19d81250e62068c11987870eea1e0c46f91df1fa61b5414a8816824b07b40f4812511be2b1c1d141538462054c24582d8824b049418f42d9828207b40f5902b03d224dc470809505b1122e14b822902a60b54118814103da07a446f85c511d6025c16cceb7052a3ac20a9c2970462070c11781ed03d6050481580a103d22b1c0a982d90466141c7138959042623ba16cc2d904520e8e4778127063f120c42d422983860284051809504510b660a081ed03d640ac4ac8127090621a20a9c1410e3607b40f5902b02a2054c4ad869909b60c7c21e86d084670284051833b03da07a439881a30f0e1dd48ef86d50e1e08cc39982d912c10b567e380a0852f03040f681eb028240ac4a780a111c605fe109817e846308c417f830911c508c60f681eb028240ac39f894e845f0e8c11781ed03d60504815873f11c508be1d188f51112071c0f681eb028240ac4708153052e07b40f581412056238478c82d5014207a477c822f0462122c46f88e30a06028419d81ed03d21c543b6878f0f0e068c2fd87628917160405043a3852e0e8c050821303da07ac0a0902b112a02841168e9f013621244aa43a383da07ac0a0902b0142084c44a8315129d0d362e288ea852f0d340f681eb028240ac14b88e2869b07b40f5814120560d344a782978e7e0a5a1a6c34d06120a5a1a6c1ed03d6050481588990e7e3c220bfc141014208b40f583091d66)) (q (ReplayFast.packedGroup 6 0x1434288839d02961eda001c4bb031e11448dd8dfd0006373c2938dcf1c3646ec1ce80e50792143c28685551f861e6c40080fb01a610dc29e860f0a6a18dc33b859c81f703941e480fb1f861e7c3a6803501fa05d46d940fb9f861e547f680d508a9000e6fe81b90976063c22891bb0fee03941e4850f035a14340a783f7000637a46c58dd30aaa1854139835f10661e543cf879b1fda1ce440086390d5203ec29780d30f9e10da07dc2bd05764572001d1bb0a4e46ec07283c90a16143c28680fb01a6035421b8d8f1c66183c09e85551f86000c3cd816d1002453c52440fb81ca0f241a380fb1fda11546d2804503cd03ee07283c90e8e1e5407d8fc3027a36921a3c0e50792363c719813d0de5079e7f6834701ca0f24286851103ce1c9403f8fbf07a2115630a8455222d0f466d28e5b027a471c1e844558aaa3f0c379879b057a44d20c7c18f08aa375c0188db888ab00cc8d543f787ee00d40178d8a87ef375c0168d92831f37f40c78685087a03941e4850b0a1e38346e780d707ee123c09d87f287ef03941e4839d06b236343cf813d230d063e0c786850ab209b46e782711be61b3422a418f831e373c13c8df6831f12ec0d681b5031e10f42968dcf0ee20fdc58a452d8d0a10f4285850f0cae14b43b8848e8a5b12ec0d681b5031e121c29647f78ebe38023f9d1c70f251f8e285850d0a5a04445588ab3097e2ae23efc7df058a0afc54c47df94aa0b045da47dda35e391a090c037024110be29a842e8f9f150c24f47c98b8a03923e3c5710b351f0e8e483c68f7b15c43ddc6091f911ede8d487a28f5b05d4521478d897e2bd23c1c03500051dc60728361079212ec6e78dfd1c1a0fdc06b8749806a1d2407e452d8a1614342a2852d098212fc5a4476f8a1a143c3b791af1c191d7e287851107220d923a0c6130c2a1d0470647598a1e143471691af1ca91d1625d8e1b1bfa36bc00480f30fe611443a0d1bb1be51bf600f84368de73f0c01a91c6892b18243f143bf9c5a38bc1f78e2a84ef12546e7416f8fde1d0443540e581ca09dc242816e84ef0efc2858d0482df142c07283bf19ba350424382cf157d0396072850d077e05bc379827724b62cba379d1b7148109de1df850d05962f5c2608aee81cb05bc1df850d01ca125c28f82cb09a903960b783bf04ee039407fc7ad19c22a6c1648c6c81cb039437686f90c9203fa13bc4bb0de61bb48f7416f84ee05ba28fccdb097e338a26acbdf097e2f5a24cc01700ed09de25d91b483330b34577416f82de0efc13b416f877e1262072c3bf01ca05bc0cc8499898214342438d028333142c69f84891a8206643af8e1683331224243859e82df03940b6874502de03cc1df850b0a1a06646218d391a7e2afc0aa85db0382337482583150f1e1d5c0bd849900110666072816d0e8a0efc28687590982071c25c8d3a81cb173c0b7844d097605bc0cc811d0896042435486f30dda143428886d1234e1d3c19380e504d238346f98dfd09aa381224cc57f24f1125e24c8abc83330efc285850d0e8a2d445a987590332290413bc487167906661df850b16a21c443a281cd0a3e1fbc4048811165d05be1df84bb035a06d4286818d0e8a05bc3ac819916a61bcc3c186ed09761d142ed82770da20be41df8497101e2cba24bc3bf03a62cba13bc3bf0f06195c324877116aa0b1c5774199897606d40d6818d02de14341df87450eb2373c0ba8dc282df12ec0da81ad031a1e0c6e78745077e1bf40de850b0a1e14342888c431a7234fc5a885db02ee05bc0ba8db5234e1d3c3668dbf1b9a124c24b8dc7237610dc6d9801f04ee32148448cdd00ce33140cc880f18aa0fbc12181ef00151e0e1df850b0a1a1e046a18d39098e2d423c0c77516ae12fc5a747758982133469e47738e2a32223b8c3bf0a16143458b476f9b9e149e2938e1a8ebf16145ec4759881e2d4c2608d3a8e9f150c29a85cc8e8b0efc285850d0a2234bc69884c116950efe3ac85110a1a1d3c1df87448e9f1d3c3acc3cd07aa370a3a7c5af0e8b39441ed8dbe8b07154470d44db89b641ba2b2d0491df10da686384090fb61fa42b2422782be089c1b485828763182c1d8473f8b7a170c0a9464f8b7e171c28146418c9e19040a943d1806a0f441ac473184fa04f44d0472f84d6099c141919e8e2b320c64284c3191d1b8e20b84c921a11b5606488c88da7032445b46b789ce057c2e946b58aae172a359c05b15891a7626387588d2f15040c6453782ba14da33cc2fd211d19862e2824e8cbf0754654818a8c3f406c5dd46178176009a2fdc31521a1162e271815f0b1517ae51a84030b25169e06488c08b471bdc3758688821b04040864599886a009a2c7c57323ed160e27c83b307d5005600a8c468b030054371442b802a10aa0b1c01502c5153600a861e8a8f00549574541802a442229cc01524f9140e00a928489fb005486a44f5802a4312279c0150b1d04b600a812c89d3005491644e5802a17aa268c0150cf1129600a8c86893b00545ac448b802a447223dc0152221056600a815888f30054889446b802a43ba082c015020910a600a8c9c87f300547ff43f5802a1d1212fc01504bd0e8e00a8dc086a7005481f434d802a409a19dc0151015084e00a8fee82e3005434b412f802a04ba013c015004d054e00a854c82830f9c8d3413f89c6) (ReplayFast.packedGroup 6 0x12fc5a1450b82ca058401344fd981231ac63c8c4f18ba419c63d449b811e0f12078c13301e1124e18a8c7488af11e4068445583524322220c33f0262011a178ce4505e102e60818113017110760ed80b1008d0fde5e789ef179a078466641558d26071c31d87e90fb6055424d87eb0ea61df416b8f97226e1f4c3bd82bd01b90fce21884df22290f4610a919e878302e412143bf80b2015402343b1819e011a1acc03706b10ebe05e8fa0875b023402343ab87860f042da84b4874f1bdc2bb819d070d0e8e7d18b8b007e0adc5c7400380061aca1bbc0030b1d0dce00183b086e3000c3d9435b800615221acc00323350d1e00185aa868b000c68b42bb80063eda13bc00313bd076600181d884ab000c43c4213800647c20f3c00309f906fe00186228373000c97341b580064baa0c7c003145105b60018d7c8283000c7e2413b800643c2094c003210503a600180e881f7000c1d140df800633d206dc0031eb50136001804c818f000c80840c580062072054c0030425029e0018fd0810b000c06f404980061c02023c003037d010600186232315002e00181e90d721b0c2df901102a500262a886370ffa1632002cb650f01000e06d8dcf000638448e9800501ae03ec0208511014e002c614803502760d1400480031c22142c287850d018e396c6c28e4d07960fbc1ac87490f2a0e746868d0b19fe343c4c5845709ee02143578d14800b01040018e11008e010405480fb0092399c8dd8e33000a1e543c9400581aa04ec0208511014e002c6148e4d07de00243938fed0f4204a40028e23018a0952024c04101521444053800b185204ec0018e110882391c1f7816d0f2a1c9c3d080050092050471840058a5614a4002416d808202a43c980fa8283035428880a7001630a4723813b00121c9c7f6812904aa3884062c29320b902a609d80fb000638441e58047836a06e42208e54808304ec07d804700820f2c0da80a90eb1011e07d85550016029c004850b0a1e184c826839d075e3082020c0fb0aaa00d41ae87950f421c9c28880a7001630a409d80031c22143402480a91c5605043ac8047025201046bd8e1c815303ec341818e80931e843938511014e002c614813b00063844287850d04a246bc72381410eb2011c09480411af63882023c13b0a1e14343ac9157077e0fbc3ee4005875a00141bb404182da38a2005c0031c22474c702813b01f600d470b8277018a1e5439380a703ce35d409d80fb006a385c13b80c50f2e1f143cd88010f2a1e8439385530082063c004800b01520fbc70d83770e8200140038049008e308431c83ab0e921614357841c84ef03ec09d83d9079606d46df41b98006384428685110282396a0c7c0fb006a063c0dc8e170aa60d720dcc18f01f600d41ac80a7073a04ec28585112545063e0c781b883cf04a48d98e008373031c70d418f8372063c700813b014e000c708850d0a22050470283ef073a2f220dcc7970e52063c70080fb0aaa1e54393813b00063844285850d0a22385c020900122ea19ec6ba81411c0a0e9c1f7843909f20dcc1bb8be317c2383457884570371063e8d980a6827703ec09d80a7073a385c2a980031c22111c6ef8035088a10e41ae8e611cba1e6c30988011b3904ee07d8355014e000c708850b0a1e079c247814b088a10e409d818e83cf031c33b80031c22111c21c8ddf01f600247308c210c2639720deca2f1a6a289c2088d4081f703ec6fe41b9808e20820dac00323a63842053c0031c22029c6c680090006384409e80c71c36110c21c8dfd175238320d6c9e1059a27720c7c0091bbe398472e8ba91c7905b68dd8e2481f7000c2218e1081cb007c11040e3801a31ca004c0031c22031c223800881b7000c2238e10818f000c2228e108013386c13e8dce8007031c22680c70006385c07283c90b06112c21f80091bfa383470d86130a11002600480c70896000c70b8583008203941e482c5059216343ff879d06ae37f2063c0090276036c06391bb084a000c37c86ed0d12385c3b7828d007e19f470d400981c6000c70b8dfd0892386c3a08daf001205d46ce827d0e962052071c00306aa02a43a240db800602a2063c00301ca12ec376850b0a1e1be434490ff091d000e07284bb037a06e428581ad036a1434288800306c2112c06d814f018e0f940c680d101c603ec09e8a490f92448c7288dc309261eb207dc0e3097606d4001844b035a03940c683e5018e036c3af8d971b32362407d8d9a81c7000c22580e507ca031c3af8dd91bba038c6ef40fb82ea2d6a063c003089610ec6f180db1b3e04f40d681b9029e12ec0de81b5031a371c0688e5d02ea031c4eb40db800610ec06d8e0c813b1cec04e40db800603941f28e051c12000c06d80e3897606d4001844b035a063413b8b5a81a71e843e583f2800737f400180d30276121c244859f0f921f8a069c0d301c603ec2428d8d040e1ef46f640fb81a6038c001844d01ca0f24285850f091e19dc70d87411b1a1554017835b10661e6c16288010fc61aa431a40e3800603ec1ce814b006e477400180fb02da1d042aa850b0296143c1ce848f0cee06e437c82a7031e18dc31a826d04e61aa46f980e30f9e099a0c7c55501ca0f2440a879d06ad05b62268e1a81f7000c2268e1b0fee03941e485551b1a011439b83711b5d034e00180e50976))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c409833f0312209c2d380810b5e024404785d1008e15741c98fe7234e0b741cd8fcf053a215a16ec33f0946012414e82f722ce0b722d3c33f104e009c097883d008d06262d3801b10b20b3c4694081819a07d4035806f0042204c41384e30b6221cc122821d21ba033c8cb860915ba45bc2ae920505f2351445b8081223e062431386dd10c222fe1048efa90c32f9c8808bf28c4f19f44308f751d9906267bc8f751d9502060408189146e189c45cc03f113e42a444648b7908e351244fc2d1059a29e2423c7a72585020623f8080907b15040b0833089c7024c2a08165066107d60fa82838abe44fa0fad2d9050600dc4098827067e0334067860b0c0620f40fa8373054e199c16f81af06623fd427185d283eb0cfc09d829d03ea011a41ed1a925b2204c4138d27048a414c15182a1091e1bbc0d7923f108d209e19f860b0c0616ec41e42dd851a215c1964283a5b2033c03c804f10260cfc44f8827009a19c41a982a103eb07d416e828105060cc40c1923f08c522d645584409167148c455488b9f46222a458c331066a22be12c82f6884f109c24748ad8cf60574441434397922e245da8bcd06862f4a1e7c3cf0841227e8ee889e915701a40ac88a98a160cc20eec1dd0b0d0d0e8468fe30685229e2b5807110251eae10f808d0c6e46a2398c02d0e6110861f784210f56455a452c2d105962ce2451c01b06c22322450c2d10596335244fd1a909e907c60f88cac913b006c4624889978e332494982b3158232b2442c88511122c841858b3a91370cfc0a9866d0276489a44cc2590541225e9668aa2912b2ed48478bcc912731ec80d8c6a912319443794267867a0b9c133488f97f6423c5e2446797b2423c5db40038006119c023488d949a294c1618a6291170e8c01f82cd15990bb6176829689d3076c274902c91130bf418b8b2a910b0c5419083091979220e4418cd7061632ca441c31705fa330a249c32109252206187831b063a2cea43fc5bb0b8205c441d46678d7e16b42e843699996335c6688cc919660da466741398cce04e243ecd0318a634146649067197d1b766b68d4f1ac21b7467b44f3827613ca43dc66d054921e633690c090eb3f342e28111022e0cd2439c08d23391fa60dc87e890b7155c42d48718aae1732436c869066921ae020845089d3044c27442138aae4a1c87a86c70d7e084a434c2590661219e0568428813f027c26684bf16c11a7e19e8049014f029c34f48658216009a431d05305c23fec056804690c319f47bd485f8c6e45e2172c2e5094e346242ec4cd16650f2e1e58ed090b70d1c2e5421d8b6e0872077c0ef08a1099e02380e704cd215e35291ac90ab0d1c353446388c6123a429c55d18a2172a426c5c70b7e19b2425c1b91d111e8600b87a09093000c1c542e38f52424210ec2e30439211e17b8330908b0edc3e8484386c20e7a3eec3bf03f91b0636087dc90831c6442086bf018921062f4822d01420d0441fc5bb0e3220f62e086bf107719b402448398dde0b7c15248358c821a2221cc33104820caa040c33109fe10e4040482d8cd20d3a410c717036918ce5e18b8f14a618cc5db481d856a2eaa40bcbc514ca0b3c6004815818e080a408c049018e19b4101480b8b5a1a7e34f81529013281433781528fff12fc8d8446388c611423fec4f906611fde2088cd88fe717a411680a10682170435747eb839a27721b4c4c906d11fa60df84508fc700542d147dd8d9201221c3c377070d19b6338866d02a51f4e232903a8f9f11c433a47c994421f222dac5b500911f2620b8a2c8f7b011c50281388f6f19042d6835a8f6716c40a947ad86c2173a3d0c01f027114267578ea11d5a3a7430a85088f3f1b3c19a479d88d2123a3c9c44707d51e0602482f7027619d2170c2e1011a019a3bdc6bf0d8e012205cc1a9036e02e40a747718482487a3b7cd27091d1d7e59b830919711d660ea818a83e70ad40f94033806618ea3a6c74d1d791d4e33e8f648d2b174434a81528e9b3db47b38eeb01a63daa3a5c5030d111d160a18149008d11e608384788e831b44377857d02e11cee1a383450ba1183e3078ec08e731abc2e5472583de37ac09d829b068e054a380c2030a8204bc02346f988e64242379c6ef0dce1a2233dc6f30cf62cb2379c317062a2d22288c5111dc51bb68a08315062e2bf2359c139008d1abe28180a88d071b0c0dc467b8642335a233c467070918ee2a98e768c6f05140a680468c6b3aec75c83ef1d79188e13e8f308c1f19f4761460d8276054a0fbc65103ed10ae21583c685630ac46018c07056e00fa280c50113f9181619a91cd051912d60b184b48b5710ac258456d81ce04e2288c27d1e9d140661c84111875099e09d826681fb285430480fc87370cb4568833081fb144407e80cf073645cc026439b8896156c1cd86050b5615b428046058c0a48ba2d5c39b0ab616ac306859f0b361c5c29d849e8b5706cc28880490b560d1c307849e878f16d41e3460f8032005c35f869b1a3916ae0d980490d321a8424f44ad895a0a5a2c7c4af078d16364f784111791143e93b8a0681fb18241cd850f00f5034e06b81750062034c3a380fc8b07208c84b91ae8a9311e401384370a5f058c1dc80928a5b050419a452b877212ca293cc7d18ee103c63d4511873600e403c86090a1f12242cf450d899a) (ReplayFast.packedGroup 6 0x6c1308085006e008c0358027004211341444021a2f609ac0b284710041189e2dc919f234d169e00d808104c209148b590b30c16182401186270b4e01fc1488d27091e111488f45a78b4e204a34fc48109fd189e00d808104c209148b590b322f6182c30480230c4e01fc34f829105e6221422284490dbb32446a246b39d3e3cac1ed8f2c8d3f008c2cb82908c4f006c040826122f645ac30585a7052215742e887cf068d169e00d808104c245ac30180230f6e0a42130c33d110a37d20fbc16309350206067801b004607dc13085c10b760204067860b0c06006c01185a709f606448028f9d125a21ec40945a7823a3b640c94261819e006c01181f704c2169c067801b24c209148b590b30c16180c0d7815d125a0a8454345a7823a006c011875d0b4e46a496e917b22d60204067916d032628dc0af862708462b748b4923f084d189e13582868b4f006c01180cf00d601bc2a6c11d0a99152625186a6851f1e9c4238ea08103033c304801b00460a3c04083758b7617042818b9c851f008c0fbc06900da052c2a6408184c245ec067860b0c06006c96e808103ee0cfc33481b5068e0dd419f82550d4e46840af900b031507de1308a86810345ac30586090036008c0fb801b22d609848d4828322f6180c011828f0b2e190456e85ad22d202041ad428f8036098496e917b019e0474147432d915a32440184081848a02046d5428f851e28dc1354261819e006c011806b00de1294223854c83ef0cfc03fc669068e20d200dc07f0912006a03fc609065a098403f81e9255a231203fc32d00fe170c2de801b0e3a18243a5842903ed148e5e282b9195514261be8fe68853075c0d58f610f6203440c7886687af1ec42e9432d80fe170c2de85c500361c74304826125b246a43a5865106590d262a983490b0d0cb619a832d03ae057419e804d085101fe00d848900fd0f3652f8bbf056a2e921c2c7b103563fa4424429387b60f341eb8ec480ff01fc130c485003501fe304801b0e3a01fc3778667049b1574344421d9c0e0f6401840819bf237ac7f3918f0f4a00c203fc01b0e3a180c0da8a8680430134359401b80fe006c01087b1043a171404086ef23ce0cd4198809d84b24302040c2450b7a076c06891050f62171404e81ed05ee020204ec1db01a202bc05687b11ec2479c126407f8036087403f8523004204c40ed80d1015a02bc04e824d89d20cd210ec01b03eb121c2b5409d821a403a03fc01b090e027400d848700fd07c6225902c80ff01fc2e0801b004221d40c4cf61205904d65e392a3112901fe30487190d7e006c0ed8021035603447f480af0ad60e7c1bb924880b32fbc2628af680370084409801b0b8616f42e2833f00fe19b47b0805910f60dcc16f8ff706620cb414086b680ff07a40f6818880b3054c7b0887b1e0e0984196401b803611fc01088130036091488f86cf0c120be402c807e80fb3f7c3d883be8037204c03e8813067e006c2af866700420dcc3388245026a3f7c14d829f0f621124225818f0c4d04d6221844b0f623d842e9886d0541006e40980210c12006c1cf807d22d6091451a8d27026a0e2c2d28335066209640c4cf61054104d619f81350f620a840c7886c80fb0624413401b90260084304807d048a006c4138059a2d60cfc9568fdf002e01643d89053031e0cd41988839115d01f6409889d104e01f20eec4cf15ed051e0ef87b123e6212203fca55178e2ed45e981cb214a135c5e5407d85f22f1c5da8bd321722f32010c0cf019a0084036807f0882051c2e2807d1155051e06780cd088201c403688b3013b22744134081a3ce0cc203fc02100e215aa018cbc703e2314a010c0cd019e182c30182450c1217d404081e900a244ac51a90b303fa3f9c298853b0a7a15842bc80c70526209c3458667043a00841f283e7223e07d403785a700fe007c04783b9008e3fdc14c81370a920f2417c80c1028e18bc226884b0d2e09b4018824d013a03747508f391dc229240ba88a481bb154c0ee409d948a0b4469482cd0a1100c612683851d423c6c79c8f371dc200c406e8175013a1de21c2c63b006600d4749424d9d5a3d4c79d8f551dce035c0ba8748828f0b4c1e48147049a0e14335c46d078e0afc1638aa6878f227c01f4385878e22341648c40828f0be419a826d078e0e1479e8f3b1e363cdc33e8551028e3ed48994385948a1e641ab87950f2e3fb439483850b0e0b4469482cd0cfa14265248c9b15450f1e1e38f3d1e763c6c33e861500110f1e3cc83570a121e540198fed070b3d4c06e8f2083eb46a496e83c70b1e03ec35b8fcf066100861228081216614c4895860b018e199c0f4805103fa209c06680cf0c0600842d38039006e0fac1728047053219aa040c60b0c06091430480810b7a170c0fa83e7223e204c0c4866d113615f41c982a7026e123a0fac3850cde02041e481f511464b62337c0391bdd07d6040838507d2447c01c86030c120e6421d848f00f2327c16e81f4870b062404083eb048a180c30580cf019a008456e85c30b7a171430488130cda0a9c09a812f026e01bc1c2857d0d3e1ff2335c4f9088a189e146833489c7427424742dd8cde15f20fac66b0e7d00862e185bd0b8a003c00b801f0042138c7fd8873043a218c024866d0f7a1e84337873e810307d41cc81f500de01ac06680cf0c16)) (q (ReplayFast.packedGroup 6 0x171430582450036033c066806b00de050489590b303fa031c28483a703e20faa1d3c53d004616e41d382dd0772011c7fb829905dd0e9e097858f008d07c612281412166182c89580c700d607f403780cd019e00842de85c50036008c060818f008e0a640f8848507ce1e4c22282911f2a27ac10ed0a9007d07c63058141048a42cc00d8023019a01bc03581fd004244ac06785c50b7a031c0c78047053201c424283e70f2611141488f95078d063e29e82dd094e009c0b08ff6831706bc049812e828f124c4408b13062e2c7a0a0c01b028e00842de86090b860504011860b0c0609141c9857d1135051e24288a68283008c281866d114d00c625e84cb15e900860a3855f00620cfc0108603048a006c01187b102823f341b6916d001e414c0c585bb2162401c3368373068a1a6459186b310f9062e12281470abe05041b6800f20a6003401087b100363f348b68031067e182c304916b0ba23f7c2d7834700fe2b741d386ed178e169c5e4414180421ec40a3855f00620cfc30586030036008c0c5818f0b7621fc336850902820dcc1a286b90d32447c8d381f108960a4410e830f06060c6c590421d843a07dc1b4c309162507c63598485090e35120c7c01b028e00843d8818b0abe17440c785b10b5a0bd4442418b8046075c252844f0315063e018860b0c06051c2af85d10b5a06d40108f61003607c46a284430d65051e00d8609004209140a386030b7600c401185c10cda050486e833f068a447c1b986990f62063c1b4807f146a3f9c8d3887d19224464591418f80423d8400d8609048a051c2dd803100461704336839f146a0a9a0a3c14708420d6421080211ec21ec40a3916b00620cfc122801b176a2f1c27e8a351fbe3f9c00b818f1792463c2d3caed013618d227ecbc71ec21ec40be8bd1059e29540ed84411fd602b48c7828e884300843d8814722d600c419f8609048a4ab451a8fdf1fce005c1df918f03b60a3c949414780620084304824500360e7c51a92ad028d0936167831714c9051e693917b22d60cfc7b08421070a051c0be81d70dda205c6a2824d03ba1acc2238291111a13a43198bbe89d30b3c8f2442183b611f41c241dd89920772126c0230b2e1114648407fa54a39d492b8225256500c6010835300fe170412681db00623f3422a80d0806309340ed807f0b760d4c0108245003606ac3d880d10fba410c5a68565051e00c2126c07f0042006c01181ab04990da65d78bb517122f2c8338bcc83ff3d840f8407f80fe1824010824522d60d4c00d81db03fe4ab40118f6101a202b405784e9173e2ed41558b9086b32f4c18b8bb486a7121c95a426185d603ac135424d8102204a10ecc6318be31948808c6083ef0bf418a8b10810317042dd860b0c12140c3a586b906e5008630586030036008c06780cd004202042dd85c1049a0cfc220866d10f205041b9892d0d72460a09ac4752345020610e802100e20a0c04080cd019e182c30182450036008c8b58261216607dc56e824d02621104268902501d611ec0b28885125a052c1488483088a04d41b48c91059a3422126c21d114d07de00d808104c200840368069019a008c0fb421d804201c4141860b0c061824122801b004609342dd85c10a061a2435c81b5043a0122126c02100e20a0c03680690102033406782450036008c8b5826121662b040fb832d025a0934268869e865b16c43d5424d80461594096832d008d07de2d781f70c6d00863058603048a006c011802100fe0cfc1a992dd049a16ec2e0887f0cda1cec29e83730282447c35c869904d23e5427e424d849a09141a991a9050601fc8b590b31a4e45247f3918f0841093603f860b0c06182433481b5049a1ae4344424d80fe0cfc3058669068e182412685d086a700840678081019a01fc19f83590c16180c00d802306a616ec2e0866d06e61cec0a086b90d320e641c98a3110d50d4e1cc848506a6108226cc6a522dd10861478d4486a70914242917b00423a2400d806f00d601fc19f80cd019e008c2d781f7008e04cc1c98fe70c4e09a47ca88b885bb059c0b286a680ff4ad454340218102033c301801b004600842dd85c100fe0cfc336814106e61ae434c82dd23524b740b580fb05210b76010807f067e16ec2e0801b004619b41b986990d72180c1a2824502824374305887f0c1220b4354826d0bea030428491a707320e4c148843f0dba3c2c3cc82dd108e3a6c7518ea708423a9216ec2251e1a3c5c26c8f1080ff00843058245003601fc37a88130c9612143688443043b37e46d5821d1bd501fe1229129004217042dd860b0c06182400d807f06a6169c858848f0cae0b746e882908b4f008c325874a86a7006c010807f0c16180c304824500d607f41c9857d0dde4a2203fc5c10c16180c011817106a60124312861b05110086040860b0c12006c011916b04c2169c01b802100fe1d2403c8053088e10fc88f929c8e93006c01186090c1645ac0408261004201fc2d380cd019e021401b8245216601ac23f80270e921de417990dc8ef3024c0b3816509fe22141cc86dc8e93020400d85a704c2008c304860b22d6008403f82450726111c7f38627110a1acc6a240218102169c06680cf003609840428037048a45ac859802300420a0c8d4807920a603ec02985651fce463c223832c804302042d380cd019e) (ReplayFast.packedGroup 6 0xc0c78b7700fa0be4189831906022dc45708b7503ae057485d4081831e000c03e8b7705ba10a45c38b730da6043c57082ff16ea0cf404082b71709043e0c7800300fa2ddc16e8b7305f2043c1558b70821f1b4c087875d0cbd10a60ed831306320c045b88ae116ea043c51b42dd831e000c16e410d83b61104066810d0eb10ee6098875d24cd063e001818f0772121c615438784b23da20c7c3870856063c03e86570772045c17c8290831f01f4001818f08520d3a0c7c387031e10ae15f82cd007d063e1c383b903b601f417c80030da61d740878fb3031d10a624383b8884f0bfc8be442186322bfa08cc66922bd041e0838119004d0f3e38c887e877f06cc14b815d10a90d3e61f83191609030e1898311161d01f603e800316f201f400180c3090e292a061c00300fa2ddc061800300fa12145bc407d8c120d3c03e8380869f0ee40388387069d0ee6001838702250e9e73c82071df10e1e2428489000630ac1658a6a87033cbc1068e7886a73be41048f2e85d7112c16ac4490521040e0b0847a80fb01f400182d5170a040c5b8800305862dda16ac4890006040c03e8b7105632ddc1608a4a80fb1824081838705624ab416a81db00061b4c122835300fa04c47d985310a7614f42f28671021a21ec29691da85630e1c15880cd03b6000c369882705d50ac6081838100060ac21d1c4ef06690e1e00181130703040c001848518560afc604418f982630cc1598c1c82830cf40c741038c12000c0818b79020605041a7c00318790bae03688b482070bac1a7810300061b4c224844308960a343d882590ba6209c198434f85d6040c0018245073e28d4956847f069e2e0494b85c51ec22e1c15084bf099a0a045bf86b715c10bae0a0800300e20bac8f143438cda15f2175c0710282000c089c11318660b2c5394113859a0b44534410380061b4c17583430702076c0c481130206115a1c0c0031856305415a8a6a86a74ab416a87b10fb90d0e2438342869f2e045bd92970992132c5c3832915c10d0e0a08812865b150445442eb914e050630480030da61c740a082eb112206d2175c489090a2a1a16ecb7714960ad45b942a98a7219941a741418bc6179432085a2818f37ac063412d87ca460203fc48f1a4e204a019c8a115320b3455b40218542204a00dcf771eea3b22001c1410042171400d800300661ec47b080230cf6220c64081d722da04a408c84788067006c01085c50282000c0678023115a19ec4418c8122da0cf43ae8119009a01e2001c141004217143048245003617d4060800307ca0fa488f80330f62446403f90dd212e3cb406ec5450a1a2d242608d2480ff3cb40d0807f146a0d4a019c0210006006c6fa81410b7a171430582450046033c066803901ba1eac01940dd80a242cc89491dd0a7a031c22082dd02c6009c0b086a68067006c01080030c123cbc011860b0b7a05046fa83e5019e03342e180390c0615940198069025a011c224900b031e12241488209074624b443d40338036008c30580210b7a05046fa800307ca2b742e180330072180c3048079009e037433682a90afa183206ec141150d00ce09a866e8007006c6fa81410042170c2de85c50792182412280230bea000c3d88033223e0fac88c85b91e4a3cbc79681a100fe28d47f382eb03b62a1c3368373065a158406e8677091e46143e091eb087e0a442368a48865b3f7c00b842a85d7091400d86090006008401983eb0b7217140a0911f0f62446479681a100fe37d401180d10fba0efc05682eb020a3eca175c01b0c12000c122802100660fac2dc85c50282447c3d891191e5a068403f8df50fba28d47f380d1015a1e8c2e185bd004619b41b984a9230a0efc7ef85611e5e3c941e485f5239e03720d0cbd3179a133457640338036182400187b11bea050401085bd0b8a0f243058603048a17d406084bb07ce096c01981a106a6414c882801701a207f47ef81df03b615847928f2f01ba19dc21341a181824a941a98211220a0d0c06dc1df01a100ce2e28023146a4a945da8b8917922f4c38485e103422ebc06d873f06ee1a2c86d81d3038a2f342eb8aec8007006c6fa8141004216f42e283c90c16182412285f5019e03340018fe705d60fac2dc8f251e5e154c01990b32252158406383a7001e00a403680370b1e0d7c31d80470f2e0a6439482870b0e1f7c44f40339e4a3cbc2b285671d3e082401942eb80420f9c00d8003019a37d40a082450bea030419683528007033400d8df5028200842de85c50792182c3018609048a008c2fa8053146a427400183eb077216e47928f2f0aca159c2a9900b0fd21cfc1bb8ff7031e003c014806d0f460d7c1c08797091e1ca433b82090b11063e03c850b0c6d000e51a8053019a033c6fa825b09be45a48d183871fee000c09b8ac705d6011a001d1692346014c06680cf0046000c0c7806d08e6204a1dcc01b00420fac02980cd019e37d40a085bd0c1641e41dc83870b1e000a1e3c0230322064c01b8540828300841b0814086a73c2474f8f2b1e4e0f3c79441f19d56089478941418042170c2de8609048a006c011814103563d841cf8a3506a619b415483730036182412283c700fe008c01081ab0c06182c09d873f0b8a07c421486ec878f0ba486e41f18ac20f242fa92a51e4a3cbc31d8033005e39aa0a0c0210b7a))) (q (q (ReplayFast.packedGroup 6 0x91a16ec4f316e20b745bb46638d12198c33282608233182410b871d023217262e48a86833f1c240cf482b9a2a287c2088d2a8fef20ac577809513e117262428217842e186a287c50f19a1085e10b860900064ab43fe8113089e026420b8ea6842f19ac4348609073e182c301800306f6091c6a288130b8a170c3fb8243042e1724198418b836e062a15ecafb057a2b9a434c609073e180c3c682471a8a204c43583eb0fee47a22a3c1a90a8e0632433c08b008d172680185c889e713cc5e2830f17350b2643482c910ce2a8a164c2c9058233da435c81305e619aa434c03f18de0b3c53f486785862b62279c31d062e2e3a10bc2170dea19b417482a2864b0c9427947ab898e35823c6c447088a0a42329c4cd0f19043e08782908c87190c329815289df1ccc15541ad835a0b2c27746e388f22a7227ac28922c20a42149c29309e90b1e1638bb517220b0c5e842ad978e2f345da89ef17a61eac37142ab855a0aac89746d797f22efc1618b96864b27cc5ae89f486270c9436b831290cb27bc04a8aec90c702c406d48398b2620e2430c0a521f92166291824e8b1b16345e64855a56e2252215c1f9048d0b1e2158cd5058e31aa424c28123710436215810d180d086610c8242908f29bc5368a70907b05b40a9483b8cda0a9a41ccd270706319c2bb82a6905f465490a82429057026c04c89e2904f0f242e748098be6202240ecbc7102f27bc20b8bcc901302f412147fd93b227e416789ec8fef349c0db8fe50ce20a9a3f9c4bb20351fbe11b82468fd301241bb86748fbf19b415147dd848e093c0588242849741f4125416b85ce05aa386c11f10c91ab635688708347073438684cd03460c8484a90090fde19f436d8930855f0dbc22f42ab855e0aaa3e7c5af09c90ab615687cf14f20acc53b47cf85960ae462b44e589ca06723e0c40f15151ef60018a008eeb15bc2cd46b58d3e1ad215fc71d049d0ac63ba82bf0561160e2c185b9233d0ffe27283fe84930d04123c249048d1ede80184028943128425583ea8f572f4c5da8301175d1cfe1f38690881317a4001837b0b7a098433681fb0af90f7620c8d4c85270a4c20b840914150a4e6078a0c8037006c14983dd0e7d1e9e29d90130f691ce62ab85910e71092600182488f4b1e9476481771d291e960bc81731dd91e6636186b90de91e4e8c6840287bb0f7496843b586fa0ed40a943cb880640ea0c3c1870306011a15ac3cd174e103c15a40e781ce0f2a3bcc8d310b20b3c460475f961a1d7c95c42c58bca173a155ca4f0556294a157c2c5055d1dc62ae83470d72172a2dac5b50ee11dd66038a6705962dc23b8ca7d059631b23aec03f1722161463e47598b660f1215fc2c5057e29a2156c2c5057e0ab454247498e2e1a22318ca9d154a103c55145b5858a0afc54d45b38b6616d2111c63104451cfe76383d51ee518c65108a25082234ca22bc631082e10544fb444188821f7c22b8c6a8e77468c8a485ef033919ae335888d0e6b1cd416792288e6b33045e1472f836a2052395c0a90ef6008a070c0e10b711ca638b874a8e0f1a7c438434f869e30aa37ac33f10751b767b68ed302e63bca36bc2cb05662a4a189c31306491b4e53882cb170518963698a610c4a2f02369c7350e551a7e29d85330b35197e8d491dd0851192e9498bc68c8b1b5c67e40e1a0fa0382320c29110d20a32111ca231a62104c69f415d82ba088a2d5d2331a0910ce21985aa856b29645d182b517710efe1df8ba08c6b111432286338b2e0faa314c4e50809189e5ed89f108362f62312c2cf17f9186e01992c48c1b157c1f2913e8bfb11141f545e58aba1b0c1a385cc8bc72f1442e8bbe8bc319b421445a7909a163e120877a813f144c04f400b8b8e002a2c4c40b2249079e0ea81e683ef07dc58040c39102030a062c6e9018907de18781f68b0f16ec3f9456580061dc22a2c4cb0ee914e6310872e8a57071c417416782ce14aa20ec3410839136e38d84da84c314b439f42538c52098202dc05b04a514b6001837a8a4717042dd800306f6054a063c1ef018d147600182468a1b141441545098e1617f2012c3010049129601184a488d7486c23544fda41a22c227aca090fee3372279c9f317b10d361a6857c89df0b4450744a9801e2a42089c11323c508ce1468233052112660078498877f32841df4457859629ea227c457089d0f4e43d81e905410a4e00d8f7d1da60f4c7bb401b8526006a253c4a709520b0c2158bdc89532edc1638ce0894f2e4c2158c6c89271c740f6860109e511e616682cb1595115e44b82cb05a233da227cbbf17f20b3c52f44418fbe2e42214d21b09e910869278c6a879703ac02343bf95360acc54443b9917622f415588c0870f1c7434443258a462aa2189c81d14c9088e046822285f71c1c4bb851c8037006c7ba83ca85bb0c4c5c342b79d1e04f4779415589820552135c809009109166088421180d063e1838c048187030c9088c34821f0a34192826a818b07a4377866d01890436163842b186502062ab85d080fb057c1df40038006091403e82f9031e2ddc040810f08522e1c15b82f90da60ee40868b7102ba0bea087c003031e043c52542b795c20bfc1888b7516e216ec1c3410f831e000c5bb810f05822dc2087c003031e2ddc0878b8701020cfc36982cf170a0aa43348370821f) (ReplayFast.packedGroup 6 0x18dc445853f0046091c83e814304f21574429848b0d861e6449685bf0b5609ba0a1c59f0a4e1d741b48f6e81df03bc14541038d9e006a073c10301ce033408bc2490c6d040e0c480e702861072075c27d2259039e20087b100da01a40d981b1035e076c123822d0142040c268832d0872195c3f3811701d61b24360816b07820a6c0734117822e11d40a787e708f61142200c7b10656091c081822d01410c1660f8305160507fe848824310124952076c0ed03fd0d9e37786e70ee10c7e455836883ff023c25587c2829f076c0ff814f00e201b4034811108861a5c131c0c91189053e088814f08862db20ffc1ff00e20a0c21d844b03fe051424484750886120c1b3800300e201b4034844903b60334124804704c60a443f681410aca0c7c2d3832c863f0a34148823301ce1b1c2174263819a000c03880fd00d21cec1f2840104c61d74293887c84c703340a281db0492011c038806d00d209e413180c902820caa131c2790a22000c06083f70dee1bc4954831f216e098c3aa88d191a22f3239dc07107ca1cea0a7c44b029d22f6124804690ff21fc45e8b1682d702340b546a1a22a400c11086a1096123760ed88db81a202c412348d98abe465246bc3e9050511ee8a2847a883b1074123447b83da46bc0ed8435103611ea36ecb090db909d678e82751e55040e0b2810291a32f2c2608aec917b22f42628c8e8fd707142c4423184621faa0e4c23111a2072450648d5898e13345f74583a35e160c41148d184621fac55148cd96fe2e0425f8b869197100c123485d90ba494a1a1c5c10b760d0c1e74773a2c61d3c90a86750ef5147e28f84c90ee51fae0e887ea8dfb1bf41e243ab875612ca161c249068e0b0a464c24904d5231e40482468fd33c2c79244f38b5a13cc1a3473d837e1fa20ecc67103b10c0e18d830315d11c5639e8a3c89731c5425c48bb91761992461c0150a06076245ec87f16351dd637487748ee7147c25e8cf28e2b1dcc38a84bd192507760ee88bd15f90016236800516a22dac2618b5e918332c45db48bd89962fea45dc72510f122e61048f4c90f72a3465248359cfe08347a64217842e3a0a13dcf2d04f63d5a39ac39f146a02e22a2cfb9084514b613c91db1f290f3e19f83ce8147028c41a446d8a8a21ea183c46d0e69089e29682268237046c18342198e124b1a05ac0b504311ece0f587b2916f0dec00189a48f030dec00188d089d30b2c274433d867a1e02380c1e90e010936166824c906b19a441a48b5839a309a392c1ed0e490aa601182a8908b2fcc2608bf88dbb313462484c7161517ce2f9837f86fe211230bc6dd16d22dbc25f8b6286ff0dfc30b41f183e23cb215ec2bd147122ce422838a915f0c145ba48ad8a820642455c31b03ee0c0c59047ab8f560faa18ecc1115fe13346064257801e095a08dc30f06060c7465e41098236042401347aba00602442dc91151f7e009c1bf907c8dbb1eac26684c11acd137626e86dc9153062c15247538ea63d8a453c5b11ed24372451c09716f5039607280488f271e4c40448a195ca2dc41848b8c86d307dc62d8369180d227e04a8c0a913b1c4c055486785e6219c211489b9d4e3c3c1128f2a8c4712f456a427984f2188c76f427984f609e477444798dd211e244bc2c913b6105c07f48959e9e09ec79548918d8a1142446c80b05e9220e63882cf150121ee6f2887a9103056c049487f962e12f42658b1888031f4420085ef07111d360fc874c8a33014428c487d9f0a3bd47c38ed501a63dfa26ec87509b9185e30b8404908b009c30b884490f7350c2628d6290eb05dc0bc8e9690db11c457947ab8f5635b2432cc0117f2133457d451790ca3e4420c8415143105be0b7851687970f2c1cf47c9805e00d473845ab9f1a16ac20a928e87bb118481d422384461f241ee486b8116463a13ac2751dc5189e238903a883727bc5e7841b17990f761ee8a2b081628b222bc4570c4d185e05b861690d3015420240e381c60e2a432cf931a0d1ff620280b708450c36375830c81cf039c13b4059806201623bac6eb0af9032e37480ca8e7f10547a546fb82e63b9a371d03d234d16de2ab877484033eac10086f489b305b47e444b98e2a326224dc1cd097111e637786f70df609aa179c5af09350ba683e8fab10110b0e1bb815284ff3cb476f81751d3d07e67958f4f04fe3b8a0f3ce6b041a3ab2098c1f90261043608682c2826304c40f3900e855b11e467482d10dc5085e1068f5482332e3c8478b9681cb16dc17480e504ed02e605c8489023102e605c81190222046405c81d51f661cfa05cc21701720464001837b0b8216ec332856a847305a426c41f5968a104459f40b98232120c3fe86030232092412381f5066a0cc405c82e1232e08e416d87450aba0a320fac7fd0c12046400181f5255a085c15682f3058d1ff608c800306f6170c2de86650e7f085c2b5473190ca2de234eccf90d39101e5da8bd3179a27bc5bc840717910b0e5bb8b8505862dc233dc5af0e7d199633690b6875b0cc41408856811302241d640b98172090a10bc4870233046424082168b9319f42a88730842f085c30d44f388ca1fa21acc35916f10d3e33d834e842f11fc08c41ad84ba1f7a099c1ad0ff9046610b86090b9219a4399871d0d1204640be81332382069c0db81af067e180c1b982e901be)) (q (ReplayFast.packedGroup 6 0x19ac17e86591f4a22a43c783a10f0a002460080e90976024c3818329010903a6167876917e6136c2744093800601a431280cf09761c0c1e38085889e0a5418083bd17cd002600180690c4a1c4c0e582fd1f4a1e24401878b0faa1e1c1678813019e033419f8047026e2fac28382d30cd609b41ca86a90d1e436c41484bb032e00241cd8f2e804b01a4042802517662eb41678a50804b01a405a866b00061894409833f04b2142c0239077053e196442b88a905ee0bbc1d0868b05f20c8c046809317862f145de802515d5024e167907f18022fcc2458afa811b294c5328a5d1472131c28a408580d202d43358813067e023412c8093004e0214074816101e1024e034866b10260964001862502ca196483b809305de215c1d082f9064606b411782cd20fe2b7c523885115a508be5538aa9147a2a84012c70b004906b616582d1114a33f46788705004b131c497400180d2121405a866b102601ac037822f004e06b40128001011b023416582d11975023654b82cd15290006012806f00d21214409866b045e01ac05a8027011a349c0018625072a0ce4126870b0b0a0b441668d2900022a7c347865d066e1d8c40285f6866f0b3416885d50bb617741568a7508060dfc1de8792849b0094046848500d2191404680030b9e0094126848500d2091c089830b0006189403788130cd608bc05a85f3055a024604883018bb6103c41b424d800601a42428625048e0094409866b045e02d40378aa7049a17cc15685db08fe113c0d9880c849b000c04685ce812311fc227402580d21214409866b00de08bc03580b5004e06b40468025180202445d941ad835a091a048c06914c62f0c0e588131a4e2fac28380030c4a1c14335826d0d1e0c047d2878b0f0e1e243ea88031052065c00492790baa176c3ee809117cd002638280090bb2158c893419797d601a453181270c26184422e402580de01a424288130cd608bc03580b5004e02340128bc500d2204c6938bbb0cba141c33580030c4a091c0898197035a2eb41858102835b0e3c10a82590dee1bc49114197800617542ed87dd17720246048819c82071a3c3859127100a207c2fb867d0d6100960018069090a1894385806f102619ac117806b016a009c0468d27059e299452d865d048e044c12681030fba0e3c108809114a2009425d83990ebd040e6938a5b0a0e0cdc37b85d50546094412c8a510d1e449c37287870efe08640cb82d6816b03243bc408d80d212143358003048202340f587dc811b01a4242866b102602342a185350359023603484850cd6090400187dd048e01a4242866b048201bc409822f00d6009c04880b5011a1f7c32a82890b8e0d8c0818d44811b01a4242806f102619ac117806b004e024412080cf067e02241ca829d011a1b9c03484850cd6195c120833f072a1af42c7875f0cde0d8c3a0475f87d61dc2046c091011a204c693866b045e0cfc02486c5096e46bc3af87ab0ee3006c6a2475f8cde0d8c3ba87b28c6301a400186308ebb2f045df8bb9039a00722d3c5a717c91d563d080888e77157434a835a85271ff48d341bd837a0a4c16683248d2b16b434a438f803e003c10a83c080eb014401c839900ed014e029838f00e910e62af83e50b9901e6334874880ef01dc0348078876303341d8408f811e217a0c8c80b0f661c9417b401186f6004400c869682b706440ad84388bcb1bdc37f85e506191c46533803f059e301a364c7190ab21ae42dd86010d0620f2132c195222a099205fc23d017d1b062f4921e827306d409c46ad80d2093a34fd25f20f918de5828637090e28ea31bcae105962c0a30cc5af1a3514fe29f871123f914fe5fb870b17f10e56001853f072a16da2dac4850d59169e034800310de0b2c66f4583a4360a8c3108152867f0cfc409456d8b6a2edc52b82c1172514fe001839d0d3e21c403480fd000614fc1ce859f23521a042b68d2104920aec1a286990f4515b6001839d0d69159614686410ad913be277866a8a7f0e740668d21080913462688af717f62fa421888d489a3134426684c117da10c45fa44d195e62bf42188652840b454443482048827341c508841319fd12ae008801900ed00ee748803b1cdd122e26390da88f71d6c228414f8ebe2c9c00e814e8873008c084441d8ab60db2200cc85181a32546378b1b113a323a1a8c7cf0b990cbe2c18450865b01a430c8c6c863f0d447a0431d88860e7a182c0450f99053e0a78305164a0bf4598430586120c5465a41f783ee0c7c1828368863701a400188468623451c61a43038d8e173a082c10517210a5e1bb8388836706cc67b4295908a2bea145c295065d05660478159052d09be3db82e884c72bb45e48bcf176a4adc3f58bc6848b46247dd41db91420c0c4578ae0836f008c44641b399d2103c67d41898512222a0b5c08f0785056625783c4829f30b458382ff1845051e797867d1e61050e0368c0d063a406c60340c3913613740fc8afe80e331c480d8c9480d3237412480cd00d201c431b826302b101b6061806c81cf039c582831118550506591900d069d04165bc831b15d9039e187831b165901a6073802300d206dc05680af020a0334816406d828e0912034c0032576039c011814b029e01a414886570b9e43d431a4069a57601b424380e7004601a40a0814b0912120c23a80030492) (ReplayFast.packedGroup 6 0x1a491a82cb165106fe0ea8696825b157c09641b3979606845e990d9176906b67a685531e6906ae244807a8347280404a8b1483371c6c1a28524816b02d424a41979fb216020c8c609072a093a0c7c0c70409062e5a08f548303470c1f5416582ae123a0b1c68d097e40220b0c1b1035206320abc7a90e4a349a0aac2f910ea04be0c9863680af4244404805703fd048e2e1834d04c1027e04f8b66823740ec1514103892e132431140f7849e091c2f48242806b00d407b40f18dfe1bac37b860110b503a608d80e918ea304417e8c6881d31aa40c7830b062e316a071c0e317f6130c5ec40e3897a135205ac6870d02216a049c2091df9024605a800100d2000c012806f22c60c34242809101d211fc25287b1033a11c483891af01c6236404980f081c70004034845101c60e7a048c091090a01a40894091804a49c4242830d0196000c05a806910263514312847f248e113c048841501661f44801889a812301a452280030c4a113c00e8d45082a053c156809081e309ec0f8871081d300040378471016a000c00f8025090a01a425287b101d21144197803d235e0654411806b07a2097a074c43f04ae151205ac3610b8e13dc1f5802500de121401180010006007c2d785cd08e20e7c07480b52076017487f83b70e1a01a433540e9800216bc7b0848500d2008c41d8812816b0004001862b0b9a15ec421409388960bac13c887e812301a4046908f089d023603480030eba294a010c48500d20084120866a804300040d58471090a1b1c35f802500061dec01081e9018e02342af836108961d3c3b983d705360644146832a811b00840f4800103561dec037848508fe1afc012806900060e7c7d580870fa60174426829b0b4a0e8c146811f087e12d404688351a8a113c20a8624811b01a40018d45089e189402c873e804300040d58f6108e201bc24286c70d7e00940348003011a0e7c1bb838503ae1f74048845110920082048c73d05420b6c8d79003096d0236001836111b21f72038cf6f0cfa3dc2035c29100d501be03786e90e2e00047b08069000620c4971406f80e201ba042c249037d01c600081ab004a0d841f580710aae000c24284d924321a6c80187dc80e30cec0f78deb0006121426c4025804a13dc037c0030b690096000831d0006009427d84ed00d21b3c2428061004613dc27084bb08e2111c81d806f0a663b6413c803f08021c441968071033a1754967888280e3100436784bb231a1a44803889b06d21054038406f80060d42030c4f70002000c030806f0b6221c418e406f80060094367802300de12743ee406f80c2000418e406180c2111c1c886cf00021214034806ba55a09e410e8a4c80c31b3c3c64025885e13dc3a7401f8b5e10e2004c47f17f10006034848500120214156800105a2009423f80690006189422781b30935000603580cd00024aa400f800100d2000c24280090c4a009455381ef00c20ab4037847f0c6101be2c28509100e1d9c107402580d2121403780cf019a01ac00482cd0596000c3128001004a021415682d3203a0242042c0cd00d60004954801f87261012004c06900de01ac06680cf090a000401280b50cd6000c3128813067e0024529801f14b619cc3d4813708d60944023881b02a2150452e8a390d260bfc557906305ad007e0018069090a18940048a630e16294c037806b019a033c0008025016a204c19f85070cba091c11b81fb02260bf400f8027025e1c042ef8a3914ba2abc34980ab0f1e02346a287f109e21b84227401f94a60bf4531801f147222041d0808514ca040c2ed8a59077a41ec52e85a91a89021633590850652113c3f988ac803f007c531870b14a607145578787010a296420183bd0be629740558d44810b294c17e8a630e160ce42ed85890ec63514349852f14b90026034848502261214004806900de01ac06680cf0002009405a866b010a0be4184854d15d502160348247090a00245e1806f00d603340678001004a000c3128085033607340e0844f15d642145e2839308ee41f45dd8bb90cba176c0814085800201a40018659090a18940048bc30e1601bc03580cd019e009419c80b510260214091812f026e062c5dd85070cba024c6a2852f076e2ef45dc81570d26176c7de87f90fae446c1f885a0812712140048bc300d2204c04281371776197428380010006196405a806f03160e84097806b019a033c012862501262ef41de8bb90eba176c26d81031789024e5e1870b02ae1a4c23f844f082a12f4412408580d2091c242800900de01ac06680cf0002009416980b5067e011c0a881630a822ef457580851a8a026c26281810ea21f6c1c9907d118102160048069090a02d4035806f019e033419f80470a822bac0b18bbd17860004012808508a611fc0aa844e810b01a4037806b019a033c2428001004a002405a833f008e058c5de86930a822bac33588131e0e091c5e18339000618945dd865d08fe113c0d1850d178a2ee483e84030b8e0ed2004c06900de01ac06680cf090a00040128339016a000c3128813059e1c4c0048151035e058c2a08bf315f6141434982ff155e1e2c3c387d50efa0b5c12887a9054a2fac32d8671024e1d8c85985db0d3e2f9a004c069090a01bc0358001022601a440980cf019a0cfc0238299053e02d409781cb0006189438982cf004a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc8ee8001203d08461248810841721dc06c420783f6091a100c8850c6e109c18841f38006169a05bc0b7021107ae12482ba814f1bbc05341c98b56000c80b40d584921cec1c3403581aa09c401a40e781ce30246358315162907160008f60804f009c4f2871482bf154c10d40418362057c02041c38486202456d41b3800601a4530419d8aea06720d0c26f048d066e06b8244832b41f41234189800201ca0bfc9ef081a2f220b3c6150c72411c40c402d9dc600b473f414f80021692012c6cb004901be29e806e80a700e4029413980aa24ca09bc1c90a2608c2090c00123fd0056001801481bb112431a40d983d20802046c3ad066901fe2e1840880df14d4219406b883210346884061838e132c04d8d5307f9013663d8c770a4e10443de402b8fee18dc45189e8804f07040e181c513b90056013906b0056091c11b806900fe009c0158247046e08ec00a8001009a01843d88021019501361a0877b01220a8c0c4402b8056009c123823b068204dc00a8069018216c410881eb0e2e013427885c70c9e29143578729009215bc2c8868b0d3607841fb814f011a423c57b8bf70fca2ec2026c0270056091c11b8137009a1e4c26d848525b62152026c48504c500ae0138247068208ec11b802b009a01ac35f806f026e01a42d881eb255a21c439c84f10b6e29140f0814f074d01be1238341047608dc013802b0d360134035c2bb255901360138015009a01bc2cf405f881e328a026c24700560372023c899102500ae013824704760d0403485b1000246a406792dd00ce1a6c01586cf0d8e21cc3bd87030762013409c879c805701a400082472352019c96e80cf072a009c11b823b01620d0409b80150056351c02383b1009a403403b803900be01ac1338195112101ae03c876e80bf1c6c0cd829d04cd011e00a80690002091c8d48067026e0d0406792dd0056351c11b82e709dd00ae0f580d90241009e1238237068204dc00a80690b6207ac24f8027000246a406792dd00ce00ac023816706a5011e0f5887301f61812015c069048e009c00092dd019e46a403580470b9e0d0409b8015042205fc0d0802b00bd05fe03381eb05f2059e036817f01b30a2417380fa805701a452280d8804f01ac09b8069048e011c52285cf0b62127c11b8015042200ac01392b100be05fc06cc0d90366059c522901b0e262fec57b90d919da2fbc1f98bb08367187c5f4417f85f20a4403640d980d2291406c8167811a2f145df816321422ef206cd01b0e26422c5fd8af714be1e2c86c8ced21b6049c3ea8bef17621b64561405f9706456494a4027805601ac09b8247008e47642af90f50b9e16c424f8237016207ac06c92d7042a059c8509115007a3d84956842500d229140468b7d09a20fcc21a86ed004e017c1b78383090a14fc4328fa5246e11620b3c24723b2157c03585cf25ae0854015813700d2011c52290f5085e08ec05880151492059c46684510dda10942688453024e10dc00c87a3080a0dbc1c4845b090a1f6429f87911f4a178a0b3c2470b62127c06ec2372559036602385b1093e091c11b813701ba091c2d8849f046e32dc035813700d2091c0238a4523b2157c2e780d900ce426404681b3211e2fdc8928be281b3085496b402b80d6011c2e785b1093e091c11b81370056036406e843f02ce1a8206ed2ad119a1bb4447865311aa2bda06cc43f1ec201ac2e791d90abe0fac12392d7042a00ac09b8069008e0f242a785b1093e08dc1168015018207ac35091c314920fb406c820703e6082c8bb80dd119a1bb40bf84850e1a185c19a875283e739ec2b383570f2a1e5c3b287c5083e217410481f2840f39cc1f683c901ba05fc77d821103d637c43cb87c5083e217458490870e1a01b206ccf051d0a3cec02182070e6d00ae03591d90abe16c424f8247046e08b40608f5525623a0c781804322ee03640158ec883671bb431b8319170d01ae22385cf002a04dc1238237008e08ec12d821f0b62127c03481b3090a181403541b3848e111c00a8137046e173c023823b04b6087c2d8849f00d218142238a450522137c03692a50365087e0348001235207bc03384471a8e087a023c5cf09d6173c8ec855f21ea091c11d80b1068204dc00a92d7042a218c1b581df00d207ac00092dd08de45240f087a302d2011c02680fb0aca19aa117c2bb1061087e3cf806d1e550606276848e82bb11e4281848e826f16c40eb8181026e057486e920f064e111c8024137830213ec10f80b100d206047fd908503ae00542d8822f0d7e21cc02381370042123c11d8820843f060405880691ff6075c2d8821f045e21cc193804700ce1d54234823b0ef508be0eb85b12169087e27d81818b62060410f85cf10e613e40eb80b101a20d042e981d700020134805421f83ae16c42e784f9216906062e791d909f216e42af83ea802b005400083790aba01a42d881eb232a410c7fd91d90c921b2c35c86c3045e1ecc1bb8629030208ec13584e28303087c63f8449030108be7fd86830c4208ec45340158b6207ac117849f1ff61ae4361816d002a1eea117c22f0aba476432486c30d7246547fd80690b6207ac341804904d61ecc2bb884309c508be11d8246843b15b46a2882d077d083e3a78fd7093a0672102c55f003e13920ffcead1e2a089479741ef8002000c94180030002) (ReplayFast.packedGroup 6 0x341b1806b1f42355c2f381b10526000c1bd8fb922d6065a035c01f08fe121400181bc803f003400f806b0496088a00fc06b001a007c92c81f280d7110c0068483090211fc035906f0dd607848ea808319a634b41678ab48107102c5568ccb059e344a035c00d049611fc041806b1426102c50d408388fe104a01dc0e317ae08c45fa402d9de63e0c7478f870b923e22009c3251aae115a006c443071a157c1b6800d002600b4333803b0c160c0a01dc29708ca097c3a782c2805b08341c6844b25e60bdc21d84490076064c041802d04fe1acc0cc40839dd20b64757819907b63d3a016cf8b01063b9c749855102f206641ed802c81070a140bb855103323ab41ed8f4c8077064c1a5855f06da003c7c5803b1d563cb47728f571eaa43940b980d70c2615443a381990f963eec216849108a6108c8488f451e06020c1d281e4841b10ec7a8843b1d5210ec10683db1e91083617b843b1ea60c2c1c6820d178d0c2e979830188763a02016c02d1dc60a1479541e583ca1cb217bc38d0ab615bc20e859d001a11cc89c42ef8b9e43d4217863285b71bb488742bb85be1522158c1b10a8d06ae0d582d30b961b0c02441ab80061714305826f090a06aa155c60b03410aa664b8e7084ab005444d41ed84c2148c002411b8f520e2c2bb811a82b721ec1e6410382060324001837b02b607b412a8669055507b608180c900060dec1ba415b8652182415440c982061214064832908810326081815b01921c1a0adc6490e9213ec06540c98cc2171c2df85c50206192400a80c90e520c2c69087c70fb90326064810303d207b4011873306520ee2081c2b109f6056c1bd8813048e093c15d85e9079e3e7408142bb81f6032a0adc81301f6056c158c3290cd5056e27d80cb02b60a9e0068017085610a20adc1d702b6064a0ecc5e90e3207641e7419da2d60bfa0cccb2f03322cf42428b5481ab16542f3871d1f3e091c1d7840306fa03542c386ef0cd204b41c9819c853f17b42f8822d0142168c3f1855d0d810a0600e8af0846313245f742078aaa0d7a0fac6470c7a0fe441041bf8d361ec417a418583ea279a0b5c55902da166a0b3c0c71fbd043614d8579040600641184103840e0a9a07dc6cd0d9611340c9408d845a02841fc40818d721b0c18082da807b0ac4244810c800b00142d78003007a0f0c0b5886b062100f600283930329001609685af0ba202048b5917b0376180c1cf80b900ba182c0138005007a097c2518ff508fe13fc24383230cd500f605c84650fa619d41fd80fb030e0cd42238640804f1bcc15d40058b5e000c0968005007a0dec040839f017201748bd802708c20f7437e83bd0b31009e09685af000a06ec228400580060dec301812d0b5e02041cf80b900ba182c0df843f011a00147d881850736047488a802709720b2428f82c10205009e44b8f4a800b023409685af0ba2153c04081bb05f20cd4198802704da0a0488a918d05ee1a2c23f8005053e3ce47418f571eaa059c78f429fa1b6402459a8a0d185e33dc34e8cee811b16bc04641bf825a16bc040839f22d606ec246847d24920fec0df826b011b3e6c1798873011906fe654803d037e0cd41988605051a190416f833c8343180c0d08195053d012e979804a853f0684070800306f616bc35f82eb078621ac00b826701ed0a3e1b680b883431704001837b0b5e09ec28186bf11920bac3678fab05de1b8c1fd81a1231a03da0d0c6cf0d7e1704001837b0b5e09ec28188c905d60bbc3719115034106ee2ae81ba843b0c5c287419d84ce02e2047c55507c220cc3cb85290ff5022e045808e81f70a7c05c40c980d20c9c00091a925ba03240eb8003033a0a0c10e828f0b5e3e6c07d920f0b9d08761ca8069000608742e7419d864e00040348033064e01a4000832d0cd2197c01b86b7007200348d4819d255213e43d186f903c1067603480010cd2197c01b832b072a05f418e8b6d03de0f9c0ce432d864e01a40008a8686571c7c909432783ae236a18fcab90596335a080c0690006329c034800305960acc547401183aa01a408080108097012c19342e785ce006a185c1d70002236a16cceaf02ea3d5a0d1c1a3140231ac63e884f18ed08267a6867d1e9d024e08b867b07c5012e195804b00020cb2025c0930f2a1c9c025409386160cac16c404b863a024c1978393041212a47828f4100960fb48c7831e8413121c1974093848e0cac197839320fa121c254918f0126082477f83ef15760b2c66c432f86560cb6444929886570f24979832706160f6418e4327917e3cea18ec8b91e010c4608b84a886173ab41048e9884933ab437d8f2e80830924020422f849208ba05ac2490169023e124808e81130924044430184921b2217fc2490e750a5e124829685fb092427942ef84921cf2175c249107d0b9e124886681cb092407242db8492136216bc2490eb1061e124818685a709241b342cd849216ca162c2490e550aee124872e85470924162429d8492124a13dc2490ef509de124858e84df0924425426b84921d12109c2490425099e124881480170924005426384920dda12fc24906e50956124837084a309241ad424d84920d1a122c249068908c61248276843f092412a41b9849206e20b6c24902d904ee124813a81f7092407d40a9849202a2024c2490091086e11f92d2842b)) (q (ReplayFast.packedGroup 6 0x86c6d480030c1601ec0dc83930016031400284850227091c03f8812818b1114001807b0226112410d81e907d645ac17f8d448017086c00084a92326085402881930226002c0cc80c5045e0b4415c8167025e09fa0b3c1e9182e31140b3819c825f07c40bb81791d2503160c9802b025e3a7a005c21b089215741f5800b0b5e03140d5412f832600ac5bd819903e205dc7494113800212a4224855d0792006c2d7918f0c32082c2e8400b842a064c2248001050e18840288189005212a48c98da903d215741e4800b07d616bc2cb85cb0ac217d4089812f02d218ec0ff818b0c6d05a678587a50c6d04be2248edf1d3e04bc0ff863b1e49044e136844902263b7c74f812f03e207fc0ba87e90aa605a41a441138326044c0ff82490c6d044e0c981c70c6e1e941a486770225071e13681f11e16154c1a481c71d26089476d41c782ee05a61688782825f04bc796416783d21b0c35c816703b2093a0b2c6b900a21b0c13380c70d9a1b2c2ae814f000601a42f2906f02c9053e02886b90d86099c06386cd0046157403d8859027f150c3108878817b02f4226844500960a0c324865701f61b3409f807b103a05340a284dd05ce066209fc0690ede316205ec445009600ec05e800325b63d2a05ec04b0076111440e8f4a8117000c025807b00ce46042ae8489000616bc24c83c500f6052c09f800300c200ac40e8ed680cf1704045918f118e16bc2e0808b078a1a648c78067017a02e4221814e8117000c007808b051d02f60b48117017a441411882f4829f000c0a740bf86f61bbc2578123017e045a0d0c1b90b2d053e34c85e7163a053c1dd871900920dec32185770c9a10120a7c71903421b42095c89f1405007600e848317f1002600e800880c30bb400ec12b05c62e140308513029e2ff40958afb038e074c25d84cb052a2f7484c801d17cd074e289814f0a7e2ff40958afb038e074c3fa851a83a71e448258bc280c32ecc0a78bfd02562bec5c281d300c22f720e9c12b15f62ecc5c28309029e2ff446984f717861db43c7878517a20d840e983f517ce103c33c41d38256144c5f982950ed20e841f5414f800627e40958afb170a17145ee8417099617ec5e1412b829e2ff400189f905f6105c5ee82f7029e2ff400189f905f610445f3841717ba2f0c0e98b8504321e3c11387f117e612fc09542fb97862e1417d830a829f17d41278bc3170a053c181830b8ec23002181c0690191053e0018bfd081e2f440a78be685f72f0c3d7803f170a0c3c84742ed85da2fe217bc5c518010bb623f8bd085c72f4423f8afb178630045fc88650632406a16cd2ed17210b2619081c7099a4b2436d8c4a85870c54847422f955612146a2420b8e32091c1d78393041602e20fcc6690ca20e1a0e8cbd917be00ec2668d230331023604692aa8377180c304825f0afa1a5200fc0630892007a06dc9f117b22f7c01d8bd703a21a3417d401f8896007c06d81bb0abe174430492f30876110c41a802d186e135497841bb8896036c23f801f0c1216ec301822f058627fc0fc86cb03750b0e2fa88b705d60b0c41a831d108244a2161c2f908cd08be06d847f003e182411782f90fde0c74233422f8c1217d445b837513fe129a111c193018506ee0dd80fb044507e644d81f91815036e2af913f003e18240318835178d007e00f824f0daa157c90a88d90fba0b0c06d91630d2a08bc41a42c380020a0a06dc24f0b9e1b543a78205048e02c40348bdb16f62edc5ea8a570bb6072c161825517ca4a6c00080da85870be4367880f0e062f92155d16b0f650a5e1718732850b191c461424d8e2e193c024424b8e3a198a0f2c06d066a0792122c1e103dd08c62d785d10556173205ac6090169088e26e8198841b145c6ab901683e728d49658404820b2e440828ce71dbd04be07984bb02ea04ba0b1c35303ca2f341f581f31e56088c03d8a550182000c0f781cd07ee0ecc1868bcb02c62f4a0f9c1e503e60fac1a9820d1e56088e034841b0b1a41f428e420d86a615742d7807b0182000c79581ef07ee1bdc2f78583150d07ce0f281f300f6000c1a98bc725b632320f9c1e500d20d4c40e8c8d178d07960f981e501fa10ec22584490732235c30680eb026a1d32075cedf09020a4479780eb1e61068e0d18c0883e7079407e839908961124141855f0072008c00185bd0c16146413c82911e56198c026848322f2178462c41e587321834465413583de448a029c13500a5035e2b780d6811f19f40474189831201da0ded085179906960dc800a832f15c43048397253d022612690430112019c11d82ed1179060630183ce81ff13dc07f802500d22a1a07fc0ff048a1af43628025032e01a400181730ce60602073c0e7112503fe35e86c5004a065c03480030d9e1b2c25d85d50b46090422380ff04f200fc44192cf09da0b220cbc0030aae485404141738b9e19a41518078820f4a0422f40e3a3f60a3401f40d7872215a204bcb6d201d020e0f5816d0b3901ae083818c80c710ec221801f00d6020c0e484830902437c0d280d703923ec48ea800300f605fc0718063142e28744f3870f015627f2031c40d167e34345568097098a018c73740e39996103450340d78756003c9744083803e110c21d800d1aae179c20281b101063ee40964083803e00346ab85e7052501ae00f84430876) (ReplayFast.packedGroup 6 0xec4fd8bfb082e41545ff807914ca2f14167860905820c4c03081f9173501e62c582f9111d01660018826808300c40ee847f0082133c57640418062077401cc47f17a500c601c803100f212ec02c807b0d320f24127871900821b443f086570dad010646787190d3217042dd8231008241c4123860302a606c443980c7048501ee0348a5f0382000c5fb83c9177e2e0495e909301361e2c3c787d50eae1ee403e815102f603cc07a8b970cae090403f806100f6466422883a106aa018c1ef407f8d321c5c0da815a80fb000c5fb90930f161f540348a5f0d323ee4212843100f62fa403081270fc2008496d845d0dbe433203dc425086243cc5f4407988fe2ed42418a5509020b3c030403980622bdc23f8aec8063132c01880790d3200e457685c10b76221c12f84850cda0af201cca3907922be420a807b15da21b45768af9039a221c093828100021d3c01c820f23ae0e7c36f82ae80f72be420a8a39039a0f244f18aed005604540928af115c611c45798127116a1b7c08340798996121c5764077872602e2039c1cf143101be13a8b9080a31c5c142404f8dce029a025c2cd02b1011e00180c88083152c03740398006081201bc4bb02a9008636680208037150c17e401383d204c2004c013003600240a582150c06091c01b8001202a0f042d884a9044212140a58001006e01cc02782150017011c33540098026121c00980010016006c1ce8393048e0ebc01c8485001211fc123866b1026113c146825d00fe27cc104403980260e4c00d800b048e180c000837b073a0e642428487007208f4335881305220a340fd82eb0c82097414c818700fe07b43b8403980260004243847f090a0e4c00d8247075e0e7418e8133055a1044227401d866a0274198401b8112004e0c8801b0026000c03d81450c16180c123800b0906122401c804119d601fc025801c8083004c001807b091215aa01cc22d0142150c29a813b0cca1f9c445401b8026000c03d8247047a006c04984bb022e014403b86030c16002c0138145029a052c24180392026099c29e85790d7a0b94119807d04f2039a01cc247047a08b405081fb030200e4094818309f20a440e480e91e5500e632082c68037004c001807b048e08f408b860300a2182c00580270a3205340a584ab08a21d6c83e80850a4a11d4020843701da08e425684a1003604340e481990fce038c288812b1dad004e123800b049e01a400a80cf019a46a400980bd00a2477410a92a9007201e438185250b9e43d4373901308a21d6c0f087a30d6e128427e80df028203aa03cc24f002603fc2908078817b004c12780cf002a1f74375852501fe01e684e85ce8027093c00a8247017a004c18e880903dd004e12780690016085405f8511002601e407f90f5202613e4320833504aa050a03cc013049e02fc03491dd0072014495482152352091c11680a100160fac06286f308a201e412690f5202501e600586f300d2085400a81fb00f2382c0f08fbf0d6e190427e80c2818b01a4247845123d6118411a4013849e01a48ee803900a24aa410a800b0b9e458c07f901302e6118c13d8012817f01a48ee8039019e01449548215019a0054123800b048a07bc7d5875b00ae17ac3d485af01be114412d8690817b093c00a8069001602f402891dd042a4aa401c80bf048a07bc96d875b04b6114205fc24f00d2002c00a80bd23ba00e406780512552085496e91a9019a091c28880bf018a05cc03c80db05ba046206dc291051a190406f86b703061e8c23d81e0818b082403040bf842a08b405087a7202614c429e90f50e52043c33540bd849e01a43ee85a3091e01846939022813b0b7c146408d84e609f476e401d803a01a440e82088117084c69086b50d0209ea01acee904e23c8a009c2910cd5002e00584830016004c045844925b201ec001803481171b2c38190fa802711fc005c4490026002c0f18035888a0bba005c0130d861ae4005839d02d5002e36680fb0d96004c005855d089200d41238089235201ec32b8015019a20244178243038604d43d18163053e0c748f5911503b50226000824e806b1ab4009c00b0c1200d4009848701121b2c033843d233202f2044c003006a004c24386090016157422484450ba2022c02585ad0036207421e81d11e95004e01a800306f61824005855d089201ec3018393088a06ec025867f00260d0c32b8c588027157431785d1087a16bc61b801b0026036a01ac00306f61824005855d0b7a00d403d860b0c060e4c0dc81230a06044a01ac6030912000c2438499095600d41bd85bd0aba002c3328145029a052c2e2843d0c1609bc001837b0c1606841f385c50a3a02247df86a11a6e445429c924a81130ba483e8577011100d622485fc8017023401a8483001502362ae8051001603140348487029e122474440358016121c005806903d211240a78035088a182c1774035806a002c0348499029e014403b855d018a36a40f48449088a11d406e82ef07d6424429d8579018e027405f87a2806b002c034814f00a21574062808d029636a40f48449088a45ac15590b304061a542cb81570e4a10f402b84b1003608340d68f4b1e6a3c74771846d006902761d9907d0d4e02740fe40c583d214f409f82028017086c22280c50d861b3435c81a5001609440b240c5888a07a422482ef088a))) (q (q (ReplayFast.packedGroup 6 0xe7c0018053001a1714009c0130e62175c2034013979202945e98359176a1c243a1400d979202945bc800306f62f1c0088099006e2ed41ba80610e1e1d0c0b781bd256d001600280130c16180c0028593001202e403785bd08960fa41f2843b1072009c006802502760984131825309661a9c16f82d480530134415401387260e340094027804e00140148557072201f2014c009000a00340018013071a01bc21d83e90896164c41c8025255a00a4132858d0a2202140164013802602e2013c005001a112400980b90726180c30591a308e609ba009c6270b25001600480050bce000c027860b00e215ec02e90911fbe0ea47d585eb0ad2009c23281570b86012c45e80130292186a009d0910af6182c7d581570b861ea409d846504be000c1bd85eb0342003409685af00ba3f7c0278569004e11ec15d829104f2004c0154071817201bc1f288ca809f00342ab8607010601e42d6829d052e3eac05c844b00490016305838d0172003401a917b06fa179c001837b01aa232c09c8fab010e00140d0804f04da09e42968f9500b6467c14d82f305ae09ac12b404f806a0034002838d01723eac1c8873500560e04009828904b20a4402d820080270e0403680130cd500ae006800300c200ac14882dd172601c43a983d90c1d00ae02d802b05b6183a006c00306f617042e287190b76003402785e7001202e402e88770421013e2e2800d009e01ae00480b8809f17043e9887704bd013610e8500800b00d4002403f806a1824125861a806b182c301860906c216f42e1800306f600e401a8485007e15ec7d588bb0cd500fe304836100ee00e201ac3610c1200e403b83610c1200e430586030b7a17142e1800306f615ec02e80d91f56054c09c804f0e4a046c783861d07c606bc0d383e7076e01ac1988288804b00fc224828d004a1824014c06f0e42427c241806d066a07941c08104804b00fc224828d006a0d54012804d00aa2e42012c06f07ca000c224828d006a355c1f1802908aa0b64012403f8452112414680350abe0d540f190510b9e10bc8ec83e90f5a020403484e501120dac210803e8113149c11180551e960ccc042cb9b172e12fc5ca40818f5a173c1f4855f23b24144224828d006a020474382f101d2064c0d140818452420203fc5c500dd00d6224844b0069006e83e801a8017155c005407d8ade134c1b2407b805e0d7203ad2250bf101be224800e80c71964956405b9ba20c9c02d402783f617a415f863f004e1574392405b849e04742258dd1022202e402d84850cd5016e84884730cd5015602a80599e6a4a440cb883480ab3cd407e80750639014e1cf89ee804b002401240298732232c0294025801e112c1548e6b07d20f9473e8e711d06034c180400f8886018c00792f30896007c006855f1d1e39b41ea8e8b04620384012400f801e112c031843b1e9a3d3c7a485c91dc5003e225801f072e10ec221841d00c6003c0148f4f1e923a9c7718f4b0a2204f41ea819b1e86124421140518d0a182405a86ab010100ee05d80b702c100de5bc8bc7176a27bc5e98bc902fe2182012cf2b113600da010c1f70d3601b200ec6b900a1006e0fe805503e500661278bc1003211fc5e7401980322be45fb801b15062ffa00dcbf700322be403492c1203600442608bdb17e2189434c801b0f021f843248717090a193c04586888037006457c81b3039612ec00d8bf7257e406a00dc4eb09da135c5ed8bff17e20c648524019803200ec2e740198f0213e400c8121179d00660eb81b1015a02bc084818c802f14cc2a185af07fd002e41a87c72521000603e800100320d841cf80150006002c2bd85730fb9002e00080190f6207141b08485002a002c01285c70b7e00840db80230c8605c40a98091019618b41e9843f01de0162005c001003201f41b0839f08e20e140eb87b1038a121423f80150006078c00d8331066a037400586f10d4a0074223810b023e0fac459837f002e3efa005c33100061c8c03488b1067a002c11f91508037000c0f1842f0002006403e8361073e11c41c281d703521ec4242847f002a091c00d83cb047e40ec1f3859701f2016c03082db028d016e10b809f0dba185c2c281fe8037000c217801500d220243da82430716172c37b86f1054e157417a807e803301bc001807b00fa00041cf855d002a0b4c2e791630e9e1efc15186190b9a485412886c30d9a139402d87d308ca006c150838b0cae00640df826880f71124037c0030b9e12143a78001002a01a403d87b11ec201bc8038091054a01fe27a8c5880fb01f403f86c30d7205b40018fdc80ff021403e800100fe00947b080cb090a02441528058810b01ec03e407f80fa09042ab807f0b2207ac37782c480ff01f41208015000620c43ee407d8aae000c87a80f120a207ac7e4407b80021ec401040798ade40ba037c0ff019501660348c58808330c435686d2806b023401a403980120e7a008c0410072004401dc069008d004602080390206010401c84bb0eee12ec01c804103aa044429b8011048e093c2f48719210a087c01d8487102e01ba01dc041007212ec08890ab195212ec123822d01420ac4127803b108203da01dc4bb05c242aa01cc039099200ec02c84851799016601c84c900762f3401c84c90076121c227403b80b2093c8568040807300e402c80410792) (ReplayFast.packedGroup 5 0x2495640178012000c031401385960acc00380690f820402008c06902b6001c00182b50c62040415c805e8017306c2078c18800f002c21f80090022002c02d80071e9a008c0d68f351cfe00bc00b8f4900f611343cd8f4f1002023c3098f990d52004a008c0071e9a008c79a80091cfe005c06083051e7d001e12380511e9e005c00580231e6a000c11680111e0200641c880d70b3e10fc33b86870d0205f47a48007051608ec0728f1c8033002473f804300463cd401780c100ca3cfa008c237000f008c79a800900a23d3c2aa8e7f005e005c00580c1088e10fc7a58f490022081c3ca87cb0e6e01447a78613000e01142168f3f08a60e4402b400b804a00240348019008e0074000801f001603fc01882b6803f01a4325401d803200942788247045a02840348003000200542df80ff0b8e057400e83070cae09dc148401d848e08b40508717003a1d2c045800e8033091c058800900463cd43e480250032000c000800b0b9e0f248ff82db176a072c00f400d80020032012c009004e20d40348029005a29940348a391496006452980250e2613c426d822f01562972016c009004e20d40348029147201a452580190592297c015c1df0012236a014c009064d009e03480270afe005c00c8069149628e452983150bfd009e08180b4804b292c51c8a530586297a011c44b06aa015403480011dc6008c09e8a548047002473f401f901e01d42ec82cf02bd00660018019002f0024005c0010006002c41a400f81960c34011871701521a242b887dc800b0014127400d8c3601a4006824e800b18240068005007211240048609001a00d4002800f073d003630480170012007c00285c5048e41f40068483004a0c7c5e940258b8a0014123907d001a120c0128b2d147e0b2c57640258906009c0128bb4804f120c2e2834f000640a43c4876b004a1cc41158b78804b1204019400d801a000c0c285011056163428790290f1e1fc42958a19012a079a00fc017003e005c2eb8003001a001400480270c0600942e2882b06f616f42e1815d04be1a2c09b850f0052067c317803e804f044404b402580060dec01d8404803f175c2e2800d000a000c25d83e709ce355c6b285011056143c01487ff0d1a01cc86d4017802e120c00b84810c35005e002800d0392005c8b585e7080a01bc09c806a802f003400281c90bce000c106829306f6005c2e087190d32007c024806702b9007e002907d00060dec00b85e70b821a6437a818e801b00340028194802709b419a8894801b00240068355002600d400f800f00aa00442228f4a802700341aa800300fe01bc02c801313dd00363048835000a)) (q (ReplayFast.packedGroup 3 0x2c5e640078012000c005802b000e000496d8b29001a2ed4123901b21422342006c00b256e0026004800b0056001c00180b300022ca2005c029001500260eb800901a1002e0158007000600640088041001a3eac00d831b0572002a006c00d0022002401e882d002e0e040098200802f00340088247007a20b400c81fb0662005c6a48259035e22c435186e701450046006801900560044004801d0702007c41680130661007e00c8009003a0e040f48669066a091c3a486bb03e9007600c81e9005600340088669003a01b4010874903ea091a00ec009105a2214009cf611a910046034815b1f56006c00980108033) (ReplayFast.packedGroup 1 0x280070006000435a80ff00a2000c000801501161ad42ab800f0b3d001e000802b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28119 : (runProg 6 (evenMask 217) (s28119,get4 s28119 0) p28119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h28 h36 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z4816 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5312 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2886 118),(R (R Z6200 u18 18) u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1320,Z4976,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5550 u36 36),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3105 108),(R (R Z6758 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z486,Z4322,Z486,Z486⟩,⟨Z1504,(R Z5076 u86 86),Z1504,Z1504⟩,⟨Z2401,(R Z5755 u36 36),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,(R Z4548 u96 96),Z695,Z695⟩,⟨Z1808,(R (R Z5204 u84 84) u86 86),Z1808,Z1808⟩,⟨Z2654,Z5939,Z2654,Z2654⟩,⟨Z3594,(R Z7802 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),Z4868,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2053 u36 36),(R (R Z5353 u36 36) u86 86),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2947 113),Z6272,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨(R Z1388 u92 92),(R Z5007 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2328,(R Z5599 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z506,(R Z4380 u96 96),Z506,Z506⟩,⟨Z1520,(R Z5127 u96 96),Z1520,Z1520⟩,⟨(R u108 Z2492 108),(R Z5780 u36 36),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3298 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4606,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,(R Z5238 u84 84),Z1871,Z1871⟩,⟨(R Z2699 u84 84),Z6015,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1174,Z4912,Z1174,Z1174⟩,⟨(R u106 Z2168 106),(R Z5384 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2995,Z6555,Z2995,Z2995⟩⟩,⟨⟨Z353,(R (R Z4210 u84 84) u96 96),Z353,Z353⟩,⟨(R u28 Z1406 28),Z5026,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2352,(R Z5666 u36 36),Z2352,Z2352⟩,⟨Z3213,(R Z6989 u70 70),Z3213,Z3213⟩⟩,⟨⟨Z593,Z4438,Z593,Z593⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5151 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z5812,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R (R Z7262 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4704,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,(R (R Z5265 u84 84) u96 96),Z1919,Z1919⟩,⟨(R u118 Z2790 118),(R (R Z6074 u70 70) u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨Z1274,(R Z4934 u84 84),Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z5524,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),(R Z6652 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4266 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R (R Z5057 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u106 Z2380 106),(R Z5723 u96 96),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3243 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4506,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1749 106),Z5184,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2594,Z5864,Z2594,Z2594⟩,⟨Z3465,Z7693,Z3465,Z3465⟩⟩,⟨⟨(R Z810 u96 96),Z4749,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1948 u54 54),(R Z5287 u84 84),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z2826 63),Z6147,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z979 28),(R Z4850 u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2032,(R (R Z5330 u36 36) u86 86),Z2032,Z2032⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4126 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4982,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5558,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3119 u92 92),Z6835,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4332 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1508,(R Z5083 u86 86),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5759 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,(R Z4556 u36 36),Z716,Z716⟩,⟨Z1815,(R (R Z5212 u36 36) u84 84),Z1815,Z1815⟩,⟨Z2669,(R Z5956 u70 70),Z2669,Z2669⟩,⟨Z3615,(R Z7829 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R (R Z1100 u24 24) u54 54),Z4878,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2096,(R Z5362 u86 86),Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6328,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4172,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,(R Z5011 u96 96),Z1393,Z1393⟩,⟨Z2338,(R Z5606 u96 96),Z2338,Z2338⟩,⟨Z3177,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4406,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1545,Z5135,Z1545,Z1545⟩,⟨(R u49 Z2515 49),(R Z5784 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R (R Z7240 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4620,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R Z5245 u84 84),Z1892,Z1892⟩,⟨(R Z2724 u54 54),(R Z6032 u70 70),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4920,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5408 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3003 106),Z6587,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4218 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u28 Z1410 28),Z5033,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2362,(R (R Z5708 u36 36) u96 96),Z2362,Z2362⟩,⟨Z3219,(R Z6997 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u108 Z604 108),Z4462,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5156 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z5824,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),Z4714,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,(R (R Z5269 u36 36) u84 84),Z1924,Z1924⟩,⟨(R u118 Z2800 118),(R Z6087 u70 70),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3692⟩⟩,⟨⟨⟨Z172,Z4074,Z172,Z172⟩,⟨Z1286,(R (R Z4941 u86 86) u96 96),Z1286,Z1286⟩,⟨(R u108 Z2225 108),Z5531,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3051 127),Z6691,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u36 36) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z5061 u84 84),Z1491,Z1491⟩,⟨Z2384,(R Z5730 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4516 u36 36) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1756 106),Z5188,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3527,Z7708,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4768 u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u118 Z1967 118),(R Z5299 u84 84),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2841 127),Z6168,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4859 u36 36),Z1023,Z1023⟩,⟨Z2039,(R Z5339 u86 86),Z2039,Z2039⟩,⟨(R u49 Z2914 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4136,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4989,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2295,Z5579,Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6870,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4350,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5765 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4570 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u108 Z1852 108),(R (R Z5225 u36 36) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,Z5991,Z2681,Z2681⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z4890,Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R (R Z5370 u86 86) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2976,Z6428,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z334 79),Z4184,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1398 28),(R Z5016 u36 36),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2342,Z5638,Z2342,Z2342⟩,⟨(R Z3199 u54 54),(R Z6921 u70 70),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z544 79),Z4415,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5140 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z5792,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7247 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),Z4644,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5254 u84 84),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6043 u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z4925 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2187 106),Z5429,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3007 106),(R Z6604 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4242 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u28 Z1414 28),Z5047,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2369 u42 42),(R (R Z5713 u36 36) u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3226,(R Z7012 u70 70),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4472 u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5161,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5834,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R (R Z7279 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,(R (R Z5275 u36 36) u84 84),Z1929,Z1929⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6108,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,⟨(R u28 Z1291 28),(R Z4949 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5539 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6731 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4294 u86 86),Z455,Z455⟩,⟨Z1495,(R Z5065 u84 84),Z1495,Z1495⟩,⟨Z2388,(R Z5745 u96 96),Z2388,Z2388⟩,⟨(R u127 Z3254 127),Z7148,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z686,(R Z4524 u96 96),Z686,Z686⟩,⟨Z1783,(R (R Z5194 u84 84) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z5882,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R Z7717 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z922,(R Z4775 u84 84),Z922,Z922⟩,⟨Z1984,(R Z5304 u84 84),Z1984,Z1984⟩,⟨(R u127 Z2850 127),(R (R Z6176 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R Z4864 u36 36),Z1065,Z1065⟩,⟨Z2046,(R Z5344 u86 86),Z2046,Z2046⟩,⟨(R u49 Z2932 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z263,(R Z4146 u96 96),Z263,Z263⟩,⟨Z1381,(R (R Z5002 u36 36) u96 96),Z1381,Z1381⟩,⟨Z2304,Z5583,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,Z4364,Z502,Z502⟩,⟨Z1516,Z5110,Z1516,Z1516⟩,⟨(R Z2476 u44 44),(R Z5775 u36 36),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4578 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1859 108),(R Z5233 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2695 u84 84),Z6000,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R Z4904 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5374 u36 36) u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2990 u42 42),Z6535,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4194 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1402 28),(R Z5020 u36 36),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2347,(R Z5660 u96 96),Z2347,Z2347⟩,⟨(R u118 Z3208 118),(R Z6983 u70 70),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z562,(R Z4426 u96 96),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5146 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5807,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R Z7253 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R (R Z5260 u84 84) u96 96),Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R Z6064 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4054 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,(R Z4929 u84 84),Z1262,Z1262⟩,⟨(R Z2210 u44 44),Z5519,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3013,Z6619,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z421 1),(R Z4254 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1471,Z5052,Z1471,Z1471⟩,⟨Z2376,(R Z5717 u96 96),Z2376,Z2376⟩,⟨(R u63 Z3237 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4490,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5166,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2569 113),Z5857,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R (R Z7291 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z788 79),(R Z4734 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1937,(R Z5281 u84 84),Z1937,Z1937⟩,⟨(R u63 Z2811 63),Z6136,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3724⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4100,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u28 Z1300 28),(R Z4968 u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 Z2274 108),(R Z5546 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3073,(R (R Z6753 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z482 u42 42),(R Z4306 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1500,(R Z5070 u84 84),Z1500,Z1500⟩,⟨(R u106 Z2392 106),(R Z5749 u96 96),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3258 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4538 u96 96),Z691,Z691⟩,⟨(R Z1789 u36 36),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),Z5915,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R Z7751 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z960,(R Z4782 u84 84),Z960,Z960⟩,⟨Z2015,(R Z5308 u84 84),Z2015,Z2015⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z6194 u18 18) u82 82),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z4817,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),(R Z5327 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6203 u18 18) u82 82),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4116,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1321,Z4977,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5554,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3109 108),(R (R Z6760 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z488,(R Z4326 u96 96),Z488,Z488⟩,⟨Z1505,(R (R Z5077 u86 86) u96 96),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5756 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7184 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R Z4550 u96 96),Z707,Z707⟩,⟨Z1812,(R (R Z5205 u84 84) u86 86),Z1812,Z1812⟩,⟨Z2660,Z5943,Z2660,Z2660⟩,⟨Z3595,(R Z7819 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,Z4872,Z1075,Z1075⟩,⟨Z2054,(R Z5355 u86 86),Z2054,Z2054⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),(R Z5008 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2329,(R Z5600 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4382 u36 36),Z512,Z512⟩,⟨Z1532,(R Z5128 u36 36),Z1532,Z1532⟩,⟨(R u108 Z2493 108),(R Z5781 u36 36),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R Z3316 u96 96),(R (R Z7226 u18 18) u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z741 15),Z4608,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5239 u84 84),Z1873,Z1873⟩,⟨Z2700,Z6019,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z4916,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5386 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z2997 106),Z6559,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z354,(R (R Z4212 u84 84) u96 96),Z354,Z354⟩,⟨(R u28 Z1407 28),Z5027,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2356,(R Z5671 u36 36),Z2356,Z2356⟩,⟨(R u118 Z3214 118),(R Z6991 u70 70),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u108 Z595 108),Z4450,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1630 u24 24),(R Z5152 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z5813,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R (R Z5266 u84 84) u96 96),Z1920,Z1920⟩,⟨(R u118 Z2791 118),(R (R Z6076 u70 70) u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3689⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,⟨Z1282,(R Z4935 u84 84),Z1282,Z1282⟩,⟨(R u108 Z2218 108),Z5527,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4270 u86 86) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R Z5058 u84 84),Z1482,Z1482⟩,⟨(R u106 Z2381 106),(R Z5724 u96 96),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3244 63),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4508,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1752 106),Z5185,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2596 49),Z5865,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,Z7694,Z3467,Z3467⟩⟩,⟨⟨Z811,(R Z4751 u84 84),Z811,Z811⟩,⟨Z1955,(R Z5288 u84 84),Z1955,Z1955⟩,⟨(R u127 Z2834 127),Z6148,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z4851 u96 96),Z980,Z980⟩,⟨Z2033,(R Z5331 u86 86),Z2033,Z2033⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6211 u18 18) u82 82),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4128 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1337 u92 92),Z4983,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2287 108),Z5564,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,(R Z6856 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z495 106),Z4334,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1509,(R Z5084 u86 86),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5762 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4557 u36 36),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1817,(R Z5222 u84 84),Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z5960,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),Z4879,(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R Z2104 u42 42),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4174,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1395 28),(R Z5012 u36 36),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2339,(R Z5607 u96 96),Z2339,Z2339⟩,⟨Z3189,(R (R (R Z6913 u18 18) u70 70) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z531 15),Z4408,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5137,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R Z5785 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),Z4630,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,(R Z5246 u84 84),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4921 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5411 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3004,Z6591,Z3004,Z3004⟩⟩,⟨⟨(R Z378 u24 24),(R Z4222 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u28 Z1411 28),Z5034,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2363,(R (R Z5709 u36 36) u96 96),Z2363,Z2363⟩,⟨(R u118 Z3220 118),(R Z6998 u70 70),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u108 Z606 108),Z4464,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5157,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z5828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),Z4716,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1925,(R (R Z5272 u36 36) u84 84),Z1925,Z1925⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6091 u70 70),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3697⟩⟩,⟨⟨⟨Z174,(R Z4080 u96 96),Z174,Z174⟩,⟨Z1287,(R (R Z4942 u36 36) u86 86),Z1287,Z1287⟩,⟨Z2235,(R (R Z5532 u36 36) u96 96),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4278 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R (R Z5062 u84 84) u96 96),Z1492,Z1492⟩,⟨(R u106 Z2385 106),(R Z5738 u96 96),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3250 127),(R Z7121 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4518 u96 96),Z669,Z669⟩,⟨(R u106 Z1758 106),Z5189,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2621 113),Z5870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,(R Z7712 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5301 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6170 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z4860 u36 36),Z1025,Z1025⟩,⟨Z2040,(R (R Z5341 u86 86) u96 96),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4138,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1341,Z4990,Z1341,Z1341⟩,⟨Z2300,Z5580,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z499,Z4354,Z499,Z499⟩,⟨Z1513,(R Z5104 u96 96),Z1513,Z1513⟩,⟨Z2454,(R Z5766 u36 36),Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4572 u36 36),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u108 Z1853 108),(R Z5226 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2684,Z5992,Z2684,Z2684⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z4894,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5371 u86 86) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2978,Z6448,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4186,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1399 28),(R Z5017 u36 36),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2343,(R (R Z5653 u36 36) u96 96),Z2343,Z2343⟩,⟨Z3200,(R Z6935 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4416,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1551 u86 86),(R Z5143 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2526 113),Z5793,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3335,(R (R Z7249 u18 18) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),Z4646,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z5256 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2738 113),(R Z6052 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R (R Z4926 u84 84) u96 96),Z1236,Z1236⟩,⟨Z2189,(R Z5464 u36 36),Z2189,Z2189⟩,⟨(R u106 Z3008 106),Z6607,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z406,(R Z4246 u84 84),Z406,Z406⟩,⟨Z1447,Z5049,Z1447,Z1447⟩,⟨(R Z2370 u42 42),(R (R Z5714 u36 36) u96 96),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7018 u70 70) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4476 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5835,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7280 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z4726,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,(R (R Z5276 u36 36) u84 84),Z1931,Z1931⟩,⟨(R u118 (R Z2805 u86 86) 118),Z6120,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩,Z3706⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4090,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 Z1292 28),(R Z4950 u86 86),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5540 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4296 u86 86),Z459,Z459⟩,⟨Z1496,(R Z5067 u84 84),Z1496,Z1496⟩,⟨Z2389,(R Z5746 u96 96),Z2389,Z2389⟩,⟨(R u127 Z3255 127),(R Z7154 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4532 u96 96),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z5195 u84 84) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z5883,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7741 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z939,(R Z4776 u84 84),Z939,Z939⟩,⟨Z1989,(R Z5305 u84 84),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R Z6184 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R Z4865 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,(R Z5348 u86 86),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z267,(R Z4148 u96 96),Z267,Z267⟩,⟨Z1382,(R Z5003 u96 96),Z1382,Z1382⟩,⟨Z2318,Z5584,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4366,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1517,Z5111,Z1517,Z1517⟩,⟨(R Z2477 u44 44),(R Z5777 u36 36),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4580 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1860,(R Z5234 u84 84),Z1860,Z1860⟩,⟨(R Z2696 u84 84),(R Z6004 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R Z4905 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5378 u36 36) u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2991 u42 42),Z6539,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4198 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1403 28),Z5021,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2348,(R Z5661 u96 96),Z2348,Z2348⟩,⟨Z3210,(R Z6984 u70 70),Z3210,Z3210⟩⟩,⟨⟨Z565,(R Z4428 u96 96),Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5147 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5808,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R (R Z7254 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4694,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z5262 u84 84) u96 96),Z1911,Z1911⟩,⟨(R u118 Z2781 118),(R Z6067 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R Z4931 u84 84),Z1264,Z1264⟩,⟨(R Z2211 u44 44),(R Z5521 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),(R Z4258 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1478,Z5053,Z1478,Z1478⟩,⟨Z2377,(R Z5720 u96 96),Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u36 36),Z5167,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2570 113),Z5858,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7437 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z789 79),Z4737,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1939,(R Z5282 u84 84),Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6139,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4104,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u28 Z1301 28),(R Z4969 u36 36),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u108 Z2276 108),(R Z5547 u36 36),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3082,(R (R Z6754 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z483 u42 42),(R Z4308 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1501,(R Z5071 u84 84),Z1501,Z1501⟩,⟨(R u106 Z2393 106),(R Z5750 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3259 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,(R Z4540 u96 96),Z692,Z692⟩,⟨Z1796,(R (R Z5199 u84 84) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z5922,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7753 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z961,(R Z4783 u84 84),Z961,Z961⟩,⟨Z2016,(R Z5309 u84 84),Z2016,Z2016⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z6195 u18 18) u82 82),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z4824,Z969,Z969⟩,⟨(R Z2028 u104 104),(R Z5328 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6204 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1333,(R Z4980 u96 96),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5555,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3111 108),(R (R Z6761 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4328 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1506,(R (R Z5078 u36 36) u86 86),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5757 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,(R Z4552 u96 96),Z709,Z709⟩,⟨Z1813,(R (R Z5206 u84 84) u86 86),Z1813,Z1813⟩,⟨Z2665,Z5950,Z2665,Z2665⟩,⟨Z3613,(R Z7820 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,Z4873,Z1084,Z1084⟩,⟨Z2083,(R Z5359 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6300,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z5009 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2330,(R Z5604 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4384 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1533,Z5130,Z1533,Z1533⟩,⟨(R Z2504 u104 104),(R Z5782 u36 36),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z7238 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4610,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1879,(R Z5243 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2712 49),Z6028,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),Z4917,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5388 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3001 106),Z6572,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z364,(R (R Z4214 u36 36) u84 84),Z364,Z364⟩,⟨(R u28 Z1408 28),Z5028,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2357,Z5676,Z2357,Z2357⟩,⟨(R u118 Z3217 118),(R Z6993 u70 70),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u108 Z600 108),Z4454,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5153 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z5814,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,(R (R Z7268 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R (R Z5267 u84 84) u96 96),Z1922,Z1922⟩,⟨(R u118 Z2793 118),(R Z6079 u70 70),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4070,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1283,(R Z4936 u84 84),Z1283,Z1283⟩,⟨(R u108 Z2223 108),Z5528,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3049 127),Z6663,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4272 u86 86) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R Z5059 u84 84),Z1483,Z1483⟩,⟨Z2382,(R Z5728 u96 96),Z2382,Z2382⟩,⟨(R u63 Z3247 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1753 106),Z5186,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),Z5867,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4757 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u118 Z1956 118),(R Z5289 u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2837 127),Z6156,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z990 28),(R Z4855 u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2034,(R Z5336 u86 86),Z2034,Z2034⟩,⟨(R u88 Z2903 88),(R (R Z6212 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4987,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u108 Z2288 108),Z5573,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3127 63),Z6859,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z496,Z4338,Z496,Z496⟩,⟨Z1510,(R Z5085 u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5763 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4558 u36 36),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u108 Z1846 108),(R Z5223 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2671 u36 36),(R (R Z5964 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R (R Z5365 u86 86) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,Z6420,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4176,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1396 28),(R Z5013 u36 36),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2340,(R Z5608 u36 36),Z2340,Z2340⟩,⟨Z3196,(R (R (R Z6914 u18 18) u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z539 79),Z4413,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5138 u36 36) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2520 49),(R Z5786 u36 36),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R (R Z7244 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),Z4636,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,(R (R Z5247 u84 84) u96 96),Z1894,Z1894⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4923 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5414 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3005 106),Z6600,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4234 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u28 Z1412 28),Z5042,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2364,(R (R Z5711 u36 36) u96 96),Z2364,Z2364⟩,⟨(R u118 Z3221 118),(R Z7000 u70 70),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u108 Z609 108),Z4466,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5832,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1926,(R (R Z5273 u36 36) u84 84),Z1926,Z1926⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6100 u70 70),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3699⟩⟩,⟨⟨⟨Z178,(R Z4084 u36 36),Z178,Z178⟩,⟨Z1288,(R Z4944 u86 86),Z1288,Z1288⟩,⟨Z2241,(R Z5533 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4282 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R (R Z5063 u36 36) u84 84),Z1493,Z1493⟩,⟨(R u106 Z2386 106),(R Z5739 u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3251 127),Z7133,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4520 u96 96),Z671,Z671⟩,⟨Z1761,Z5191,Z1761,Z1761⟩,⟨(R u113 Z2622 113),Z5871,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,(R Z7714 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4773 u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5302 u84 84),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z6172 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,(R Z4862 u36 36),Z1063,Z1063⟩,⟨Z2044,(R (R Z5342 u36 36) u86 86),Z2044,Z2044⟩,⟨(R u49 Z2921 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,Z4142,Z261,Z261⟩,⟨(R u28 Z1343 28),(R Z4991 u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2302,Z5581,Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R Z6891 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4356,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1514,(R Z5105 u36 36),Z1514,Z1514⟩,⟨Z2469,(R Z5767 u36 36),Z2469,Z2469⟩,⟨(R u63 Z3274 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4574 u36 36),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1854,(R Z5230 u84 84),Z1854,Z1854⟩,⟨Z2690,Z5995,Z2690,Z2690⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z4898,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5372 u86 86) u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),Z6495,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1400 28),(R Z5018 u36 36),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2344,(R Z5655 u96 96),Z2344,Z2344⟩,⟨(R Z3201 u54 54),(R (R Z6939 u70 70) u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),Z4420,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5144 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2527 113),Z5794,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),Z4678,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R Z6060 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,(R (R Z4927 u36 36) u84 84),Z1259,Z1259⟩,⟨Z2203,Z5477,Z2203,Z2203⟩,⟨Z3009,Z6608,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),(R Z4250 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,Z5050,Z1465,Z1465⟩,⟨(R Z2373 u42 42),(R (R Z5715 u36 36) u96 96),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3234 63),(R (R Z7019 u70 70) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4478,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z5853,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R Z7287 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z785 79),Z4732,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1933,(R Z5277 u84 84),Z1933,Z1933⟩,⟨Z2806,Z6131,Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨Z189,Z4092,Z189,Z189⟩,⟨Z1294,(R Z4955 u96 96),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5541 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3068,(R (R Z6749 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z471,(R Z4298 u86 86),Z471,Z471⟩,⟨Z1497,(R Z5068 u84 84),Z1497,Z1497⟩,⟨Z2390,(R Z5747 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z7155 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R Z4534 u96 96),Z689,Z689⟩,⟨(R Z1787 u36 36),(R (R Z5196 u84 84) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,Z7744,Z3542,Z3542⟩⟩,⟨⟨Z940,(R Z4780 u84 84),Z940,Z940⟩,⟨Z2001,(R Z5306 u84 84),Z2001,Z2001⟩,⟨Z2859,(R (R Z6190 u18 18) u82 82),Z2859,Z2859⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R Z4866 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2051 u36 36),(R Z5350 u86 86),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2943 113),Z6244,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z269,(R Z4150 u36 36),Z269,Z269⟩,⟨Z1383,(R Z5004 u96 96),Z1383,Z1383⟩,⟨Z2319,Z5586,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4370,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1518,Z5113,Z1518,Z1518⟩,⟨Z2478,(R Z5778 u36 36),Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4584 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1864 108),(R (R Z5236 u84 84) u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2697 u84 84),Z6007,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z3986 u86 86),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1161 88),(R Z4910 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5380 u36 36) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2992,(R Z6544 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R Z4202 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1404 28),Z5024,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2350,(R Z5662 u96 96),Z2350,Z2350⟩,⟨(R u118 Z3211 118),(R (R Z6985 u70 70) u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4430 u36 36),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5148 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z5810,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R (R Z7256 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4696,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R (R Z5263 u84 84) u96 96),Z1912,Z1912⟩,⟨(R u118 Z2782 118),(R Z6071 u70 70),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4060 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R Z4932 u84 84),Z1265,Z1265⟩,⟨(R Z2212 u44 44),(R Z5522 u36 36),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6632 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4260 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,Z5054,Z1479,Z1479⟩,⟨Z2378,(R Z5721 u96 96),Z2378,Z2378⟩,⟨(R u63 Z3239 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5179,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5859,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z791 79),(R Z4740 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1942,(R Z5283 u84 84),Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z6140,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4106,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u28 Z1304 28),Z4970,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 Z2277 108),(R Z5548 u36 36),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u28 Z3086 28),(R (R Z6756 u18 18) u82 82),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4310 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1502,(R Z5072 u84 84),Z1502,Z1502⟩,⟨Z2394,(R Z5752 u96 96),Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,(R Z4542 u96 96),Z693,Z693⟩,⟨Z1797,(R (R Z5200 u84 84) u86 86),Z1797,Z1797⟩,⟨Z2645,Z5930,Z2645,Z2645⟩,⟨Z3589,(R Z7799 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4789 u36 36) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2019,(R Z5310 u84 84),Z2019,Z2019⟩,⟨(R Z2884 u24 24),(R (R Z6196 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z978 28),(R (R Z4849 u36 36) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2029,(R (R Z5329 u86 86) u96 96),Z2029,Z2029⟩,⟨(R u118 Z2896 118),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4122 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4981 u36 36),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5557,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z6763 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z491,(R Z4330 u36 36),Z491,Z491⟩,⟨Z1507,(R Z5080 u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5758 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z713,(R Z4554 u36 36),Z713,Z713⟩,⟨Z1814,(R (R Z5207 u84 84) u86 86),Z1814,Z1814⟩,⟨(R Z2668 u36 36),(R Z5955 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3614,(R Z7827 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),Z4874,(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨Z2095,(R Z5360 u86 86),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6307,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4170,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1392 u92 92),(R Z5010 u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2331,(R Z5605 u96 96),Z2331,Z2331⟩,⟨Z3175,(R (R (R (R Z6910 u18 18) u70 70) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4390,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z5134,Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z5783 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R Z7239 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4616,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R Z5244 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6031 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4919,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5404 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3002,Z6580,Z3002,Z3002⟩⟩,⟨⟨Z366,(R (R Z4216 u36 36) u84 84),Z366,Z366⟩,⟨(R u28 Z1409 28),Z5032,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2358,Z5704,Z2358,Z2358⟩,⟨(R u118 Z3218 118),(R (R Z6994 u70 70) u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z602,Z4456,Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5154 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z5823,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R (R Z7269 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R (R Z5268 u36 36) u84 84),Z1923,Z1923⟩,⟨(R u118 Z2796 118),(R Z6080 u70 70),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4072,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1285,(R Z4938 u86 86),Z1285,Z1285⟩,⟨(R u108 Z2224 108),Z5530,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4274 u36 36) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5060 u84 84),Z1490,Z1490⟩,⟨Z2383,(R Z5729 u96 96),Z2383,Z2383⟩,⟨(R u127 Z3248 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4514 u36 36) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1755 106),Z5187,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2598 49),Z5868,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R Z7705 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4758 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u118 Z1958 118),(R Z5290 u84 84),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2840 127),Z6159,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4857 u96 96),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2038,(R Z5338 u86 86),Z2038,Z2038⟩,⟨Z2912,(R (R Z6219 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z4132,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1339 u82 82),Z4988,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2293 108),Z5577,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3128 63),(R Z6865 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z497,Z4346,Z497,Z497⟩,⟨Z1511,(R Z5087 u86 86),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5764 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z720,(R Z4560 u36 36),Z720,Z720⟩,⟨Z1848,(R (R Z5224 u84 84) u96 96),Z1848,Z1848⟩,⟨Z2678,Z5980,Z2678,Z2678⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R (R Z5369 u86 86) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,(R Z6424 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4178,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1397 28),(R Z5015 u36 36),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2341,(R Z5615 u36 36),Z2341,Z2341⟩,⟨(R Z3198 u54 54),(R (R (R Z6916 u18 18) u70 70) u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z543 79),Z4414,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1549 u96 96),(R Z5139 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2524 49),Z5791,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z7245 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),Z4642,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R (R Z5248 u36 36) u84 84),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4924 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2180 106),(R Z5421 u36 36),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3006,(R Z6602 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z396 88),(R Z4238 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u28 Z1413 28),Z5043,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2368,(R (R Z5712 u36 36) u96 96),Z2368,Z2368⟩,⟨(R u118 Z3223 118),(R (R Z7009 u70 70) u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4470 u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5833,Z2541,Z2541⟩,⟨Z3434,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4720,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1928,(R (R Z5274 u36 36) u84 84),Z1928,Z1928⟩,⟨(R u118 (R Z2803 u86 86) 118),(R (R Z6104 u18 18) u82 82),(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩,Z3701⟩⟩,⟨⟨⟨Z180,Z4086,Z180,Z180⟩,⟨(R u28 Z1289 28),(R Z4948 u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5538 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6727 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4290 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R Z5064 u84 84),Z1494,Z1494⟩,⟨(R u106 Z2387 106),(R Z5743 u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3253 127),(R Z7145 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z684,(R Z4522 u96 96),Z684,Z684⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z5879 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z7715 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z917,(R (R Z4774 u36 36) u84 84),Z917,Z917⟩,⟨Z1978,(R Z5303 u84 84),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6175 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R Z4863 u36 36),Z1064,Z1064⟩,⟨Z2045,(R Z5343 u86 86),Z2045,Z2045⟩,⟨(R u49 Z2927 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,Z4144,Z262,Z262⟩,⟨(R u28 Z1344 28),Z5000,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2303,Z5582,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4362,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1515,Z5106,Z1515,Z1515⟩,⟨(R Z2475 u44 44),(R Z5774 u36 36),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4576 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1858 108),(R Z5231 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2694,Z5996,Z2694,Z2694⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),Z4899,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R (R Z5373 u36 36) u86 86),Z2135,Z2135⟩,⟨(R Z2989 u42 42),Z6519,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4190 u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1401 28),(R Z5019 u36 36),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2345,(R Z5659 u96 96),Z2345,Z2345⟩,⟨(R Z3203 u54 54),(R Z6960 u70 70),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4422,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5145 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z5803,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z7251 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),Z4680,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,(R (R Z5259 u84 84) u96 96),Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R Z6063 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R Z4928 u84 84),Z1260,Z1260⟩,⟨Z2204,(R Z5510 u96 96),Z2204,Z2204⟩,⟨(R u106 Z3010 106),Z6615,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4252 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z5051,Z1470,Z1470⟩,⟨(R u106 Z2375 106),(R (R Z5716 u36 36) u96 96),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R (R Z7021 u70 70) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5164,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5855,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3456,(R (R Z7289 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),Z4733,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1935,(R Z5280 u84 84),Z1935,Z1935⟩,⟨(R u63 Z2808 63),Z6132,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3722⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4098,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1298,Z4966,Z1298,Z1298⟩,⟨(R u108 Z2273 108),(R Z5543 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3071,(R (R Z6751 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z481 u42 42),(R Z4302 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1499,(R Z5069 u84 84),Z1499,Z1499⟩,⟨(R u106 Z2391 106),(R Z5748 u96 96),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3257 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4536 u96 96),Z690,Z690⟩,⟨(R Z1788 u36 36),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z5911,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7750 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z941,(R Z4781 u84 84),Z941,Z941⟩,⟨Z2003,(R Z5307 u84 84),Z2003,Z2003⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6192 u18 18) u82 82),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z4867 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2052 u36 36),(R (R Z5352 u86 86) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2946 113),Z6264,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z270,(R Z4152 u36 36),Z270,Z270⟩,⟨Z1387,(R Z5006 u96 96),Z1387,Z1387⟩,⟨Z2326,(R (R Z5598 u36 36) u96 96),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R (R Z6906 u18 18) u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4378 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨(R Z2479 u44 44),(R Z5779 u36 36),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4588 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1867 u104 104),(R (R Z5237 u36 36) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2698 u84 84),Z6008,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,⟨(R u88 Z1162 88),(R Z4911 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5381 u36 36) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z2994 106),Z6547,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z349,(R Z4206 u84 84),Z349,Z349⟩,⟨(R u28 Z1405 28),Z5025,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2351,(R Z5663 u36 36),Z2351,Z2351⟩,⟨(R u118 Z3212 118),(R Z6988 u70 70),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4432 u36 36),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5149 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z5811,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4698,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R (R Z5264 u84 84) u96 96),Z1918,Z1918⟩,⟨(R u118 Z2787 118),(R Z6072 u70 70),(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3686⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,⟨Z1273,(R Z4933 u84 84),Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5523,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6643 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4262 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,Z5056,Z1480,Z1480⟩,⟨(R u106 Z2379 106),(R Z5722 u96 96),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3241 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4502,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u42 42),Z5183,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5863,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3464,(R Z7690 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z793 79),Z4747,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1947 u54 54),(R Z5284 u84 84),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u63 Z2820 63),(R Z6144 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3738⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,⟨Z1307,Z4975,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5549 u36 36),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3100 108),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z485 u42 42),Z4314,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1503,(R Z5074 u86 86),Z1503,Z1503⟩,⟨Z2398,(R Z5753 u36 36),Z2398,Z2398⟩,⟨(R u127 Z3261 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,(R Z4544 u96 96),Z694,Z694⟩,⟨Z1798,(R (R Z5203 u84 84) u86 86),Z1798,Z1798⟩,⟨Z2647,Z5931,Z2647,Z2647⟩,⟨Z3591,(R Z7800 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z965 u84 84),(R Z4815 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),(R Z5311 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z6199 u18 18) u82 82),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28119 ok28119)
