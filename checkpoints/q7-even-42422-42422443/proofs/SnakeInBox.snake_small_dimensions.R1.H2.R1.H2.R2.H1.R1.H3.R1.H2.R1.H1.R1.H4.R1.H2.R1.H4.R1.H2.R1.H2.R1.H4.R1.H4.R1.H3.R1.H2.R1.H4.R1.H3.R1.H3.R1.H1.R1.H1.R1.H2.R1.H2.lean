import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s23948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878301994572759086) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 1008926169741606984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398212635) (lf 13959528543) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 882803388063383602) (lf 2056431) (lf 2056431))) (node (node (lf 1171595) (lf 5756068777307456864272) (lf 1171595) (lf 1171595)) (node (lf 135802102669479) (lf 860285395295158292) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 9002839845076273135624) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 115462680231996) (lf 3326245) (lf 3326245))) (node (node (lf 10182728842672787832836) (lf 9298140881439586730008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231119008) (lf 12818677796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 828743701471100948) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 10478164982626875818004) (lf 13825065032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 131405666967755) (lf 115455096930364) (lf 131405666967755) (lf 131405666967755)) (node (lf 13872528070710259515496) (lf 13959135268) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1080953530431176720))) (node (node (node (lf 1335435) (lf 1135014320695902262) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 9298140911126400680014) (lf 1433745) (lf 1433745)) (node (lf 51133398229021) (lf 134148203995228) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 1098976173398786098) (lf 8658034753) (lf 8658034753))) (node (node (lf 918820095555354756) (lf 119856431841296) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 66524816023577) (lf 114362028294164) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 891787499184635912) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 936859786321412164) (lf 3440961) (lf 3440961))) (node (node (lf 12282159251) (lf 837755297430192156) (lf 12282159251) (lf 12282159251)) (node (lf 13758931077) (lf 1004418176765280294) (lf 13758931077) (lf 13758931077)) (node (lf 16175145169) (lf 882786896999645204) (lf 16175145169) (lf 16175145169)) (lf 3309933)) (node (node (lf 1826977) (lf 123159127523406) (lf 1826977) (lf 1826977)) (node (lf 132505178579089) (lf 114362364190788) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712016057) (lf 1098987168514752548) (lf 16712016057) (lf 16712016057)) (lf 981891931351760920))) (node (node (node (lf 1613957) (lf 112163272884296) (lf 1613957) (lf 1613957)) (node (lf 1089973376418857106) (lf 1004400582565707784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 7305577260705321746440) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 891813887463702584) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 8265060158517142978576) (lf 1187857) (lf 1187857)) (node (lf 138001260109979) (lf 105014500835364) (lf 138001260109979) (lf 138001260109979)) (node (lf 108807751488355205487820872) (lf 9003056017858387312648) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342663) (lf 1044943972181180486) (lf 3342663) (lf 3342663))) (node (node (lf 88520954912905) (lf 105564793733166) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259987013) (lf 105015306321970) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315699) (lf 1098992668220751892) (lf 16846315699) (lf 16846315699)) (lf 3449251)) (node (node (lf 4362346521) (lf 136355548954736) (lf 4362346521) (lf 4362346521)) (node (lf 14698569875) (lf 1099000917779185732) (lf 14698569875) (lf 14698569875)) (node (lf 16846250171) (lf 7248511012) (lf 16846250171) (lf 16846250171)) (lf 1080953531236483100))) (node (node (node (lf 13745036271623) (lf 1117005970372755534) (lf 13745036271623) (lf 13745036271623)) (node (lf 7852204069) (lf 74773166784520) (lf 7852204069) (lf 7852204069)) (node (lf 1892581) (lf 1044909887320260616) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1098979471933669432) (lf 3522833) (lf 3522833))) (node (node (lf 5570207763) (lf 112160387203096) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 122608834625572) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 114359141744660) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 1098993765584699474) (lf 3277139) (lf 3277139))) (node (node (lf 85232590957988797898440714) (lf 105565599039546) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8634058124478159274122) (lf 1004411580903374904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 97860561813540) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184)) (node (node (lf 303139) (lf 1135012667535720512) (lf 303139) (lf 303139)) (node (lf 16577650887) (lf 945866978798223434) (lf 16577650887) (lf 16577650887)) (node (lf 140754468946164) (lf 1098976173398310954) (lf 140754468946164) (lf 140754468946164)) (lf 13825761358)))) (node (node (node (node (lf 155659) (lf 1008913530592428078) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 1135030259721961544) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357895706) (lf 115455097012306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 97863783120946) (lf 2023647) (lf 2023647))) (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 828743701672427540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 74772965195784) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 134154378182716) (lf 3162411) (lf 3162411))) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (node (lf 680003) (lf 134148203995172) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 882786895388966932) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 10805813397) (lf 16107044936) (lf 10805813397) (lf 10805813397)) (node (lf 8191291231262545068174) (lf 127558314950716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710259417144) (lf 134148203708452) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10939990040))) (node (node (node (lf 7158066364012550996100) (lf 927843788759089210) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974465) (lf 9298276037806919712880) (lf 1974465) (lf 1974465)) (node (lf 68725987057693) (lf 127558314983528) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 101161244262456) (lf 17249050873) (lf 17249050873))) (node (node (lf 3154239499) (lf 138548129792016) (lf 3154239499) (lf 3154239499)) (node (lf 136902151184537) (lf 945837291984273428) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040927463) (lf 909801898767892488) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 114362363510852) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 8265006121918684200988) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 122606687453222) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852679251) (lf 936857584076898324) (lf 7852679251) (lf 7852679251)) (lf 3441009)) (node (node (lf 1826971) (lf 119861129461846) (lf 1826971) (lf 1826971)) (node (lf 1080978823360118928) (lf 1004418178778546244) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389615723) (lf 1044946171204288548) (lf 8389615723) (lf 8389615723)) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 117660831105096) (lf 4765048839) (lf 4765048839)) (node (lf 3825623061) (lf 882810539452432392) (lf 3825623061) (lf 3825623061)) (node (lf 1585337444088922204) (lf 8559955857719852957704) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326211) (lf 936859785516105784) (lf 3326211) (lf 3326211))) (node (node (lf 149535729000462) (lf 9298167898639304491024) (lf 149535729000462) (lf 149535729000462)) (node (lf 137451705688218) (lf 14965620772) (lf 137451705688218) (lf 137451705688218)) (node (lf 136905372803301) (lf 891794094777729044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195211) (lf 1044949476316086346) (lf 3195211) (lf 3195211))) (node (node (lf 10268876937) (lf 119858445107246) (lf 10268876937) (lf 10268876937)) (node (lf 1477237857281687560) (lf 1044940128856637490) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8389599349) (lf 81371108966420) (lf 8389599349) (lf 8389599349)) (lf 3219847)) (node (node (lf 6510092321) (lf 9150449847353957941294) (lf 6510092321) (lf 6510092321)) (node (lf 1728661) (lf 945864779774967878) (lf 1728661) (lf 1728661)) (node (lf 68727732019293) (lf 134148204101668) (lf 68727732019293) (lf 68727732019293)) (lf 11678277678))) (node (node (node (lf 9740205143286557491204) (lf 1008923977362178134) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7852236821) (lf 105012488142856) (lf 7852236821) (lf 7852236821)) (node (lf 1876131) (lf 6789203534629336137736) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 107758314094652) (lf 3473689) (lf 3473689))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 13960208420) (lf 1581247) (lf 1581247)) (node (lf 68727060930637) (lf 801722101559345172) (lf 68727060930637) (lf 68727060930637)) (lf 3424599)) (node (node (lf 14698127515) (lf 131953878499386) (lf 14698127515) (lf 14698127515)) (node (lf 59929625469003) (lf 114361558097976) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712130803) (lf 1044932977064558628) (lf 16712130803) (lf 16712130803)) (lf 878297594512916496)) (node (node (lf 1368227) (lf 9150512907644345892928) (lf 1368227) (lf 1368227)) (node (lf 2040023) (lf 122609103372362) (lf 2040023) (lf 2040023)) (node (lf 1056887) (lf 7248248874) (lf 1056887) (lf 1056887)) (lf 14631067738)))) (node (node (node (node (lf 1204357) (lf 107214598111286) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 8043744298613848326220) (lf 25841409253391) (lf 25841409253391)) (node (lf 999919527894007962) (lf 122609640243282) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1827007) (lf 9002893911361545863218) (lf 1827007) (lf 1827007))) (node (node (lf 1679499) (lf 95667175669776) (lf 1679499) (lf 1679499)) (node (lf 3825655833) (lf 882810540257738772) (lf 3825655833) (lf 3825655833)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 134148203970620) (lf 3424567) (lf 3424567))) (node (node (lf 702645114753925252) (lf 112160655638556) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1728707) (lf 860288695038050342) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 945837291111677972) (lf 62129856946281) (lf 62129856946281)) (lf 3309923)) (node (node (lf 221207) (lf 117661435084876) (lf 221207) (lf 221207)) (node (lf 123709085573325) (lf 134148203995196) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130793) (lf 107758314094628) (lf 16712130793) (lf 16712130793)) (lf 878304192119652376))) (node (node (node (lf 4630585349) (lf 1080966176089964602) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 666607518017028104) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 134153237332076) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018097) (lf 7305793459875714990136) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745239183) (lf 918813493921644560) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475160) (lf 1044940126843371540) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911047) (lf 114358336978952) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1044942872938086468) (lf 3260741) (lf 3260741))) (node (node (lf 10330428896601853558792) (lf 1116978477548503068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 98531217821735768159698950) (lf 122607492284458) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7718199347) (lf 936859783100186644) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 1564815) (lf 138552827412566) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 1044942878508122180) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 13959397412) (lf 8255135803) (lf 8255135803)) (lf 837759151358033948))) (node (node (node (lf 13355786375) (lf 136352529055816) (lf 13355786375) (lf 13355786375)) (node (lf 7852236851) (lf 1004411577682149384) (lf 7852236851) (lf 7852236851)) (node (lf 17248821457) (lf 828737101985251336) (lf 17248821457) (lf 17248821457)) (node (lf 3211529) (lf 1044949475108126776) (lf 3211529) (lf 3211529))) (node (node (lf 1187977) (lf 8264843990133075312664) (lf 1187977) (lf 1187977)) (node (lf 4094124061) (lf 122607894986788) (lf 4094124061) (lf 4094124061)) (node (lf 136355080093924) (lf 1044916484390027284) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359055) (lf 9003056054142271029322) (lf 3359055) (lf 3359055))) (node (node (lf 12416458905) (lf 138550143057966) (lf 12416458905) (lf 12416458905)) (node (lf 99740291179273090748661770) (lf 1098983324385181746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980549875) (lf 91263491948580) (lf 16980549875) (lf 16980549875)) (lf 3383707)) (node (node (lf 10805780625) (lf 7896071256936496496698) (lf 10805780625) (lf 10805780625)) (node (lf 1613973) (lf 1044943978019749958) (lf 1613973) (lf 1613973)) (node (lf 68727329235005) (lf 7231952430489609371686) (lf 68727329235005) (lf 68727329235005)) (lf 12483584058))) (node (node (node (lf 83572078723204) (lf 1008926176385433690) (lf 83572078723204) (lf 83572078723204)) (node (lf 30239992635415) (lf 1099000913752653832) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 9002812823478508863496) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 114362497417276) (lf 3490077) (lf 3490077))) (node (node (lf 14161207443) (lf 927825091357114392) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 115455096930340) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590604) (lf 8560090972305744085012) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490139)) (node (node (lf 14698111115) (lf 113262583201856) (lf 14698111115) (lf 14698111115)) (node (lf 13758980293) (lf 1044936275599810616) (lf 13758980293) (lf 13758980293)) (node (lf 16577880247) (lf 891813885987192868) (lf 16577880247) (lf 16577880247)) (lf 107212047974416)) (node (node (lf 56628540203047) (lf 963882476215304264) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711868569) (lf 115462680338514) (lf 16711868569) (lf 16711868569)) (node (lf 974959) (lf 13959397418) (lf 974959) (lf 974959)) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 981891933365026870) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 9298140910026889052236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555817037) (lf 127550328922204) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 1098992670234017842) (lf 8658067553) (lf 8658067553))) (node (node (lf 1679505) (lf 9664266256) (lf 1679505) (lf 1679505)) (node (lf 66524279136281) (lf 1004411578487455764) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 7453376426261984362564) (lf 3506491) (lf 3506491))) (node (node (lf 5838921751) (lf 123155772080156) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 1004410480183771174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657395039200706664) (lf 1098959680723976212) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309929)) (node (node (lf 1319067) (lf 136353133035596) (lf 1319067) (lf 1319067)) (node (lf 123709085573265) (lf 1004411581708681284) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641238713) (lf 114362497417252) (lf 136905641238713) (lf 136905641238713)) (lf 918841536568459288))) (node (node (node (lf 1122437) (lf 1008911880586788928) (lf 1122437) (lf 1122437)) (node (lf 102816619585683) (lf 122604673597448) (lf 102816619585683) (lf 102816619585683)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 8560172056890246201400) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745222791) (lf 1008885487811231760) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 122605479493652) (lf 32439015923739) (lf 32439015923739)) (node (lf 15503777959) (lf 1044909887320719368) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 114362497597510) (lf 3211591) (lf 3211591))) (node (node (lf 101715094462613) (lf 9298077833243826683932) (lf 101715094462613) (lf 101715094462613)) (node (lf 963883583311200390) (lf 127556167467050) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662515) (lf 9002920916466635718676) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 2214830097) (lf 138553095848026) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668770955282) (lf 107759388057668) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980598971) (lf 115454895603748) (lf 16980598971) (lf 16980598971)) (lf 927831143905607708))) (node (node (node (lf 13355901063) (lf 1117004870861127756) (lf 13355901063) (lf 13355901063)) (node (lf 4094107685) (lf 122609506254856) (lf 4094107685) (lf 4094107685)) (node (lf 876645) (lf 909801896485879816) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 101162318266424) (lf 3375377) (lf 3375377))) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 8389140541) (lf 107758515421220) (lf 8389140541) (lf 8389140541)) (node (lf 7315742795) (lf 747678906030800916) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 134154378182748) (lf 3539279) (lf 3539279))) (node (node (lf 3959660571) (lf 123157516910646) (lf 3959660571) (lf 3959660571)) (node (lf 8634058124478226456770) (lf 122607895019576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549861) (lf 13958987812) (lf 16980549861) (lf 16980549861)) (lf 89619861889040)) (node (node (lf 15100813457) (lf 1135009369000837178) (lf 15100813457) (lf 15100813457)) (node (lf 1761367) (lf 1098987168514957382) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 936857585284857894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1335368))) (node (node (node (lf 2885804043) (lf 1117015863829921888) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 860278798225293332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 936849886690082824) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 111056849027132) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 9298077831044803428376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601568) (lf 14966030372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584210991) (lf 7305739396888977145876) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 51129237069845) (lf 131954281152576) (lf 51129237069845) (lf 51129237069845)) (node (lf 12322920488879339946054) (lf 122608700391484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9150697582724241866934) (lf 101162317971492) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981874338628845584)) (node (node (lf 127005875364007) (lf 1117004865827602504) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711950489) (lf 127557309030504) (lf 16711950489) (lf 16711950489)) (node (lf 2105583) (lf 7305739413381651562546) (lf 2105583) (lf 2105583)) (lf 16644333688))))) (node (node (node (node (node (lf 155653) (lf 107214061240366) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 1117012562409111624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 67626072694859) (lf 14966980716) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 114361155158066) (lf 2056415) (lf 2056415))) (node (node (lf 1269899) (lf 83572547584016) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 801722103908155412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 882780298319200264) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 13959397436) (lf 3162407) (lf 3162407))) (node (node (lf 86321931657363) (lf 9298167903037351002136) (lf 86321931657363) (lf 86321931657363)) (node (lf 565315) (lf 7248535588) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 8560117993903508357140) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 85837127663781805736280084) (lf 14362001480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405666967751) (lf 122609640030268) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445950943288) (lf 6174507044) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080971122617221136))) (node (node (node (lf 1597579) (lf 864793393975787578) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 9298140915524447191126) (lf 1974447) (lf 1974447)) (node (lf 68725718605853) (lf 134155384815708) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 882806686598266936) (lf 8657969249) (lf 8657969249))) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 106115288719513) (lf 114359142178836) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 8560199085085080240196) (lf 3473729) (lf 3473729))) (node (node (lf 14429642899) (lf 9297996768450533867548) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878448541828) (lf 91265841201190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248952529) (lf 8560172037099036901396) (lf 17248952529) (lf 17248952529)) (lf 3342701)) (node (node (lf 1269911) (lf 131955220676686) (lf 1269911) (lf 1269911)) (node (lf 132506252353681) (lf 114362363404356) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445854497302812360888) (lf 114362765885476) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1008913529116033048))) (node (node (node (lf 1105927) (lf 113254932742179) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 828737104602660872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 7453151213295266594824) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 8560181064089500958776) (lf 3227907) (lf 3227907))) (node (node (lf 1224996691971784712) (lf 9298077826646756917264) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 104466155454618) (lf 91265840758820) (lf 104466155454618) (lf 104466155454618)) (node (lf 13282160193960349040712) (lf 801722100888141844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375433) (lf 1098987168514932806) (lf 3375433) (lf 3375433))) (node (node (lf 101715631349909) (lf 11677532206) (lf 101715631349909) (lf 101715631349909)) (node (lf 40136939708425) (lf 882810542271004722) (lf 40136939708425) (lf 40136939708425)) (node (lf 16309182643) (lf 945837291782946836) (lf 16309182643) (lf 16309182643)) (lf 3506553)) (node (node (lf 6509830169) (lf 138554572243056) (lf 6509830169) (lf 6509830169)) (node (lf 8929206034056095482002) (lf 1004413780866187334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 134148203970596) (lf 16846119099) (lf 16846119099)) (lf 1080971123422527516))) (node (node (node (lf 40133852274697) (lf 981902377450422358) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852204053) (lf 122604674056200) (lf 7852204053) (lf 7852204053)) (node (lf 1925349) (lf 1098953083654012936) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 891820483057057852) (lf 3277077) (lf 3277077))) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (node (lf 516155) (lf 111063492804644) (lf 516155) (lf 516155)) (node (lf 137454927306954) (lf 1044916484390076436) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293523) (lf 9003056058540317540434) (lf 3293523) (lf 3293523))) (node (node (lf 10537361555) (lf 12482838586) (lf 10537361555) (lf 10537361555)) (node (lf 1679437) (lf 909828286174543928) (lf 1679437) (lf 1679437)) (node (lf 7986896983) (lf 882803388063301668) (lf 7986896983) (lf 7986896983)) (lf 878287698908119056)) (node (node (lf 319523) (lf 8043699256020504772672) (lf 319523) (lf 319523)) (node (lf 14430036119) (lf 111057050501194) (lf 14430036119) (lf 14430036119)) (node (lf 17181942010) (lf 101159096746026) (lf 17181942010) (lf 17181942010)) (lf 13826023502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124630487086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 1117024657037197384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407855771) (lf 1044950569250971730) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 1098976173398392882) (lf 2023615) (lf 2023615))) (node (node (lf 10537279627) (lf 7084252365015470014480) (lf 10537279627) (lf 10537279627)) (node (lf 9076653868811560468630) (lf 1004403881905946644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 1044909887320457224) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 1098993765584617532) (lf 3359023) (lf 3359023))) (node (node (lf 10537345173) (lf 102265050841116) (lf 10537345173) (lf 10537345173)) (node (lf 1614019) (lf 134155384815652) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 891794094777925652) (lf 16040714415) (lf 16040714415)) (lf 3195235)) (node (node (lf 87971467575444) (lf 16643981384) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092566125297806) (lf 7248535612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070710125199416) (lf 891820483057057828) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13087473688))) (node (node (node (lf 1089541) (lf 981886984287633466) (lf 1089541) (lf 1089541)) (node (lf 1974417) (lf 12818571300) (lf 1974417) (lf 1974417)) (node (lf 68725718491165) (lf 1099005865245966440) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050865) (lf 1044936275599523896) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301723147) (lf 783705504831881232) (lf 5301723147) (lf 5301723147)) (node (lf 105565532897432) (lf 1004418175557320724) (lf 105565532897432) (lf 105565532897432)) (node (lf 16577798375) (lf 9002920909869565952008) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 1098992671441977412) (lf 3178821) (lf 3178821))) (node (node (lf 1253401) (lf 918820090991411228) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 1098983323579875366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852679219) (lf 891794096254402580) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 1237135) (lf 123159664394326) (lf 1237135) (lf 1237135)) (node (lf 8855446076609906966672) (lf 107764958068804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389615707) (lf 111057922768932) (lf 8389615707) (lf 8389615707)) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 119859854393416) (lf 9597689991) (lf 9597689991)) (node (lf 7852204083) (lf 882780300131205128) (lf 7852204083) (lf 7852204083)) (node (lf 12987084341976450695200) (lf 9002677715489687502856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 909828285973217336) (lf 3350935) (lf 3350935))) (node (node (lf 1224996691971784712) (lf 85772107743256) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362575931) (lf 105015306240036) (lf 4362575931) (lf 4362575931)) (node (lf 1117024664621465828) (lf 909808493555646484) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244363) (lf 114362766164042) (lf 3244363) (lf 3244363))) (node (node (lf 12416393365) (lf 123156980039726) (lf 12416393365) (lf 12416393365)) (node (lf 1663051) (lf 105015306715186) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 1098959680724238356) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)) (node (node (lf 10805813401) (lf 1008901980485648430) (lf 10805813401) (lf 10805813401)) (node (lf 14161584277) (lf 1004418178912763974) (lf 14161584277) (lf 14161584277)) (node (lf 70926889492573) (lf 801731997163995174) (lf 70926889492573) (lf 70926889492573)) (lf 13087653934))) (node (node (node (lf 684626317392527492) (lf 1080981571400237142) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852040213) (lf 74774039224328) (lf 7852040213) (lf 7852040213)) (node (lf 1925351) (lf 7231925392399170682888) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 1044942872669356092) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 13959421988) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630630988) (lf 7231925398996240449556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490135)) (node (node (lf 12550627475) (lf 136351925076026) (lf 12550627475) (lf 12550627475)) (node (lf 59929625468997) (lf 122609506648120) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130791) (lf 1098976173398310948) (lf 16712130791) (lf 16712130791)) (lf 878301992559493136)) (node (node (lf 1466531) (lf 8043744292016778559552) (lf 1466531) (lf 1466531)) (node (lf 1761433) (lf 1098989372571549770) (lf 1761433) (lf 1761433)) (node (lf 1056879) (lf 134148203708458) (lf 1056879) (lf 1056879)) (lf 14631329882)))) (node (node (node (node (lf 1335429) (lf 918841538581725238) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 9298122895628379537484) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126021967331868826) (lf 1098993770618060882) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445859000902036996286) (lf 8560181060790966075442) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1187973) (lf 100065222246416) (lf 1187973) (lf 1187973)) (node (lf 8120639543) (lf 882786897200971796) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 7453367386077380771848) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 127550597431356) (lf 3506487) (lf 3506487))) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1004403883113906214) (lf 1613893) (lf 1613893)) (node (lf 1657386792662171752) (lf 81370034962452) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342691)) (node (node (lf 221199) (lf 119860458373196) (lf 221199) (lf 221199)) (node (lf 132505178595533) (lf 134155384815676) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130745) (lf 1044942872669356068) (lf 16712130745) (lf 16712130745)) (lf 878307490654584856))) (node (node (node (lf 2483200005) (lf 1116999922454822970) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 1004384089891045384) (lf 3959873587) (lf 3959873587)) (node (lf 12839492372788972978204) (lf 134148204101727) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249018081) (lf 7453367412465659838520) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892722831) (lf 927820693310603280) (lf 13892722831) (lf 13892722831)) (node (lf 1116998273120780440) (lf 1044916484390510612) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040911015) (lf 1098992667415445512) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 9003056050843736145988) (lf 3293509) (lf 3293509))) (node (node (lf 10330428900450345598984) (lf 1134992876326420508) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 127008023109831) (lf 107764957872170) (lf 127008023109831) (lf 127008023109831)) (node (lf 111830139851395719213236274) (lf 909808494763917332) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3424627)) (node (node (lf 8191210140627507527822) (lf 123159932829786) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512453668972421186) (lf 1044942872669577284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599027) (lf 127557308317732) (lf 16980599027) (lf 16980599027)) (lf 864780749122306076))) (node (node (node (lf 11208351879) (lf 138551552344136) (lf 11208351879) (lf 11208351879)) (node (lf 3422855189) (lf 909832137216704520) (lf 3422855189) (lf 3422855189)) (node (lf 15101206689) (lf 74770817515528) (lf 15101206689) (lf 15101206689)) (node (lf 3260681) (lf 114361558204472) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 9150287705672744402968) (lf 14026940553) (lf 14026940553)) (node (lf 8389107771) (lf 12818284580) (lf 8389107771) (lf 8389107771)) (node (lf 136355549880550) (lf 81371108507668) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408207) (lf 1044950576230367314) (lf 3408207) (lf 3408207))) (node (node (lf 12416393353) (lf 105565330604086) (lf 12416393353) (lf 12416393353)) (node (lf 99740291233316286277107722) (lf 1098976173398679602) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104933028069) (lf 114360349671460) (lf 139104933028069) (lf 139104933028069)) (lf 3441023)) (node (node (lf 12953329817) (lf 9150449853951027707962) (lf 12953329817) (lf 12953329817)) (node (lf 2007189) (lf 1044943972181205062) (lf 2007189) (lf 2007189)) (node (lf 68726792364093) (lf 882796790993616934) (lf 68726792364093) (lf 68726792364093)) (lf 12886237248))) (node (node (node (lf 83572548509830) (lf 1117012567442522202) (lf 83572548509830) (lf 83572548509830)) (node (lf 65424633258023) (lf 105013292859412) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 828737102253850632) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 108857825738812) (lf 3359007) (lf 3359007))) (node (node (lf 12013756563) (lf 1116976278525247512) (lf 12013756563) (lf 12013756563)) (node (lf 11806208975238779568160) (lf 122609640030244) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314358860) (lf 9002812830075578630164) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178845)) (node (node (lf 14698373275) (lf 117660629778496) (lf 14698373275) (lf 14698373275)) (node (lf 14027432133) (lf 101162318291000) (lf 14027432133) (lf 14027432133)) (node (lf 16577781975) (lf 114361557778468) (lf 16577781975) (lf 16577781975)) (lf 918841536031588368)) (node (node (lf 10847144907794593103878) (lf 981896874993221704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 2040033) (lf 122609641062482) (lf 2040033) (lf 2040033)) (node (lf 115457138689183988937637950) (lf 127557308317738) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 1008913531129298998) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 8855446073854818779212) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057755) (lf 127558314950748) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 9002956961756329164850) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286277) (lf 112159850332176) (lf 1286277) (lf 1286277)) (node (lf 4362543129) (lf 909832138022010900) (lf 4362543129) (lf 4362543129)) (node (lf 134155989721284) (lf 9002893888271801679880) (lf 134155989721284) (lf 134155989721284)) (node (lf 3350935) (lf 936857587298123844) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 131951865233436) (lf 10268893331) (lf 10268893331)) (node (lf 11953940559313576148996) (lf 1004411579695415334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194345) (lf 7305793440084505690132) (lf 16175194345) (lf 16175194345)) (lf 3342697)) (node (node (lf 1319063) (lf 138552156323916) (lf 1319063) (lf 1319063)) (node (lf 132505178595473) (lf 909834889686761540) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114361) (lf 945864778902454308) (lf 16712114361) (lf 16712114361)) (lf 927848735823216664))) (node (node (node (lf 10000343173) (lf 1080969474624847936) (lf 10000343173) (lf 10000343173)) (node (lf 837769598262853778) (lf 747672311309844488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778327) (lf 6789068426640514777096) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 882806689282687032) (lf 17248821441) (lf 17248821441))) (node (node (lf 13892706439) (lf 1116971880478736400) (lf 13892706439) (lf 13892706439)) (node (lf 67623924949035) (lf 1098983322371915796) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076870068535266164902) (lf 74774039199752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 1044949476047650886) (lf 3227975) (lf 3227975))) (node (node (lf 10268893333) (lf 8265123215508996046876) (lf 10268893333) (lf 10268893333)) (node (lf 1035941177349128326) (lf 134153237332010) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577880275) (lf 114359142154260) (lf 16577880275) (lf 16577880275)) (lf 3252619)) (node (node (lf 4362346525) (lf 131956428636256) (lf 4362346525) (lf 4362346525)) (node (lf 14698602707) (lf 122608700719172) (lf 14698602707) (lf 14698602707)) (node (lf 16846315739) (lf 1044950569250865188) (lf 16846315739) (lf 16846315739)) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 963883583041880142) (lf 13356032135) (lf 13356032135)) (node (lf 4094107669) (lf 945830694914506760) (lf 4094107669) (lf 4094107669)) (node (lf 942183) (lf 114358336389128) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 1098979471933538360) (lf 3440913) (lf 3440913))) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 122608700391460) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 7231871355800711905300) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 127557308350568) (lf 3162451) (lf 3162451))) (node (node (lf 6107144219) (lf 131953610063926) (lf 6107144219) (lf 6107144219)) (node (lf 8043708269824413548682) (lf 882806688410271800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982863588) (lf 115454224187428) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620667195420)) (node (node (lf 15101075617) (lf 9298140900131284402234) (lf 15101075617) (lf 15101075617)) (node (lf 12618104422856248672278) (lf 1099000917913403462) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792886373586534460) (lf 114360350113830) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 589891))) (node (node (node (lf 2885902347) (lf 1117015865977405536) (lf 2885902347) (lf 2885902347)) (node (lf 101717107957911) (lf 747678908379611156) (lf 101717107957911) (lf 101717107957911)) (node (lf 1597603) (lf 828737104401334280) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 1044946171204288572) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 9298086838244058185752) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705568800) (lf 127556167467044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960527) (lf 7453313349478921994260) (lf 7449960527) (lf 7449960527)) (lf 3375457)) (node (node (lf 51129505521685) (lf 136352327729216) (lf 51129505521685) (lf 51129505521685)) (node (lf 12322920488879339945998) (lf 122608834625596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 1098979471933243428) (lf 2039929) (lf 2039929)) (lf 981891930814890000)) (node (node (lf 127005338427527) (lf 1135019264605519944) (lf 127005338427527) (lf 127005338427527)) (node (lf 136354475983000) (lf 127557308317791) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105567) (lf 936849889508655154) (lf 2105567) (lf 2105567)) (lf 16644595832))))) (node (node (node (node (node (lf 90119) (lf 927848737299611694) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 1135026961187029064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 67626072629275) (lf 134154378182751) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056383) (lf 97862709379122) (lf 2056383) (lf 2056383))) (node (node (lf 1663115) (lf 7084234350616960499728) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 1004400583371014164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 891787497708158984) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 127557308317756) (lf 3309863) (lf 3309863))) (node (node (lf 10268876947) (lf 9298275989428408090648) (lf 10268876947) (lf 10268876947)) (node (lf 581699) (lf 14966161444) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 828743702544842772) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 10478164998020239958042) (lf 14630469704) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 114912858267791) (lf 6376095804) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259515448) (lf 127550328635428) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999919636250640))) (node (node (node (lf 1335443) (lf 107214866546746) (lf 1335443) (lf 1335443)) (node (lf 16174669969) (lf 9298167939321234718810) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057741) (lf 127556167499880) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969217) (lf 891813885987225656) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 136902151184567) (lf 122609506353172) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986798631) (lf 909801897694150664) (lf 7986798631) (lf 7986798631)) (node (lf 3506497) (lf 114362363379780) (lf 3506497) (lf 3506497))) (node (node (lf 12282159239) (lf 7896071240443822080028) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1044926379995160614) (lf 1630279) (lf 1630279)) (node (lf 1153054011731804368) (lf 882786898073387028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3285391)) (node (node (lf 1269903) (lf 136353267253326) (lf 1269903) (lf 1269903)) (node (lf 1080987069898670284) (lf 122609506746436) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056315) (lf 945866977925742628) (lf 2056315) (lf 2056315)) (lf 1080971123154092056))) (node (node (node (lf 2617319431) (lf 113254932742211) (lf 2617319431) (lf 2617319431)) (node (lf 4094107699) (lf 105012487749640) (lf 4094107699) (lf 4094107699)) (node (lf 1827023) (lf 936830095480487944) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 891813888537444408) (lf 3285391) (lf 3285391))) (node (node (lf 1224996691971784712) (lf 8265123208911926280208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 137451705688242) (lf 122606686879780) (lf 137451705688242) (lf 137451705688242)) (node (lf 13282196222757368004680) (lf 828743699055018004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424585) (lf 9003056051943247773766) (lf 3424585) (lf 3424585))) (node (node (lf 10805780629) (lf 112161863598126) (lf 10805780629) (lf 10805780629)) (node (lf 57729259986953) (lf 891817741525762098) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 9002956945263654748180) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 4362346513) (lf 138555109113976) (lf 4362346513) (lf 4362346513)) (node (lf 1728709) (lf 114362497622086) (lf 1728709) (lf 1728709)) (node (lf 9298289549712696230074) (lf 127550597431332) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116999920441557020))) (node (node (node (lf 79791760533807327459983364) (lf 981902379597906006) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4093943829) (lf 1044940126038065160) (lf 4093943829) (lf 4093943829)) (node (lf 1990885) (lf 114358336438280) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 909834881834975292) (lf 3375385) (lf 3375385))) (node (node (lf 5570453523) (lf 119856968712216) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 111057050353700) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 1098959680723828756) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342675) (lf 127550597431388) (lf 3342675) (lf 3342675))) (node (node (lf 10537361547) (lf 112162668904506) (lf 10537361547) (lf 10537361547)) (node (lf 51132458688581) (lf 1004413779926663224) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986896951) (lf 891810587452260388) (lf 7986896951) (lf 7986896951)) (lf 10939924496)) (node (node (lf 352291) (lf 9298077853035035983936) (lf 352291) (lf 352291)) (node (lf 9076798001593970114710) (lf 122609103241290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980590836) (lf 882806686598234154) (lf 16980590836) (lf 16980590836)) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 1135039055815114824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407790235) (lf 1044957723190165586) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 7305793456577180106802) (lf 1958111) (lf 1958111))) (node (node (lf 1187979) (lf 702640711539064848) (lf 1187979) (lf 1187979)) (node (lf 1515577) (lf 105013293056020) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 74774038937608) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 127550328897596) (lf 3506479) (lf 3506479))) (node (node (lf 10268876933) (lf 105563585773596) (lf 10268876933) (lf 10268876933)) (node (lf 1630403) (lf 860285396503117862) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 909808493555843092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003)) (node (node (lf 270359) (lf 16912449608) (lf 270359) (lf 270359)) (node (lf 8781650092566125265038) (lf 14966161468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775554793) (lf 909834881834975268) (lf 136905775554793) (lf 136905775554793)) (lf 878297595049787416))) (node (node (node (lf 1409359877) (lf 1008908582051905594) (lf 1409359877) (lf 1409359877)) (node (lf 16174817425) (lf 107764958093380) (lf 16174817425) (lf 16174817425)) (node (lf 12839492374438441861196) (lf 1099005860212703327) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249050849) (lf 101162318004280) (lf 17249050849) (lf 17249050849))) (node (node (lf 3154239495) (lf 837748700360425488) (lf 3154239495) (lf 3154239495)) (node (lf 136352328261814) (lf 105013293318164) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257863) (lf 114358336847880) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1044942872669552708) (lf 3195205) (lf 3195205))) (node (node (lf 31337759285257) (lf 981870486714122268) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217785703672605851654) (lf 1098969576328912934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986896947) (lf 8560181044298291658772) (lf 7986896947) (lf 7986896947)) (lf 3482023)) (node (node (lf 1564823) (lf 131955757547606) (lf 1564823) (lf 1564823)) (node (lf 1080987069898670224) (lf 107758515617860) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389615675) (lf 1098989367538040868) (lf 8389615675) (lf 8389615675)) (lf 878297595318222876))) (node (node (node (lf 10134560903) (lf 123158389325896) (lf 10134560903) (lf 10134560903)) (node (lf 4094058533) (lf 1004410478170505224) (lf 4094058533) (lf 4094058533)) (node (lf 12987084341976450695200) (lf 74769609555976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 909828287046959160) (lf 3482023) (lf 3482023))) (node (node (lf 149535729000456) (lf 7084252369413516525592) (lf 149535729000456) (lf 149535729000456)) (node (lf 35738222026781) (lf 122607492284452) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621465828) (lf 114359141695508) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260747) (lf 1098992671844630602) (lf 3260747) (lf 3260747))) (node (node (lf 101715631349897) (lf 131953073193006) (lf 101715631349897) (lf 101715631349897)) (node (lf 50033081294923) (lf 122607492759602) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028083) (lf 9003056024455457079316) (lf 139104933028083) (lf 139104933028083)) (lf 3416479)) (node (node (lf 12953329821) (lf 7527109351664846848054) (lf 12953329821) (lf 12953329821)) (node (lf 16443400341) (lf 108858027245638) (lf 16443400341) (lf 16443400341)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109)) (lf 12215148598))) (node (node (node (lf 684626317392527492) (lf 1117010368419266646) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1499191) (lf 1098983321566609416) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 7305712368694143107080) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 107759387836476) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 14966980644) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 7305712375291212873748) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539287)) (node (node (lf 14698111123) (lf 12885491776) (lf 14698111123) (lf 14698111123)) (node (lf 114912724082885) (lf 945857083193573432) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130775) (lf 101159096746020) (lf 16712130775) (lf 16712130775)) (lf 837759150552727568)) (node (node (lf 1315106069256880132) (lf 9150566950839874437184) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16711950551) (lf 1098989367538212938) (lf 16711950551) (lf 16711950551)) (node (lf 1007735) (lf 114362363183146) (lf 1007735) (lf 1007735)) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 927848737836482614) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 8265123241897275113548) (lf 61026049810447) (lf 61026049810447)) (node (lf 1126021967331803290) (lf 1099000918718709842) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067577) (lf 9002902918560800620594) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286289) (lf 102264245534736) (lf 1286289) (lf 1286289)) (node (lf 35737953558553) (lf 1004410478975811604) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443580645) (lf 936856483759947784) (lf 16443580645) (lf 16443580645)) (node (lf 3522871) (lf 1099005860212703292) (lf 3522871) (lf 3522871))) (node (node (lf 3691192343) (lf 117658213859356) (lf 3691192343) (lf 3691192343)) (node (lf 11953940561512800755778) (lf 122606687060006) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1657395039200723052) (lf 1044916484390223892) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178857)) (node (node (lf 188431) (lf 123158993305676) (lf 188431) (lf 188431)) (node (lf 114912858316945) (lf 891820491177246788) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303956283625) (lf 107759387836452) (lf 141303956283625) (lf 141303956283625)) (lf 107212584845336))) (node (node (node (lf 4630683653) (lf 1135009371618508858) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 105012487553032) (lf 7717969971) (lf 7717969971)) (node (lf 12839492374438441746460) (lf 134155384815724) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249018049) (lf 936856486981173304) (lf 17249018049) (lf 17249018049))) (node (node (lf 11745222795) (lf 963849490866438160) (lf 11745222795) (lf 11745222795)) (node (lf 136352328261784) (lf 105013293449236) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577781959) (lf 945830694713180168) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 1098986069003436100) (lf 3342661) (lf 3342661))) (node (node (lf 10330428900450345582600) (lf 8043699236229295472668) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 127007486173319) (lf 107758515421226) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577896691) (lf 8560199058696801173524) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (node (lf 12470404365078690807826) (lf 1044957722250641476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599019) (lf 13959528484) (lf 16980599019) (lf 16980599019)) (lf 107212853280796))) (node (node (node (lf 13355835527) (lf 963882483530252364) (lf 13355835527) (lf 13355835527)) (node (lf 7852154917) (lf 1004413776705437704) (lf 7852154917) (lf 7852154917)) (node (lf 1153045214564843680) (lf 882780298319003656) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293449) (lf 1098992670636671032) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 9297861658262689251352) (lf 1319057) (lf 1319057)) (node (lf 68723570860061) (lf 14965768228) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880548) (lf 1098959680723779604) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440975) (lf 127557308317788) (lf 3440975) (lf 3440975))) (node (node (lf 6789122479188201341064) (lf 12214403126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99740291233317385788735498) (lf 1099000916571226162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980582645) (lf 4026875940) (lf 16980582645) (lf 16980582645)) (lf 3506559)) (node (node (lf 15100813465) (lf 918836583665827898) (lf 15100813465) (lf 15100813465)) (node (lf 16443285653) (lf 108858899685446) (lf 16443285653) (lf 16443285653)) (node (lf 114852675792889672658419772) (lf 114360349851686) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13087801408))) (node (node (node (lf 83572548509828) (lf 1080987066810892384) (lf 83572548509828) (lf 83572548509828)) (node (lf 93696104730989123407855638) (lf 81370236092436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 7231952413996934955016) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 1044943972181000252) (lf 3473695) (lf 3473695))) (node (node (lf 14161240211) (lf 1134990677303164952) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601592) (lf 12818546724) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1957999) (lf 828743699323617300) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 8043618171440365453450) (lf 119859653066816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114362968260804) (lf 1099000916973879352) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577781943) (lf 101161244229668) (lf 16577781943) (lf 16577781943)) (lf 927848735286345744)) (node (node (lf 10847144912192639614982) (lf 1008918473160097864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843353) (lf 13959422044) (lf 1843353) (lf 1843353)) (node (lf 2105595) (lf 828760191998033970) (lf 2105595) (lf 2105595)) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 1080971125167358006) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 9298167931624653324364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 7248535644) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 1098976173398655026) (lf 8658034801) (lf 8658034801))) (node (node (lf 1679493) (lf 113259361976336) (lf 1679493) (lf 1679493)) (node (lf 8120705081) (lf 909808494965243924) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 891820484533469252) (lf 3375425) (lf 3375425))) (node (node (lf 10268893319) (lf 136349911810076) (lf 10268893319) (lf 10268893319)) (node (lf 11953940561512599404548) (lf 1004413778718703654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194321) (lf 7453367392674450538516) (lf 16175194321) (lf 16175194321)) (lf 3178861)) (node (node (lf 1319055) (lf 117661569302606) (lf 1319055) (lf 1319055)) (node (lf 132506252353741) (lf 909834883244310596) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018089) (lf 108857825738788) (lf 17249018089) (lf 17249018089)) (lf 963859940656201752))) (node (node (node (lf 13221568645) (lf 1116999922857476160) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322978) (lf 1004393985495842824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778319) (lf 666607515668217864) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 9002893914660080746552) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 1134986279256653840) (lf 13892968591) (lf 13892968591)) (node (lf 67623924883483) (lf 1098959680724262932) (lf 67623924883483) (lf 67623924883483)) (node (lf 1908841) (lf 1098953083654471688) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 114362497728582) (lf 3260743) (lf 3260743))) (node (node (lf 10268893321) (lf 9298140883638609985564) (lf 10268893321) (lf 10268893321)) (node (lf 1035945575395639430) (lf 134148203995178) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880243) (lf 1044949472692207636) (lf 16577880243) (lf 16577880243)) (lf 3375481)) (node (node (lf 6509830173) (lf 136354475212896) (lf 6509830173) (lf 6509830173)) (node (lf 16309215443) (lf 1098986074036666436) (lf 16309215443) (lf 16309215443)) (node (lf 16846315707) (lf 1098993765584617508) (lf 16846315707) (lf 16846315707)) (lf 981874339434151964))) (node (node (node (lf 7305658333200028598407) (lf 1008919579315667022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852236857) (lf 1004418174752014344) (lf 7852236857) (lf 7852236857)) (node (lf 942187) (lf 945830694041714696) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1044936275868319800) (lf 3457297) (lf 3457297))) (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (node (lf 8389107741) (lf 108864469516324) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 9002758786880050085908) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 1099005866386817128) (lf 3195219) (lf 3195219))) (node (node (lf 3959644179) (lf 136351656640566) (lf 3959644179) (lf 3959644179)) (node (lf 8634004080183119200394) (lf 1004410481391730744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 6174359588) (lf 2023543) (lf 2023543)) (lf 1335363)) (node (node (lf 8265006124671490523280) (lf 918839882200711232) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12618104422856248573974) (lf 114362766843978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946164) (lf 114360350244902) (lf 140754468946164) (lf 140754468946164)) (lf 1597512))) (node (node (node (lf 5033385995) (lf 1117024662070427760) (lf 5033385995) (lf 5033385995)) (node (lf 135802102669491) (lf 1004393986301149204) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 111057922768956) (lf 3227941) (lf 3227941))) (node (node (lf 1946361877) (lf 9298122867041077215256) (lf 1946361877) (lf 1946361877)) (node (lf 12953526433) (lf 127550328922148) (lf 12953526433) (lf 12953526433)) (node (lf 7449731119) (lf 936849887495389204) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 51131384569877) (lf 138551351017536) (lf 51131384569877) (lf 51131384569877)) (node (lf 12322920488879339913230) (lf 13960208444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440393833) (lf 107756703416356) (lf 66528440393833) (lf 66528440393833)) (lf 1008895936393117712)) (node (node (lf 127005875298439) (lf 963883575726948424) (lf 127005875298439) (lf 127005875298439)) (node (lf 1794139) (lf 127558315802728) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 828760195219259442) (lf 2105535) (lf 2105535)) (lf 16912769148))))) (node (node (node (node (node (lf 155655) (lf 963877534318641198) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 1117015860944044104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104576584825608357357961242) (lf 134155385569396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 1044932977064640562) (lf 2023663) (lf 2023663))) (node (node (lf 13624270987) (lf 684626313029550096) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 860288693830090772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 114358336585736) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 13959528508) (lf 3326247) (lf 3326247))) (node (node (lf 10537312403) (lf 95667980976156) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 134153237332004) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 9002839851673342902292) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 10537361557) (lf 15033172040) (lf 10537361557) (lf 10537361557)) (node (lf 8781650092566125297862) (lf 127556167467068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872496543863466164280) (lf 7248248868) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878287699444989976))) (node (node (node (lf 1597587) (lf 918836589504331834) (lf 1597587) (lf 1597587)) (node (lf 1581201) (lf 9298240000213807661152) (lf 1581201) (lf 1581201)) (node (lf 53332555702301) (lf 127550597431391) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657838145) (lf 114361557811256) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297241) (lf 945860935041040404) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 8560199052099731406856) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 1044949475913433156) (lf 3522881) (lf 3522881))) (node (node (lf 14429642887) (lf 8043645193033766928412) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 91266713640998) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 9002893894868871446548) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 1564827) (lf 138552290541646) (lf 1564827) (lf 1564827)) (node (lf 1008921229322190992) (lf 945863680263340100) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389615731) (lf 111056849027108) (lf 8389615731) (lf 8389615731)) (lf 1116999920173121560))) (node (node (node (lf 4764803079) (lf 113262784528456) (lf 4764803079) (lf 4764803079)) (node (lf 3825623077) (lf 122604673794056) (lf 3825623077) (lf 3825623077)) (node (lf 1843297) (lf 666607517815701512) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 9002902921859335503928) (lf 3293443) (lf 3293443))) (node (node (lf 149534722342920) (lf 9298140877041540218896) (lf 149534722342920) (lf 149534722342920)) (node (lf 1126004372998078618) (lf 12818137124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803303) (lf 81367887282196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162443) (lf 114362766032970) (lf 3162443) (lf 3162443))) (node (node (lf 101715094446217) (lf 113261375242286) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259970569) (lf 1004411580500721714) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867123) (lf 1044916484390486036) (lf 68727597867123) (lf 68727597867123)) (lf 3187075)) (node (node (lf 6509830161) (lf 7896071250339426730030) (lf 6509830161) (lf 6509830161)) (node (lf 2007251) (lf 122609506762822) (lf 2007251) (lf 2007251)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701)) (lf 1134996726765027356))) (node (node (node (lf 9740205138888510980100) (lf 1008923975214694486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852236837) (lf 1044909887320743944) (lf 7852236837) (lf 7852236837)) (node (lf 1876163) (lf 1098953083654062088) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 114362363183164) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 122609103093796) (lf 516143) (lf 516143)) (node (lf 68727060930661) (lf 6789203541226405904404) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359063) (lf 1099005860212703324) (lf 3359063) (lf 3359063))) (node (node (lf 12550643867) (lf 123157785346106) (lf 12550643867) (lf 12550643867)) (node (lf 59928551710789) (lf 114362028589112) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986667575) (lf 114361155076132) (lf 7986667575) (lf 7986667575)) (lf 13087408144)) (node (node (lf 417827) (lf 7896134310629814681664) (lf 417827) (lf 417827)) (node (lf 1843415) (lf 1044957722653294666) (lf 1843415) (lf 1843415)) (node (lf 17181942004) (lf 13959135274) (lf 17181942004) (lf 17181942004)) (lf 14362894422)))) (node (node (node (node (lf 1138821) (lf 878307492667850806) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1135043453861691464) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 115455969452114) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958079) (lf 8560172053591711318066) (lf 1958079) (lf 1958079))) (node (node (lf 1286283) (lf 8264843985735028801552) (lf 1286283) (lf 1286283)) (node (lf 4362543159) (lf 122605479100436) (lf 4362543159) (lf 4362543159)) (node (lf 7852564549) (lf 1098953083654209544) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 7248511036) (lf 3359031) (lf 3359031))) (node (node (lf 10537312389) (lf 10469572636) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 114359141892116) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 270351) (lf 113263388508236) (lf 270351) (lf 270351)) (node (lf 8781650092016033906830) (lf 134153237332028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130805) (lf 114362363183140) (lf 16712130805) (lf 16712130805)) (lf 878301993096364056))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 131954281660560) (lf 860268901815189512) (lf 131954281660560) (lf 131954281660560)) (node (lf 12839366271999406604316) (lf 1099005867393450088) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050817) (lf 1098979471933276216) (lf 17249050817) (lf 17249050817))) (node (node (lf 5301985295) (lf 8265006115321614434320) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780440) (lf 81370236551188) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638257831) (lf 1044949471886901256) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 1098986069003305028) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345598996) (lf 1008892084880998428) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 98531217821732469624815622) (lf 1099000915765919782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255332403) (lf 9002902902068126203924) (lf 8255332403) (lf 8255332403)) (lf 3506545)) (node (node (lf 1826967) (lf 136353804124246) (lf 1826967) (lf 1826967)) (node (lf 1080987069898653840) (lf 122608700588100) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8255332411) (lf 115462680231972) (lf 8255332411) (lf 8255332411)) (lf 878301993364799516))) (node (node (node (lf 11208302727) (lf 131954482479176) (lf 11208302727) (lf 11208302727)) (node (lf 4094058517) (lf 891817738707189768) (lf 4094058517) (lf 4094058517)) (node (lf 1585337444088922144) (lf 801715503818375176) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178761) (lf 114361558073400) (lf 3178761) (lf 3178761))) (node (node (lf 1187983) (lf 8043483061248158040088) (lf 1187983) (lf 1187983)) (node (lf 68723839311931) (lf 105015708942372) (lf 68723839311931) (lf 68723839311931)) (node (lf 131957033582820) (lf 81370034765844) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342667) (lf 1044946171204436042) (lf 3342667) (lf 3342667))) (node (node (lf 10805780617) (lf 136351119769646) (lf 10805780617) (lf 10805780617)) (node (lf 99740291233317385855918146) (lf 1098976173398417458) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712114419) (lf 1098959680724369428) (lf 16712114419) (lf 16712114419)) (lf 3359103)) (node (node (lf 15100813469) (lf 864793387868880954) (lf 15100813469) (lf 15100813469)) (node (lf 2007237) (lf 122608834805830) (lf 2007237) (lf 2007237)) (node (lf 68727329366077) (lf 828753594928267302) (lf 68727329366077) (lf 68727329366077)) (lf 13087719478))) (node (node (node (lf 79174032212100) (lf 1008926174237950042) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339772698647) (lf 1098953083654496264) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892547) (lf 8560090965708674318344) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 1098986069003108412) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 9150422813661565763608) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 115461539381284) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408012) (lf 936846588960456724) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3391835)) (node (node (lf 12550627467) (lf 112163071557696) (lf 12550627467) (lf 12550627467)) (node (lf 14027432139) (lf 1004418177973239864) (lf 14027432139) (lf 14027432139)) (node (lf 16712130743) (lf 882806686598234148) (lf 16712130743) (lf 16712130743)) (lf 864780748316999696)) (node (node (lf 1368103) (lf 9298140903429819285568) (lf 1368103) (lf 1368103)) (node (lf 15101255833) (lf 1099000918181838922) (lf 15101255833) (lf 15101255833)) (node (lf 1007727) (lf 114362765885482) (lf 1007727) (lf 1007727)) (lf 15033720928)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 8855419052257054507084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 127556167467100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 9002920932959310135346) (lf 8658067569) (lf 8658067569))) (node (node (lf 13758603409) (lf 105562780467216) (lf 13758603409) (lf 13758603409)) (node (lf 66524816023607) (lf 891794096455729172) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241477) (lf 882780299929878536) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 134148204101692) (lf 3359035) (lf 3359035))) (node (node (lf 5838675991) (lf 119857237147676) (lf 5838675991) (lf 5838675991)) (node (lf 11953832472922519257092) (lf 882796792805621798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1657395039200723048) (lf 81371108704276) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211625)) (node (node (lf 86441664369572614215221262) (lf 131955086458956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 132506252353743) (lf 891820484734795844) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114409) (lf 1098986069003108388) (lf 16712114409) (lf 16712114409)) (lf 918823944382414872))) (node (node (node (lf 4630814725) (lf 981890282822516800) (lf 4630814725) (lf 4630814725)) (node (lf 7718002739) (lf 74773166325768) (lf 7718002739) (lf 7718002739)) (node (lf 794719) (lf 666607514057605128) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 882806688208945208) (lf 17248952545) (lf 17248952545))) (node (node (lf 13892706443) (lf 981863889644355600) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 81371108990996) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 8560235080896750436360) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 8560199086184591867974) (lf 3162439) (lf 3162439))) (node (node (lf 84122774184073) (lf 8265060165114212745244) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575865442498) (lf 14966030378) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846332147) (lf 909808495837659156) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 2214830105) (lf 136354072559706) (lf 2214830105) (lf 2214830105)) (node (lf 12470512451469747699730) (lf 107764958199876) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599003) (lf 134154378182692) (lf 16980599003) (lf 16980599003)) (lf 918823944650850332))) (node (node (node (lf 11208417415) (lf 1008918477656555596) (lf 11208417415) (lf 11208417415)) (node (lf 7852154901) (lf 114362028195848) (lf 7852154901) (lf 7852154901)) (node (lf 843877) (lf 891787497707962376) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1044936275599786040) (lf 3326217) (lf 3326217))) (node (node (lf 1712273) (lf 95667712540696) (lf 1712273) (lf 1712273)) (node (lf 4362575901) (lf 107764957872164) (lf 4362575901) (lf 4362575901)) (node (lf 1925227) (lf 6789149498030877360148) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 13959528540) (lf 3490127) (lf 3490127))) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 105015708975160) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114405) (lf 111055640805412) (lf 16712114405) (lf 16712114405)) (lf 3539327)) (node (node (lf 12953329809) (lf 1008908577555415098) (lf 12953329809) (lf 12953329809)) (node (lf 134154513055892) (lf 122608834936902) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658288700) (lf 91266713354278) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 589859))) (node (node (node (lf 1138699) (lf 1080987068958376032) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 122605478903828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 7305739390291907379208) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 114362765885500) (lf 3490079) (lf 3490079))) (node (node (lf 14161436819) (lf 8043699234030272217112) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288241696) (lf 6376095780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 7231952420594004721684) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 107758515421244) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1044936275599491108) (lf 16577650871) (lf 16577650871)) (lf 963877532305375248)) (node (node (lf 100617059360903) (lf 1080976068271767624) (lf 100617059360903) (lf 100617059360903)) (node (lf 2039961) (lf 14966980700) (lf 2039961) (lf 2039961)) (node (lf 2105591) (lf 7231952437086679138354) (lf 2105591) (lf 2105591)) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 1116999922186387510) (lf 1204363) (lf 1204363)) (node (lf 1581231) (lf 9298239989218691383372) (lf 1581231) (lf 1581231)) (node (lf 68725718605901) (lf 14966161500) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034785) (lf 9003056040948131495986) (lf 8658034785) (lf 8658034785))) (node (node (lf 1679517) (lf 117657408552976) (lf 1679517) (lf 1679517)) (node (lf 8120639513) (lf 1004413777510744084) (lf 8120639513) (lf 8120639513)) (node (lf 7986815079) (lf 936857583271591944) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 9002902928456405270596) (lf 3408193) (lf 3408193))) (node (node (lf 12282175639) (lf 138548935098396) (lf 12282175639) (lf 12282175639)) (node (lf 15369609413) (lf 945847187588923430) (lf 15369609413) (lf 15369609413)) (node (lf 17248952553) (lf 936856484565254164) (lf 17248952553) (lf 17248952553)) (lf 3244397)) (node (node (lf 1564833) (lf 119860592590926) (lf 1564833) (lf 1564833)) (node (lf 123709085556881) (lf 1004413780731969604) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018041) (lf 1044943972181000228) (lf 17249018041) (lf 17249018041)) (lf 963877532842246168))) (node (node (node (lf 1220741) (lf 1135012670153392192) (lf 1220741) (lf 1220741)) (node (lf 1089971177395601554) (lf 860285394489851912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843423) (lf 7231790284410349322248) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 936857586492817464) (lf 3187075) (lf 3187075))) (node (node (lf 7600842263877932630150) (lf 8043699229632225706000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 1099000914557960212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642313) (lf 1044909887589253128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 1098992671576195142) (lf 3293511) (lf 3293511))) (node (node (lf 12416393367) (lf 9298167905236374257692) (lf 12416393367) (lf 12416393367)) (node (lf 8486466157489704943750) (lf 1004403883919212594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 114359142285332) (lf 16846315731) (lf 16846315731)) (lf 3424633)) (node (node (lf 2214797329) (lf 138553498501216) (lf 2214797329) (lf 2214797329)) (node (lf 16309248211) (lf 1098986069003329604) (lf 16309248211) (lf 16309248211)) (node (lf 16846250203) (lf 127550328897572) (lf 16846250203) (lf 16846250203)) (lf 1008895937198424092))) (node (node (node (lf 1122313) (lf 1080977171206242382) (lf 1122313) (lf 1122313)) (node (lf 3825508373) (lf 105012488011784) (lf 3825508373) (lf 3825508373)) (node (lf 106994141370981130044981282) (lf 74772964999176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 9003056044246666379320) (lf 3490065) (lf 3490065))) (node (node (lf 3422724115) (lf 10201137176) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 108858027065380) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 828743699055067156) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 134154378182764) (lf 3227987) (lf 3227987))) (node (node (lf 6107389979) (lf 138550679928886) (lf 6107389979) (lf 6107389979)) (node (lf 8634058123378647646346) (lf 891813887665029176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 828760191729549348) (lf 8121147479) (lf 8121147479)) (lf 878285499884830736)) (node (node (lf 1335331) (lf 1116998268757803072) (lf 1335331) (lf 1335331)) (node (lf 14430134471) (lf 122609506795594) (lf 14430134471) (lf 14430134471)) (node (lf 140754468946164) (lf 97860561813546) (lf 140754468946164) (lf 140754468946164)) (lf 13691543628))) (node (node (node (lf 5033517067) (lf 1135039058432458864) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 122605478952980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 828737105475076104) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1098989367538040892) (lf 3309861) (lf 3309861))) (node (node (lf 1677893637) (lf 8265123213309972791320) (lf 1677893637) (lf 1677893637)) (node (lf 17248559289) (lf 127558314950692) (lf 17248559289) (lf 17248559289)) (node (lf 16175194347) (lf 7748461254658811691028) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 10478020867438799962132) (lf 13690830920) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114912858300615) (lf 14966980668) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306077753) (lf 111055640952868) (lf 66528306077753) (lf 66528306077753)) (lf 1008913528579162128)) (node (node (lf 819750800901554310) (lf 1008919572671742024) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133398278219) (lf 13960208492) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 9002839868166017318962) (lf 2056439) (lf 2056439)) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p23948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58237ac73b0de91b2e39d86ca8ceb1d1c33a463d8e8e18f236dc7470db517ce3ab85f28e1f1d542f9470d8ea617ca385c74f0be514ce399853288bf1c3c22f47098e1a117a33bc70b08bd19d6384845e8ce71c4c22f466f8e22117a0cbc677032d19b633a81968c9319cc0cb41618cda0582005c6490015191e323800a8c87190c005463d8c7a002a226c1bd086e113437e874d0cde05640c1874b0b5a175c37d87510d2e095c15fc2e3057d101e21c840687b710ec1ed43dd88760f721bcc43d06f10df621e837c86a70c1c1a9434f860e0d3a1dcc3090771112e21b844a889310dc2244f9b83923e6a7c9c2eb1f2501d6220807486030ba41804fa7838e3d8a79fc6271e7d3dbe26e8f6e9eab0c3c7aa435b861e0d6a7adc5431eb53d0e1878f429e3307ac78c4f4b861e3d2a799c3051e653c561858f149e0f0104783421d85de08721c7c445071d0c8e1858322881f11042074361861e0d821acc30f06b10e262228388870f11141c3438d888a0e32142c2ed05090a26176828885170bb414542c585d60b12161c2eb058508160f48204840307a4100420783d2081a11dc1eb047508fe0f5823e87870c441e141ff83d207fa19ec30d06790f9622183e485070bb4141428785da0a1a121c1eb048508f60f5823c848307ac120433f861a0cfa19dc30d06750cde186833686730c3419c435d861e0d721afc30f06bd105e22084168827110420944118882104220ac44108293bd61878ef488ab10fc22a40b9861a02e279ac1eb1e693c3e0208f0e9f4b12542ad4fa38dfe199e3a086669f4300d418d4f9f88da156a375c7050dd51a463a086908e731acc39c40b980b612e419f40b5817202d4014431b86060c6a7cec46f003a080a7cdc4370c4e112a7ccc5b70bc13e5e0e48f849f2b07440aa4f938b720b12227c437089d3e4625784d09f1f140427f847c9f1b0bb408f82829f171bfc39fc7410e7d3e2601d806a9f0f17dc2ff85dc9f0b10dc313844b1e820be2163c2eb058d3e0e0cc81a302a93e067bd81cb0346062a7bfc015003a01aa7bec4b70966184a7bdc1cb02a93de626d81e51e493cee3158f3a860318bc18046558df219527bbc289023e04940384f7583d212bc100464b85d2074c18044a5894a14b4139845f03ea192c38942c985d60b227b9c2eb0b720b227b8c6150a92175a7b4c4850989287e7b488e694370d1c242831a942f285c50f841b14353dbe0f2807f04190c76245831c8d671be435945c588d611b42e24efd89723bf27b6c2e90c76076c1804f69843e235c1138883045223a421b8623038e3d9c2268f6902ce05cc465841d11c93da621b82271106071c11488e90c460ba410f88d71ece11347b482c89ed718bc2f14f698b72170c476841b11c93d9e0e380a50c99085e27c82e7014a085a7b2c61b05ed3d8e21b86230899179e04f8095011e179c02980289ec33d3431486129ebf0c342228443067d3d7603f820a9d6b3d74248848d1d693d766ca84891b2d3d6e07b83c284eb0b9413a4f598ca21ab279fc2e11e7d3d5e018831886b702141ad4f5582d205941ad468b8ea21a2a7a9c437089a06047a8c6fd1e9f1d343374f4d8b6a16cc23e420383d2080a7a5c08506b93bf60f48efc9e930ba41804f478b6e178a7a2c4f90a2d0e2e22280bd07153d0e042835e9e831a94381c7050e053cfe0e482fa9e7b0bac2e08f3b89fe184a79cc44105d6170c3094f378aaa178279ac54301ee08fa792c45f1e4a13c2799c4a700920cba798c1ed0e93019c33d86518e921942797c0d300dd3cb62dc86129e5718ac2ee4f298e3e19f2332c6e70ea21992793c63f0d550c5618183149e4b1c743a387089e4713642764f2186060c7278fc4db09d93c7618c84f11e371abc38fc73b0e3d1b1e36387470d553c662a085c30481198e0de8197089619cc3a886fa8b2b1c94331458d8b1a16543094f1580820c8a2cec1170abe04cc2c484f38cd61c143a140758b6e104a039c075001a01ca277c5910b3a184a22cc4f308b213ba785cf0b02860442785c0e7036604e408840e989b20da427840e781d2039c0d946839e2a1a0a1c5c50b07153bae222850b071d179e0c38189011e06cc0738eea8bcb17942fa85e69dd707a40508029030e06247754ef783d63bda343c4450715192e32586868d7f1be435f46899e161a2278bc5f30a2e1d3c3a887268d6f1d1c363463f8c7e1ada78ac7470e293c4e1b98db49aaf136c26c8d569e231d1c3444f0d8ba613c2370c4db1e19191632286e08e2f128419646418c821c5a787c4971e0d1ae632086b89e1b1c742784f0b8e8e1c72784c6170a2d3c1e185837306453c163a386828cbb1c04093c72d0cb9048e091812700513c0e092812100513c0608e811b00513bfe05280ca9dfb016c10242f985c20be277dc623087202940e3844d0c9b1c04326865d0191257677d829d051e257277dc97b0526254a77cc36b19593bde0758539047d3bd60b2816906bd3bce241857f0a953bc67788ef31bf6094472a4ef384ba091470c4ef19c06389c1258e889ddf396c1338d7483db07840f64dff9bfe3bbc7788d89048e382a6ffcdff04ba091412c8d6a9de3092c1308d609ddf3bbc6ffcdff04a2099c6af4dff9af609346ff4eef9ada37d412a8e2e9ddb0a6c14e87a69dd7015c0d9431786060c5a774c1c905ed) (q (ReplayFast.packedGroup 6 0x8f285fc2ed05d2052c2cd82aea12b0d142508047065d182e2fe860b16570f3c2d14ac1806e425253cca7915812c3658682ac96230fdc1554b0d8bfa0bb430582e92182168a53cca79161a0bb4174824704aa2c4485f8b2aa183052c15550bf8b360ab253cc2eb05da08f4838853914f22cac1358ac0a17b0bb417790bb809e07fa85cc4f90a291d561cd8754a16f0b6439642e385c616b438549cf85a60b644e74fe9838a3fa285ac037062a3ff67fe81ec8a7b150429e50b399fa39541358d72a163126478a50af8c6e07641d18454a043157c2c04f37815e40823a7c41b0b5618640de874f05ba3cda856c045006201a47ac8316a157070c854c12f0cce1bfc22750a782e6170c209506f8c3241ba852c1d520913f067e082faa14715d414550a18c32106c225509f88320d34763509d8c4e426284dc1c7208142660e3844e87b7045c2af83daa12f1a04339509589260c6a849c1bd02b610747dc40f5853203d213bc299022a158413b5091897e26ea847c4bf1389423609483e491ab106c46a4f3b8b563cea845c1c3026542262af858481eb045484440f181ea03c40d9493d884a109c20c893ca113187c7d1c1c31f45421e0e082d90c360a6c17b508585d6059c0d9508382ce0b2281ac0632069420628580bd071940f68388dfe9f7f07247df47278c2e40f226ac70b0e4d134e269846109a941fe0dc864d0e9d043608c8567032e1a4c13a4105820a0434014466d8cda03227d9c1c71f6540060dc80fd00c6400409a4eff886e045c77f844ea0fb01140fa507b80c604ca83cc0fd036e060a83bc1bd0e9d17662d585d8a0eb0a0c2b88240a0e708cc15f506d823241b2838c0eb047541be2258f379e6e175a836c43b05c6159c119906b84ea1a542f9506987860f5a79dc6191e75419e188830f082141960b3818aa0c70064088505f86ae417a804d0090da941860b681b29ebb3d74065505f8bea17e420a81a50d0d1136214844ca0bb190433b505b8c821ab282cc6050bc5415e20d8f9aa0ab1704164505380760134014406b809a01aa828c667209f1a8417d4fd18b6e3f42826c1db0c761152825c1d9209318b422a50478dd21bfa80bd01706f540460e79010a08b0be4821c1850ce21a92820c0a7019140fe7fe831aa07b13a480c503b8c5a3f6281cc34b071540de0b18165005140d608a81328cdb049c33646d38dde1b4a393c7270a29400680080caa067059c7b9503182c6041c0c5502f9f920bea816c5f70bfe178a815c62d205316e42f1502787ea01ca812c61b059e3fa2811c34d204313f41bd453d8a7a184a80fc6410cf5407677a838ea03701440365019814a13e450d4fdb85b63f6a80bcf5d0191405605280c89f0b0b6c7c250138c020b22808c63708a9403e30d900d85f21764805c7130d3d042608481030051402637483dca00f018c0654fb19f621452802c1c700c63e8e2278fa302653f9e3128fe6a00718b47e650018cce196a7ffc1931fd13ff634086b49f6b018c7da4ffb83560552204c5b1069a10227fcc2f71f5e04ca7fbcf0305113fd6057837c9f0b06ec7c244178b86105a7f9c093011a00a27f8c11f050d3fbe053837d068a145a7f6c0a51fd13fae01f80a09fd30be47e080c89fcf3f1439885149f0b10a47c24fe5823e0a227f1c04f04053f8625782029fbf054c0394fdd822e04ca7edc61b05f13f660e784549faf05a420a4fd589720cf27e9c15b084616ac2044fd186ae10527e7cf2909e13f360ec839f08a93d460de8f509f970be47e4c6a51f8f1c0c22745eb86ae14660b985c30829144e28c85eb0a253f160dd8fc38c4a0be27e0c65f0d493efe31382f89ea33e9c7a881849f673ecc0654fbd892a13427ddc7250a2d3ee60c28f5108953ede27b832706f91cc635387309f6b03347d9c1270e02113a7d8cf77089d3ebe33586a49f5b0c9c1a44fab809a01ba7d4c44b1eef1c0c3974f659e8a1d5e3ab80ca9ebb1b4432c4f5781b201ca10cc4fd04313d4e32286b09e77112c2ec8f378e261bf278ec65d01953bfe32486fa809b012c02681b29df7191c3374ee9832e1c3a50dc0c90a2a1d5e33087308eab140c1c647538a0614923a8c0a701951d3e30c84290895150e07b85430481176e38985da8bcf00fc2f34663886e198a3a6c3031e391d2e20c8efa8e8f0bb47bb44a583c612923a0c1bd1ea51cee0178f308e6f00c450d47338b6a3cea396c2e11ec90c76181831c8e570c0c7ab471789ba3d72382c3050e2d1be63148f3685f70b8417d420d83ca0832105c1e504150d5618383548de3071477f4329860a0ca2197c305065d09de172827683eb078c0fa41f383c607ca10cc2e704310d4618383508d530b8477442f785c20bda17ac2e105e90bce17082f286330c0c18c43b786120eda195c30506550cb6182832c86630c1419843b386120eca1dac3090769102621c840886f710f41bd46a78d521a9a34ac6a90d2919863548660832f1c140cb46718e0a19c236bc7050dad1a6e38286f08cbf1c1432f466b8e0a19aa005c69b00151a0634d86808caf1a6c32b46478df2191a371c6f90dc51c96396872a8a671d0429946e98e821ba2362c7410d891c4e3a6874a8ddf1d34377470b8ea21c2a324c7510c911b9e3a886e68da31d4436846978ea21a5a347c7510d1d1c4639287368def1c9437b41618e76) (ReplayFast.packedGroup 6 0xbd631282f49f773eec3514fff81da0f0a7adc3111eb53f5602883389e5f10ac0dc861705b63ffc8224f2d8abe045c31082a105f61a8433386e90e7e04cc1ee83450b113ca62e18173059130e630d85ab201930c626c8a3f891628fa46ac39d2021234602d8fd4919f233c46a88d097f318ac7964673890a0e9c1d683630a1e19cc18a4bd197a2095412b8c3697a330e41358c4e977b181c2924bb7a1be0eca5d8c5b7081d2eae2508345008e0cb25d0c27904092e6e2dc85de972b128c83e4b8f89420d142624b4384f208fa5a0c57721192b4e231846106fe0cec567c01706b92a360b782c295033d4c7904a45948a08dc540824d04a62a32540ca8104ca2d02565ca730b092aee0dd90449543039429883b894e71a9c3a24a45846e2b2c5228a73049e2b4a522c237148a2b3c5658ad304a242fc5834a918c4216143a286a705f52a1e31082fa94f30dac18e4a5387fe0ee2522ca451595293e0a48072945b0294200c1c5204908de11b8400939b035c050440185d60bb4838823d0a722c1c539826915a50abe78281f2846f08c411b84930922273211bc237055e28b4135826508022e3a524c011003e028251fcf211e3613b2516c2eb05da2ac411e8a2d150e1684517c46508da1342516c25915190ede21d83b688030bac17690c0855f0bac1769070846f0bac1769071046e100401b830303ce128c17682e9145a28bc02283470e6e1aac35a86ad1e0a195c32081f500d23da4149812b0af60abc5434a2d85d60bb401c8a2d157614e412180191e5e2a82516c2eb05da40fc11d801900722a8406984c182a601b2200c237006e079c25182eb05da09ac11e85270a722cec0f6830303ce078c33c867509b630c211bc23105d60bb483889cd04d62a420f3ca791456079c11b84c11762121c5298a7883cf10041b981e68803183c2fe90e10a4a43740f342ef9e5213b211bc1e7046e183c2fe90e106e6149486e42df85de0ba41174237949229e451f8237176229e48698b95094228b4260848703ce0d8c16f8345008e07b433c867f0c7e1adc32a832f065a297c03381bf022e029c5d0836f176e2e6c5d5866d09b2100403e8352947f29242608bb1090e28fc7fe8b42947f130453c824d147d292653c90bd098200bc01b81e7149e29225d8ca79217a438461290e114ca2ef45e88bb116861abc38f8b3903ce0d8c17782e909da143c8684bd1a1c2079c1b98bf8977b1304870848d18492d0e260802f03ce0d8c5e883189673136c59c4a4f86e6295a260cb430982079c5de8a4e969312842614ad7809e2c32260c4c103ce293e56b837315d1130687084c115f528d618c86738ce61ab2260c2ef14f20bb410081ff093a010c24281e706c6434c85e8a4f06321ab432082e9146a2d2456790dd0a1e13042bd82aca1bb0bbc17490d1813208ba5a4c6ad0c821ad432b82ed05d22d240348f690542254a5e8d0e114f2434c1a3834317a140fe130826b150d079e53c90d103cd2ef601b803114692e1e7ac831a969700c418d8f5900cd2d2601886b50d5a195c320806905323da2527c341068e293a0f3d0dd03ce2d24243848515ad2d265d8849315f5079e53c90dd03cd2d161a38f68968742f453c4b3381a62c3601d814900d92b7608b908914d313cc0974a5f808e01a2522c24515a528fe85e8a448a5b0bb41748b0c83cf079c515852d147e2bec12a8b48947f28ac2a282ed05d228fc565824b04ae2b3c5868a72947f28ac86982ed05de095451f8b448a5b2b5c12a8b4283cf0bac17682ef03ce14b45298a5f0032090c236820094bf0bb417781fe94a7434c17682ef16862d145658a3f969607fc01b804f147e405c0f64a2b85d60bb41778207847a08ec2368019040d273617582ed177a43045a1452d85d60bb461590c11691079e0f38afb049a2e1a0f3c52d1456079c11bd0bd1491079e0f390bd14d1079e0f382368ce719042614237806e434c85e8237149e18fc1a086ab06320dac52f4237a1a60bb417781ff040242f4021801708d6293c529835d06820ddc38241e7806e0c0c4e681e706ce136411b8673158f1a040f649cda1a60bb4177849d0942081c0278a4e846f0bac1768237046a2732515c52d217a28d2296d0d30a5a2e5456e83470a5f00dc81f81ec8a5b2ccc56b8b01006228ac2508345008e0c140f382df158e136c87287190cde130c26285310a5e14b430e85110e1e1bac87383190d561ad431f8657065e0f6c03450e786d62bd2872c031068a1acc18d501780620d1433f86b30e560d9c80b4b33868a0c1416f802f21ce28b45db90e51665439e01783051ffa1cda80bc4a1068a011c33c867f0cf618fc32a86410e0a01a403384c3037e029c2889016a1cb128402381e709b607b433c867f0cf618fc33a86550c821c1419785310a5e14b403484c3098a13dc1ed861d0dd61c3a86eca7921ba0bbc17684610401417682e84c4a1c7136c33a50e1a1a229e27e3c00d06450d4626e83508d2711ac1ae427784ee3f1c34950dd94f2437419150df8c8a1af2328c0690ca219ec0f650dd85da0bbc00681fea1b7143c1d450d9892230aa86bc605034e43561e28412a1a70bb417784b900b6081a868c2ed05de3dd2867c0170141433606c806c8653128419450cb80a20cf2864c07f09ba0d4a863c14b0565431601e8322a187125c78a50c18a72))) (q (ReplayFast.packedGroup 6 0x5f448f508d8e7a16125d0c46508c209e45d08019048503e60b180f88bcf07a42f3410d8876043277fc1c31dfd3ed60df8fb48e9b122c3a6454b8912152a80bc48b202d3cee20d8f3aa06b06fc81a4fed838a3fb2226c2d30899408e07990fc8f3f06f43cf464d838e1932594c48516512fe61758bf8a02b02bc811440982be10227edc1c5202937662bb908c907f06ec7ed473786061cda38bc1e50e2d1aa631386a886af0e441ab475581661d5241ac4a1094637623e3c83f224e20d416687c6a24f0b3c16d87b0907f208c41f82d50f6544062429100a24b12542cb8f90a24712a42558612a23f125c86242758ac209d2884c16908253a9e237846709953a6e02c8338993f12c419d4c9580aa06ca648cc91192a44241a28ea6992b327c64a4c919d36327c6484e9ba2123a6a88ec3411b3133b6676825504a634ba676cced04d63852889d1131c3e09ac678511384aa094c6a65109868e0d0c75d4c9f995e0d0464f50fd8352069c87bc53d048143c60e0812ea1df07a418684b91e9942361e3908c8f3f1074225479d8f3a1e7c23e4e79837607140e088809ccb39941b583671cf1399673483691cc93fbe27b80a70d4a1a8c32f86d70e4a3fbc065505f9a7636c41358ed8882b141c23e435786ae417c22a8199033a105430086868c9b02943268fa6a1d3029c27b837ca1c317e430085dca0c311048305097839a3d22849c61f21113e8621f8441140224b42148a04986309ac606c25715992ca61a08fa091f3106c47c4a5381c2294a590c43f088a2c7606b83ac840b08141e78adb223a2c3e1328b78947b4224373873c89af19d426b911a8ce7187c849431b807243ba102c0b90682121422b843f088a12f41e98a33006a0c6c35a868103da2bb406b8672817302e4221844521ed02e625e8b0f146602e41e48b208173081451e802f090e078422b8309181a2cbc29480b9212e135c88d90f1178502e622184450172303459785290612081451e802f090e078422b8b29212e135c26c911b163930361848b0f097a28cc61883d5181930c61028a3d005e444c39b4c0d888611148704b0f84ca2c3a5ebc02f21fd2c6e13c82ac961f110c222911e840b43945e380d921ca2f1c58d804f040a11ac21f8441088a0eb41d3850f06c601bc5eb800f005600f41b08b9918622f0a102cc0d15c2081458790fd1626303458d84bd21d209848848a32a1e313645eb4205981a2c6c02781af0c1208c48788287040943c660690f0a24300e488ac0d100dd43c601c8b1b21df013c260c0d10981115e25e849d0946128422b8a3d181a43bc51990f1222a2c3c12a9108a22b12f424e84a30942115c51e8c0d21de28cc87e8b13224a442287ecc0d224543be25184a108ae28f424e8b1b21e243a6129825f161e44845894ffd84f208fc00c8ba088af115c88a90e900620d1c87890fd1ffa43ba587c443088a2c3a892c26121e1445625e9125093a445425084a3224e0f3c5975127894209a45bd512587a228ca891cb1b2243013c5d0511f96f602e458a4b0f968e02e45874b218886111459080b91795447625e8c2ea233013c01c8070a22b110c2228336947b110c2228a51017228f2877c4570882111418c836306ce0d6c8774b13888611145b080b91625443e0228650a1f33c1432750f18886111487c4c2f87a628ca5fec6570d812a9613c823c94672ae45fe8aff185e28cc54a8be7154930be53b81e1223230bc55f910f15fe43c424383070cde1acc5528be7152a00dc1b38318985f2bfc6179114a2371104222808506c1446626d8a7e985f28cc617511594ee2bfc88a8c2ea22f1104222837106b5445688a8bfd953e2ff45525115806e121c1b3831922272b1c35a511181ae0eaa887c443088214a42958aab1eb62a12871c4d90ce930d60f2848121c5308e61a8c230ba62e4a886c29b221704bc7d782f6a0b7416c7b4454b8b9a152a884c3d3165d43f622184450946128487e5107803e0442882c36d154928ce51983411531425e84b90fe958f121c563510381d60442880c3470e5507ce251804503e543fe24381eca1fb2f5c05c8b28a1f70a2411f50f98946128487bcac501722b8287ac1c90c4e0bec7a08f9aa1e7054c1fd4a33888611141a3833900a228ca878c443088a128c2508a7d01722a62877c443088a128c2508b1d01722f0a876c43f08860fea875c0a71f6543a6221844509461284870cb1901722e62597c443088a2cbc05c8bda9fff110c2208ffe9ebf052c1fd4aa187fe2a82617c3cf152930a629c8c1b81d609025fec441088a0dbc1ad432d8092129c1964be786e610fc2228bb581ae0e9a5c4cf8b0b112bfe5c48afe80030d9c26c86df0c8a1b2c358835300020c725c4cbfd176a306c8708be71852122c1b384d9006e0c74357871f1e1a2e22606c0511ebd2ff61e28c0d079e30bc8708be71852180c2fd8441183617741b483ff0b9a28641b98bfca1cf13641b483ff069d439622184451fa94386222844106b60dbc5fe50df8a72090286ec44308823d6a869c4430882111419b833908d6005c1b050bf806e284e7fe8f2092070a2c15848ff8c0617ec2f148cf919e240c47f84291201240e20e84231205284622184411422106c50950bd837a4094225507d888211141ad50718c4e41160e4902ea07f3eec17d50259eee145a806c18d089d) (q (ReplayFast.packedGroup 6 0x3f5e2db8fd6a29315dc8a4468389721a0a1c0c4df0701327e8e3915a87070e0c64f51e99e360c528f3c1d908a947964888965059a25ba8f1c6f50d5d478601a80371999477e30e8adc896712cc1004fa98c463ea428a51dd92da262c14b89548e631cc48df51db9f2e261a8ecc96d21ea261a8ebc99912de0a5c4ab4fc38e623f0a8eac97712b20a5c4de51bd839206f44864ec5868e0d0c7624f2d83823cb2398c73123790d4603f8350a3a7075c1804f959e023e526e2c48b090a3712758c487091a124c75851d1859a47127fccff91381473e4bb8919059a259a8e6ce3518f20d1c7284ded9bda31928e5cc871d0a0d1c73351c989163ad28e3c62320493eee3128fbb1f8947160ac8abaa2e745cc1fd51c383820a848df51c1a2b612fc812483d897e145a3c9c793107946fe31282faa32f124c85a4793a32e0a843c951bd8c4a14528acd1591eef3ddc2894fb18c463ec28ddc1c91f97189c7e551b98e623f0a203c5ab02b6108c20351b7838206ec469483d907a1e9a7c5c61f1f16424a7dcc1c71f7146d62a491b5210d3ee62138fb8a36b29cc2c351b394e6450a03ec29f0abe045c03e51b1809207d28a7c117229e4222361c063097e157c08b86c2a35f00e405051ad8a9218540e2829d216e46ae5399088a35309946a0488b838206dc44551a787224132493c41b124d37d667a8df504a635b28d2c1c9089d468e64083431c79438e8718678a33f0a7c8cf5187a30e0f928a6c0492299468601c806ca2671884899519f8c3e467603190051f6706547d9519b8026008405050cf801a433a490c2d3124146661a08b48a32f1e4c14b878e907b20f414a881ea32b188417b51939c3209346db51919b02380c12a8e88867f12c419f518f81660e220b0c62102c1405e80b8bd6a31b12c419b43bd8c0e0f941de83110829248e16582d705b2248a74cc1171d31462e30085f90bc5282e31086251415285621584231429462626f835ca01b12fc65c8ec19d820d0c75646d5864e0df436a86d10dd21bec80691308107020c04081b2a30f015419d51859eee45628c1c615084a112a331c41d02b6198a6c8d1290b0d29a637586a4901f157c08b8a690b110ef61de83e484ef070c8b586ff0e7e187c08a82771b2203d2348c1150ac21a423c9c7930532203a8c0ca730d5145fe36b86a4a2fb06ec16b82f68a1b11b4239850ca2f704542b0916ea2e30a1c14281250405060e30c80fd0852060a565c2a1210e152456546d38c2a06f4369510b807e044287cc1e903d60a12369c2dd0da5060e0db844b0dfe1bf43338f4f030604ba369c4290a921b4c2254749805e1d245eb44158a121052202c40506f540260df9170877f0efc88444f389e643c22c5c58b22c93a660e08e989d6f152456e4d9f897e367a74cc0fd05ae442a6c8d0f91b21367e14b8d908bd3367c1a18d928b17157c373873d0b11161e2c585e90b0d32762af85889713327475b83471d311a3e2b08d9104662e2439e818d0d1e09d2369c6ff0dfa1cfc38985850bda3dc2204c4090da6405208cc0af023240227e4c2a11f91402619385672011176e30a908705b215242ed51799ca245de71f83411c6945d616c912ea2e70f141f2517180c619928b7ca690b0945ae30f844e9be7007c00c80be9bdb37cc1a38dec825304a41454ced873a076c8244191994633b41a28190a2272b7444f50f9a1f242a26e3c1c3037e228a6d0c61f1381328e8898da122d6371a5fec047212a2ff403341918322328a8b6c051071145ae12b826b1ad14026804837ca2cf459c6d94665822e45943328132a2d310a416d8f9aa2cf44746c75165822e45828b1c11504e94586193915f8abe0f728aec1c304ed456e311844ea2b3188c2244da1a2263342676cced1b41362e1a383451b15455e62d8d8f068e36ca8aac0371e41454e2b082990b1145463138fa28bb7176c34f514f89e604ca72dc5d30b9e396a8a6c4a706610c761b3831c87030dbc1c0514b805e2f5c1a280470e9145260948288855f0abc33c472d83760b6c39646ef8dde1a7a8a0c5a122812f462d084d283232f44625825318e104d601981ec826304d40c68130830706440c1444d8c3211327fcc979052e256a7d6c62103823fe26d0cda11992095c6b24dc191be03f44874dab8c3e2e226c6cd8d1b5636541b28dc08d07016c10141f3894607cc34184c299472f44631416182c20bda64dcc5b1f5a363a0b0ca730b1103766518cc10682326a03ec5490c2a029c21e81bf0b0a1d0c39e866b0dae065c171870b025e04cc1bd80dd00fa16ac07e80ff00c20584321514780b20f8c19e51458386158408a861f089e1bfc348c6670d221cfc8a250f9805a43e28a2c275025e095c2c251438c2a15242c251418b36126a89fc61f227b070c22751379ade44dc628513b86ce1caa35fcf1b06391a1634286bf1e6544e663183431b413eb61a18d988d870c9c7d683dd0dce1b0a89bc3431ae144d60168c549f9307047e4513383922e22898c32707b944be0e48fc8a25b03ac11f40e781ce04427cdcf9b1e821aa27e4c6271f921aa2078c0f107852e265c4844e9b2315842c44d8da25a36441b48d8ca25b0d9c1b58da6a257038431e4f598062019c7ac872a9f173e2c22751298e7e1ca2846c68f211943e602281f321f2019a1c0c3811e95449e028833aa1fb) (ReplayFast.packedGroup 6 0x2a82142c56f05094a6e0b382c28017002c3678354a5333d243c95297892642fa94ac23f04da07d2949c2290fa93c6678c840e8cc7186433142ef805e123417781eca5231eec401528f8fce0c9c3f1528d8456213a913d2270d5544ee245913aa517124c0f65289a4e220328d8c4a7236149ee214841b24f54a1e3c680f510014a1617282e7100116fe2df838ea507071c0645281872a463a1c3c30d061e140c1cb8386a4ff0e648c74ce999d248623c8c7a1082e1e42412c30f0622209420b884aa4fb0c341888115022e3aee40d8b4110d11dd63c18771097e1dd400e830b002a0c341d68ebb19220c9c03683eb0eed49ee3b1926b0ef549e693c887b0c4621f293cc61d0c3e21da84fc84b108e427c4205277839a0c02763c3671d8d1eee10f87d48f5f1ebc5a087ba97630c3c1888bb0a4eb0e74939c30b061e0dd265bc3ff196d49c6285830d061e02f41c7526f8346066c0c5526d861a0c3c281838ea4d705a48334e9d868a3a72775c0bd1dd549a686f854301e601d27d4c4e91f5145a68b48994a4cf072c8424e559caa36dc12c8e88a4cb345c6c3826b1d2d47f68fe8267243147f68fe8cd504a2330a8fec24f04d235aa8b5c29d225d45a648891691335432e25a85772195422e1518f8c9d63243c22689629c9318a48fe4ad386da2b4a6e2c29b0522254a6cac1150532422a297c4930a5d364e1b38e488aa73ac46e28d950902364a2a6c54d0aa611f26b4c29f13812e6e3178b9a99a333441278d68946b12142518a349127225c14b8892867f140c19f439b8166140c1cd8686a203071c8b541298aee04a282dc34720b64402931c1d324151a3e25f868e976f2edc84a5261802e003c037525f86fe12e2265c46d08ca132a92ec52109a52b4e569837f064600340078693067549661e78e1ca4430ddc5d54ce984aa099c1358ce8a433486412982651c15486668c824d19e548262b79220a1d3157c9045019837240627b7c2cd1f891a2627886891edd05b631a924281db030411740cd82da0f04208403b807603b2063c0c7031e03322c4c61d0d421a8c39f872524321622347c6230d1d2aee30d815b08462aea7aec0a71eba43a2923c5b91ed52d2e0228485068e2d2a7d3cf771f4d444631a9246a04b13e43119025243d42d62358473048245c23ccc7990f2e00a260fc493090e38e25fbc46106792f962b7828689e7188408b84f319392f3e1cb9010975f128c2614b378b2e3ef257cc11f05da184c14582c12045298e27e81188d5f1abc57c472b8886111492046af8d5e2ebc5f38bf68d5f124c5e78a6324b242d42878be50e561abc38f8c1f1e3e2cda5f2c441088a0d8c1ad8be506ce307a85ac43f088a42d41b1911117ed42d65e790b514c52f3e249803724ba2bfc22b81ed0cfe19ec3598641179e0c6426183630a1e2fdc21f844501a60eaa5e7c34121ca2f3a92ec43f088a2fdc069925aa16b124c92c90b4a4b714841d65259888611141a3834315fe49045e752578a520ee292ac37124a701040504b8f890e2f5c80f8b8e855f0abc0f6525191d203f448d524f839a062a926c683017a12e2837c429037a41ba7a0d21f1e8246fa925c169039e062a924c0a50cd9153e2ab854f08f94906256833682e305c49205231807248c28cac5d720164652923c2a5212d49160b985c38b860b1a921c2a90c9549060b6802887130e1c1c486070b7f06ac1f2441782e6105a2ddc5bb0b7e11f291fc5030d0d48f6059838ca47709ac57b44dd887a10e403f84dd06a948a69169229245d480e2819202a47300f48ff52378d6e1c740744b7784ce2dda91ac529087210ec1d9522f887210dc91752338cf207b2918c085005148be2e6842ca45b10f421c84d9069d0ca621e843b06513d4e7a9922b887210ec07083b4a4531adc37940ed81da00a2913c63f21290576788807b041a057431e435389b20d4a798c02f0142030479852258cf22f5a360c6c123571a045eb5047a2b6411c1ee4d8b85da15bc30944b980b612e269bc4c9098e11f262ac6370a0611540ce838c8bd331546c585e8897312e419d4c5598c231541a08c569a4b11ac23184d08a7f14f411e453b9a9234941b28d368a6f14fc29d86128a6b14dc29a8612a0ab071431091ab05f5414682a8f42843302bc10c503585f60654350866720f50a560e2829520a240d2911c4f70a293f060e28fc0a4430a9c7f24fc19f82032a8afc11722bd41ee0df907a9f5f3ebc8df521f8c46426290ec6290bb9486e30e90990dfe1c0439f87250b0248662f88516a4230cdc8c691a3896a184a4e7c9cf2421391e8d18e46a42f07a410e4d91897e364441e5201a402263202ac0550671485627c883ca427071417c521193c20b2c4ec520f838a18947f782f89dc73b4477383ff1dc520f630e883ca41b3f04064520b823e05521c5c391071547be8f78d3c9fd318847f45209897e162221ad1e30869481e27b8fc2a40b042c0c5520380de012c028838ca403260c4c58899235a25b28ffc05100dd47f62aa85a2a3f715542f251c18c3a47028fcc1d3060140be313902ea3ef188482251f58992131c7a651f3823e0ad28f8c20515fd42f631190bca3df347c1a08d28a3db258c48782cd12d947ae486897d05aa25828e3c9bf084624626e2c4931b89222e0df888aa2c70a648b14ff589fa3fd21dfc5bb077d)))) (q (q (ReplayFast.packedGroup 6 0x2bc5d88479003a119c23a830b08de005418783f507ce2194424879d030242bc1c3877700da49d442d806310aa0d346528c9306d632a20c0c47508de044405783f508ce11e41f3879d109221ac75384bf03024124171801d002a4332171c0af07ea0f9c4248ea7030241245d8886506160c3c17190030732215442d834d1712329c1a18ea285c70c3c3bb8cb700c6329a0c0c01d0616005418681d908a60b8a088c0af0a2a18ac08881810ace0fd411487d50ce60b2c2f185b9105d19ce3bf929d1fd21f5228ac11107ea06044268515015e04441fa818110ee4a7c93c8567254a157c21d84bf075a49c44048f451e2e1ca42d2873f21d20a747b587d48a2b02bc08883f5030221dc94f9279254a2ec4438855f08760c3c188884d1d4e12fc7648ed308063c5a0c0c61f0ace02bc5d886d30ef6145404f8763037a056c20e86730e8206041348f8a8a2b159c36980af17621dec30f8111004600543b9841908921bfc39f86eb036a072405087d50a2a18bc7a48545051a424a375c01d00460054050810b0dd60a340378f808da702bc36987dc8dd73e2c36ac5450bc91b4e30f90990e02049c37f873f0dd2071c2af85e50192031c2a2819520420d141ee45678ace04441fa87f28acf4aac30f91a50e0e1a9c0e4829d05f51456185831125610446088878a8303187c3cf86fd1e9e06f420e815b0ce6096c0c04111822e0a7c2af81110faa18840e085150ace413a354c62b2051159e14f86670e7e04bc13485848a2b0704310829f06160c4417b910d0d4203ec39f83a5874a1612171c06d192104460578479004e04440e68515031649bc0b3824124ee0bc43dd902d05c51456057844d87a61792171cf9d1205044608880fd0f55044600a802702220b8a1d2c54507ad0b8e11383a505e21eec14f830b062208a41eb854523be0b8a1d2c1b7037e1d8a171c80b0f06213c3e180a5200102be3ff86eb041e0b8c1f583f50fe602bc2ae83a510da159c40f844d10e6106c35487d505b23e5a1d2c55d07d6157c2b08817074a1c1c35385150faa1aa61518f9d1fc9145616c829d0d5102be17183f50fe6186405786d30e861c0c1d2c619234a112488087d5044e49ea057c6eb05c60fac1fa87f30c3221b442883a509fa02bc36a43a585c60fd43f9847908ce156c39e87010e4a049c30c8861074a1e149449282889b0c3c188841724d620cc22687c4874b0c34187918f25021d5442c83a510fa13a427a85148e7b0c2c188907725621f12369c5492286160414e87d504521fdc25f87dc8bdb204425f881c85c71bac173847908ce11d4237878d0bda1e9c959861522861cf436987a307ce1e7421d87450e160b8c3b4474589f213f43d283870f351b4e95991430e861c0c30a86d30f0e49ac3d0841b089117b63c6847908ce156c185830d06221fec30a85490bda070c3a2926b07ae03ec8bd8add0836112c7618eaf0dfe199c39f81310b0e489c39b4745804e0c2c00a8311256917b623c84670ab6009c185801506224ad42f687d50ff6152423c84670ab61eb43a281bf045249ac1878311044e3a9c3b8877b097e3b8a3d6c229003a0c2c00a830d044e3a9c427806d0f06018c06e47458dd61fec2a486150f1a11e4233855b09f20c2c18883d701f62b743a28ebb24fa45ba3a2c3e71b2221222f6c7ad0f1a11e4233855b05b2421c35086670bda1d143e245eda10e1a8439f861b0a9242242f647ad861611e4233855b0622005401392b68f2301c4648478d8ff60a7c3c547698b561e42375c7ad0dd63bb43dd878d053e2032375c7ad08f2119c2ad86eb0f4e203482b87ba8e8b49ac878887310f6106c7cd46eb8f5a11e4233855b0c2a152437587690abe46b48448acb0ebe1d14353917d012a1e1a3b4c47908ce11d423785ed0f3a0f9c8ba87a28bdb0b642a4861506160c341888acb257207042ae85ed0f5e465493583d701f644348bd8113083e0f9404f88548dd71eec3c685490c2a0c34187880310ba20241f38807022e42243a186eb0cd6459483d880524fe1da242ec7bb0f1a111c1fd83d9228a20023d6c47908ce156c185831107d60fd495d92bd10ba1eec40486d325621eb242ec5490c2a0b6442e9271100e20248c0908890bb45d475d8869109a21748a187430e8a1bac3539161031a42da95ec80d10f645d43dd52bb8ff60a743dd87caa0af421c35086a50cce1c0c95c87c521e249ac43d905710e54ae6013830b002a0c4495bc177256b04441eb50f186160c441eb83e701f621b408b90f0a56711e4233847508de0c34188855f0ac21e745a0878ea307070c8c152b182160f5a948c4f9238108b611687d48c7318e484b4ebb861a0c442af85611d754a263c28861014a4a22062c6590189403617082e7252132de23c846708ea0c2c237830d06221e74436877710d6219403184bf196e40325c4c30b061a0c3c5c45281861a0c3c940529d814e029494e4791861e0c443c84801861a0c444008b41100d1ebe18683110abe15843d752af85860b140cc85f51e914ab60b3924ea2f70c341888add22f621945a08818a557089c3ea52a985b62aea1d2c30d061e0e941d780b3071d4a9e30d8fc0a54b0b8417387bb10114a8e1938ff4a543189428b529f89ee13e494ec85d24e2202294cc28d2531175e2d5861b0bad2a860d48612950300dc24983651502) (q (ReplayFast.packedGroup 6 0x10060538fc0852b359c6b98249199902c63e48401052a02c490b85f91f990a563e4821f08021f2423d81eb03d20a5409483f507e61f24200847b08ce1fd43f087650fb21e243fc86c30fc90a561fa87f50eca1f4c3ec87890f9a189414a44cd83d60b0c16281a50c02485a23dc1e90a0a18dc1ce821d033a1152200c7c90fbe088c10f822108ce466c1d284cd08f61e0442f883b106221fc0538400899b119c1d4903a88f7119c3fe847b09ee1f8223dc4e90c2e1f843b287d3014e071450d447987e6042c15a447588d211c41f984cc88df07149034467817a142c90b444984a605fa20bc62b1e8d103e35287032131101621185d6874b07ac94d43a3884e3e5a013c173004d0e8619386d10dce0df42f8913084ef09dc84e4389810a3faa188ca09125e108c500430f91a2432c7f2430d8fbe1fd427487fc861715ac25d4291807a01ba112c0150b7a170469b41318f6220b420e882a823306f40dd81b9115d009e0f585c28047189481f401d803a320c1a28e6a803b0d0c1a08c8a802b089408c80270262008c00e801503af0fdc0384027804e008c185830d00be32442d08449068638d208cc29103ae0462148c3e90045075e112802700460c3c18883fd081e419c9358bb10bea066422a83f7104a1ed4429884d0f2a0b440c1411985220464013802307e60fdc42688490f2a188c08b81d71f450a4604c830d044a0c3c8c78023061e0fcc84f884c844b008c1f987f30232143c11283ad24e20a443b38119243e071c38081270712032a148c02307ee075a116c3451c6108961d092aa8263009c011830b061a32442d08c7882330a4400e8131002a1fdc3e781190ece01bc3ee8023044a1e2c1d287f307421f541548466844b009c08a907b037e19a409380cb0ea2028c93687e2823308943e5830d0046007418580150fba0464038822d074632442d08416845b1f7408c878b022a009c3f991510459046618687550fc613f401183f102321f9a148c02307ee0a421d0c02720e10a460eb928d004604c418687f70eaa08943f187cf0f96298c1f487e683af11bc3c541318046101415281d7061a0c445a0859b0b420a443fb8015003a01c411587d50382009c185830d07421a84333846f026604c408b88490bd209ac06e446f88ea1f721d0c7d50382009c79f82f3074211bc23ac0630ecd0e861d0802288df0c2c18685e904ce0372202c7f703ae08ac011846f05c63e74938830d06222d042024467804e0c2c1868c7508ce31da237c30d06222d040d5926d0809119e1a08c790a4231f2202cf7f004e0c343c587670fba4a3c2024449804e0c3471f4417804e31e2202c06318ed100e63b834118f90ef61a183471c850e961fc8022804f009c148c78b03af0fdc011402783ae0a340118479004e11bc12082910ade0a6c3dd917085230a443e743a187e621321cdc635212d09de32e86f083e70b6c7cb41d785360a3401187bb0faa18d47a481d704ee07cc3b38389814a1f2a13bc0230c6a3d240cd8f9d05c507ce14687bb0faa07cc0118635212e0c4418784171eda1eac9428277022a1fcc188830f082e1ffc33187ea84ef09dc40d42e38ade0a2213bc0231042206433183e9022e205a0f9c0230faa18d43dd8479004e16e47a4819903360b1c7ce85df0b1e43ea0c0c5a90b4e19da088c61f089103d67328e7d1cda0d9474740af838246fa036cc9719420d0465c40238ff6044401183eb0fcd008e0c087f3022202bc5d8830d061e0c441718b41004601b43c5913f0df61b4407a81f307360e8413b8387853245120f9d13f0dfe1cfc18683111682187c18581f3022a0a6485580fb0ac20e920f9c81100c61daa07ac0af022206043f9830d06220b8c5a0802300da1e2c89f8701024e03d40f9876b070e49c494386f125250e1e3b5861f21d620520f9cbb101ea206489f86fb0da20c3c1cd83a103e509de40c81f3902a204c80a8221100101b6233846f09a2060418682e3061e0c441c480af004649cc2878b410fe6187c0888bb1003a0c2c00a827700da159c64886ff0df61e544258811108e210439f86d1053215848ae915301ea40542c2848303e509de00e830b002a0c3406087910f2a09dc89f4023861a0c441718b4103021fcc08880af17620c3c753838707120ef4060861f1762009c00e8023002a100c89f84490f42107420c8787012e1e62201c61f086e2ec4185830d061e0c4437f86fb0cce09dc648805f080a1e843c792b30f4a1e6c17284bf09ee3b4c76484030e1510165d8830f0622365440c85ed1da63b241ff8ed484ef1bec36886ff0e7e187c3ca8811108e045414c915301ea42ac016827717fa3fd21dec61f086e00741858015061a01b42b3877519221bec0e38795109e212c8068811108e1b4408a856109ee029c32484050e150e1e186831105c62d040c087f30c3e02bc28a87d50c5e0e1c1d683bd08f6159c37f873f08ea15142f0830d061e0c442ff86010b7d159e89f91010ebd11ee3179298877b11ec233830d061e066c0ce83bd071d1456186831105c62d040c087f305e21e4c18683111682187c18591a50dfe1cfc23a854507ae03ec28a878f0f4a367c3ca451583920c341888b410c3e42a4089811507ca17b42ae913288eb16142c385610bd90e1e186831105c62d040c087f30c3e089c3ea879320890b8e1fd81818222) (ReplayFast.packedGroup 6 0x9616e818280430a847d6401b85ca0432009c021004e006c012801301861fba010c01b004e18ac7a38229045602a401080df0832009c11480a91f2e1f4a06fc0df0fbd008605888370ef2189c7f640138036009423b80df00420d747eb87df0fc21fa41a680a91cfa11a400983231cc9009e0128095004d037e04f80248153009404a837b059602a43e940c3872e40ea054c229004f0dec3fa8765004a006c054862f1e8e027c06f81130f9a187405880a509f20b9c0f581e90252009c09881bf0fd21f940af85b1018504c613987888227006c3178f470226037e05880a50036009493b828d05ce08cc06f81310ff21fa43ef815f0e9604343f783ed0fc904c60df87f902da1e2206fc0b109f20b9c30e85610262055c06f85f3031a1a5413a415788721fa2098c5b10fd1037e2b0861d0162029427c82e70be61984064402581be1d94012801b01ae412a076c4210811037e06080ed01bd044e3fc82b90f9903b6012801b04523db414681db0162466c82485e5072215142cd87e10fea1f643fc84fd1b21037e06080df00360094316847123360e742f185e50c022cdc29240ad83aa1152054c0b1041e08ba051c62d1e8d00963f780a9014600940f5801b1f2620c416887c0815302a411380b1015a19343b240ad815200940f5801b1f263dac2db813105a21ea2054c0a90fa5028e01281eb00363e4c05680a30f51037e058820f01d902a63d4801b004a07ac7c980a3859a1f42012c0250f9a07ac00d8f930fa207ac0f480a30466372a051c217016208243f784370036171c17381eb03be084c10881f10466358405487d30c4e3efc34e80df0146056415e83630eb61c2c7048565091a3c9206fcfbf0d3a1a5c05881f1057e16bc31381eb1ac2006c2e381df1c1212343d4875d23a2109c79240a983d6358405880a9086e006c173862f044e08a43d487f50eca05643118fb904e211243ef811504de1e2492183730ff238043479196815b08a43e940a98392071c0de87b3044e1d82012c21703d6006c7c980b1099a009441c882d0f7e037c3be822b10ea13e43128f6f0d4a1a9c056885703d607a40948867087606ec00d8f93105a056405882e723a2108443785b70df221e42af85f30576372c10880a881bf009426688390f7e02b4060919a815b07ac0f4812910ce10ec0dd801b1f2620b40ac80b101321df405280a90d4a484c1798621051a0a1443c40a9803602c417381eb03d2044a012c4cd03d6006c7c9802502ae02a405180991f7e1a9432f80ad0f621d840af909b0f7a3f443dc40ad82ae07ac00d8f9302b2056c3b6882b21363f4441440a383d6006c7c980a3104e05643db40a9904605643d940a3814605643d440a383d6006c7c987b10746208a012c4cd042e02c401081e90026065c0528211004a028c3b7402583d202c410b8197042202942668021002600943b080a38456119c4e68dd4804b02c410b81971f7e1a94338869d0c4e084405480ad014a063c21b80df074607a410b80b104222c540f58dcb042a028c176801b1f260b9c107802508e2004c41382bb0e16157414591710346047c785879701fa336206fc1e91aa207ac6e5801b0b8e077c1b18dd70132136c246817f0eb213c406f80330e3e190a0cbc4cd0fa646f421b801b01620b9c0f581e91f7e1a94089c197022640b414544cd83d607a4094801b1f2602c41738273044e08a43e887a90fde1fd43f287890eca056431180a51dfd112621b81970d320afc2d285e2842f11241148449003602c43d487ef0fea089c3118765042e1a34381879f0fd211d62db8f6a88931f4c1bd8449059a1ea2224c37b0fde07247df86a50ce235540f58ddf0f520564224437b83d6006c7c987d0861b108c83c40c38abe045c7744027887610e4431401b80360c34013822b08cd009e1868027003602c4107822f013e006c3e387d30ffa1f443d4837b018611d2186c01b0fa61334013801b0162083c26a822f012a1f1c1868e8689ab009c11587fd09aa186c3b28fed0161133601380b1099a14143fe87d1045628b43b24505803602c410780d7045d13563fe82cf0fa1133600d87d2894b072c902447588521fba233c0b1041e4342061c1bb0c6e05dc41f86a50cbe42bc8cd839d08aa075405887650f12029406180630fb10dee30d91c4804f1ff40f582c302ce006c01387d305b61ea2013c01b03d60b0c0b380270fa61fa455d87a88037089c00d42b983d607a415c401b8452006c3f780b10eca1fd43fe837b0fa20e943d4864d084a13321d2c2d5085205647a8437b816207ac94d8f6720ee1ea215cc2a5050909ce0f581e92115006e3fe801b00260ae40378272857308a423a427384521fd43b282730572466c3d481b9016213e405280c90cb21b44826837307221f643f0801d06f90ae63fa8617016213e43ae82e703d607a41d287d10b5a027c1868b8b1c12375c7498c8d1bd2361c26a8045090e0824252427383d60b4c16e87d125361ea2058c7c9016208843b2427185ca07ac0f48e031bce09c46ea40b181621f2410f87d2816302c40e38fcb0f920ae405382730f9202c423382cd059e13dc3fe87a90a0a0dec36c8661213514161a58fd70fd20d34266c09f0fbd119e11187f484e709cc3e442b988ce1f82139c4cd0fa102c605887ee84e30ae415d827104e63ba223dc62b0a49))) (q (q (ReplayFast.packedGroup 6 0x5ee097836300922bfc24283150d5a190422b801b015610fc221817b1466052c1fd857b168905ee07d86030bf606840d485dd0316179a0bcc01b01562f0456d826716f104061a283411499012600d80ab025e110c22084450b422f443248f91145e349424b83d70786007c02440ab83de184430185fb0a0a2cdc8f8401b887e110c1d8801b0b3643ca00dc01b14722b141d8812f06c610fc22183d3079e0f1c2cd83fb14ee2b6c579812b006a0384055867315fd02ae56d8303158a28e402281e3025e0d8c22084450e562b841a183170d5618f469284d300ee01261b0852106e9006e1d8828d03c2081457f872b0d220dec24e83d3079e0f1c2488a9516322e645268ba9025600cc0708049060a297c32786530c7e3c1431e85951e660cb48d880ab020205e40bd825300351276102849d15fd1a66115829086f70ec41028aff0b3204bc1898aff1a4a134c290837a8d231a641d8820515fe1b641e3872b0dc22ea45cc83ff0d211b860978363252d1b6634c820515fe1cac24e86d9173e2f0c1a18a548db3081457f872b025e1b641b78bc68db3081457f849d07621a642cc925d174a0d0c52c4699879e0ec2348c443088211144cf8327135108161d883cf0409130e1ff8bde840b1a6424383b1040a115c0978363087e110c2cd83fb0256054c3488315215a1ab432084c30a1e2c8452c4691887e110c1d8859b07f6054c09586990d2200cc243820508ae293402280690cae1c6c261850f16422e9234cc691076210fc221859b07f6054c1298b0f090e081422b812f06c6110c222834122aa0d1c3558a5114823c1419c85390086006494a4691897a30bc1d8468f8836245a33bc21d045d179e21f844106223e8420e841b1265175e2d090c6893b054c248c43f088616841fd43b18bce0ec4248872b17b512461d885d70bce124424e872b07a22a62295c3530012495a24ec72b1731124624e83130762179c12a84910c920f5a248c443088a43749208b46876312742eb85e7025e0d8c18285d90cee12443248a9514fa0f5c8aa84a707624374347852b15091a3e24881e10d5619d412a86e109b62cc233bc5e70bae2afc324c43f088616847af45d98bb20f4455c45d9860a078424683d1078a2afc53e8aab0b9a129c294812f06c629fc26d8f24893b175c1468b0b158a2c1453b84890db2078c34885d915ce127418386750e6a152c2bd843f088619241fd45d996162c142e686d9091204bc1b185d921a62b822ecc69103c619da2ebc12f06c617645858ac5160a12240f185cd0d2219bc2eb8ae721a62b8433bc3050ced175e585866f03c62c1424e85d68cdf14a4295868f15e512762218445093a129c19b8ae08baf0c1c3488b0b091219bc3718a5315e643742eb469189b62b222ecc0fb0bce09ac2ec80fb07ae3c3c60345e7825e1a642f380fb0d220dcc373826716fd1b9e0978373180d1b862218441169a3d6c608469187ae176686e85d88bcf2bfc2f386990dc228cc34883d116f11b8651983d1025e0d8c13390bf17811b4e34081308d332bfc34a86991466179c22b8b0b0da61b6456d8303025e0d8c5648f7916091b6629385291ffe2bca369c5d115a91a6658580fb07ae43746064695825e0dcc5764691825e0d8c85f468fa1ba2b32346c4bf12391a1658882ac8cef129c7924673868e42b21bdd11b06e907260e4855f06f5190e0a585a10569170e2e685d1171904be47f86730b8610fc0d081a9088218d4508818b01f6042c32181c3022e19dc09786670dfe456c50b82290226198a33bc4410b8619cc31a81a10352062c08586430bf60a3414d90970cc519ce21f85c3132919263248a768cd3230c20d88be8cc7278c20d89e48cc3266c20d89928c93052c568464391f223da31ac60d1272106c49a460d883a10a450c45d98bae2afc53b82551509175e6188b5504a62c2a2e1c441088a17641ac860d0b862fa45f385d68c1b0da422284410bb20d642e1836517ce2eea2f6c9bf0a9226f22f3c483090e2c2a2ecc60d0c0641f427145d786d60da45cf45c398060da45ef45c18aaa3e1a2dfc241051503160df80c48b77109487a45b1853e46d22d7c619200901ae01c806a8b53186c7f6458fa3e60a2a2c3c4251f2d16161358ce6861b185c27490b882b7056c18645178c46145a2b3d0c90d6e1b822a7c05919290bd630b8549053a175480582f48a9b0d7c27085e28a2b09046ff450583de3df425791f089fb011c77d44d59b12095c6b044cd817600a2258c169094911f631585e288ef11c425784ad00ba00a2233c61709d217621d0c6070bf2168a062c0a7022e018c1d080c4889310947d44415837e018c3ab883c880b1a148d843a38962468a1bdc29d236642da00ac0150a9900ee00a803a869b00542a742e5802a48c215ec0150b7505c600a81708577005481b42b9802a47d213ac0151fed09ce00a8f9484e3005420a4109802a0422082c015020909be00a9052846700547f94217802a3e3a10ac0150bcd084e00a8f60842300547a64209802a3c0a0f8c0151e01048e00a81228053005401441df802a11f20cbc1a71541063e0e282fa831b0b6c202418389f24a820afc61d21d1055e0e48f40804f18840134131806e4a2a089c62723490436151926281bf021492a40b5872e3152058c015041e02c405a40a985261a42013c2a11d31) (ReplayFast.packedGroup 6 0x15c41454441887e110239cc4e303bd06b60cf81ad02a91cd630f8615144d124e247849323923722399c495087e156a395c085071d16f617581d7040a16f2163c5ff058d1ca62148926858f138c2b8416b82d606cc07782c68e13006c19e46eb898607fa12bcd7b1abe095c66246999af21a6468246e78c520dea371c1bd0372228a2dec5bd03bd110622083d6874300541d046e188d615e236cc6d91a4631241a18d2c8db31b641a3834118811b6661f83451a3515c62ba857103bd1abe27081d68d33094c6fe457988e615e234acd6f1aee0d046b846918b26167c0eb4649990e1a44742401d803a19247314691868a39c2344c3e911a119ce0d2866f833a062a329c5ff0bea168a327c5e71999192673a8347190918f6717826b19e916362c68e888c6b39c464383431ccd0f8e1f183388c2736141a38c5284c7098c6c44611857606ca304c0eb0051180e025916c8bf708442ee412382460f922f3c25f04c636da2ecc5d30ba23b7a2e1c5990569165635b86db06a600241da458d84d6343a2bfc31b047d153e7f2920909561342038c0d100e114f6270836080e301cc0a980708817102c0cb44978ba611621d6c229055901c6038804f007a125c29a84d109561d1c51783ad003208fc29e453f89b61a2229ec3cf1de114de6da8db10ba6360229ac3f700e50eb688f8f5701b214841d6839d07f2134a112c2eb044a075a295c52914a5141e2a185191eb5117e24484d9060e0ffc294870908be1b2c322852a8a0b141412f824719dd141667e82531bf501c601e80710d3213be1fb84d282df10a420d892c828305bc09bc16b0051042601f81370282020c08480a1030e013226bc19d1ff5135667484d5198d0eee1dd90a68213004c041803f02120282267c49322a902c6058821c8987015c02981b2893b06947aa8ef50a0e0e32096c047068a04b4016806885ab16b416a906e8037006c2a7406b803601aa1d1c01b0745124600d853e81cf006c07344858036499a22bc01b09dd111600d8af88887006c87b40838036020a220c01b0a6d10fe00d85348787006c90843b180363eaa1bdc01b1b150cb600d91228643006c5fc431b803614f218bc01b210909be00d826e809b006c026431580361cca181c01b1ef9085600d82148427006c109429380361632102c01b1e79075e00d86128367006c0d940f1803614dc07841af8036061c07341a9927a18d20d0c04f1fc105ee2368465099d05e633d8641169104be2948c34820300bc8874049801a418a00dc6af062e05e410281a1079e006c0bd810100922bfc0d48487006604bc1b18a1316b906a60bd801b0c1206bc02481a123e207bc1448aff0202121c0f08457025e0d8c51983d5079a3bdc5ae8b6f167e0c0c8aa8a810a621aac26b8b6482f701240d0817b185d06860d0810104c209645c941a18202006c18d8b7482f7097c080c1010d2a2b6a080c10100922bfc0978363090a05ec01a8a39035243945708341062a1ce40d041a9809230ba0bdc04915fe1214080812f06c63c843588711147243945708341034205ec8f841a180362b440248aff0bf610fc30484410b462c2c2bf866f1406281c20d8ef282f7006c56881011472012457f8485025e0d8c79086ad0c821aac7828457098a4394570829323610406024810114662bfc00d812f06c60f440d08b5d068e1cdc01890ad0d6a05ec58941a18092040451983d115fe115c0978363034215fc130905b15b50686024810114660f441e98aff025e0d8c5e083470e6e00c485686b5165e05ee32b8a5e82f3012400d85fb0c120f4c2d14101834206bc02f801b01f60554024843f0352182422081011c92062c4674101834206bc02f801b02aa43b2024c1d702020f440bc8049025e0dec0bd8321220a2a7a0bdc10102f6445c52a4321803604bc0968b6506da2daa0bcc101079e17ec30185dd025e0dcc19081790b9a300a190c101025e0f440d081af003605ec0aa844106e20dcc0eb84c31201075e0d081af02020f4400d817b02aa0f141e7872b0c0617ec221844517962aac5b78a5d025a075c2ee88fb11fa0c9c47a41d782020f141e78c150b9a30420bdc101078a05ec579817b00920dec196417b82020f441e7872b003605ec0eb832100920ec2190c101078a0f3c60a82671705075e097810106420c7c0eb83cf0bb1075e02781d71f210ec61bd8101079e09ac88b8bee86f704041e785fb0c0617741e8872b0036110c220844507fe28845028a23064e05ee5b0817b17b50cb6080911715cd012608083cf009105e6080812f06e60f3c6034101862e0f4c0808bc100362d741308ada82030c5c0bc86e1065a28e424786e1020204bc1b1843f088a011c1a18f590182496c576432d8dc20c5c1e98b0a8637099c5ac417982f204ba14cc29914bd0c5e00d831706362a2c12c8a8e8637097c1328b58862f2b4453b825b15a90406395801b16c204041e98a9904b62dea102c43f088604ac1fd41018e5604045ed417b84c62a62080c72b020105e60a4809900e5040600d8b6104ba2dea05cc22b00e502ae46f829b12d901262e18c228037006c18d801b03de012457f80b9015604bc30185fb088204041e28179068a0dc41b985dd180e2fcc5ef8c0307fe17345024179825e0dcc52c4101803602ac0248aff03de02e4080817902f629c451c8267148d)) (q (ReplayFast.packedGroup 6 0x396c4e2884111da26c44be826909e5049600c80bf01dd04861f48338815302a44298285042618c42b785a305c6048486f83a12292066c0928f49067e147479c8223040a08ac4288f4301561e7c13b433f867e3244055485387421706114828e8743084c05485c10af615bc14286310b460b8c09090df0742066c7a48853040a21543cd8f291e861e8a42ac56f10a3024404e827487430e8419045c18152084c2e08213015215ec115822910a2214e7118dcf18e638ac6b684a317ae407c5a243a1802613fc28083a090a31d94427907112a6237444b897d022a16ba427c97705b226fa2e0c5550c6217042d1484d80c6071c78e913c908f0dbc1c4456b9cb639842e88e58859f22a444b82cf112915a62b58568904b38ac7118c73068e211a2c8c6310026089422144df86de137c7a1437b80c62372109c0a90992131c31880130a42146c2c8822504522134176837b05c6084c15e9147105e20943c98634909b08a4290828f16ce02a428d80130b2208942cb8631092237fa220c3e9088241a2395c0810e55212644b912f114508b671c822d18e920ce26d8a3e815308a411583fb229202a2200c62100c610021c3cf1b0631063e838897b112e20cc88040a98eba0e1c45189bd11ce25dc4ac8621031e371c05443878eba41c44bd88dd070e254a3cdc79b12dd1f9e4b7899b21061f9a414c4bb0b791e8e424882906d61e8a425c107030e006c01448499c7639641b28e4c908f38ac6398e231b9e00c451a4841936225f44e2905511511db66b68e2b1c461db46e7483d838e06f4440468f88521a3a41dc2230d0520e6524910a906f15442ac81de90671974418d283213602944a3482f8136023c13a482d868e14ba415c99512de24444c9841d21e920a671b83691c65209e04180a08f8f1f1c46e4825930a243c4b692a91319208e6b1824b1b2d208641082610496313a410cc71048e318a40fc22b10220cf41c990ce903b37dc6b782551c79206e711836b1c5920664b6829d131509de4ca896f11362514470806304ed205e26d82ee8f6726f414e8976858b1ecc71a421780260bac2de85ff042e0c6c16244c38032130a237c89912da26042378988902312e440848158a5e388a2b4c5ff0ad2085a409c893114d20468a483371d3612d4144480d8a8a486a05ec50b017a0872261c01702ea130a032c03100c9202e06b83ae9013099c713428f9b8a0a3a403c12105c520167f080192169200e27c8fb08fbf1f7c4c5463d8c7a35b2400c0ef04811ffe7948f428ffb429c79a92448ff7094c70047f781a201ca094c12907f51fd684889bc8fe7380c1298d0e8fdf25bc83889948fd7099c8d4458d8b1a36023f4c5250ea646223f3c2cf12c91f9675083691d5110264f489c913da10244e9433f867e149226ad1fd09a91f8e3dd8d848fc318cc22a42c78c0e0b1a3d0c4611f3d1436120850d088503be07787a08f1705f43c5428f91b20a3c46e47df853e237a3eec5190a851dd607980ef0eea08f23ecc97f132e12fc4cc47d589be0d7a3c5c5d308651abe317878a89bf137c35747d3a1aa0d7a128c25104ce359a3aec75d05360a7c4bd46e78dce0aaa3dfc7bf12f11f462f7900e8d270dfc34991268f9f0bac3c947cd92ca25bc167899a8f9715d47f147c191d21f044bc47c9859e259a3e3c8db059e23b2346c68d123509c6138838c8f8b18041c647c39c4a38ac1a08e228f830a844e047bf897e25ea3dec5c506051eee3dd8265049a33c23ddce0704a63452112c631044916fe08f85be8c1b109c3064467883e119a279c2a109e51cd630e87348f7314e411f42438a82090a181c1ef060512de25b81d680170c1c005415d83ca05723dbc42721791ed613282671a0d1ece6c98e52842f004c10b45e78bce42ca3d8c8e112de26644c8802712211ebe0ac90788f5b0a6c47347ab92e60c9c4b84287850e43e410447a992de0a744cc47a792ee26f415088e684eb43e413a47a59ca638d41b58e4e8f470d9c72547a181e606ca3cfc0f504b236323cec90f131a0b6c4b6479b85b2266a3ccd1d70eed1e5e4ca89bf123225dc16d80f48f2326fc16e89188e731e446444217842e1ce22ccc01305721664795479592e625c44a98a6312811e4e49191ea8f233a346c18b8f1ce51e3e6568ea5068e3b52054c0a90d411b662f486d904ca00723c6c3fb07922d023c5c5b703ad1e2624591e909d91e1e0f782010607079c181478582521a0c5a047838bea180429245d58c361754805908686230d1462d416f862205bc499841d14091e064c689870852243a3bfc17108211df620c8427122d1de6212877884870b040798242804b243c46f898d004a261a3bdc9b3084224623bcc42b123115ce2b984ba8043045c0104777a2d225ba3bac2eb0365177e00980150bbd1dce31585250c02178a14bc91d12120a5c48647718bee2ef23b7c3711e951db601b8a34856708240f882b28ed70dc4861476985da077c2b8831b22e11d9e4b691bb130d1d964b69071130d1d8e4df91bb12f91d864ab898f128a298c4c8475f932a46ec4b743e380360f8c0d9475d91ba0a74475475b91da0a7c4e24759866e0ce42308fc68eaf257c4be8297138907264f889fb13ba27e40e489f48c9f277483889f48bcf193c2f382611a811d562b88ff08e8b2224031890e8e83229c031898a8e7b) (ReplayFast.packedGroup 6 0x21a67418d3b04ca36c2432c985083a243a370c1651dea1b843ea483d9376265427489be9037226c45284e911511de641e8dc711cd0ef60df83bc8cc70dac1b38d328a13198c21285088aff206c2bf4081810202fa334ce791199175671e82551bed17162a485d48a13198c20c89ee896f1de4432891e835314240d48937127e107c49d413785862a3409b44b3840212cc2e284b68c7b18f44628869118118f631e866890d3107c464476d85da1db44ae8b5690cf075c25d82bc90cb109c4df4857820e085231ec4250832231a138c8570c7a097412c8dc2810f021c13842539a26360c1298e0490c73ae46568db1171e3b523f9c263183637fa22fc36908bd06be0d381ae8cdf40f4131460da19e1fca284c60d0cdd0cce2848332899b111c26648618a422f42357c2e90d5d18260f58608835f06640d7454d810a153217ac2d905e9177e31485de8bab0b642ea485f936e10744de485d84c6440c6ff485b801e441a087c10f020e00a242ac0eb225a14f411d40f3847e08f40798f728f6b18b47cc421583de079c10a463d9b06098474842638c7a21543da8263198d1ed612e825b19a918f631e87b51af609a466248099012395412e82611b01202672a88091ae5216640a8d6c90af3bbc714485584be09641308d1890a703bc11d483d9b8e20f2337ca150cdd21461a28eb89097344c6c1826b1d21210602782908e1f3bf4775870e87bb157c08b8a3d07b920c67398e8d068239a2412c0b70719207e684826b1cdd206e175823a9023399c94b8d808fe7004c52482e48aeb15d400e47eb868231b23f4cd1f1a7a0d1c62247cf87ce41a23e4c189109519be50e8421144912761c6849d0cdd0cfe19f80288f7b06941c747b18fe609941268cee8f3f263475889868f3327144de842912391e5e047877b813600a23bbc279040d0b06165890a84fb3ca4546835e84f709ec13e82c1032e06ca3bac775124224ca3bac2dd05a227623b6c2e90f9d1cd682682b48e67093c66647299d0a321c6c08b8f1ce11c3e34181ff0966014c1c746eb85ba243a35fc4f90e1d106e47688e50836239a266c7350c32188c51440b7816e133230fcdd907f516a616889648b1f1df43bd458d93ba0b5c49545738b1e0ab2199c3330ae515d606e82670bd1094612891908ae309941338d268a9f06fc8ef454189460aba29ec54121050b060d982c1100113ce104828a815f162405744ed8f7a080a270cc891cd20d1c746441194d2457a201d08f1385100616589da87df26fc3e48976860705a4208424394560804375824306050ef617392488743054c3fb425184a2464a1c3c775047d0a5e2c687eb1b6e09a4666423782163dea0eac4e11e9506b61c384ec831f042c14240dd81ba3b1474f83451d6502a60c783f70151063e054818f0216004c0548285031f063c22681ac831f08dc05481ad02760514114822b04460754200818f07de0e741cb8feb219e0ce404187cf0039063e0548237045206b4111818f03aa14741158847077a0e4c14b8feb01020e3a0eac18f015208a411b87710741063e11181ad045602a411b813b028a08a4287840305d6020c7f58363104a1e748e6839d031d06b60ea80a9035a08a481683a19fca25720d6c23703aa18ac11180a9035a3e0c114822b0a1e3dcc2f1902d0f0616dc26f87a3104a47941ce83930741100e3c988250593206c71441d581520fd41158237015208a47c181d50592088c200851d09ae0ef41c98297071e00743c98f2920a10a5e1c9822b06fe0a5c8a48fe50aea207a14bc7970eae0a5c409879901ea41fc16d80a512810ef61158401077a20442f4825900390ef63ab829710264754418865d20ed0b2611b80a90f061dc41648fe50f26472c8ee41d5846e02a47c182290456088c1de8401045a063c1f781d5072e3a6c0aa418f846e08ac1148401045a063c1c9837f0f461dda0c7c2370456143c1d3818f06c624644df897705b62092200c96d0f3a263444c85a912850ef68e6850f0f061e9416487930ed90e860c791ce846f148411b43758c3e16021b0c1d524150cfe0f8805c867715c47f242e392da1e743c091da846f02a41fa8236858b1afc22c4237858a02a411582e3028a042c09d8feb07a6020c11b8ef085c7179c0548229058a12542a7895d0f4a1fba162c09f145e08a405483eb058a0f4c2f282e312ba3e3460d8f290f660cec12e8e5486773a0c3b191bb0e510b8e2f2822b1ae6394c7138e5b04ce2102162c0a90122146c7c184d70bce28bc6928fa5078e2cdc1ba8075095a0e341b042858136023c0f88f7a84ef03ac2214205866e0ce42358ace815302a41f982290eba0812109d24b06b5081605483f3040a02a41158213050a4734116839704ee1e8c7a5835b08d6138419b833b07be44248674277840a02a414291cd04520e5c109822b04ed0a160548223042608ac1428397045225fc3d1834b12da22644c5898112863cdc31081c522fe0bea142c213040a02a431b897f058a02143f4422d845a0ef42014277913626644b788e10802263a109c20501520e7411491cd11aa0d8c287876d0f3a0e743b94205840a0fcc05442058a4202a4808820504520f9c3d8875d0f49081611480a9073a18dc22a819f06ea02141f3822b0026146c10285e30bca156405182110a7a12b405a42058eba12f43998e531c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x387c33f86551ad601ec6388b8f0a4a05e4096861d0ac242348b1407b80f2373401586791e0a46c41828f0f1c3e128c1b980d71ad63884246867d0e3e1adc0f08b53169e496403d8e1709b20da40748f230cea172430b850f0a22159438683a90a660ddc873407b86e6431423180d7002601045a880df00f63bd402681cb0fed00ae0158e1f1ad63c3c0988e10805735ac2438b5102622f5c87f81351c2231c40158cf301a60dcc08481af219901ee069808505ca3d0c8d0860d078207c407c407983d201e470f822317a237fa03ccd6b092631c424381e91bc2083c5a98b4f17ae19e47108f110c7e136c38b820b1c2e001403d80790a0a0b0c3a481bf1c3219b408b909524be3852282c347068a384470a8ad31c31124e027912083d307a4282849318e114166b585051c3e2f5c33c863f005e2d4c5a78e211bc2136c3418e15060a011c8a58525175642540ae81bf014e045c3364179890e2f5c1a2817883d335ac2828e1f03d204ac3418e150a4a31c47f190bb08c211ac0a987548a4b121c1a28047058514167f08057095e080428288611c3114165f2925d1c3112761e88cf289273d5c70c447781a2293a0d7c049009600340d7818900990eae1b88f1481270b7416c890c8113022423b8363074e040c05b80c3012a023c3d28f57205a024c3d183ab06ee0dfc249836b1cae31ec6ba90171c81124e71c8c751c6235bc3608baa81130e9c23b83630206030c04a8089075e394a23bc4770926027c04a83a724ee040c06189dd13ea22c40ab808913ed124e04d809f012a0e9c08180b70186124c04483ae8927473480d917688ef027c04a83a7016e040c0618089088b0ebc72843ab87560c541ae43a7a4ee17942aa875c86b715bc4174103879e1792079d071038e03ca07cc10301f1068624e8f4a816f47ec269809f016d02fe3108582816f02fc05b81a0867715c43fa41a18a0618ac7a380130bca178c24a82110a9a12b4339838e816f18ac7a380130bca12548c585e3042212b405f809b0a9a0e3c08380b6817f088c04f80130c56178c15c85e5092a3e4405f8229034242c42e180a8834317941e781cb002618ac2f185e5092a084415c8f91017e02a40a5813f011e062c04d81a502c611da05fc071034208a4315822b0112166415682b523160bb40e5811f011e02fc0d9902d088902268c58088833b08ac7c88073015102260ce862b045208ac00980c30bca024c81685e3092a0c8418a82b904223e4425680a900e601bc04f81cb02160cec86f818b12ba069404483a70a0a35ca0cec013033a11842318864833b18ac2f185b3002608442ff862b0a4a3d1c04f809b011e153419080c3176a0d6c877870f071e0a1c0d2819d1836062a1adc22b015247fc25d40c387e6030c2f242bb80c6226a061d03b0cc623541e78545118e08ac00980c3089a114c3168f472316026c114835b24de062c04985e3205a10fc0d28163057616d429d83e70bf61d840fe84928ec3475c3b087ce8a7714ec07a82651b19231e11186628f9f277445889f120aa27e22fdc62d106e17ec23287ce8cc740ec463801307221134229862d0bca3d1c8c5809b0316178c2a681a5057616d41c78335106d14ee29d86631a420da468e48c7a076231c04f83a8918f035c81d48c58072034c1d848c3a3c63c82460c4bf015d0e1e0188f2084f709ec1c3461988ca11847fe412f861204ba1fcc06507f20eba249c317092516be30c8fb30b5d22fe1cb8752915f045c83d48958382157c1508a90882b029427c841491270e6491e40af854202ba440c1bf00c6188415090351f8121fe0df80631ec921f643e86231b4121f64dd861d1379083626d820c830746e40c141238ada048a076c9e7138e27444f580ed12491ef67548ea106d23a9232ec36b1d8d194632e80c6858700bc328406f8022006403740bf809602fa13ec27d0f7a0b0a43dc93310da24aa43cc1170b5d21de79689ac90eb323c73783471d2921ce27c8d9090db10ac20f892c90bf17c46d5481f97ee0c8a3fac81f1af91f2e6598edd068a3afa3acc3e70eb1141e0f084a108bd13be6df83451b390f7e1eb83df0a0d124e400828a881b079422f41d183a21d92141c2830f963fc21d1c3a3067909ce42f891c81e73e2c4bd4089871e0224079819683a31fd43df41c98d1a243a08dc4931d69016e0f4805b005104162cb84d281e710341af408d8a7203ca032c09501a208ac27781c9011a0fdc08f81d105da020c08d812b0182035c1138013020a010c13983d30bca21b440c879d00c921b68ab91cd04b2472a139c14b039302341fb811b03a2482c08683f5051a1d9406b822b22ae472c132886d1a790236068808c80cb31cc7118e2f091e0192049c5fd20b1023611380d70126023404c8013023608ac1f583f507ee134c439827307a625743d285e5239a0722439c2270d091fee3fd8d7c8fc70dac94b406580ca00c45c342958a0a0a5206ec22d0bd2098406e47bb8f7633443f1486f88e616fa432c83709350876468821d017a46323cac7950ec9046e068811a82ab21944c3411d87d63f5208dc1d110de055408e811b002608ca0aac3d102a921c6242818b034e2002437c14b01ae0f3c14b486d8f7e0b5c346479590da41c43ca486d929626ac4ac8a6313411fd683887f490d72624274898c8e671ec46b387331b01) (q (ReplayFast.packedGroup 6 0x48e41fa835f08c6012c1ea8bb5071e3bd406f419f84520bb20a0c19f0281045e0cf81168c23067c46243a3833e0e8a09dc19f0275183e0cf88528c17067c3704605833e219a259c19f09650f2e0cf83ca84ef067c13b4441833e110226fc19f09bd17f60cf88008987067c26145fb833e1f52077c19f01dd17860cf87088bbb067c34840f1833e03c200dc19f003501ae0cf806a8923067c24840e7833e039a22bc19f08ad110e0cf84428107067c041443f833e10fa1e1c19f07850ec60cf83b08baf067c830432d833e0cb2137c19f04dd01360cf804c862b067c18a4293833e0a4a0ebc19f03ad06ce0cf81b28b93067c31585b7065916ce02891208b33261c4c689890b66172444c81c70bba16642eb8f628bbb172444c85b3131a261c0e490770baf087c7b389428b93089c2d9c98d12da261c7c281c90b6620648ec45b3931a1666212850d813e25fa092c19f0a1a007c09241db87e6076c82483912006030c676863b1e9217941e992472316087c1fa83cf0b6616645e88fdf0f761b640e48dc112c60b4416f45998c76076c801904907223d242f292472316087c2d983e70bc616d48168ced17a20fcc00988d10b31170e0d591868b67067c86f8df3027516661fa8559106e0ac439e8e9b097516560df90068b2325dc44b88dd10f225ca2c1d1d9131a25fc21289868a831efc4b644f1833e146c2c843e39b0e14bc73643e1a38212fc42f43ab890e15021c0c1cf011e40c43bd4365833e072c30841d5802208e41434197833e0e041bf8205176a07541f183e108a2065a102c37f04090d7e0cf8065029e0ec2177c19f00ca053c09e83b102ce209a174c65d1d960d9476b42df8586342416f8d151e1e343a16fcd0f1a26331c16f8c3d005e345c24682c31a120dcc87f86790cfa18fc38f8f152162118c03385cd01d23434569876f2442342a16fcd0f05be0b0c1b98d0885bf331c1618d09218a126403383a104c233d2161ccc7252e345c1b58d12848b0964122825b1985079e0df8faf20f506c617386be834f067c0208373104d04de009809d026d067e0d8858307a20f3c0f386050bfa067c0d382e9031617843b641b183ce06c4305858283cf16541af82c303ce0e8453641e7836230ac5eb8679005e079c022858303c60b7c0338b3b07560f145f58c13060e01fc89542c386be16640d882ef0b6629940178c25058607b433e871f0b3206c460b85cd09e20eac17545b38362051c1358ab085df0d7c16f82ef04d62ab2177c3ab05be0bbc1358ab48757160c30281a7010a0eac1b884630fa50bbe16f81e709460bbc2d9826b153516ce0f381e308be0b7c1358aa686bf160c58081b115f6079c2518b0703c62bd41e290d715de117c571808506bd16660d8848721b116561e7858285df0f142c141b18b063c3c57485950b0606c43078f0f0ed61a1c03890c306c6079c0f782e914ae2ffc5ee84d90cee143c17745958b060264861431b8636222c334435f87560dc41af4147828e1fda2c1c2df148915c6115806511d115ae2e68e828acf3a3477385cf1dc9100e201898c8a9f17446a44533855e33340168c5a86bf118c1af452d8422178a245c2790f710bae24582eb06ce0da475683d1079e351c1358ee68a0b034c24ec1090939122e17583691b7d0f5628e83ae85d70bac751836b1d9d0bae1758d351b520f542458ed0893b06bc7c4448b84ce39ea175cda906c642c41358ed0825b004c09641af85be06ba0b5c2eb02d507660ec87e082130b7c084429181b20a421d3c28d074d0fe64028f74879700fc3e441ad891606b21acc5b90df1021e1af808706b10f061ab8984877b187430b8a0e863706dc0dc81bb11090c466d983111b310c1600e87668127024c4be82d7123d0abe01780331889019e0338d271a9e0abc1b58d4a855f335403392971a4d019e6a08f0f00cd08ce86180678466019c6258d4101a60dcc81383ae85330ffc1b48566848f2b1c36740679a9a35047838cd500ce098c30c84d4846708cc625850f1a8214846a68cd500ce05e441d8d2e846708ac039815304c5087601c91fe83eb466438c86b31581057629084d301a214d2033ccdd008a128c01784871a8243fc15786791e0a1adc0fa821d105a349c5698d391a9e0c1c26c8067078a352c6a2836921ce0ffc531859480cf128c022802f21fe19e478281f50cfe195424382af157a019c0808115077a0574672421d8946011401790ff0cf23c140fa867f0caa18fc02f8d2f04660d145c78179065e452c14c854e8057091c015405591a202f402a821c85db3db41d742e5803a1e7a16fc2e507a6181417585fd05d20b7c06b80950bba1e4c5be42e585ca0f4c29682eb05da19ba172c1e703de0bb4174847707a2175c05442c39672309213dc56b1c5e38a42e68e2c8467312c2928d2e8417059c1758039076107a60f489bf083e26520f4c4190cc10516640825518d1050600980ef048204ec0a0901282770c6c13d4135a1be098a096c1411ee5045e03281450276209a07cc0c10466010c39d407b89a63e44054402b8056386203cc3f909a500ae7108de109b635ac03c8e11091a00ac33e871f1c1638741b58f0c80f3135403c8e1515a6385c1b980d71ad63884246802b0cfa1c7c33c86b70796387470d836921ce3c8c1bb90da80f3127403c8dcd005619e478291b11e1e) (ReplayFast.packedGroup 6 0x90411e85fd0022006400481cd056a00ea000c0010469039600081b080f300042f9406980021c2a01dc0890136002608f8364800b1b648f64003892a10fc0ef40018002000c0028007895a2cda001c00315be000c5e68003000a0ca40018001178a2f547878b9706d6001426786ab0db648ac1a74001800600140038bc500022e5c24c8f068003000c0038bd300020d1c2978ade800f00040038aeb17f604e44168ba2800f00ec0028143000e2dc412f83d31565001e19580e50076000421e834702920d1c018843d087210ec03c87370d561ad435686b70db6195c32083b507660024003845d08b601a41aa8f69053e2d8a03ccbe100f2303a0a1c32b01ca00040028afd15e208741e98a7481cb04e456c803b16b6097c0028139063900ee0008005007604e45d98ad907a62a4c1958ba7245646ac372403b800a0f4c01d8c19156603941e38c0a81cb0004018922b0c8a1ac453c8c26807700141e980010656039410e803a81cb00041a3852f15e1000600283190002039451b84dd07a628c426786ab0db648ac1e38a5a81cb000c0728bc501a63f7a072c03900a21302000c3190006001421c80e514862da45af8051041a2ccc5b18a89078e2dcc5b68001245503960728a37000a097c19840e581ca2bac0a1825f15450396001800501ca0cb41a7c3d3152d0cb600180e504be2b7a194c3c717910c66001800506320f3c5d18b9715b2034c02880db1666054c549825f16b50c6600283cf149508ce93081f0843b3d4c39b41f181a6004c06d803903e10836042823283e307c48d783f50cd22ed2072c0d3043901e689d86c700f1036e02891a08077001421c843b0e6e1aac78286db076a039406d8a830f7209b413c803a800700141e3820d065204e40018005087210dc5d383410686302c52d912501a6303c58f834f0d7a1aec37b86cb00f22f841b7860d02ee30241b5842e841b000c1958af1041a296c1d08b8104b22db2106c00302720cac5d38af106320832195c3c700090ca60028329000704e40018005063a000c91586dd0d720d3c58b843d065a2ecc1958bab1496054c5ad825f15b10cb6892800486570d3c58b843d17662eac88c8a4a80772e5453d400380061aac31f86db24560caa001c439087600ec91583b500060cb2198c3d314610cb60a18ab714f22aba01dc6dd0d7200ec195c32b069e00141968331224a0f4c53d433195662fec59280d315ad0cb61068143146100ee36e86b9069e0834002803b065a299c8928a3a865b00d401d86dd0d720d3c196849316490cb61a78493164e29e4002834f224a2c8a194c3c717e10c761e98a92835f0cb4268414986fe26020a1c3d30009039629880e5076d04e61e7800480770d041948b28800b0d9c01d8f0f000a0f140a18139029209ac5784149800a06bc0a4923a835f00141358b0282930014294803b06ce10e421d826b02922bf45728bb715a62b7a09cc14300760d9c1e281391e1e001421c843b156e2acc5548aaf0a5205245db8a9d15a62a5a0a1c03b06ce0f1409c8005087210dc0a18a31156e2aa455780d3246a17340a486df063a2a720a1c3670286034c0d7803b078a001421c843715e22c0c57b92350b9a052436f8ae5063b1bd406f8177086106be1358004828700141358a3682730f4401d4107814204e40a18082807700ec0028107006206bc18e848f000a099c5c5431d820e00ec01881af000a099c5c241af800a2bdc2478b02820f1414002403b8d7e004c1b38005020e2ee45d68a4b0b9a05245ce836f0c1a00ec2538a9282930da4914403b887210dc0bb8187031210c402686f30d6e1b6c198923500762e9a083c6bf00260d9c0a48c1d14c206bc5578af7006e0c745f18085108e061c0c4810704dd06be91d8004829300140a48035091e29ac0028035091e0e845b9825f1605052635f8149000a2c0c53a8a370d262c3456b86f300a22b0c31f834f15bd05261b38005006e123c55b8a6b166605240d7450596ee2b62247c48f0a091afe06b83668d270dac917450586d6230c91744dd94c20dac5354331810a0cc2253c26b15b10c7603c86c706390d9e0028c0117ea0d9c5d1836b245e1bdc35884cf15d50d9e00283d1154609ac575434f887a10ec8a64331966a13745ce43299e4e0ca2195c341065100160028c32863318fc3558ac084670dbc3494005961200145df87e31841083621e843b008e0d0c195407986ce48b2002c005005e12349198c051e1e30b421e863f0d6e2eac5ec8ad317da48b41b48c20800b29bc0028bbf180a0dcc282823304ca2e42002c00506d63082002cc0506622fb4042836f0d262f640698b91167a01e426d8037091a10f421d83190e9a1aac1698f110c7e0834002832a80f330141a08073185a148403c433180723014069843d087210ec26c8367069e1b2435c91ff22422f64021804f0662129c596469181be0dbc86284631e8612c40394235846a169c8354687851e2f943ae466fa272365a2bccf4308d63d0c2bc84de8cdb0714906466980260e1402883648673006c19c466387223f62099c063037e1bfc3808667024e04cc0ca85948cc313dc7f3465585a21eba30cc48d1f9e07b22c2c339066e006486f90a2897740b425d852c84af095c90c82550b090afe0ac82be864703f416f42ed92f641c44de4291807a03647ab83230522))) (q (ReplayFast.packedGroup 6 0x9a46bf4203999a09a46c040e39e2a11fc1e78dbd1b7236bc2e68ad303d636941bb83691ab648dc1a8404386d2038a005c3cf078a0f4414b81eb06ee06f4101820115a6019c00582651cfd002e01980e103c2010426c83ff21ce1b3432283b507b2207c021800b00fe09946f542038402019c1328e908403099c13582de83f709ac77041bd837a019c1328e8a837b09ac1338d1081c7173429484d907fe439c36686b70e22191437b871d0a960ee41d9842d086613ac2af80e3037a411a0f5c7591769075631b88be832f09ac69f4143899a113a09fc6e7056900ae130802a826f0904343413384d6361a097c2df0b9e153a091c56b1d0d04862e98e88821f0dcc14840d38242331467e80d701a633dc6808d0506d6133c35a86810246340c0878bd71875043e681803923fe33e41a0810e824733f42cb925c82433314033826719e9034e67e8f0f1a060dcc8588067078a33fc2a28d05024230ec0698cc503c2048c67c84a11a02117c3488cfa82470dcc0698232824333fc033812119f233149128cc503c22b4c67d84d919fe14a418484810d6e19d42518cd709720ddc8738d0082431284090812f19bd048633c8bd71989043e2978cc481ef3b5c2e78ed881eb23b4150897c801b0034114875c801b146c28f8013051a131c26480f5044a088c07b800d0a36004c112851f0922201c27840f7851a08a41119171051d03d62b785c081e70ae422b40f1815a1cd202cd1850a2d015e02b813f0296054c1fa85230a3a001400983eb176a026c07884b1039619cc0c58365071e016402e82810c1503c61fa8bb500ae04fc0a581cb070a03c478390b108ca21c426a40f187ea2ed404d8057027e004c1c28365066a14741f581cb0962148c0788485032e08a40a5828d000a0f5c2a280f30bc6156410840f3845603d483880f3112d03d64ca83ef01e903ce83880f312e501660e58083071e12c42fd40578026063c1fa8bb507d6148c28e8005045600e409e823304460d7c17784b1034a408c1c782830af1014e3289100805310944d94005800a00a41f98bb48053015c114810f01ee14742908223000a016400983970e56048402083d11e0e0f144e6812307ee118c339838f0ffe08ac146858300520e84146857b0e72014c3b1884924ca10942c885cb1fda252a090c39700ae164c114810f01ee0a3428e85210446001402c86310456004c24d813309be0e3c0d580bb07ee0aac09b830b10520a2c13b854303d6048209bc20309da09e4235827c826703dc290849b00b2147402b859304460014318822b00263ce4302877709aa215c083410f8bca03de2cd805681b71f341f7850908321094200405780ae02061e883cf04c5015e00280f701520fdc7ab40538f361d7a014c2cf07de1f1c03190710b5e25f2006c20107f21da2002c053013a0244318851d0ade14841ce836f06e60164006859b000a09d2006c05323f615bc114851d0a42027c1ce837300b218c4009849b0b460e8400688290f260b92006c0530ade08a428e8521013e0e741b7837300520032029c223045214841ce836f07260dcc3188053093615a42d1828d07d21e52029c3730456014c29a859b0151014e28e852106e60e741b780590b3618c400240298c62075c1158013054e07f40ee802908c60d3424d40298026085c15e84c2801b08ac1c98223001a024404e809f073a18c4009802900a608a40ff82a704fe09e40ee81370bae47ec2764053873a0dbc1b980590c621474002400d80a60202002c0050446036a002c00d000a088c0ff400587a60fdc00c857f009e015c2aa8545078e043c0fd80050a324abc94d8687045a04ca002c04f09660c0c11480050609043e1118200801b155c2aa80130ade0fdc1e99119021e003400b801903fa0a1c2de90de821f08a40874133930a261c487874f1319043e2b78013060a024404e813303aa00a207bc5210a46088c06d85550452016428e822b002642c42ab80f70ade0fcc1fb83d3176a44643958305021e04cc0ea8797012504ce36c89ce821f014c0fe821d071d03de06d90b1217607fc00c90cf07e60fdc2bf929b060a0a3c11689ce81b7168c329856f0f0d016606d8059003706240c3801b0026023c087405981b608ac02c803f022e20e206dc05907e62ed41f4820511a208ac1ea823307ee036c00c90cf066a08a48fd80f7079e0f14181826304560a34090c5830242212c42790710b2225f2090c63d083607a409989b3022625d207bc631002602a42cd91410bba0af422040db80b20fcc5da838507d2234411582330c6208f419e84611e0e02a42cd822b07e60f541fb8631002608a406d81430276135206dc797011e026c06d80f707ad036e27982aa80b30fdc1c98121002e004c02c83cb009101661f480db0b26166c1b9839306de048402c8019097218c48c6833707ae0f7c22090a308160ce417e868481b70e4c25c8373045602a406d83f11fa908f62ff856d074508d6025838e843b075c15e85fa820f00fc0838838841b0dac6d841eb87ca0e142e1419d85d21ef20a7c597145e12542ad83cf074212542cb819d029e2cdc25585010b920c8405b822b00de49840ba8039076106c631485551f3105260a4890d05a225820a4c2d70581050e22981dc82730f3c0544009a066002201dc7e922ae09948e54009985219cc2aa853903d6) (q (ReplayFast.packedGroup 6 0xbe4269898b016a3a140ca8097114d06463e88fc2830b25ec05689c1022626f4061891d1f8a1a9432f83f511d6262c0c88185209506464538741018d06164bd80ad1382044c4de80c3123a3f1435286d70ce20fd48db839907ce26944d784f71f6e0c9c330819306f20da40c240b592f602b44e08625022626f41cf8391114e3fbc4d240ad92f602b44d2822b114e044c4de898b0446253c7ed86590da24a8c0d540ad8456229c08989bd0c6e0e5c0ea8223097a253c7ed865b0d8a02b405a88eb064a262c3a083488307089c45341138226111c0c18799138a24740c881f312f506460c8894f0226111c0c18799044e229c32681a9845227020c8c1830226087c11180b28307111c0c8897b0306044c7948273123a0b5c7cb4191a48e060e4b58113123a05642238183138206444bd8227114e3dac2db82d104e63d420c8c113123a0b348dd41838226247411588a7045225ec31386a912d60b342078fbe8227044c4e2818313820644113821f114e253c0e384f90892027c4cc4191822627140c8897a8307044c4e2809f133208a44bd82d90b0d044e2238113074e022417681a9044e18bc10f89c1114e3d1c04f894f03c226da089c065114e074c4a780a502261c0409392828227487c0898183138107863a5899883a7087c819897b12d60b2c8dd41cf896202220d4c447051a08a41764183845225ea059c9c512f624744e081cf1316074c03288eb01660b6c0dd81830351074e4e0897b05b6229c41f920f1e5e1a944d289990d360d5c1c889b71fa640e411741cf923a25ec4e289bd0f3207ca059c91d12f627144e082db038202cc3ec842b09d21f447f340b392f627140598099114d06a6110894e816727044c582db0256018c059883f241e3cbc35289a50fb2197c34d83570de226dc4a78fd306960e2a0cac0b3037a1efc0d180c308060a6c03192a7032a079a059c4bf137a068c0d480b30f7d06a60d184bf10fa26f484c8701024e06a20dec1a3097e3db414681a90cb6199c45781ab87ce26ba0d4c595014a087c4a741a391d223ac25f88de8343018c4c3419b91d22294031898883230b648dd417181a249848d7414184be0964161413393be0b5c498411d92da237c4c685c51315000e28d8002805b12fc016407790d625fa038c15920e500f60688073021e0f1401e811d01a221041e7807100320dc474180771ba900f600c803d028205c41b6813282e305c40a090c5072a142c28185f900e608bc0e98fdf1e9105c60a0831f01b201cc1fa83d4828300f400c83710281051611592028283180c88a407783c601da082c14f020904de16f8df504be09246b04133a22a01460288234819b033478c410980ca0422097d1bd023224a2090c3cf0f69038e0a28c50806b00d4019913481c325fc15d88e08167189c7da408381fa23ca035c0d100d501fe11188aa80bb32b44288ed4805307a44c98029137100b61758ee4803301740168fdf003101de7408e891d0a39dc743883508bd01761e788090522006202bc23b0a7a08fa016c0d10033002c1e88f15078a118c01680190606442430081a1078a44242ff83d10016035c93784b124960ebc002917280330f4401680191e2a118c7a1800b079e015c7418db104ce3b6202bc46908ca01fa00ccf1508c63d0c00583cf07a200b408180e308d2119486180950ce649bc03b805d0452147402b8005071e2ed41c081cf00320c5c15a81370bfa095a02ed26f0ce611a41d783a90702073c775805d062e08bc7b68ba109a901fe9378673012a01fc1d783a907023bac00c805d045e3db45a184d480ff08a402b8005056a098a03bc19100ee04844fd83691d9901de2e689fb06d239dc1348d30805b0f3c2f28f1508d2119423183c507a20f3c8618041001600b40428f4306ba037c85380b300ca035c0f5838d034605c430385f900ba479c8b985a3154a1352016cf1508d20f141e883cf008200b43bf90cf01ae0a5a016c04101c63c5423f83c507a20f3c861800b010604cc0168cb5025e32f41358c5e805b04cc03b802d00ce350c6958ccf1a6614a418484a117ae0784871402d826601fc01681fa80ef0bac2b389fa805b0384184802d026601dc1008ec280ef07840238f3100ee191c33f90fe80ff00b46dc8dc31b7e369c6ae8d571b3a0c240708529094201fc0f284fc8107038c78a846508fe0f141e883cf2186010400580830282066c6dd83451b35066e1e283d1079e06f20a0c1bd18b9020e041812f0282317c6308c6318b2313462b84a108190506019826b197a32ac6608c6700fe0da41ff824706a504be0338c37188e310c62485071881020e0c880d7139a433c09782030352114c228814101050646324831104ce1f2a0a0c1ab033606440a08262840713bc132884a825f019c16f812f0406099c277420384060d1467182991a69080e1338cc883d73c54231800b010a0d7406f87d301ae1f12071c3d1079e038a099c13310f6108c21089fa826727cc4368a0480170f3c00583d101c704cc071826704d2334a099cdc900ce099474b40e382660b7a021c26504ce019a005c3cf078a0f4400580e3008636dc0338dc315a607ac6d6837706d20ffc87386cd0dee1e2c6c4404380160f440218ccf04d2360a021c00b07a2010c569820280870f1400580e31e2a11fc1e88325040607ac1bb80431996) (ReplayFast.packedGroup 6 0x93c1b58df6815f16dc0e7918b096204fa014c0af004e031c20f8021005205841fa83e707e6022c9258615114223944c289a9053e03d20b0c08f1ed903d60df854900c6453a014c0270042031c2128363005205a407a828d249e042c473829f0736022a0afc29f011503d60b481cd031603d41b1808f0c7220f471640f585a603d208ec88111cd008601080c7084a213c057811d12ee186c45192130d4a197c1118fdb129504761b1883d109e0ebc74340f59e52259a06cc881130d0086063841f015e009c1fa83f30042036407a83e7011623744b98897037e18542a4914f00c6480207ac0d907e6022c30a83f501ea05840e0815f01f604741f38549222504760e084e907e6022c1fa88810e6217bc08e416189d2220c0e282f50bde1cc20afc3f30116492c4508881130903d604588a507ce46b44d640d987e60fd43ae402187e60fd406380af07ce03643ae802081b30fcc9004021804e2f3c1f383f3011618541fa80211106225c44e889f0382459419386ed07ba1a9c2e882f68043009c1f383f301160fd401088dd235a238a010cbcf07ce0fcc0458615037e018c06c8971133a00842e8914e81b30f9c1f9808b201222044b940c7815e009c45480c701b225f41f9808b07ea23b4440898c81b30fcc04583f511da22a41f3898d136203d414688af201219ac4d38743179e036207ac63b212d031e0138363005202bc06380f5024307340b4808f031503d60638169039a0efc7a4818b206217d47948413079a1452063c8a9137e25f425880c711da0a6c4be40c7838e40ba057c095004f031c25b80270456019411380f50856246c465890d121e0fcc34680af011503d606384b7004e089c032822b123e270c476897d0c4a06dc0d983f30116157c07a840302c205f44074027818e12dc01388890376048482683f5121e0fcc465806303a5048648683f511960fcc0dd808b1e5a243a013c0c7096e10ac45481b90242009c1fa88ec804f25f40d9802703c904860d9904d07ea26341f988ed00c60314045875b1fba269c33583970e8603660af89c2818f06f40f080d90b1e06c40f180c71e52473a063c8e712ee0484451841713763f14352865f0342031a0f1c0d9037a06c44bb858f0242228c2db86f9011617943d9854507d641544d541b181b211d42c74121844e06c4032808b045626ec4bb88e71182261a06cc1e10842078c31691e701b2089c1cc806507ce0fcc0f3808b024225b446f8027130504861f9808b07ce01940f5861d097e0484472899f12ea26a4150858a824308ac1f984d307ce019431685b702420f0c0f9c75d045907ae11584d300ca18b44da87c10b6e04841e1822c83d326241f383f3011608ac2b8887712f1079e113806507e60ad20f1c1e10842028c4c288a103c641340f3897483c722844c283f511ca078c1cb89b503ce25d41f9808b082a087c4a441e787ea239444081e587e6022a0f1c8a1130a0fd4472899f018a0f9c4d441e1837a24641fa88cb03c6022c48781e50456412c1f381e1123607241cc89150c3a162c48941e5921e0fd446588890e8a07941f3904d122a074e0e9828d1ed9074e0df808b03a6199448d839712250796045890f11120fd446588811219078e0de83f31231074e30e850f037e018c346859c837b109c3be85b7037a074c46541e1851a0a848e9890c83a7070c23e891b22b61c1c35386f90116470c7b5890c837b1df42db847d084e243c213891b00ca22241fb808b0d1a20342f241bb87ce24520d9c3e7136106ae41f86ef1fa5067e18a85b9064214042ef413d88561cb416d90428247048c74440bba2222152047c0bb031240c40098187011e09bc1e5809f07a60f440cf810b051a17940d5813d07f6190c0028c910b0504f604a809f075e02ec04a809f033e042c09e83fa835711e405dc1892062004c0c38095011e09bc1e58797013e0f4c1e8819f021600fc11485e503560fcc82682b10752082405d81b283570fec1d7857b0b42218c3948c910bb226320cfc3c9011e004c08583e907962d04158413d8312167c22a85a10af6006424e83d300260a3404785e50796218c64887290bb2282445e89e102ae283202bc013021606ac142813d03963d242fb805709260a2202bc1ab00ca004c085828500ae1ccc0d58065013e067a02bc06f00ad06ae0e582290546042c1fa8065013e0ebc95686730c1e1cca0d4d0751fc9065600e85e904b208b2038c2d100e1056e16e815a830b123478f418381b247fa08bc1690c15044e01585d48193047c14140b5807e045a059c1d11ca102b61158534812f262403b8899121e0ef480c89428117022c056894f012e060a056c21f0115025e04581a91316029405688eb012e27140458113137a143c30b81bd10fd02b608983f51379025e08989bd0116030c113891d1eda229c10f828d0372253c05280c90cb6199c08989bd07ce0fd44c589af115e23aa045c08b012e02b40c28998815b25ec08989bd0116030c48e81bb015a2704312809705f2134c4c59003020602d48e590a500e5025e08989bd0116030c48e82d712f5022e4bd89c505b225ec08989bd015a02cc1fa88eb0382270431282f90d461c9434f8713138a262c3fc8097133213a42338fc30a2626dc27a84f7032a492c4d288a701160f2c449409792f6044c4de83f511d6070405689c10c4a)))) (q (q (ReplayFast.packedGroup 6 0x35c0d58ccd029e360407c800a81af12f4189911d0b66455a06ac0cf1ab2136c28780d5199a06ac3c4820d019d035607d84bd01ae316c0678d5909b608a43b8850f074235cc078814f23c20352078c3a10132206206bc4bd1b02035c66680f1029e1dcc00c80f99b6214dc04f90fc81e3035c02f8533019e356426d850f01a9035e0e980cf1ab2136c287814f0062035610681ac819f03540a781ab019e34fa06ac0d501ae0a3418980f10b6602a2078c83b01ad035606b8e531b6a0304078883b01a903c61a383a1196103566ee850f01aa2eba06bcebd062636d425e80af0182143c0fa40d58da61c6a067cdb5079e09ac76f40c1890e06ba04cc631165501b60368ec1068e3a7204ac137048a034c132824f1abd00be0a4802e80cb007c00780b0806f019404c803701ae088404a8683019e0064060814e819f019406b8db50132430c0a7820d01e1025603280d71b6a026401b805f012a430c0a78c9b041a25fa04ac0950132089c06b80651b0200dc02f83110b1a36d40c080d70419019607880d700ca009c74140658026026404a803701ae089c06780d500ca121c0e791ed0f3a03e42dc816a839f0d1c0c0c019029d01961158071044e088404a8065039e241c48688cb09f207040c0802312320a840f241cf845601c41138221039e13e416b8940839f08ac03880f10f6e089c16b897707e6035c11380f1045601c406a84d31db613a4824897c81e3026404a822b12220884113894500e225bc27c82d701ae026404a891104563eec3ec81d9039d00de06b8037029e026485880f100ca1fda068c363003100de06880d718b600dc04a8099196207844888227190e319426d896f05b618620f0c0d7016d030606b80c11aa62d2c6d941d3862606aa0e7c2270ebd073627c8180838706dc4c341bd87fa471c347841d123d06ee47080fd122106de25f808a83673fd42028218805b01c4013802d011506c607b856b1d1103de2ec80f6835f12046da41ab87a2053a0bac27905fa0bfc1214161813e00620a7c161029e399c1338d8e82c3363c68f82651ccd053e1e98eaa8273225c1bd896c820b0b6447640f380de0ec493081748177000c05d85a104c502ee00180ba81e3321c62d8267196502ee07880eb02da02ec88540f18b4237fa05fc017001e4452043c8d7204a220a01ac02723b1005605f8a73150d001e0df90408007165c92e80130b2e001c23684730006132a003c007092a165c2ad4007800e0f3c1e9810506c6165c24a85c7013e2cdc269807b095612a428780150b9218ac114832101e247b416f83e3006a0b140aa8e68800f2cdc2cb87a10b2e134c2cb8b3708e234942368007079e125429080150a3e17240798087051a03c40ce82290c9d03ce59b84af0271003600687a4816f3be46584079a05a0c5200ac0b7095e179400980151f7a13fc03c40b78456053c7ef85210a36004c079862b016e08a42f283cf092a001c0d786350b7205220a7c5e50273053c09c407980260ae41494015802a3ef2023c1611fba011c03c41818386327a03cc61b05c232748af88950abe120c5a484a10a8e1c54320863f0cea060438284fb00f101160d5840707fe30e2017cd81190e3754742802f008a0eaa0d2c3c51b5d068644488a3085222a202eced500ba2d2475c419b85fa0772001c51f0005062e16e832282fb33346948d3d0a4a311207ac1a52039032e06587eb18dd032e1a183471c2503161c6836f071d01c603889c3018a26ec065842901ea022c83b86fd0e260b742a48f7105aa16ac4b48f291369032e48d818b11d2032c07a80c502fa004c04f899703360a347fc818f07d6262426983af061e0064057419b819625e403889c3018a16ec4dd418b9236032c07a808b12f203144dd807113860b647e440cb81ea022c06289bb00e2270c0be88a5038e015c474809f132e460c3808127043e032a07ac0f5034201c44e180c5137641dc3808127031625e40be88a5038e087c0b680cb929a02940cd80ca831703d40c581a1813e246a0c5c071138603147c289ba81eb0fdc062817d034101c68fd818b11d2031404589bb00e2015c4bc80f523ed01c60c588e902fa031404589bb114a21f484c86fb0d2e246c0d889791ed647e492385a5054625a4038895a83630b5c8b541a1932e009c039819b075e32b20c5c0c51376022c0be88a5233e2622062c0c5209a0fcc1fa8979011623a41f389ad1e5a2622062c18b004e265c0be88a5072226244d183f511d20f9c06289ac831705f41fa819b07ea05f4039817d031625e445283f507e623a404588811311062e0be88a503160fd448d83f307ce23a4061808b135a06fc4e186151eda3224146914f0b9e32ea0c5c3f307ea06844b488e92056062a0d0c17705a20fd447492510316113416f418b81fa270c0be88a50372022c6b486150a922b741f389ac82fb05f417881e9137602548dd82d7123505f6113897882c307042088a8681eb0a74063c3f7011502be0639179015e47bc12f9166818f0e8464840af9922293c0688c9080530dcc00c4027804e00a40579277024218bc06183630206089c114854d075e0ba43f240af804e00a41b180af0206179481691fb0026025400480c7056a15cc156810b039640c43cb853b03ee1534315822e818f17948fd8009205a040c0448ff1021625740698699026e) (q (ReplayFast.packedGroup 6 0x228a05bc037110502b601b88a8813300dc4474089837a26e434789b280ff32346298c87005232243f18c8280f70a74045407380260264039804d00f3063c0444073a31601cc11590cf00f6088c03f80ad013208a423e85b700f23d0c2f290b1224200f4054883b03fe1cac1c780471fd6135c0f9407b8132179423e80730026125415c90b1224201ea056c5e500060264019822b00e608a4867847d0b72179411190b1015220ec0ff8047003a01b401391e48133462c2f28003045601cc04c82290446292423d807f051a11f42db80791e8615142dc862b087e40b41d682b5020e110c2df811f10760fd46ec882b045614ec92981a70e5606d40138253239e43d42048f8b01d902662f2800300fe01e481680130012023c9378673013608a41d682b50ae60d940fe883680e717940018073092616cc31580132316156425d407380e6088c315847d0b72000c04c80b707a602a425c8095040e06540234073800601cc05680b786e61dca039c09f0c5608ac0398039029a1aa47a380f2815b1564001807f0c5602648c5847d087e16e405b84b9154a08a415680470bd2007412680ac816f000c03f862b231611f42dc8099002612ec0098229013a024415a82ad05660fac2c240ad8196383c706834518d501fe00285550f064872023c22912da03444c382f1006e02b405b831b008e0a34006839700fe02e407b81270d461e7417940b980fe00341cb82f1006e02b405b831b008e0a3405c856f01820bcc352865f01ed03060cf91ec8173011c05b80b880ff00341cb839d05e200dc05680b70636011c146888d116222cc06080cf11762a1c35286d7014622dc80a807e819f221c14682f10ade0b5c17986a50ce2147409f83210b6e22b445b84210ca903061ce88b1110e223431b88bd107e10ac35292a90ce222dc05c856f0caa22b428e8f3881730bc415a40ad815a02de02382a7018102b60688987008e0a3404183f3011618843368083008e0a34006839701860fcc045898d0a1e029c4788843108a02b405b4083806e2262023c0d104da00dc07880830172261c44c80c3131a00341cb82f10af620640e28a870d3a1a2c35286d70d421cfc37486670d4e143c11187d711be26044a180470365020e17880f10af62064310808301a2003401b80f91fca3fc406f81ef04620714543869d0d161a5c06b892f01f627fc10c80ce81f707140068503072627d43368193027a2824315832103ae275c2d282cd057d035e1ce839701ad03e6068898701e20bc42bd8819006e0c6c543800d072e1a9432f8037113203de820898081e3022c06880f081eb148400640f187e6261a06fc0b911720e7401980b506c1020e068800d01060e5c4c340b9823e037a041c56f0106003406b839d0171035e1fa803c810700dc041856f05e220642bb808b131a15740788887116a035c44a40f1838a2a4406bc54504f5020e178856f103215dc1fd855d01860c6c7c3854507a62a4406980831261034683880d105e247ec40c40d181a2035c08f9071051a037e026823681af0bc4055907081a3111c17882e2819f088c4e540c187ea02e617880ae808f011c18483da816f0f9c4fe40ad83822a1c350873f0dd2199c353804680ab01ac00e81b707da0152040c0291b0101be1fa88e080d73a1403580291cd501ae7498d850fc63a32026c0b9039601ac0b3804d224101ae0408363006600f40358493006602041b1803d0a0602b4115806f0172148c2218f8d224202e4281808106c6072c028804d07d6045a040c0b9039608ac0378081041608ec05c810b023e08ac037808121be150c0d4884107ad02060568081017208a44ae82230191020604f8080816704d404a4081817208a404081cb006602b401e806b0b661844281816701ea193c69280790f9a1f0a057c8190ec902661c9875280d700e40a2403d976a0032019c22b204d0086059800d807a0a5c01083d1029e0264019865d010a0032019c09907a20084001814f00d600cc3918681026236c2019c50f0066116204cc06b1dad003601f822b06c60284085808f001901ae03581ab0042000c14b406b804e0084287806b000600cc94b91e1058a36d2035c0210006202401380210a1e000c0a38033252e36d462d8031058900f60018021804236cc742826704ca3b741e98d3c806703dc091402184460264067850f006600841b1803d00d6338440b8c4480d700f40108363097a0264067850f03560c4c078403d80420d8c01e8099097a08ac0d58313015e465a01ec021013e00cc25e822905be1dcc0494021806612f41148783007a05c4841805d05be1dcc3e680211a7501760848189030e01aa01ec03d097a026406780c10a1e0604189813101e219ec1b58641175e01746ed403d8302026406784bd0a1e0c4c0788347016d00ce25e8099019e143c01e8033029e03c41b5878f0066053c297809880bb1a0c02e40338182026401981ed045219f438f80d1097a1dcc04c80cf01821e0c115850f01ae061406f83710fce379a01ec0c1013200cc0f6867d0e3e033c28780f9007a03440c284971be103e625e80990456053c29780af807247fc05740f1826219f438f9197030a37b206bcf23030a37ba06ac71d0db614ac0d24099819e12f43b8822b0452035406b814f00821dcc078831110820e841e78d7301321d1c0d8875681e3) (ReplayFast.packedGroup 6 0x2ec06f40098012003c04e803f0136003400b902d23f6004415a862f0bf60104923853b11c2244407e85a905bd0046004803f013a026c00680410022007c18081991ee602ca00fd1fb0eba034c0a080270375005e8fd85b70bca3dac1e382b5214e49a404a400d8012026c04e803f007200b42f291fb205a0f1c8c5800d214e01d435792691f0601e42b9400d800a202c001886900760552004c005005a47ec2f285590006005c00482b50562087c317924705fa05140068129024a0ccc1fd400d85620ad410f86830c3d00260028017005a17942a88559205a462c02391fb089a007c06f82ad023e002458d821b031e07dc0188147001a1cca004c00501be083c0018065027a02c405e800904722c74017401f800a113401685e5000640b48c5804723f6087c357810d00ae023403887bb036e070c0aa80830c9a250a00bc02d0bca462c02391fb0026005c8fc83d3000a04ac00184d7079e0fac09f88d1003e012c0628b1d02fa008412d88108097001440587a90041007e002836300a2202c0ce4017808e004c2f2804b002e007c42d812d21be0252025c047002600b42f291fb00960f4c04a808d0c3e1a0c926805b043e035c077404b8bca40b413a808d0325011e00291fb222a124c2d984d3009600142f28559231604e4317813e805b001431683f523f61794051902b205a1514023800f002200fc04e90df0bf6000c0164047800a17942a2902b01860fd48fd8003008e0144078812321be00b604a828d056a087c0378071011600b44398944808f00142f280032056030c1fa91fb03b6040c15a875d01be1fdc00280710292015442c403181da138c060400d86de0142005c08b006e41c408e80b8800b001401c80bf001602840188005074200341b9836f0336124c01c925d008e126c07d8746806300143fb800b0452066c006805f074200cc40c837306de00c42d980730006088c02380c9012603344184047800a003402f83a1006608a4018819b022e014c8ea400b800a1fdc005804c8063053c002c0f500090076047910301b500160068031000a007411482b4803b00c4042800d0052052c00e822900e6011c049808185be02041358874810b002c018401d8062052c0428031045205441fa83eb001600340238073079e1e84049807300fe0b7c035801d09c21784044817301ed02162cd80318336043c0188229103202a441d80f5032900c608780a9010a215c018836302321e8a018c10f025e00c4054883b0a1e02bc070811b04f6116439086b3070e38f41338d6e81c30f4c04240af825e143c6bc8e4504ce05e473080031cb900c62878e231c5a378c01882c91065021608780a91076098c001822d10b2043c054883b04c6000c116812f045201cc0ae8161013e03843d18085015d05860398229021e02a441d8263000608b43ce415d829a1e72087c01906e60032042c1d50425014604280a08067043c02e8313025e00e40c18051006600140ae8363045202bc94b869482bb04bc0b08051825e3d5c0b1836f02ba04bc01c818322422c740288eeb0bf2192c06f416390160576097814f87ea1fda087c15d025d0176097810f00ba05740a7405d821e04bc0b18e231bca35bc60f8e39049a37dc2498dd1094605941b7817100ba099406941659c4638ec71b85d31ade38cc3d1830704ca14fc7bc80d3056e149c61487f282c7043c0a74161809a05c2087c10f07a20f3c2f3410f821e04be63c812f005231d2097cc7f18a21f8c63d405380a6022a093c98d121e3cbc4b640e3893e417206dc85b0279008e2f88022816b0a6c87a40818c260202036c10b016900062b28000809f2084071403d80c616ba01dc103007500d60058bd107ee0fd40058071051a042c04f880b007a1f640db8034807b34f403582651b65002e085822907ea04bc252867300e6058c0b4819f01ea027c04d816b007a088c09380470016013c3418161003a036c036400b825e042c33983f5045201cc04f803d0a0605941c7800b0a761f343af4165825e12940858673033e0fd407a809f013600f40b18223024e05941bf8180824f140c0b18771024e48fc341886f1de9067e1d6819b800a00320c0c153030104be08581cb20c9011e002804681ef0d1c00680290a46147481187fa813303dc04c4087810e239a04cd1bd013204ba0c9c3d30129063e0fc80de831312fc8ac4081810235f2066c0890fba03320b3c02712dd05060a081671aea096c6c1416784ca097c71441419a42333c0a080d280df028c31685e30b6a3d0c2f283cf089a40ac061853b1222059c16f80fd00dd059e48882d113a901e6078848b00f102660e280988273462c0b34107849a33aa03cc10700e6202c3994047808e0eb2009c01300f100de01b8138810f00dc0434187806e066a0c2c03703410606009833e812f00dc04b412f806e04ba083c037020d05ae009879682cf004c25d414d8026063a0a3c01306c9049601b8124828b004c296413f806e19da09ec01309e504de01b8444826b00dc40d4131806e1de2093c0131049048e01b8838823300dc1c44117806e204a070c03701c1042601b846e81f7004c16340f9806e1b8a07bc037023103ce01b8dc681e300dc52440ed80260842050c0370141037e01b822e81af00dc0ee40d1806e2242067c0371111032e01b88968183004c0ef40b9806e))) (q (q (ReplayFast.packedGroup 6 0x22bc00e403b806e0a6c01b81c1000a46fc352870302ae00dc00281c10c4a0614225402f813e00ae011803703820024002829b0fde009c015803b137e213c0c8402b816a00da012c0a5043e005a011c02b016e0094473802323f623b401788cb007f41dc10f8f67002d00be015802323f623b4002802511ce188c1cd821f051a0a9450f801711b2236c27c85ad20da0fa4471402b804a239c015804d011500ae01b802511ce47ec08291ba804b0fcc011c00b11bd007603080408037004c1314017802e252c1f9801a802f005c00dc00b1285005e00f80d1000a188c4a1816d1f6a235a007c98d000a01547d3800f2435004e009801d0036004404f8017070a00fc1e9802b10ba061c073401b8036008c024814b07a62022011c01b07a600fc01180910c120942011c06d0245007600d803f00260fcc1e983f507ce012442e88d1067a0ac425a801c8037006c00940158016020a009c3d30bca00ac0098023002a00b414683d107a61fdc2ba8024802b00b43fb83f3002a0ad44c6904d0dd601ac03f8047011a020a011c02b002600fc1e9885c80270f4404783d300561fdc0278021005e004c01180eb225a08541ad40138fee004c4c6805104f5013e01587f707a6037402780518fbe0e6c055404f8bca09ec116898c8057042c0a5802b07a60fd413885e50f0100ae1fb800a8047013c04e8343004600ac04240238cde44dc1258d648017002c1fa80158fee002c2238021002a01fc011808b00ea32fc02c8cc100f6014202cc07f04ce3182028ccbf07a60f3c6248c99197203f407f8a7906d610d2011c0150fee008c09782b500fe00840398cbf00a2024c2e782dd05a63304469809711dd014601087f7002a008c09782b500fe01cc00488ed0a920b741698cc11196025c46d40158046002400281b70116014401b8059016e23b40e285490029016603185b10159014604580050046002410f805900c6034402880ac80b3022c002800911da235c028c54910e5008e005828d1eda1d72005c08b00ea008c005821f0142002c04580510046087c3fb802100ea0164657815f025e0bfc17e806b010e31241328c60810f0ac41fd801700920f243c687850706022203dc5d319710166005802300a2022c03a8005043e04c4043806301724a44068400b80461fdc0458075004201343d3800b056a31f2026c0370eba47da011c033006e014404c808b00ea0014026829d002b008c00a404d806600dc028808b0daa01ec00280af0bd900ce02680a700a2022c03a802100d600cc17f82a300b202c405985450152028a059cca321c22e6c24840b1829600ca054c00500ea0f8490d80f9019d016602c879080670084045807500d60014053805123f200cc05483d30f22397c057c3e10a9203e448f40a9811601d405380211cba0134028810d00b226fc2e780a28067029c010808b00ea394402f803280b3001403a8059030a409490d9099015217347bb4059800a01d4088805903121bfc2f884f90e7e0dd400780a9843e2542053c005051a01440458075004201ac8fc879104ba486c10f8185000a016490d84f901a1028e002807512b2087c2b0894b0b0244a490a405180a2015c028808b00ea087c0518005010e018c05c81cd01a1028e3fb8021195e027c00840a1810e0012028c08b004201d402d80510fee002c15a812e80a300d404f805080b701ec01b404189ee3c2201bc037001225f201bc05b07ea028c4b9896d00b6032c00280a10af6010401088dd006e1fdc3618caf12e20e440b38cb881470f9c02dc977000a02842bd80410196071c2e3805b0e021c94010921b001e144a050c005018e028c4be80a112de13a40f280370fee004465840a18196031c46e81bf0116001405080a70c660fb4331896d006e25c43d58f5c814f25dc00280a312fa185c06388dd01963ed44b640a1800a032c0508961014625f448683a503ca25da051d1fb0115028679489750116028c00280a112e2032c05380c711ba188c426896c8143032c06388dd037e022c00280a112de009c0f289771ec61c04392835912fa0c344a080bd0d12004484040a181160284051c3f312ed028600280cb243e1bf47a780a1013e2432050c0c711ba022c0ad91fb12f901d62bd8074800f237c4c080070105027640e81131045026e12f82de812f0f4c956409380122412046c17707ea0fcc92e83e707e6022c002861d03720024146808d131a370446f8eb713050236031807511da0b7403540698afa01a2030c0a709ee18940e282e10d4a1a74351865f0dae1c943a8837d2446018425084e709ca417426285a70e2a01a431f8563065d02261c2813a80cf174490d40298176008200cc3cf07a2006403380291b6e0994744401987a200a400c837101123c4c6668db11b4612242e680d501d102260148197003200a41b8836320be173404484d90c320abc1d085e6811309ac69840859c8e09546fc40798ce205640bf40778c46467203ac1b7000901c64b182d1121d0016002807080e700140d1406f800a025a032c00500ed016e002814280ab00142cc4053800a282a028c005026d0136002887c809700140e84047800a0722020c0050a8100ee002883c8073001409a4031800a0422017c00502f500b60028bd080430014269401f800a037a00bc00516390046002880a801f173c035400d800a) (ReplayFast.packedGroup 5 0xfd400580530132001417d804b00d61624099400380020024003800300260fd400b40098002052c000800700060fd400887b0800f001c001800c800f00241b1800b0032001a006c0130129001e0098003232e001a004c0030b36004c26a40038032000c016801a8007000c10f80090d0a00040048003043e0a34153800b07ea1d92004c0130011000e009800f0006003419d800b0a5d003e007801f02ea154c014802704ca14bc0118cdb004a30fa013c02300fe0004297812b004d00a600780290b36002a014c0290a5e0cea014c02300860202007c00f00460534000401b8006006a007c013001d009e0808dd2801f098c001801f1eda00040b691f90066022c4c38781001e020a004c023001204bc06982651c4601ac1a38814804b040409580008047006423b800100be054c0118021017e002402e80d304ca4a5c2978e2706c607c43e1402387ee000200bc011052900561fa80008013096404d4007800e09943fd4007820e0b7a000c0070012008c0028001002a0fcc045800b010626343eb87db043e005c03782e709f2469c4c083e700fa260a00ac001000e002400a801d930e020c4c6803f121d00560048005002a26fc311801c802b001430b801d0046005403180010fee00243c8807e803b00540038023004a213200ac0230002002405680cf0026062a000c0070012008c002801501e6000405c821f002e200c04f80388003005401180f30fee001c00480050052007403f806b00c6261c4c687d70fb60154311857b043e0e6c8888017051a255417384f9024204540008985214216ac79d870301ca139427380e2803b001c00a80090046001400e821f0736005c14684f9004e00ac03b89be8057029400285950cbe1cbc01e830d013e2652013c023002a03cc0048005130e2634224850c803b001c0148009000a022c0058987131a0154033800e802b001c0048023000a0fcc00a81bf0016263410f809f002e1c9c4bf401587e60052003c01d07e60054003808b013e008c01b888100122634032897f004e176a003c0050046022c01b88810012001c093897e800f022c01180371102243c011808b006e2204004898d003a022c0118037000a470c350873f11020a843128007193a0f9c4c14007800a008c01b81c1003a022c44091c30d4a1a6c015865f0c4a1444017898506ae001a017c69f0e261a7417085ab00d20632015c03705b600c402283c0803b008c01b8009005e00ec05c801d01b2022a00ec009004600ac017803b137e00dc48c883f0d4a19c416d81c10f5a03f40ad89b3003a01e44b3401d8af61a8c39286a10cce1fb43f880b9000a0eec2f589ab1342)) (q (ReplayFast.packedGroup 2 0xc6bb4005800a001c00582a900010016003800500ae0002002c0010006002400382a90546004c00a80051ed6491c2f285b721821eec0e18047130a10740388d828013001c15482a3002a2634001800500121dd416e87fd008e05bc6df4009800601ac6c181c30852011a003c001006a0004146803707ee) (ReplayFast.packedGroup 1 0x107ee008400583f5000a000c02b91f90039000e02d804b0005001601680048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23948 : (runProg 6 (evenMask 217) (s23948,get4 s23948 0) p23948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h70 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R Z5779 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2304,(R (R Z6647 u40 40) u118 118),Z2304,Z2304⟩,⟨(R u127 Z3254 127),(R Z7578 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4733,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1376,Z6118,Z1376,Z1376⟩,⟨(R u49 Z2542 49),Z6828,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R Z7712 u40 40) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z481 u42 42),Z5050,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1655 u94 94),(R (R Z6226 u82 82) u118 118),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2837 127),(R Z7114 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5269 u20 20) u84 84) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2006,(R Z6511 u94 94),Z2006,Z2006⟩,⟨(R Z3092 u44 44),(R (R (R Z7241 u40 40) u82 82) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4468,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5831,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2357,(R Z6699 u110 110),Z2357,Z2357⟩,⟨(R u63 Z3271 63),(R Z7632 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4779 u20 20) u84 84),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1413,(R Z6142 u40 40),Z1413,Z1413⟩,⟨(R u49 Z2597 49),(R Z6852 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7741 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z550 79),(R Z5128 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1756 106),Z6272,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u88 Z2904 88),(R Z7133 u110 110),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3816⟩,⟨⟨(R u79 Z746 79),(R (R Z5288 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2072,(R Z6542 u40 40),Z2072,Z2072⟩,⟨(R u108 Z3117 108),(R Z7264 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4104⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4556 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1286 u90 90),Z5980,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6739,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7656 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z353,Z4872,Z353,Z353⟩,⟨Z1492,(R Z6170 u82 82),Z1492,Z1492⟩,⟨Z2668,Z6882,Z2668,Z2668⟩,⟨Z3651,(R Z7791 u110 110),Z3651,Z3651⟩⟩,⟨⟨Z602,(R (R Z5211 u20 20) u84 84),Z602,Z602⟩,⟨Z1821,(R Z6406 u94 94),Z1821,Z1821⟩,⟨(R u113 Z2956 113),(R Z7157 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5310 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2116 106),Z6568,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3165 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4178⟩⟩,⟨⟨⟨Z146,Z4644,Z146,Z146⟩,⟨(R u26 Z1303 26),(R Z6015 u110 110),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2525 113),(R Z6761 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R Z7687 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4928 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7075 u40 40) u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,(R Z7839 u110 110),Z3703,Z3703⟩⟩,⟨⟨Z643,(R (R Z5247 u20 20) u84 84),Z643,Z643⟩,⟨Z1923,Z6460,Z1923,Z1923⟩,⟨(R u63 Z3025 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5716 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2223 108),Z6607,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7422 u85 85),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,(R (R Z4222 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4356,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,(R Z5785 u100 100),Z1038,Z1038⟩,⟨Z2319,(R Z6659 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4751 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,Z6123,Z1392,Z1392⟩,⟨(R u49 Z2546 49),(R (R Z6835 u94 94) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7717 u40 40) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z496,(R (R Z5060 u20 20) u84 84),Z496,Z496⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6231 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7118 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5274 u20 20) u84 84) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z2025,(R Z6524 u94 94),Z2025,Z2025⟩,⟨(R Z3096 u44 44),(R (R Z7247 u82 82) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4054 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4482,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5872,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2364,(R Z6704 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3291 127),(R (R Z7639 u94 94) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4783 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1439,Z6147,Z1439,Z1439⟩,⟨(R u113 Z2621 113),(R Z6861 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,(R (R Z7752 u40 40) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z557 79),Z5144,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,(R Z6288 u118 118),Z1786,Z1786⟩,⟨(R u49 Z2920 49),(R Z7138 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩,⟨⟨(R u79 Z750 79),(R (R Z5298 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2079 u100 100),Z6548,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3126 63),(R Z7269 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1291 26),Z5990,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6745,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3327,(R Z7660 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4900,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z6176 u82 82) u85 85),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2684,(R Z7044 u82 82),Z2684,Z2684⟩,⟨Z3663,(R Z7800 u40 40),Z3663,Z3663⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5217 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6438,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u26 Z2978 26),(R (R Z7168 u110 110) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3868⟩,⟨⟨(R u15 Z768 15),Z5462,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6579,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3185,(R (R Z7292 u82 82) u118 118),Z3185,Z3185⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4680,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1307 26),(R Z6022 u118 118),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2529 113),Z6806,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,(R (R Z7693 u94 94) u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4934 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6206 u40 40) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2767,(R Z7096 u94 94),Z2767,Z2767⟩,Z3719⟩,⟨⟨(R u79 Z648 79),(R (R Z5255 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1932,(R Z6467 u40 40),Z1932,Z1932⟩,⟨(R u127 Z3045 127),(R Z7224 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3992⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5730,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6624 u118 118),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3233 63),(R (R (R Z7442 u85 85) u94 94) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4234 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4432 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5802,Z1141,Z1141⟩,⟨(R Z2343 u110 110),(R Z6668 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3262 127),Z7596,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u86 (R u70 Z283 70) 86),(R (R Z4769 u20 20) u84 84),(R u86 (R u70 Z283 70) 86),(R u86 (R u70 Z283 70) 86)⟩,⟨(R u26 Z1397 26),Z6130,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2550 49),Z6839,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,(R (R Z7729 u94 94) u110 110),Z3575,Z3575⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z5064 u20 20) u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,(R Z7122 u94 94),Z2860,Z2860⟩,Z3773⟩,⟨⟨(R u15 Z731 15),(R (R Z5279 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2058,(R Z6531 u94 94),Z2058,Z2058⟩,⟨(R u108 Z3105 108),(R (R Z7253 u82 82) u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z5959,Z1235,Z1235⟩,⟨(R Z2371 u42 42),(R Z6710 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3295 127),Z7643,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4859 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6158,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6867 u40 40) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R Z7766 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R Z589 u44 44),(R Z5155 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1791,(R Z6300 u85 85),Z1791,Z1791⟩,⟨(R u49 Z2932 49),(R Z7145 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩,⟨⟨(R u79 Z754 79),(R (R Z5302 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R (R (R Z7274 u40 40) u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4584 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1295 26),Z5996,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2497 108),(R Z6752 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3352,(R Z7670 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4917,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u26 Z1506 26),(R Z6188 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7050 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3680,Z7816,Z3680,Z3680⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5221 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1894,Z6446,Z1894,Z1894⟩,⟨(R u106 Z2997 106),(R (R Z7177 u82 82) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩,⟨⟨(R u79 Z789 79),Z5657,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6590,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3196,Z7333,Z3196,Z3196⟩,(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4696,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1355,Z6028,Z1355,Z1355⟩,⟨(R u113 Z2533 113),Z6817,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z7698 u40 40) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z447 65),(R Z5013 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R Z6211 u82 82),Z1606,Z1606⟩,⟨(R Z2778 u22 22),Z7104,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3739⟩,⟨⟨(R u79 Z659 79),(R (R Z5260 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u70 Z1957 70),Z6483,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z3057 127),(R Z7229 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4012 u100 100)⟩,⟨⟨Z935,(R Z5755 u100 100),Z935,Z935⟩,⟨(R u108 Z2278 108),(R Z6631 u40 40),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7470 u40 40) u85 85) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4239 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),Z5810,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2350,(R Z6691 u110 110),Z2350,Z2350⟩,⟨(R u63 Z3267 63),(R Z7617 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u86 (R u70 Z289 70) 86),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u86 (R u70 Z289 70) 86),(R u86 (R u70 Z289 70) 86)⟩,⟨Z1404,Z6136,Z1404,Z1404⟩,⟨(R u113 Z2575 113),Z6845,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,Z7733,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5069 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1735,Z6256,Z1735,Z1735⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7127 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3799⟩,⟨⟨(R u79 Z742 79),(R (R Z5283 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2065,Z6536,Z2065,Z2065⟩,⟨Z3112,(R (R Z7258 u40 40) u82 82),Z3112,Z3112⟩,Z4088⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4538,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1273,(R Z5964 u82 82),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7649,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4864 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,(R Z6164 u118 118),Z1464,Z1464⟩,⟨(R u113 Z2636 113),(R Z6878 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R (R Z7778 u40 40) u110 110),Z3644,Z3644⟩⟩,⟨⟨Z594,Z5164,Z594,Z594⟩,⟨(R Z1813 u100 100),(R Z6338 u85 85),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2947 113),Z7151,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨(R u15 Z760 15),(R (R Z5306 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2108 u42 42),(R Z6563 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1299 26),(R Z6004 u40 40),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2510 49),(R Z6756 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R (R Z7683 u110 110) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4924 u20 20) u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u26 Z1513 26),(R Z6195 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2706 49),(R Z7057 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,(R (R Z7829 u40 40) u110 110),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5243 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1918,(R Z6452 u94 94),Z1918,Z1918⟩,⟨(R u106 Z3008 106),(R (R (R Z7195 u40 40) u82 82) u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3895⟩,⟨⟨(R u79 Z793 79),(R Z5671 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2189,Z6599,Z2189,Z2189⟩,⟨Z3201,(R Z7363 u40 40),Z3201,Z3201⟩,(R (R (R Z4214 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4714,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,Z6106,Z1369,Z1369⟩,⟨(R u113 Z2537 113),(R Z6822 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R Z7708 u94 94) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z455,Z5028,Z455,Z455⟩,⟨(R Z1630 u24 24),(R (R Z6220 u82 82) u110 110),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2815 63),Z7109,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z678,(R (R Z5265 u20 20) u84 84),Z678,Z678⟩,⟨(R Z1998 u40 40),(R Z6496 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3068,(R (R Z7236 u82 82) u118 118),Z3068,Z3068⟩,Z4030⟩,⟨⟨Z961,(R Z5759 u100 100),Z961,Z961⟩,⟨(R u108 Z2287 108),(R Z6642 u40 40),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3250 127),Z7569,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4246 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4332 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5781 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2312,(R (R Z6648 u40 40) u118 118),Z2312,Z2312⟩,⟨(R u127 Z3255 127),(R (R Z7581 u40 40) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4734 u20 20) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1388,Z6119,Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R Z6829 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z486,Z5053,Z486,Z486⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6227 u82 82) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),Z7115,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨Z694,(R (R (R Z5271 u20 20) u84 84) u100 100),Z694,Z694⟩,⟨Z2009,(R Z6512 u94 94),Z2009,Z2009⟩,⟨Z3093,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3093,Z3093⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5856,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2358,(R Z6700 u110 110),Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7633 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z300,(R (R Z4780 u20 20) u84 84),Z300,Z300⟩,⟨Z1426,(R Z6143 u40 40),Z1426,Z1426⟩,⟨(R u49 Z2598 49),Z6855,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,Z7745,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z551 79),Z5137,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1761 u100 100),(R Z6279 u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u88 Z2905 88),Z7134,(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z3817⟩,⟨⟨(R u79 Z747 79),(R (R Z5289 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2076,(R Z6543 u40 40),Z2076,Z2076⟩,⟨Z3119,(R (R Z7265 u40 40) u82 82),Z3119,Z3119⟩,Z4108⟩⟩,⟨⟨⟨Z88,(R Z4557 u100 100),Z88,Z88⟩,⟨Z1287,Z5983,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6740,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z7657,Z3321,Z3321⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4875,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6171 u82 82),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2670 u20 20),(R Z7040 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3652,(R Z7793 u110 110),Z3652,Z3652⟩⟩,⟨⟨Z603,(R (R (R Z5212 u20 20) u84 84) u100 100),Z603,Z603⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R u113 Z2958 113),(R Z7159 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩,⟨⟨(R u15 Z765 15),(R (R Z5311 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2135,Z6572,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4180⟩⟩,⟨⟨⟨Z159,Z4674,Z159,Z159⟩,⟨(R u26 Z1304 26),(R Z6016 u110 110),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2526 113),(R Z6763 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7688 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4931 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7079 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3704,Z7841,Z3704,Z3704⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1924,Z6463,Z1924,Z1924⟩,⟨(R u63 Z3030 63),(R Z7217 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3980⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2224 108),(R Z6615 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z7423 u85 85) u94 94),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩,(R (R Z4224 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),(R Z5786 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2340,Z6663,Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z7587 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z275 70),Z4757,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1393,Z6124,Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R Z6836 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z7722 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z5061 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7119 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R (R Z5275 u20 20) u84 84) u100 100),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2027,(R (R Z6527 u94 94) u118 118),Z2027,Z2027⟩,⟨(R Z3097 u44 44),(R Z7248 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4056 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4494,Z35,Z35⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5887 u82 82),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2368,Z6706,Z2368,Z2368⟩,⟨(R u127 Z3292 127),(R Z7640 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4803 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6148,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2622 113),Z6862,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,(R Z7753 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z565,(R Z5148 u100 100),Z565,Z565⟩,⟨Z1787,Z6290,Z1787,Z1787⟩,⟨(R u49 Z2921 49),(R Z7141 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u79 Z751 79),(R (R Z5299 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2080,(R Z6554 u110 110),Z2080,Z2080⟩,⟨(R u63 Z3127 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4572 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1292 26),Z5991,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2477 u44 44),Z6747,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R Z7663 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4904 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1501 26),(R Z6182 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2694 u100 100),(R Z7045 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3665,(R (R Z7801 u40 40) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5218 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1871,(R Z6442 u118 118),Z1871,Z1871⟩,⟨(R Z2986 u42 42),(R Z7169 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3874⟩,⟨⟨(R u79 Z785 79),(R Z5469 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2171 106),Z6580,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3191,(R Z7321 u94 94),Z3191,Z3191⟩,(R (R Z4196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4684,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u26 Z1308 26),(R Z6023 u118 118),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2530 113),Z6808,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R Z7694 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4935 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6207 u40 40) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2774,Z7097,Z2774,Z2774⟩,Z3722⟩,⟨⟨(R u79 Z656 79),(R (R Z5256 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1941,(R Z6468 u40 40),Z1941,Z1941⟩,⟨(R u127 Z3049 127),(R Z7226 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4000⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5738,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6626,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3234 63),(R (R Z7443 u85 85) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4236 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z5806,Z1142,Z1142⟩,⟨(R Z2344 u110 110),Z6670,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3263 127),Z7602,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R (R Z4771 u20 20) u84 84),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨(R u26 Z1398 26),Z6131,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2551 49),Z6840,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3578,(R (R Z7730 u94 94) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z512,(R (R Z5065 u20 20) u84 84),Z512,Z512⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7124 u94 94) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3774⟩,⟨⟨(R u15 Z732 15),(R (R Z5280 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2059,(R Z6532 u94 94),Z2059,Z2059⟩,⟨(R u108 Z3107 108),(R Z7254 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1236 26),Z5960,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2373 u42 42),(R Z6711 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3296 127),Z7644,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4860 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1445 u84 84),Z6159,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2633 113),(R Z6868 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7767,Z3639,Z3639⟩⟩,⟨⟨(R Z590 u44 44),(R Z5156 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1808,(R Z6310 u85 85),Z1808,Z1808⟩,⟨Z2935,(R Z7148 u110 110),Z2935,Z2935⟩,Z3837⟩,⟨⟨(R u79 Z757 79),(R (R Z5303 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2104 u42 42),Z6559,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7275 u40 40) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4588 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1296 26),Z5998,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2498 108),(R (R Z6753 u82 82) u94 94),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3355,(R (R Z7671 u40 40) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u70 Z392 70),Z4919,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1507 26),(R (R Z6190 u82 82) u94 94),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7051 u82 82) u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3682,(R Z7820 u40 40),Z3682,Z3682⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5236 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1896,Z6447,Z1896,Z1896⟩,⟨Z3002,(R (R Z7181 u40 40) u82 82),Z3002,Z3002⟩,Z3883⟩,⟨⟨(R u79 Z790 79),Z5661,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6591,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3197,(R Z7343 u94 94),Z3197,Z3197⟩,(R (R Z4210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4704,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1356,(R Z6102 u82 82),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R Z6818 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R Z7701 u94 94) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z449 65),(R Z5019 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1627 u24 24),(R Z6212 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2779 u22 22),Z7106,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3742⟩,⟨⟨(R u79 Z660 79),(R (R Z5262 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u70 Z1963 70),(R Z6487 u118 118),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u127 Z3061 127),(R (R Z7231 u40 40) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4016⟩,⟨⟨(R Z940 u20 20),(R Z5756 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6632 u40 40),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3247 63),(R (R Z7471 u40 40) u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4240 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z5811,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2351,(R Z6692 u110 110),Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z7622,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R (R Z4775 u20 20) u84 84),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R u26 Z1406 26),Z6138,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6847,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3613,(R Z7734 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5070 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1736 u42 42),Z6260,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u88 Z2892 88),Z7128,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3800⟩,⟨⟨(R u79 Z743 79),(R (R Z5284 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2066,Z6538,Z2066,Z2066⟩,⟨(R u108 Z3113 108),(R Z7259 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1282 u90 90),Z5967,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6736,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7650 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4866 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1465,Z6166,Z1465,Z1465⟩,⟨Z2645,(R (R Z6879 u110 110) u118 118),Z2645,Z2645⟩,⟨Z3645,(R Z7779 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u108 Z595 108),Z5183,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1814 u100 100),(R Z6346 u85 85),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2952 113),(R (R Z7154 u40 40) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩,⟨⟨(R u15 Z761 15),(R (R Z5307 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2110 106),(R Z6564 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3162 127),(R Z7280 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1300 26),Z6007,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2515 49),(R (R Z6757 u40 40) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z7684 u110 110),Z3394,Z3394⟩⟩,⟨⟨Z406,(R (R Z4925 u20 20) u84 84),Z406,Z406⟩,⟨Z1516,(R Z6196 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2707 49),Z7058,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R (R Z7830 u40 40) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5244 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1919,Z6455,Z1919,Z1919⟩,⟨(R Z3013 u90 90),(R (R Z7196 u82 82) u85 85),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3903⟩,⟨⟨(R u79 Z794 79),Z5701,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2212 u44 44),Z6600,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3203,(R (R Z7379 u40 40) u110 110),Z3203,Z3203⟩,(R (R (R Z4215 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4716,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1370,Z6107,Z1370,Z1370⟩,⟨(R u113 Z2539 113),(R Z6825 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3489,(R Z7709 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z459,Z5035,Z459,Z459⟩,⟨(R Z1631 u24 24),(R Z6222 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2820 63),Z7110,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3758⟩,⟨⟨Z684,(R (R Z5266 u20 20) u84 84),Z684,Z684⟩,⟨(R Z2001 u40 40),(R Z6500 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R Z7237 u82 82),Z3071,Z3071⟩,Z4032⟩,⟨⟨Z962,(R Z5760 u100 100),Z962,Z962⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6643 u40 40),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3251 127),(R Z7571 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4248 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4340,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z5782 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2315,(R Z6651 u40 40),Z2315,Z2315⟩,⟨(R u127 Z3256 127),(R (R Z7584 u94 94) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4740,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1389,Z6120,Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z6830 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R (R Z7715 u40 40) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u106 Z489 106),Z5056,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6228 u82 82) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R Z7116 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5272 u20 20) u84 84) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2010,(R (R Z6519 u94 94) u110 110),Z2010,Z2010⟩,⟨(R Z3094 u44 44),(R (R Z7245 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4476 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1218 88),Z5865,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2362,(R Z6702 u118 118),Z2362,Z2362⟩,⟨(R u63 Z3273 63),(R Z7634 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4781 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1427,(R Z6144 u40 40),Z1427,Z1427⟩,⟨(R u49 Z2609 49),(R Z6859 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3618,(R (R Z7750 u40 40) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z555 79),Z5142,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6283,Z1765,Z1765⟩,⟨(R Z2906 u118 118),(R Z7135 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3823⟩,⟨⟨(R u79 Z748 79),(R (R Z5290 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2077 u100 100),(R Z6544 u40 40),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3124,(R Z7266 u82 82),Z3124,Z3124⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4559 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1289 26),(R Z5986 u94 94),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6741 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7658 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4894,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6172 u82 82),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2671 u20 20),(R Z7041 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3654,Z7795,Z3654,Z3654⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5213 u20 20) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨Z2965,Z7162,Z2965,Z2965⟩,Z3864⟩,⟨⟨(R u15 Z766 15),(R (R Z5312 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6575 u40 40),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3175,(R (R Z7290 u82 82) u118 118),Z3175,Z3175⟩,Z4184⟩⟩,⟨⟨⟨Z163,Z4676,Z163,Z163⟩,⟨(R u26 Z1305 26),Z6018,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2527 113),(R (R Z6786 u40 40) u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R Z7689 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4932 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,(R Z7081 u85 85),Z2755,Z2755⟩,⟨Z3706,(R (R Z7849 u110 110) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5249 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1929,Z6464,Z1929,Z1929⟩,⟨(R u63 Z3031 63),(R Z7218 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5724,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2241,(R Z6616 u110 110),Z2241,Z2241⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7424 u85 85),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩,(R (R Z4230 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1048 u22 22),(R Z5787 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2341,Z6664,Z2341,Z2341⟩,⟨(R u127 Z3260 127),Z7588,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),(R Z4758 u100 100),(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1394,(R Z6126 u94 94),Z1394,Z1394⟩,⟨(R u49 Z2548 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,(R (R Z7727 u94 94) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z5062 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,(R Z7120 u94 94),Z2855,Z2855⟩,Z3769⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2028,(R (R Z6528 u94 94) u118 118),Z2028,Z2028⟩,⟨Z3099,(R Z7249 u82 82),Z3099,Z3099⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1228 88),Z5915,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2369 u42 42),Z6707,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3293 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4839 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6154 u110 110),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2623 113),(R (R Z6865 u40 40) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3633,(R Z7763 u110 110),Z3633,Z3633⟩⟩,⟨⟨Z579,(R Z5152 u100 100),Z579,Z579⟩,⟨Z1788,Z6291,Z1788,Z1788⟩,⟨(R u49 Z2927 49),Z7142,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩,⟨⟨(R u79 Z752 79),(R (R Z5300 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2081 u100 100),(R Z6555 u110 110),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3128 63),(R Z7271 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4576 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1293 26),Z5992,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2478 u40 40),(R (R Z6749 u82 82) u85 85),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3335,(R Z7665 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4910,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1503,(R Z6184 u82 82),Z1503,Z1503⟩,⟨(R Z2695 u84 84),(R (R Z7046 u40 40) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3666,(R Z7802 u40 40),Z3666,Z3666⟩⟩,⟨⟨Z608,(R (R Z5219 u20 20) u84 84),Z608,Z608⟩,⟨Z1873,(R Z6444 u118 118),Z1873,Z1873⟩,⟨Z2992,Z7171,Z2992,Z2992⟩,Z3875⟩,⟨⟨(R u79 Z787 79),Z5589,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2172 106),(R Z6587 u110 110),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3194,Z7331,Z3194,Z3194⟩,(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4688,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1341,Z6026,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6809,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3445,(R (R Z7695 u94 94) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4936 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6208 u40 40) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),Z7098,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3724⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5258 u20 20) u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1951,Z6471,Z1951,Z1951⟩,⟨(R u127 Z3050 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4002⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5745,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 Z2274 108),Z6627,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3237 63),(R (R Z7446 u40 40) u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4237 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4440,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,Z5807,Z1145,Z1145⟩,⟨(R Z2345 u110 110),Z6672,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3265 63),Z7604,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4772 u20 20) u84 84),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1400,Z6132,Z1400,Z1400⟩,⟨(R u113 Z2569 113),(R Z6841 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3579,(R Z7731 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5067 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1733 u42 42),(R Z6252 u94 94),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7125 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3793⟩,⟨⟨(R u15 Z735 15),(R (R Z5281 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2060,Z6534,Z2060,Z2060⟩,⟨Z3108,(R (R Z7255 u82 82) u118 118),Z3108,Z3108⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1239 26),(R Z5962 u82 82),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2374 u42 42),(R Z6712 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3297 127),(R Z7645 u40 40),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4862 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6162 u118 118),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2634 113),(R Z6870 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R Z7768 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R Z591 u44 44),Z5160,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1810,(R Z6311 u85 85),Z1810,Z1810⟩,⟨(R u113 Z2940 113),Z7149,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3842⟩,⟨⟨Z758,(R (R Z5304 u20 20) u84 84),Z758,Z758⟩,⟨(R Z2105 u42 42),Z6560,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3152 127),(R (R (R Z7276 u40 40) u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4600,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1297 26),Z6000,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2504 u110 110),(R Z6754 u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3357,(R Z7672 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4920,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1510,(R (R Z6192 u82 82) u94 94),Z1510,Z1510⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7052 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3683,(R (R Z7827 u40 40) u110 110),Z3683,Z3683⟩⟩,⟨⟨Z612,(R (R (R Z5237 u20 20) u84 84) u100 100),Z612,Z612⟩,⟨Z1897,Z6448,Z1897,Z1897⟩,⟨(R u106 Z3003 106),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3885⟩,⟨⟨(R u79 Z791 79),(R Z5663 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2182 106),(R Z6595 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3199,(R (R Z7346 u40 40) u94 94),Z3199,Z3199⟩,(R (R Z4212 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4710,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1364,(R Z6103 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2535 113),Z6819,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,(R Z7702 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z450 65),(R Z5020 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1628 u24 24),(R (R Z6218 u82 82) u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2806,(R Z7107 u94 94),Z2806,Z2806⟩,Z3745⟩,⟨⟨Z669,(R (R Z5263 u20 20) u84 84),Z669,Z669⟩,⟨(R (R Z1971 u110 110) u118 118),Z6492,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u127 Z3062 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4020⟩,⟨⟨(R Z941 u20 20),(R Z5757 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6639 u40 40) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3248 127),(R Z7567 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4242 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1181 u85 85),Z5813,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2352,(R (R Z6695 u110 110) u118 118),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z7629 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u86 (R u70 Z292 70) 86),(R (R Z4776 u20 20) u84 84),(R u86 (R u70 Z292 70) 86),(R u86 (R u70 Z292 70) 86)⟩,⟨(R u26 Z1407 26),Z6139,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2594,Z6848,Z2594,Z2594⟩,⟨Z3614,(R Z7737 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5071 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1737 u42 42),Z6264,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u88 Z2895 88),Z7129,(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3810⟩,⟨⟨(R u79 Z744 79),(R (R Z5286 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2070,Z6539,Z2070,Z2070⟩,⟨(R u108 Z3114 108),(R (R Z7261 u82 82) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1283 u90 90),Z5968,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6737 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7651,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),(R Z4867 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1467,Z6167,Z1467,Z1467⟩,⟨Z2647,(R Z6880 u110 110),Z2647,Z2647⟩,⟨Z3647,(R (R Z7780 u40 40) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u108 Z600 108),Z5186,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1815 u100 100),(R Z6347 u85 85),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2953 113),(R Z7155 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩,⟨⟨(R u15 Z762 15),(R (R Z5308 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2112 106),Z6566,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3163 127),(R Z7282 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4170⟩⟩,⟨⟨⟨Z139,Z4636,Z139,Z139⟩,⟨(R u26 Z1301 26),Z6008,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2518 49),(R Z6758 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7685 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4926 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1519 26),(R Z6198 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2719 49),Z7067,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,(R Z7831 u40 40),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5245 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1920,Z6456,Z1920,Z1920⟩,⟨Z3018,(R (R (R Z7198 u82 82) u85 85) u110 110),Z3018,Z3018⟩,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨Z810,(R Z5708 u100 100),Z810,Z810⟩,⟨(R Z2214 u44 44),(R Z6602 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7381 u40 40) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,(R (R (R Z4216 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4724,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1371,Z6108,Z1371,Z1371⟩,⟨(R u113 Z2540 113),Z6826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R (R Z7710 u94 94) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z471 26),Z5046,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u88 Z1649 88),(R Z6223 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2826 63),(R Z7111 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨Z690,(R (R Z5267 u20 20) u84 84),Z690,Z690⟩,⟨(R Z2002 u40 40),(R (R Z6506 u40 40) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3073,(R (R Z7238 u82 82) u94 94),Z3073,Z3073⟩,Z4034⟩,⟨⟨Z963,(R Z5762 u100 100),Z963,Z963⟩,⟨Z2295,(R Z6644 u40 40),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7576 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4250 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4348,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z5784 u100 100),Z969,Z969⟩,⟨Z2318,(R Z6652 u40 40),Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z7585 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4741 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z6122,Z1390,Z1390⟩,⟨(R u49 Z2545 49),(R (R Z6832 u40 40) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R (R Z7716 u40 40) u94 94) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5058 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),Z7117,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R u70 Z702 70),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z2024,(R Z6522 u94 94),Z2024,Z2024⟩,⟨(R Z3095 u44 44),(R (R (R Z7246 u82 82) u94 94) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4478,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5870,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2363,(R Z6703 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3274 63),(R (R Z7636 u40 40) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4782 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1430,Z6146,Z1430,Z1430⟩,⟨(R u49 Z2610 49),Z6860,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7751 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z556 79),Z5143,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,(R Z6287 u118 118),Z1770,Z1770⟩,⟨Z2912,Z7136,Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u79 Z749 79),(R (R Z5291 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2078 u100 100),Z6547,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z3125 63),(R (R Z7268 u82 82) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4560 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1290 26),(R Z5988 u94 94),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2454,(R Z6744 u110 110),Z2454,Z2454⟩,⟨Z3325,Z7659,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4897,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1496 u94 94),(R (R Z6174 u82 82) u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2678,(R (R Z7042 u82 82) u94 94),Z2678,Z2678⟩,⟨Z3661,(R (R Z7799 u40 40) u110 110),Z3661,Z3661⟩⟩,⟨⟨Z605,(R (R Z5214 u20 20) u84 84),Z605,Z605⟩,⟨Z1834,Z6416,Z1834,Z1834⟩,⟨Z2966,(R Z7167 u110 110),Z2966,Z2966⟩,Z3866⟩,⟨⟨(R u15 Z767 15),Z5458,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6576 u40 40),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩,Z4186⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4678,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1306 26),Z6019,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2528 113),(R Z6792 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R (R Z7690 u40 40) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4933 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2764,Z7095,Z2764,Z2764⟩,⟨Z3716,(R Z7850 u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5254 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1930,(R Z6466 u40 40),Z1930,Z1930⟩,⟨(R u63 Z3037 63),(R (R Z7220 u40 40) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5726,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6620,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z7437 u40 40) u85 85) u94 94),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩,(R (R Z4232 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4428,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5788 u100 100),Z1129,Z1129⟩,⟨(R Z2342 u110 110),(R Z6667 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3261 127),Z7594,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4764,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u26 Z1395 26),(R Z6128 u94 94),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2549 49),(R Z6838 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R (R (R Z7728 u94 94) u110 110) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5063 u20 20) u84 84) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R (R Z7121 u40 40) u94 94),Z2859,Z2859⟩,Z3771⟩,⟨⟨(R u15 Z728 15),(R (R Z5277 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2029,(R Z6530 u94 94),Z2029,Z2029⟩,⟨(R u108 Z3100 108),(R (R Z7250 u40 40) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5958,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2370 u42 42),Z6708,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3294 127),(R Z7642 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4855,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1443 u90 90),(R Z6155 u110 110),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2624 113),(R Z6866 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3635,(R Z7765 u110 110),Z3635,Z3635⟩⟩,⟨⟨(R Z588 u44 44),(R Z5153 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1789,Z6292,Z1789,Z1789⟩,⟨(R u49 Z2930 49),Z7144,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3831⟩,⟨⟨(R u79 Z753 79),(R (R Z5301 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2082 u100 100),(R Z6556 u110 110),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3137 63),(R (R Z7272 u40 40) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4580 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1294 26),Z5994,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6751 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3351,(R (R Z7669 u40 40) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4916,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1504,(R Z6186 u82 82),Z1504,Z1504⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7049 u82 82) u110 110),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3670,(R Z7812 u110 110),Z3670,Z3670⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5220 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1892,Z6445,Z1892,Z1892⟩,⟨(R u106 Z2994 106),(R Z7172 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3880⟩,⟨⟨(R u79 Z788 79),(R Z5653 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6588 u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3195,(R Z7332 u94 94),Z3195,Z3195⟩,(R (R Z4204 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4694,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1349,Z6027,Z1349,Z1349⟩,⟨(R u113 Z2532 113),Z6815,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7696 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),Z5000,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u22 22),(R Z7100 u40 40),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3735⟩,⟨⟨(R u79 Z658 79),(R (R Z5259 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u70 Z1954 70),Z6472,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u127 Z3051 127),(R Z7228 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4006⟩,⟨⟨Z917,Z5746,Z917,Z917⟩,⟨(R u108 Z2275 108),Z6628,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3238 63),(R (R Z7461 u40 40) u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4238 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4448,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),Z5808,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R Z6690 u110 110),Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z7611,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4773 u20 20) u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1401,Z6135,Z1401,Z1401⟩,⟨(R u113 Z2570 113),(R Z6844 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3589,(R (R Z7732 u94 94) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5068 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1734 u42 42),Z6255,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7126 u94 94) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3794⟩,⟨⟨(R u15 Z741 15),(R (R Z5282 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2064,Z6535,Z2064,Z2064⟩,⟨(R u108 Z3111 108),(R Z7256 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1242 26),(R Z5963 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7648 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4863 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z6163 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z6871,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7773,Z3642,Z3642⟩⟩,⟨⟨Z593,Z5161,Z593,Z593⟩,⟨(R Z1812 u100 100),(R (R Z6336 u85 85) u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2943 113),(R Z7150 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨(R u15 Z759 15),(R (R Z5305 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2107 u42 42),(R Z6562 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z7277 u40 40) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4606,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1298 26),(R Z6002 u40 40),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2509 49),(R Z6755 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z7682 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u88 (R u70 Z395 70) 88),(R (R Z4922 u20 20) u84 84),(R u88 (R u70 Z395 70) 88),(R u88 (R u70 Z395 70) 88)⟩,⟨(R u26 Z1512 26),(R Z6194 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2700,Z7056,Z2700,Z2700⟩,⟨Z3686,(R (R (R Z7828 u40 40) u110 110) u118 118),Z3686,Z3686⟩⟩,⟨⟨Z618,(R (R Z5238 u20 20) u84 84),Z618,Z618⟩,⟨Z1899,(R Z6450 u94 94),Z1899,Z1899⟩,⟨(R u106 Z3005 106),(R (R Z7194 u82 82) u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3886⟩,⟨⟨(R u79 Z792 79),(R Z5668 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6596 u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3200,(R (R Z7351 u94 94) u118 118),Z3200,Z3200⟩,(R (R (R Z4213 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z194,Z4712,Z194,Z194⟩,⟨Z1366,(R Z6104 u82 82),Z1366,Z1366⟩,⟨(R u113 Z2536 113),Z6820,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R (R Z7705 u40 40) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z452 65),Z5024,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1629,(R (R Z6219 u82 82) u110 110),Z1629,Z1629⟩,⟨(R u63 Z2814 63),Z7108,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨Z671,(R (R Z5264 u20 20) u84 84),Z671,Z671⟩,⟨Z1977,(R Z6495 u94 94),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z7235 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4028⟩,⟨⟨Z960,(R Z5758 u100 100),Z960,Z960⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6640 u40 40) u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3249 127),Z7568,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4244 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5815,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2356,(R (R Z6696 u110 110) u118 118),Z2356,Z2356⟩,⟨(R u63 Z3270 63),Z7631,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u86 (R u70 Z293 70) 86),(R (R Z4778 u20 20) u84 84),(R u86 (R u70 Z293 70) 86),(R u86 (R u70 Z293 70) 86)⟩,⟨(R u26 Z1410 26),Z6140,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2596 49),(R Z6849 u40 40),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3615,Z7740,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5072 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1755 106),Z6271,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u88 Z2903 88),(R Z7130 u40 40),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3813⟩,⟨⟨(R u79 Z745 79),(R (R Z5287 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2071,Z6540,Z2071,Z2071⟩,⟨(R u108 Z3116 108),(R Z7262 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4100⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1285 u90 90),Z5978,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6738,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7653 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z349,Z4871,Z349,Z349⟩,⟨Z1470,Z6168,Z1470,Z1470⟩,⟨Z2664,(R Z6881 u118 118),Z2664,Z2664⟩,⟨Z3649,(R Z7781 u40 40),Z3649,Z3649⟩⟩,⟨⟨(R u108 Z601 108),Z5189,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1817,Z6404,Z1817,Z1817⟩,⟨(R u113 Z2955 113),(R (R Z7156 u40 40) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩,⟨⟨(R u15 Z763 15),(R (R Z5309 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2115 106),Z6567,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3164 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4174⟩⟩,⟨⟨⟨Z141,Z4638,Z141,Z141⟩,⟨(R u26 Z1302 26),(R Z6014 u110 110),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2524 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7686,Z3397,Z3397⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1553,(R Z6199 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2738 113),(R Z7070 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,(R (R Z7832 u40 40) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5246 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1922,Z6459,Z1922,Z1922⟩,⟨(R u63 Z3024 63),(R Z7215 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3976⟩,⟨⟨Z811,(R Z5715 u100 100),Z811,Z811⟩,⟨(R u108 Z2217 108),(R Z6604 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7412 u85 85) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R (R Z4218 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4726,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1375,(R Z6112 u85 85),Z1375,Z1375⟩,⟨Z2541,(R Z6827 u118 118),Z2541,Z2541⟩,⟨Z3495,(R Z7711 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z473 26),Z5047,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u88 Z1650 88),(R Z6224 u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2834 127),Z7112,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5268 u20 20) u84 84) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z2004,(R (R Z6508 u40 40) u94 94),Z2004,Z2004⟩,⟨Z3086,(R (R Z7240 u82 82) u94 94),Z3086,Z3086⟩,Z4036⟩,⟨⟨(R Z964 u84 84),(R Z5764 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2300,(R (R Z6646 u40 40) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7577,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4252 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23948 ok23948)
