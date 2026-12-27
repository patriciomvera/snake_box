import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s35546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 8707773037675025088580) (lf 57349)) (node (lf 1053937981793255562) (lf 1008908577555300376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 1826879) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1062926485121449996) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 16443154581) (lf 8265060175009817395246) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 134153237332004) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130805) (lf 93468420816916) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 1080962877555081268) (lf 10403094675) (lf 10403094675)) (node (lf 175930450911294) (lf 8265006138411358617658) (lf 175930450911294) (lf 175930450911294)) (node (lf 876647) (lf 14966997074) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 1062958370958917668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 918813493921251344) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 8855419050058031251528) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 93465468026888) (lf 15906726059) (lf 15906726059)) (node (lf 3375385) (lf 891806191687614506) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3359055) (lf 129755660517446) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1080973869248479256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 120959097602056) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 8707664920497642422284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 1581239) (lf 7527136372163099492404) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836929063844724740) (lf 1080966176089964602) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 16376389748) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 120953259130916) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 7084387473004291375120) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 8265123241897275113548) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389501029) (lf 945863679390810120) (lf 8389501029) (lf 8389501029)) (node (lf 3195173) (lf 972880885551136818) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 129756868477016) (lf 13221666949)) (node (lf 1466419) (lf 16107044888) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 105012756545548) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 891789699013197836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 138001394393259) (lf 113261777895476) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218701) (lf 1540191) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020102025499227619420) (lf 129749620146212) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642887) (lf 13423108168) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 8855365002464456196160) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 909804095508938760) (lf 15906676933) (lf 15906676933)) (node (lf 17249018081) (lf 1540134) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 8043708236831480463376) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 9150593980134220103758) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 1098997064119549960) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 1062947375842918450) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061900174174208146) (lf 98967723868206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426767385) (lf 1098983322371915796) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712130743) (lf 9002983962463372509196) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1135012671898730676) (lf 105565330604086) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976450695256) (lf 1099000917779185732) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139104664395965) (lf 107764756545572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107389979) (lf 16107044899) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 112163608428616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 12616761352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178761) (lf 16375513126) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012479320070) (lf 1008901980485435416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 138554572243056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 765688905285795852) (lf 16040714415) (lf 16040714415)) (node (lf 3391803) (lf 1540200) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 13154189380) (lf 155655)) (node (lf 7315218469) (lf 12885426200) (lf 7315218469) (lf 7315218469)) (node (lf 12470512453668972421186) (lf 12818087944) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332435) (lf 7231889365801174908940) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 117659421818926) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 14966816806) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114393) (lf 7969795161945964691476) (lf 16712114393) (lf 16712114393))) (node (node (lf 14161207443) (lf 963870386754863158) (lf 14161207443) (lf 14161207443)) (node (lf 1581245) (lf 8043681238323460374586) (lf 1581245) (lf 1581245)) (node (lf 942187) (lf 14764728412) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 1062960569982205988) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1008885487810838544) (lf 221199) (lf 221199)) (node (lf 14497161412) (lf 9150666034429723279432) (lf 14497161412) (lf 14497161412)) (node (lf 16846250155) (lf 972875381952888840) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 118758665027626) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539279) (lf 1062958370959196230) (lf 872488965)) (node (lf 16040452239) (lf 13690830872) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 122604942049292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867061) (lf 990895281510514700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79174300680324) (lf 3539321) (lf 79174300680324) (lf 79174300680324)) (node (lf 2040001) (lf 8855301945472603127860) (lf 2040001) (lf 2040001)) (node (lf 68725987057755) (lf 1004423674591936554) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 8707836061681529323540) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966046916740) (lf 918839888039215168) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 134148204068900) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 105562780467216) (lf 1826959) (lf 1826959)) (node (lf 8043708269824413548682) (lf 9150593979034708475980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057873101) (lf 13288128520) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326245) (lf 1098981675117740082) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 134155183489116) (lf 1543577607)) (node (lf 63225878437907) (lf 1117010363385823256) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061472918) (lf 105013292859412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863540) (lf 8707773006888699510796) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956875) (lf 810727101253836816) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 123157382692916) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944780) (lf 12819333224) (lf 138553297944780) (lf 138553297944780)) (node (lf 139105067245789) (lf 891806189405683748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143619751945) (lf 1008916274136809539) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 76972793364488) (lf 7449944167) (lf 7449944167)) (node (lf 9482761497348356702400) (lf 134153036005414) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1335331) (lf 123154966773776) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601103884) (lf 123159664394326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 134148204068872) (lf 7449960527) (lf 7449960527)) (node (lf 3195187) (lf 972885284268736580) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143287027277830) (lf 3195235) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64324987412517) (lf 7527091332868290822190) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 12819333156) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 9003074034455920082956) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 123151745310744) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138551351550132) (lf 7896107283534492270646) (lf 138551351550132) (lf 138551351550132)) (node (lf 12987084341976450662432) (lf 1099000917913403462) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345000124) (lf 120958896275492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 16912769148) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 118753161674760) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326217) (lf 1062970465587003430) (lf 3326217) (lf 3326217))) (node (node (lf 1400875) (lf 918833285130780696) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 8855446081551400173658) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084186217) (lf 891789696731217932) (lf 70926084186217) (lf 70926084186217)) (node (lf 3350935) (lf 118759873118296) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 8707809066472044118084) (lf 1106053)) (node (lf 1351139264657915916) (lf 1080969471201902616) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 133605361377491) (lf 122607492284424) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 765688909446594572) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 136351119769646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139091) (lf 1564710) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 972880883537870868) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 864793393975787578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 117660227125306) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 852063) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 852004) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 6862999522521609830416) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 8265069198701746569292) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 107764756545544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522845) (lf 134151828045866) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 129755928952906) (lf 1409392645)) (node (lf 1433745) (lf 1117004865827602456) (lf 1433745) (lf 1433745)) (node (lf 135804250415315) (lf 105015978065932) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724918087124272316468) (lf 107761535320076) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112159649513604) (lf 3391869) (lf 112159649513604) (lf 112159649513604)) (node (lf 67623924949035) (lf 8043681235024925491252) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057741) (lf 882810542271004722) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 1098959680724336660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 981890282822516800) (lf 1677910035) (lf 1677910035)) (node (lf 125907571875973) (lf 112163071557696) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 134153237332072) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 11408850982) (lf 8657969249) (lf 8657969249))) (node (node (lf 270353) (lf 7600959357463881646096) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 117661569302606) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 14496235528) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326247) (lf 118759201898546) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 990910672257384536) (lf 4764852231)) (node (lf 102816485367955) (lf 1135030259721961496) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526963769431) (lf 122608164175892) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 9396092940) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 8265105214304626065460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 13154902084) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 93465468026916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330573015638421454856) (lf 13691543628) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 127007486189767) (lf 9150548936441364922432) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927719) (lf 801722100888010760) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 13288128550) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 9150548910053085855760) (lf 417827) (lf 417827)) (node (lf 130306960629963) (lf 123159932829786) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 6272559594774731063308) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 13289095238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 12685058227) (lf 7527136368864564609070) (lf 12685058227) (lf 12685058227)) (node (lf 1117015867454570696) (lf 122609103093796) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440393833) (lf 9932406804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 119858981978166) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 945866985240674378) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1056891) (lf 13153894436) (lf 1056891) (lf 1056891))) (node (node (lf 6241345557) (lf 1135026963804553306) (lf 6241345557) (lf 6241345557)) (node (lf 57730333745223) (lf 119860189937736) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 12616777736) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 12617859114) (lf 3457297) (lf 3457297))) (node (node (lf 58827831894059) (lf 1080962874132037656) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 9298276025712291807322) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 1062926485121433612) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 1098999267974873180) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1098986069003403332) (lf 1138823)) (node (lf 25841409253391) (lf 13422362648) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1564680) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957189) (lf 3277173) (lf 1140957189) (lf 1140957189)) (node (lf 1107989974220161174) (lf 100067638165556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855819) (lf 122610311200806) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 1098981673104474132) (lf 8255332411) (lf 8255332411))) (node (node (lf 3556941843) (lf 12483584058) (lf 3556941843) (lf 3556941843)) (node (lf 1614019) (lf 8855419042361449857082) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 15838576735) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 990910671452045348) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 98965710602256) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 131955086458956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194661) (lf 129754989428744) (lf 7584194661) (lf 7584194661)) (node (lf 3473695) (lf 9003001993354556440618) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 14093713490) (lf 4630683653)) (node (lf 1581201) (lf 1117005965339246616) (lf 1581201) (lf 1581201)) (node (lf 135804250415255) (lf 9395757068) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641320629) (lf 8707745985290935238668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973575) (lf 3359103) (lf 1140973575) (lf 1140973575)) (node (lf 103916399648939) (lf 112162266251316) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861196) (lf 1062954527366152242) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889558125) (lf 108856349081636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 801717702841434120) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 11945787430) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 9150485859658302554128) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 136353267253326) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416012) (lf 16375513096) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3440941) (lf 134152364916786) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1062970465587101788) (lf 13355901063)) (node (lf 133603213598867) (lf 7084360467899201519662) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 9932890132) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 8707809035685718540300) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 918823943845543952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 139101174472891) (lf 9298167918430513791028) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 1004421477313478724) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 11945787428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 483355) (lf 1135020366734786638) (lf 483355) (lf 483355)) (node (lf 127007083520135) (lf 9150593972437638709312) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 1062930883167813640) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 14496235558) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927598900822020) (lf 810743593928343576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 131956428636256) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 7969660049559096819724) (lf 16040943823) (lf 16040943823)) (node (lf 3424567) (lf 13557530698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 134702859460787) (lf 7527172397661583638574) (lf 134702859460787) (lf 134702859460787)) (node (lf 1117015867454570696) (lf 115455096930340) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 801722100888158228) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570207763) (lf 12080021539) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909216) (lf 1062960575552520266) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007735) (lf 1098986069003108388) (lf 1007735) (lf 1007735))) (node (node (lf 1279072873855795212) (lf 1135039058432458864) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 103365501861896) (lf 7181262891) (lf 7181262891)) (node (lf 3195157) (lf 1062952877561839658) (lf 3195157) (lf 3195157))) (node (node (lf 129204361715851) (lf 12214255640) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 9298276037806919712880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952557) (lf 103363488563212) (lf 17248952557) (lf 17248952557)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 115461874925636) (lf 90117)) (node (lf 1053944578863022218) (lf 900825483422728216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 1564767) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1098955282677284876) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 113261375242286) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626206978123) (lf 134155384815652) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130777) (lf 765693307493105684) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 1135006073083625524) (lf 12013707411) (lf 12013707411)) (node (lf 1441222253865320480) (lf 8855301948771138011194) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 942183) (lf 14497079384) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 13556596772) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 927820693310210064) (lf 270351) (lf 270351)) (node (lf 118760746303684) (lf 9150566955237920948296) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 1062942977795899400) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 8707755008982864412714) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3408207) (lf 134153707094086) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1117002666804314136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 129755190755336) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 882808890453426188) (lf 2007157) (lf 2007157))) (node (node (lf 630797) (lf 3424633) (lf 630797) (lf 630797)) (node (lf 2039991) (lf 105565196386356) (lf 2039991) (lf 2039991)) (node (lf 9224371956382669815962) (lf 12819185706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 9932963860) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966046916740) (lf 1116994973108994106) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940561512800755778) (lf 7600959383852160712768) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990851) (lf 1004421478253002834) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 1062970465587003428) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 102264245534736) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 9150566957436944203852) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389501005) (lf 972885277557686280) (lf 8389501005) (lf 8389501005)) (node (lf 3227941) (lf 990895284060651570) (lf 3227941) (lf 3227941)))) (node (node (node (lf 107762072780933) (lf 3211609) (lf 134154915053656) (lf 107762072780933)) (node (lf 32439284441139) (lf 16643981336) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571270) (lf 1062954524816015372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 8707754992490189996044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154239495) (lf 3539327) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393243) (lf 9298086853637220974644) (lf 138001394393243) (lf 138001394393243)) (node (lf 123160135155916) (lf 1827004) (lf 123160135155916) (lf 123160135155916)) (node (lf 14020102025499227553884) (lf 134148203528228) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 9150512907644345892928) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 9395339272) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 118759872987174) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 9150512881256066826256) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 9150666037728258162766) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 120953259130888) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 1098976173398753330) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 7896017207143898185774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498056) (lf 1099000914557960212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880279) (lf 8707854071681992327180) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 1080953530431176720) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1135012671898730676) (lf 8265006136212335362102) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12986944728738600517664) (lf 13289119814) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104127525053) (lf 108864268189732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627475) (lf 16107462768) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 107756703219720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 990910671452045350) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912193109418018) (lf 1080959575597105176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1062962225558880396) (lf 138555109113976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 801717702841630732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440955) (lf 15839232108) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 129755526299716) (lf 548871)) (node (lf 7315218445) (lf 963875879145439256) (lf 7315218445) (lf 7315218445)) (node (lf 12470404365078690807826) (lf 14965587976) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332403) (lf 7305676342096147333132) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 3441009) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 119858445107246) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 122608700391462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018073) (lf 801722104512135188) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013756563) (lf 981884785264377910) (lf 12013756563) (lf 12013756563)) (node (lf 17248559293) (lf 8265042167208377647162) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 14967079004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 14093533220) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1116971880478343184) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 9298239987019668127816) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 97863514603528) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 120957688315946) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 118760812511306) (lf 1409359877)) (node (lf 131403384971407) (lf 981896874993221656) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 860280996711710732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681444) (lf 103363489103884) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136352328237236) (lf 7527172400960118521908) (lf 136352328237236) (lf 136352328237236)) (node (lf 6510321755) (lf 105014769811498) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 9002983966861419020308) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 918841539252813888) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940561512599404548) (lf 8855337980866691924032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 1099000919121363032) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 1099008059235991588) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 9298167931624653324364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 972886377069330440) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162407) (lf 107764085456946) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 15838576744) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 1008926169741606936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 122605478903828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117027414004498612) (lf 115458116829196) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956871) (lf 810737552788455440) (lf 9731956871) (lf 9731956871)) (node (lf 138001260044443) (lf 131953475846196) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553499295948) (lf 129755191410796) (lf 138553499295948) (lf 138553499295948)) (node (lf 139105067245757) (lf 11408850980) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48929945329673) (lf 1080973872671359048) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821732469624815622) (lf 131954281152576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1062926485121237000) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 13153894438) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 131951059927056) (lf 303139) (lf 303139)) (node (lf 121509793849541) (lf 131955757547606) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960495) (lf 1099008059235991560) (lf 7449960495) (lf 7449960495)) (node (lf 3277107) (lf 107764756840516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987412501) (lf 100067235512366) (lf 64324987412501) (lf 64324987412501)) (node (lf 136904298930391) (lf 14966816804) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 81366410887188) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 138549404860440) (lf 9731956877) (lf 9731956877)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 13557555274) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513899808129212) (lf 12617318436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698373275) (lf 1008923970718318659) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 113263120072776) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 6979616776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375377) (lf 129749620686886) (lf 3375377) (lf 3375377))) (node (node (lf 3959808043) (lf 12080021528) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 9395535884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375425) (lf 1062968271932588120) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 972885278631592004) (lf 1138821)) (node (lf 164933992267788) (lf 1116998268757737496) (lf 164933992267788) (lf 164933992267788)) (node (lf 120410953375891) (lf 14966816776) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 8707628891700623392780) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 3539313) (lf 1140957195) (lf 1140957195)) (node (lf 12282388631) (lf 138550143057966) (lf 12282388631) (lf 12282388631)) (node (lf 121510733439131) (lf 1826854) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 990895282047385620) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 900822190994817082) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 119859250413626) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1826920) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 15838576676) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 7379508356586416799760) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 117661435084876) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 1540104) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359007) (lf 8117540263416377835562) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 8707854105766852788298) (lf 2483134469)) (node (lf 1974447) (lf 1135019264605519896) (lf 1974447) (lf 1974447)) (node (lf 119311441748119) (lf 122608164110348) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798452) (lf 7748515293456293724172) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112159850864772) (lf 3416479) (lf 112159850864772) (lf 112159850864772)) (node (lf 11585104751532957909034) (lf 8265042163909842763828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321741) (lf 1004411580500721714) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 93461307244580) (lf 2072701) (lf 2072701))) (node (node (lf 1677910023) (lf 1008911880586788928) (lf 1677910023) (lf 1677910023)) (node (lf 125907840311429) (lf 8043699256020504772672) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 666609712007053320) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 972870983906312230) (lf 8657969217) (lf 8657969217))) (node (node (lf 532513) (lf 109960827043856) (lf 532513) (lf 532513)) (node (lf 51132458688581) (lf 119860592590926) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 14764703752) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326251) (lf 120958225186866) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617434119) (lf 3277149) (lf 8707854113463434182744) (lf 2617434119)) (node (lf 133603213615283) (lf 1117024657037197336) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 882810540257738772) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 129751768203276) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150619963546) (lf 8855401024664405458996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 13154115652) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 1062942977795899428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573015638421438472) (lf 1008919577168183374) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 113812943986823) (lf 8265123235300205346880) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986798663) (lf 882786895388639240) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 1062958370958917670) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 9150593946049359642640) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 131956025983066) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 846758103201513484) (lf 16175194343) (lf 16175194343)) (node (lf 3506485) (lf 972886383780364358) (lf 3506485) (lf 3506485)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 12148170901) (lf 105564793733166) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687688) (lf 1564708) (lf 123159866687688) (lf 123159866687688)) (node (lf 70926621122665) (lf 972858889278357524) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 1013431976714764448) (lf 1004418179181199434) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056887) (lf 972885277557686308) (lf 1056887) (lf 1056887))) (node (node (lf 6241296397) (lf 1080987066810892384) (lf 6241296397) (lf 6241296397)) (node (lf 48933166964745) (lf 123158724870216) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 107756703236104) (lf 7449976939) (lf 7449976939)) (node (lf 3490065) (lf 972880885014265898) (lf 3490065) (lf 3490065))) (node (node (lf 90068884532267569981440010) (lf 1135006070465789976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339913230) (lf 9150666047623862812768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 1098955282677268492) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506497) (lf 129754989428840) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 118760544075846) (lf 1204359)) (node (lf 61026049810471) (lf 963880277192015896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 778248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 97865930522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 139277) (lf 3309941) (lf 139277) (lf 139277)) (node (lf 12953510069) (lf 7379535397975390371892) (lf 12953510069) (lf 12953510069)) (node (lf 9224371956933029675210) (lf 129757338239014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 107762072190996) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677893637) (lf 963872585778118714) (lf 1677893637) (lf 1677893637)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 15839518828) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 118754235842596) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 7896017190651223769104) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 136353133035596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 891820483057057800) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 1062942977796407338) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 129756465823826) (lf 4630814725)) (node (lf 1974465) (lf 14362001432) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 12818939916) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 9002893890470824935436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648923) (lf 8265060178308352278580) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977997) (lf 1099000916571226162) (lf 123709890977997) (lf 123709890977997)) (node (lf 70926889558109) (lf 311332) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 12282159251) (lf 12282159251)) (node (lf 1026930679425286276) (lf 9298077853035035983936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 103363488350216) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 1062947375842476070) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 9298059812248247402512) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 138552290541646) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135037413930598604) (lf 990910671452045320) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3457325) (lf 972875383026942002) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3408225) (lf 1098999263142936668) (lf 108861718642823)) (node (lf 6863008549520194945170) (lf 7379508373079091216430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 14966489108) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130803) (lf 8117540246923703418892) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 927831143100301328) (lf 1187857) (lf 1187857)) (node (lf 139100906021045) (lf 102266795671606) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 107764958167108) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 972875381952888868) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 745499) (lf 14630469667) (lf 745499) (lf 745499)) (node (lf 127008023109831) (lf 9150666030031676768320) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1098959680723648520) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 14764703782) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199943) (lf 864786790262095896) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886822541) (lf 136354475212896) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 666609717644263436) (lf 16040943791) (lf 16040943791)) (node (lf 3473719) (lf 14094401618) (lf 3473719) (lf 3473719)))) (node (node (node (lf 5033385995) (lf 3342697) (lf 5033385995) (lf 5033385995)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354476007624) (lf 122610311200804) (lf 136354476007624) (lf 136354476007624)) (node (lf 13872528070710259417176) (lf 9932423188) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5570256915) (lf 963869287243235380) (lf 5570256915) (lf 5570256915)) (node (lf 1564847) (lf 8855446061760190873654) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 1099000918181838922) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 13288128548) (lf 1007727) (lf 1007727))) (node (node (lf 1279072873453092876) (lf 1135043456478969976) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 882798990016725000) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 107763548586026) (lf 3277077) (lf 3277077))) (node (node (lf 129205167022219) (lf 864793387331960856) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 14965792806) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 882782497342275596) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195205) (lf 8707755023276515573828) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 118760409858116) (lf 286725)) (node (lf 8633913991695749628042) (lf 918839882200645656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 115461539487826) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 6567806579146423091212) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574676) (lf 8043708253324154880046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398212635) (lf 122606955348006) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 846774596413046804) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253865320480) (lf 9150449853951027707962) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843843) (lf 14496292952) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 972888576092618788) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 9663873040) (lf 778273) (lf 778273)) (node (lf 13490503876) (lf 9150593976835685220424) (lf 13490503876) (lf 13490503876)) (node (lf 16040943787) (lf 882803388063301640) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 972886378143219782) (lf 7158066364012550996100)) (node (lf 11745452175) (lf 1135017065582231576) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254343) (lf 134153237331976) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867123) (lf 12617613324) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 1581237) (lf 7896071253637961613364) (lf 1581237) (lf 1581237)) (node (lf 1810525) (lf 11409285162) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 10000416900) (lf 1135009371618508858) (lf 10000416900) (lf 10000416900)) (node (lf 11953832472922519257092) (lf 109964048269376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990819) (lf 990907379560972370) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 7379562399781945344016) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 9298140910026889052236) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623630630988) (lf 107759119400968) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260709) (lf 103366039240754) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3277145) (lf 14764802140) (lf 1105927)) (node (lf 32439284424723) (lf 16912449560) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191327264458147414166) (lf 1062972117002059788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863588) (lf 111060070252556) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 89619861889040) (lf 5301723143) (lf 5301723143)) (node (lf 102816351084699) (lf 117659824472116) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499295962) (lf 122610043551832) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025498824900700) (lf 103365501861924) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 963870385950048390) (lf 981894680869027912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 117660629778496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134156258156740) (lf 972854491231649800) (lf 134156258156740) (lf 134156258156740)) (node (lf 17248952513) (lf 120958896275494) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 117657408552976) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 9298276019115222040654) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 1062970465587003400) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 891820490975920196) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 14965588004) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577880247) (lf 1062926485121990668) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 1134996725959720976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138551351550138) (lf 9150449851752004452406) (lf 138551351550138) (lf 138551351550138)) (node (lf 106390194929471084095537184) (lf 13288333382) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 1540132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 16107044931) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 108856349065224) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260681) (lf 1062968266563715110) (lf 3260681) (lf 3260681))) (node (node (lf 10847144907794593103878) (lf 864790088797028376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 9150566962934502342742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 103363488546828) (lf 1974385) (lf 1974385)) (node (lf 3473723) (lf 16376103028) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 134153572876356) (lf 155659)) (node (lf 7315169293) (lf 981890277923356696) (lf 7315169293) (lf 7315169293)) (node (lf 12470512451469747699730) (lf 105014769303560) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 93467883945996) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 123156980039726) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 122608834625574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 882808890990297108) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 14161240211) (lf 14161240211)) (node (lf 1581217) (lf 112162668904506) (lf 1581217) (lf 1581217)) (node (lf 1892581) (lf 852031) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 14496235556) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 6641611572038928285712) (lf 778255) (lf 778255)) (node (lf 50033081294923) (lf 9298276015816687157320) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1062947375842476040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 11409358890) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 120959835799626) (lf 2483101701)) (node (lf 1071961176664260750) (lf 1008918473160097816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 765688908842614796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389300) (lf 1098981672567603212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 7600959377255090946100) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1062954526829281322) (lf 6241869901) (lf 6241869901)) (node (lf 16846250171) (lf 990873288862040084) (lf 16846250171) (lf 16846250171))) (node (node (lf 12080816260) (lf 927847087293972544) (lf 12080816260) (lf 12080816260)) (node (lf 125907840344261) (lf 9150485886046581620800) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1062970471157170268) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 103365501861926) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 9150449830861283524624) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 9150666036628746534988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091621) (lf 1062958370958917640) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211559) (lf 882803390479368242) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 16375513192) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 1080987063388209176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 122605478920212) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 118756651761676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 810727102260609040) (lf 13892722831) (lf 13892722831)) (node (lf 7010609527555859234970) (lf 136351522422836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 134155385405556) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 945849385739436068) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330320810210796666888) (lf 1135017068199903304) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217821735768159698950) (lf 136352327729216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1098955282677071880) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 972885277557686310) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 136349106503696) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 136353804124246) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 666609713080860684) (lf 7449731119) (lf 7449731119)) (node (lf 3309875) (lf 1062957276816310340) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 102266258800686) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043081) (lf 107764957872164) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150697582724241866934) (lf 103364025417748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 138546787147800) (lf 10805715085) (lf 10805715085)) (node (lf 532543) (lf 7896125297933001785398) (lf 532543) (lf 532543)) (node (lf 123709890961569) (lf 13556768842) (lf 123709890961569) (lf 123709890961569)) (node (lf 9335178535360133824700) (lf 129754989428772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981886983751221386) (lf 1008926174237950042) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729259987013) (lf 8265069196502723313736) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 129749620129800) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408145) (lf 1099008059235991590) (lf 3408145) (lf 3408145))) (node (node (lf 7181033515) (lf 963869282075574296) (lf 7181033515) (lf 7181033515)) (node (lf 43435743043599) (lf 9298167939321234718810) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 972854491231846412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 1098997068951617624) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 8707854102468317904964) (lf 1204357)) (node (lf 164933992218636) (lf 918844280247222296) (lf 164933992218636) (lf 164933992218636)) (node (lf 133605092909203) (lf 111063492804616) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 3178869) (lf 1140957195) (lf 1140957195)) (node (lf 16577388723) (lf 9150593962542034059310) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139083) (lf 122609640030246) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 103364025974804) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893651) (lf 918836589504331834) (lf 1677893651) (lf 1677893651)) (node (lf 614467) (lf 123157785346106) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 15838576703) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 16375513124) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 7527082309176361648144) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 118759872987144) (lf 7584194667) (lf 7584194667)) (node (lf 3408159) (lf 8707836073776157229098) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 1062960569982451786) (lf 4630618117)) (node (lf 12953444497) (lf 13825064984) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415303) (lf 882810539720867852) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250566708) (lf 8117450174931155845132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 8855337974269622157364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389402717) (lf 12819251250) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 97859890626596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691192343) (lf 1080969474624847936) (lf 3691192343) (lf 3691192343)) (node (lf 1026932878649893058) (lf 8265060184905422045248) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693637) (lf 76968229961736) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 1062942977795899430) (lf 8657838145) (lf 8657838145))) (node (node (lf 794657) (lf 8043681215233716191248) (lf 794657) (lf 794657)) (node (lf 59928551710789) (lf 123159127523406) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 851976) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375405) (lf 11946229810) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 1062968266563846232) (lf 4765048839)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 909832138022010900) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 134149814779916) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 864770297789153296) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 9298122882434240004148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 14966882372) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 1098971775351734308) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 1008919572671742019) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 9150566950839874437184) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 9932275720) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 13556596774) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 136354072559706) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319)) (node (lf 3359031) (lf 108864268468294) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 16443154611) (lf 8265006131814288850990) (lf 16443154611) (lf 16443154611)) (node (lf 136354476007638) (lf 778276) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 81370840072212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1812111379) (lf 837768497676632116) (lf 1812111379) (lf 1812111379)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 990902981514461258) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056879) (lf 107759119400996) (lf 1056879) (lf 1056879))) (node (node (lf 1279039888104259596) (lf 1117015863829921888) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 57729259986953) (lf 131954818023496) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 311304) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 990895283523780650) (lf 3522833) (lf 3522833))) (node (node (lf 102816082649227) (lf 864791188308672536) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 9298240000213807661152) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706664) (lf 765688905285812236) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522881) (lf 1099008064067895404) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 120959567364166) (lf 1335431)) (node (lf 61026049777679) (lf 981894675969933336) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089990970752647314) (lf 1826824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 7969795157547918180364) (lf 16846315699) (lf 16846315699))) (node (node (lf 5167521805) (lf 3342709) (lf 5167521805) (lf 5167521805)) (node (lf 1499317) (lf 102266661453876) (lf 1499317) (lf 1499317)) (node (lf 8191345281055680184474) (lf 134155384815654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 108861583835156) (lf 8255135803) (lf 8255135803))) (node (node (lf 3556974613) (lf 981886984287633466) (lf 3556974613) (lf 3556974613)) (node (lf 1663171) (lf 8855446063959214129210) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 16376127604) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 1062968266563715108) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 8264952072126085890064) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 138552156323916) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533805) (lf 909834881834975240) (lf 8389533805) (lf 8389533805)) (node (lf 3522847) (lf 882808893003563058) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 120960775323736) (lf 10000375941)) (node (lf 1974417) (lf 14630469656) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 9396019212) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 108861046964236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 3408255) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 8855355988668131672116) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218715) (lf 122608701374532) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 118753161691172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 927851485340483656) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878448541828) (lf 113262583201856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 882782497342062600) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 107764756545574) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 112159850332176) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 8265123242996786741326) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366860) (lf 118754235842568) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359023) (lf 8707836078174203740210) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 1099008059235991656) (lf 13745036271623)) (node (lf 8929061901273753084066) (lf 7527082325669036064814) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287234073) (lf 990896931314827284) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130791) (lf 972854492306014220) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 10939924496) (lf 9346855575561) (lf 9346855575561)) (node (lf 139101174472885) (lf 8264979114614571089974) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 1062972120760156228) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 97863514603556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 118211393151111) (lf 9298239982621621616704) (lf 118211393151111) (lf 118211393151111)) (node (lf 135255904018630) (lf 93461307228168) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326211) (lf 852006) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 918829986595848216) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629901) (lf 138553498501216) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 8707529812508821061644) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 14497054808) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 12685058197) (lf 9298059828740921819182) (lf 12685058197) (lf 12685058197)) (node (lf 1794139) (lf 12818645028) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199448) (lf 1062930883167961108) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5570453523) (lf 981883685752750132) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 7379562422871689527354) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 14094426194) (lf 876645) (lf 876645)) (node (lf 974959) (lf 972886377069330468) (lf 974959) (lf 974959))) (node (node (lf 1279072873855746060) (lf 810727101253746704) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 57730333745161) (lf 9150548940839411433544) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846266603) (lf 11408850952) (lf 16846266603) (lf 16846266603)) (node (lf 3293461) (lf 8707746001783609655338) (lf 3293461) (lf 3293461))) (node (node (lf 837765199679471754) (lf 918836583665713176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 105014769737770) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 9395552268) (lf 1990771) (lf 1990771)) (node (lf 3227973) (lf 111063828348996) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 120959433146436) (lf 548869)) (node (lf 2885984269) (lf 927847081589604376) (lf 2885984269) (lf 2885984269)) (node (lf 63228026183699) (lf 122610042732607) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896947) (lf 846770197829599244) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8265069182209072152622) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 122607492284454) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018101) (lf 97866467393556) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 1441222253865320480) (lf 7527172404258653405242) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843811) (lf 14967046232) (lf 843811) (lf 843811)) (node (lf 2105583) (lf 111057654333476) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 963849490866044944) (lf 221207) (lf 221207)) (node (lf 14497161414) (lf 9298167929425630068808) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 11945787400) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 115460130095146) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8707836089169320017990) (lf 1089541)) (node (lf 16040452267) (lf 927853678659469336) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 860268902083624972) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 972880883000999948) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 2039989) (lf 8265006135112823734324) (lf 2039989) (lf 2039989)) (node (lf 53332555817037) (lf 14966669354) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739))) (node (node (lf 12080816274) (lf 900825489529700416) (lf 12080816274) (lf 12080816274)) (node (lf 97926681079912863791333380) (lf 8043681241621995257920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1062964973599031378) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 129749620686884) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 7527136352371890192400) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 8855446073854818779212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091627) (lf 1062957271447273480) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309861) (lf 1062952878098710578) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3293529) (lf 129757136912476) (lf 1006706695)) (node (lf 63225878470707) (lf 1008923970718318616) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 1098983321835044876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618513076) (lf 8117477196528920117260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 89619861536784) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109995) (lf 119858847760436) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520908) (lf 122610311987292) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067245805) (lf 882798990016725028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 1008916278633300040) (lf 13745439023113) (lf 13745439023113)) (node (lf 98530627489893313900199942) (lf 119859653066816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 990868890009567240) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 129754989428774) (lf 17248821441) (lf 17248821441))) (node (node (lf 123158188531856) (lf 119856431841296) (lf 123158188531856) (lf 123158188531856)) (node (lf 12249124504285601153036) (lf 119861129461846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 129749620686856) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 13154877508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140480991253) (lf 9297969756748374245422) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498008) (lf 122607492284452) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 1098955282677825548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 105564055535640) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138551150198964) (lf 109963377180726) (lf 138551150198964) (lf 138551150198964)) (node (lf 12987084341976450695200) (lf 14966898758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131196) (lf 118759872987172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 16643981379) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 294920) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 1098997064119549990) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192639614982) (lf 900818886352863256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 9150593984532266614870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 882782497342259212) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506491) (lf 990910677894529112) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 945863680867319876) (lf 77978150488493595035746308)) (node (lf 164933992267812) (lf 1008911876090232856) (lf 164933992267812) (lf 164933992267812)) (node (lf 12470512453668770955282) (lf 122606955347976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 7969759128750899150860) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 131953073193006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 122609103093798) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 12617678868) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 14161436819) (lf 14161436819)) (node (lf 2105537) (lf 8265060181606887161914) (lf 2105537) (lf 2105537)) (node (lf 1925349) (lf 1564776) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 14764703780) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 95667175669776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 113263388508236) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1098976173398310920) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 129753781469226) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 13556842570) (lf 4630585349)) (node (lf 1581231) (lf 1080976068271767576) (lf 1581231) (lf 1581231)) (node (lf 119311441748167) (lf 860285394758287372) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681396) (lf 7453367388276404027404) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 112159850864778) (lf 3375485) (lf 112159850864778) (lf 112159850864778)) (node (lf 32439015923739) (lf 109963242962996) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 122608164421682) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 1062930883168501780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 9298059838636526469184) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1062972122370768988) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 882798990016725030) (lf 8658034753) (lf 8658034753))) (node (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 8634058124478159274122) (lf 9298276018015710412876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823949) (lf 13556596744) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309863) (lf 8707746006181656166450) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 134156257230956) (lf 2617368583)) (node (lf 102816619602099) (lf 1117015860944044056) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287348809) (lf 1004400583371014164) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135043461982748852) (lf 120955675049996) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 138550545711156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1004413780731969604) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 972870983906312228) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330573015638421454868) (lf 927853684363739212) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 118211393167559) (lf 138551351017536) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 81366276538376) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 1062957271447273510) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 666609713215078412) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3326259) (lf 1098986073835339844) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 1812045835) (lf 1812045835)) (node (lf 1387172460461703188) (lf 7379562416274619760686) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 122608700391460) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 882786895388770324) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170764) (lf 11677319203) (lf 87970662170764) (lf 87970662170764)) (node (lf 516155) (lf 8265060179407863906358) (lf 516155) (lf 516155)) (node (lf 141302345441441) (lf 14966931530) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445872510601273245884) (lf 134153036005412) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1812111373) (lf 1080983768276009050) (lf 1812111373) (lf 1812111373)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860028488) (lf 134148203511816) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440913) (lf 882808892466692138) (lf 3440913) (lf 3440913))) (node (node (lf 32438747488267) (lf 1008905279020367896) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339946054) (lf 9298239996915272777818) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662171752) (lf 76972793561100) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440961) (lf 1062970470955843676) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1062957271447568452) (lf 1335429)) (node (lf 1433647) (lf 927851479636181016) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 516104) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 846774595876175884) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167489035) (lf 3195253) (lf 5167489035) (lf 5167489035)) (node (lf 16577388695) (lf 9298276001523035996206) (lf 16577388695) (lf 16577388695)) (node (lf 121510733373595) (lf 122610042732582) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1062952876085444628) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029715) (lf 927843788759089210) (lf 29138736029715) (lf 29138736029715)) (node (lf 680003) (lf 131953878499386) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 15839256684) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 115455700910116) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 7600869285471334072336) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 123158993305676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501035) (lf 12617318408) (lf 8389501035) (lf 8389501035)) (node (lf 3440927) (lf 990885383489945642) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 120960372670546) (lf 2483200005)) (node (lf 16174817455) (lf 1080977167783411736) (lf 16174817455) (lf 16174817455)) (node (lf 119311441649815) (lf 1004410478438940684) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 882782499758440460) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 11585104751532957843482) (lf 9298059832039456702516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369933) (lf 11946156082) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084829) (lf 12616777764) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838675991) (lf 1080969471201927232) (lf 5838675991) (lf 5838675991)) (node (lf 918844288368394372) (lf 8855355995265201438784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 765688905285599240) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 103366038798374) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 8265042144118633463824) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 131955220676686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152652) (lf 15838576648) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3391789) (lf 129754318340146) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9003074076237361938520) (lf 13355835527)) (node (lf 133603213631667) (lf 1135043453861691416) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106505241) (lf 12819005460) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896951) (lf 945832894541742092) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 900809545336029200) (lf 13892968591) (lf 13892968591)) (node (lf 106115557187765) (lf 8855446060660679245876) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 103366038798372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221195) (lf 1080977171206242382) (lf 221195) (lf 221195)) (node (lf 118210990497927) (lf 8855446067257749012544) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 81370839941128) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 14093533222) (lf 3285391) (lf 3285391))) (node (node (lf 6778429477) (lf 9298275985030361579536) (lf 6778429477) (lf 6778429477)) (node (lf 130306960629957) (lf 138553095848026) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 81373255860236) (lf 16175194287) (lf 16175194287)) (node (lf 3408183) (lf 1062958376327938118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033287691) (lf 3260777) (lf 5033287691) (lf 5033287691)) (node (lf 103915996995733) (lf 9150449847353957941294) (lf 103915996995733) (lf 103915996995733)) (node (lf 136354006221000) (lf 1826852) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259515480) (lf 1062930883167944724) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 1004423676739420234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 1062957271447273508) (lf 1056863) (lf 1056863))) (node (node (lf 1279072873855795220) (lf 1117015860944044099) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 57730333745221) (lf 136352864600136) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 129749620146184) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 103365502369834) (lf 3178773) (lf 3178773))) (node (node (lf 129205167055019) (lf 900819985864507416) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 9298276029010826690656) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 801717702841647116) (lf 16175194349) (lf 16175194349)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 13288407110) (lf 1204363)) (node (lf 11142328850567594852390) (lf 1008916274136809496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 122610042732552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 801717706465624076) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167521805) (lf 3252619) (lf 5167521805) (lf 5167521805)) (node (lf 16711606453) (lf 7379562419573154644020) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956933029675162) (lf 105015978311722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 118757188632596) (lf 16980599027) (lf 16980599027))) (node (node (lf 3556941829) (lf 1008908582051905594) (lf 3556941829) (lf 3556941829)) (node (lf 1728707) (lf 9150593969139103825978) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 16375513183) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 1098997064119549988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 100065222246416) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 8265105227498765598796) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194637) (lf 13153894408) (lf 7584194637) (lf 7584194637)) (node (lf 3178789) (lf 12617924658) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 14496366680) (lf 13221601413)) (node (lf 131954281660560) (lf 15033171992) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164759) (lf 14966423564) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 7969885229540465754124) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154239499) (lf 3441023) (lf 3154239499) (lf 3154239499)) (node (lf 103916399583387) (lf 9298077846437966217268) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 1564860) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227619436) (lf 6979633188) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159239) (lf 13422362659) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 8265069192104676802624) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 891789696731021320) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 111063291478054) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 113259361976336) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 8855419053356566134862) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 1062968266563715080) (lf 1957999) (lf 1957999)) (node (lf 3408175) (lf 9002983983354093436978) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 40133852209159) (lf 40133852209159)) (node (lf 8929043885775664726162) (lf 7600869301964008489006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 1062954525352886292) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 8707836057283482812428) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 981874338628845584) (lf 18143082815497) (lf 18143082815497)) (node (lf 105565801365684) (lf 7379562420672666271798) (lf 105565801365684) (lf 105565801365684)) (node (lf 1843297) (lf 1098986074036666436) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 1062947375842476068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959644171) (lf 15033720928) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489772093634) (lf 9298276011418640646208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 97859890610184) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 15838576678) (lf 3350935) (lf 3350935))) (node (node (lf 56628540137479) (lf 11677319192) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062970472097464516) (lf 136355548954736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 76968364376076) (lf 16040911023) (lf 16040911023)) (node (lf 3359035) (lf 14765490268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 16443220149) (lf 112161863598126) (lf 16443220149) (lf 16443220149)) (node (lf 51133398278219) (lf 129757338239012) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 846770198366470164) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 105565599039546) (lf 175926223028256) (lf 175926223028256)) (node (lf 942181) (lf 14093639762) (lf 942181) (lf 942181)) (node (lf 909407) (lf 108858631045156) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 864770297587499024) (lf 270363) (lf 270363)) (node (lf 12101532535098123534404) (lf 8265123239698251857992) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 972870983906312200) (lf 15906726091) (lf 15906726091)) (node (lf 3326229) (lf 108863060230186) (lf 3326229) (lf 3326229))) (node (node (lf 1053944579064422562) (lf 12482723864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 105015306608690) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 972854491231862796) (lf 8255348851) (lf 8255348851)) (node (lf 3260741) (lf 8117477227315245695044) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce618c83388937136424d433586320cd21d7c31d075d0ea618e83a8874f0c741d3506983aa41a21fdc4dd07f50fe626e83f887ff13741ff429985f20a6220bc31f082d0b5617b82d4859f0bdc16742cd85ee0b32101c1d3040541ae0e9906a84b7075412d425f83aa097a20fc31f083d106618f841886cb0c6c1b2444b89b6112a224c4db0891111e26d844684c70754131425d83aa0972130c1d504c108160e9820486cf0c6c1b3436386360d8a1afc31b06bd0d8618d836087570c741d543ad863a0eb220ec31f0839110e26d8442888b136c22244f589ae13d2837c5d520dd128e26c84a2893f136424f449d89b21272250c4d9094113ce26b84f289e3135c27844f789ae13da897c31f225d44760e9911ca14f136c85350c983aa43228b2c0412105458e1eb85baa2c321743c1c8a50f05457e0c481748f2b1e540c7515d80720ca28adc7dd107b218c41e47d9914a1f628acc6310652200444d515781ee44428aac225010e08028a9c77d1135423e2a0908ea2a3169c2d68526a29f05a4096514d83aa1a9434f826281a7034c067802486530c44194514b899e1cd4272441b863e106a8a4c1b302b205da8a3c1b510ca05dc3c8c7f70f2145160e0913aa2871a9416744e9899e13a28a0c5d30ba2149a451c8a5114544fe382870d0dc94446188803902424444194441b8c3e106a89ec4db0cce0d54224441b821e106a89dc4cf0e6a13948688304a2730c742c58526a26f00f4840433d807e0cf2168c2f705a11ece3f487b2a26b041420e513389b6135c23a513184c600940fa816705a544be26c84db082d092e0e8824aa25b0c7c082841aa2571a9416850cd8e724332894c31f0835449e033909f90f21d9e42b87668f7b427c3de51258176088a891c5550c0e0a2c890c50b03ce1d7c43842d385ee0b4a88fc2f70d4a0b4a88ec58b011a080a812c7230c521b02809c52f0ad53fe62bb85792001398e2ef85db0a4d0c96188832489f31d0c27c49af813626ba723ce4720260dd47fc4e4786f60dbc8124b7b88c22dea5c2c45908a6115c5c24e2f9c5e391c71a83b51cc5391e7178e47076638e288dc37b0a5e0ca2723c3b91c5f392472383bf1c5d446617b86110c2a0b5280ac3bb076e405288bc035222b14d4195480190ae20023bec8570ef9444e3708648a223200c3bfc7e90efd0ff626b80cd07f9443e3a384f6a21b171c17980bb0441222645888b31111442e2e3859d0be10c0e3948302a213133c39884e6a20f439439b871ea20b0c6c26e84db06cd43fe3a390fea207052c09046ef8c0603dc31986ef04991f1e45587c6a20316742cf8baaa1ff135c0e284f8a1fb033407750fb821e107a147c2f1051d43e63b187faa1ef114c514430785da0c1a87ac02f064d43ce18d805701ae0d9a878c085075143be2098bb2a1db1fac875c8bb0f7943a60cb81a701dd439e42d878991661e22872c6a10d3e149a059c5830bc502be05780130165438e04283aaa1b7438480590db1ff9438687083b7076a394a870d0310786391286fcdb7076a36ba86ec18901c9436e1de83b51c61419e26e80d720cd436604283aca1af435c80583c11ca5435e1df83c51c61435672790470786401a869c57f0b6d43463f9886190c62182183c1c1060d433e17b86ad219b174438f50cb89b20bdc357871ea193187c087825ea18f183c293865d0c95431629881d8a187155c02a834aa183019485fc7a10ec722b43b150bd8206418a85dc6b3099142e6352871ea16f053c41b88bb0f0142d606d8064a1671d343fc50b18d7a18ca857c2bf035542b63fe8881913e22023abc757113218ca408c81111561fe2855c53900720caa854c5230a220cf61ec833ca14f19ac0a18446a14b06d40c784e50f2622ec42c50a38f4a1dee442877aa14300fc19c5099826e194c0a890898cf6421e3c28863114d04b6351849e824f04b400a8126a103020c054481389ae13e23d6c31d0b1602341d547ab8246007c3a880ed01511d4608080ff0355000e0019081210e00b484b8319004e0cf401685411e251bbe3e388ab1129001e2b58005a1321eaa001c0bb017a036c8409089210e00b400380030dde0ec41e78f030aea0e5c40987510f5a001475d50678bc20ff2377c0270165100626e85e108010cde18c83368ddb1bb438186ee84f7075413d90668f6313741fe475f8ebe1ec2405c8571015427e45d8886a13b22ac408480586320cf23a6c74d1009001600280010a9e079284dc805213322ac439509787b63c4a841c3192105425600f812aa12721cc44a908a90631d5c41850918a9a0d22847c3d7067942362b588758ea221d2845c56b0a0618aa844c02d1e211f2e3ab87ca86770c6419d5087805e00b47785085915a1eb2841c5430679420601680291bd52066081812a8eb71d6c40c507f86120b7a83ec72b0ced41ee45587aaa0f3153c2b55077820a04aa83ac0e920e7217c3b8c88f0ee116f609e8141004916e62de850f0b7104fe09f813b004941c605d80e6a0df13641ce83fca0db1f7c45d88ae860b0bb4182506b810e0894102506984e6040c12f464f81360382324c64f0a221922833c1030c2a097a6d5c36d06f60ddc6d550659c2e37941348e2ca0bf00fc82f5063807a04aa830c03120c200a40168dcca0c300c46a780331a6500c60158031006e34d282fc3cf0679) (ReplayFast.packedGroup 6 0x442a91dc83710b213a2098c1330262092c3e58754a47304d40a8523787e60dc42f952358dfa10b290fc7710f31208e4258822a2c3221c2f8415389d245840a947c58a86192a3bac5c7017620a441087750f8a221c90f52338b8e02ec42c885f21d61dc4446921fa21a487c07252318e0a1c34375522f8e5247fa916c73b0d4a1baa915c82107e148a6331871ea44f0e34912c5cd07e1488e30c871ea4431734110521f841617c290ec56b243721d43d052198fe6218427452178eb61e6a90ac6a3097a1baa909c0bb0b8e442a908c0bb01c9483e25a872709cd483638782d2a417056434b82b6a4131d0c27b52078b0207fa902c5430675480e3949201860a1b0c44c87eca3ff06f404f91c8a3fb07ac15b51fb907210b28fcc06101cd47de0e0918ca2f745ec2f851f5813603948f9c7710fe20bfa8f8c59f23df171c8e251ed87160fc28f1c09b23c547ae01f8336a38b1ccc8e251e98e7613048d451b589b646d28f3c7a91005479683984e8a3c702ec0f580e5221a4786875876aa3bf1a741c6848ca3bb0c148bc8150a3b7031c1f951d98b3a442a8ebc4b52325475635784a2a32706d404d91092326217c0c491d38ee203928e8c659027210b28e7c89501721d2a8c4c5c52311473605e83f306ea17ca8e5c0bb23930c148cc80e4a38f1aa40b1825905a947168cf88930be1470e3c58783029d47060b584a08f2b1e243ca51bf8d8622de3c888b6a37b083470651bb82c21a7415b4e0f9c1e08347ca51b982f21e3407251b782c21232892d12509cd437686e8178a36b19ac38f51b38a820cd28d8d199060946be09b8150a35b067407751ab82b612bc34a848ca353070c27b5193836a464a8d3c39d20cd45de34b88bd0b8e07ac44390eb0fbe45dc11051a5a1d608828d1c16b0d5e12828d0c34f07f517d61a783ff0e2a11222f7c5f50dea17ba8cfc1b3233b1ccc182519b8d861bec2f851998ee61fca8cbc305042a1eec3f851958e6a0c128c9d1092323439c0bc518f82b605e28c6c73523170c1486884e6a31302f41f85187911a17ca8c2c15902f1460e04280b0a3031a8c250517f8b8a0d041f9517d8de20c12449c7f5112545ee8b884e8a2f31e143f9517783120ada8bac5c50be545ce273917190c22242881d10301cd45be410876aa2db1734111478d8ee21e328b5c8310ffd45664428754a2630edc778488991121b0a892c6c32247226442d511b86ce0e1288bc087011a1ec283ac1bf013e41d427351158eb21e6a887c18f10e1442e07285f122071dd444950f58baa0ffa86bc53922b143562ea85faa19b0d3c22450c5817a039a858c727096a1392852c1570e954266087861f04c11b1644c86c4a1271b0429986c2a123075489847ab807a1eaa845c4cf214941c6296908aa02b073489146ef83a21bba461c459213123062969092917f00ac88148bd8e4a442a45dc533216122e686b90d48c9f06c432748b3877a4052458c3c3222d22b6017911a91571a8486648a585e6449244fc4d7221d0c0e1768302911f0c4488a4863862243d242bc313212121360e590c484430bcc11041f3839e07ca1cdc31507351fde0de907089cf133c273434586260d121a5c31306950a46178829083cf07340f341e3839a078a0f2c1cd03c907860e681e084470bcc1114397862a0e5a159c2ef0565087e179821e83b3072c0ec424d83a20932180c2ed06010bfe17682fe864f0c44193432386220c8a195c3110655103618b840c868f0c4c1a3434986260d221a6c3130699102618b840888170c5c205448d89a212321f8c4d507e11e5e3fb87968feb1fdc3fa47c58fee1f123bac7f70ee9063e431818e8f1f218c3c7482790c6209a407c86310991dce43187728fd3218c407478590c61e12007c7e9001d1ea63f487a88ed31fa43b447cf8fd21f3a3acc8570eb1211e42b88469067215c419488d911e2232412c88f10491f0644787c08f77223c3dd47d1914a1f4241cc8a51071226645988b0909722cc425481d916620723f0c8b30fc11ede45987b690db22ec436475d91761d72424c8bb109120de45d8836904322ec41047df91761f7a3eac8bb0fa92216442889890a722144294845910a2112428c89f10a1205644f88148b9f22b42e74843915a210a433c8ab10cd1d2e455874a905722ac415470191861c02441c8bd0e0121c6460870090df22fc380486d91721c022e7c8830b9d142e436850a90d721ac285486990d2142a433c8670a151e76438850a8f3721bc285418f8f36063a3ccc799031d1e5e3ce818e8f271e5c0c7475d8f26063a007c75d001d1d663ac800e8eab1d5400747538ea6003a3a7c74f001d1d2e3a5800ea2d30fa41d651678082201215ac2ef05690ade17782b689171344245442989a610a2215c4d3085510b6269842c87df13541f743f389aa0fca1cac31507290e6618a839887270c541c9440f862e103a272c4cf09c9138626784e089c7133c271515583a64552847c319211d453e26c914ea29707048a5514385ee450a096c4d9025913e626b84f8867b0c6419e513983a644e2895c2f7225544d618f9134a21306fc88443078e6a0c1a878c31d21e143ee30f90faa1b30c7486c50ab862242aa871c31d21c5430e18990c2a15300fc85450a186324282116c2fb045907f60e981fc8403074c10041ff83a607fa82fc31d20bd)) (q (ReplayFast.packedGroup 6 0x1b410253ab8296019a9d4c53f07aa4e9e2bf85baa74b1a2432453a38fea22a29d0c2ab0cde15aa9cfc24d0f9e1e729cec72f273719dc45487f506094e663978304a72f00f49cac10502494e4e28793918a3a19129c7c47f081d4e363af8802a717012c9b348c3918631ca9c4c3b12155230e63688c2a70f006405640ab802a007c055537f802a007c05848c399a24e049bf803b263a315c9c38cfd04da07643cf882b01f2230c30084d308194e1e9c38d1c918709b4461538785ee0be430a827504b9230e0ec860101f20c5c64881cd05d61e7c3d387a510561df4442840d081e0484318863308b2194c09b8695095e056c0d787230cf6230c453804b101e063c3a5807709194e0617b82f927014e160ee81f110cd4e0e995889ca6b314449ac537f85ee0be49bf938184e649ea9bfcc5719a24dfc01d884d0f4e200418888ad18314dfe17b82f904ca09b412e86151a394df63d4884ca6f711fc1cc537986ea4d529bbc065213e15a29bad1e710994dce1c3833aa6031c743859300a6e315342b4536f8c2644a29b6c1d923ce0c9a9b5c03b005e30229b4c51d04094d9e017832921f201929b2c80b0f3520263ab8808a6c714542dd4cdb8ece4d52636ccdb0a6214bc6364cdb99b614f463e501386f6404a9b0c0fd0e954d7e28685150b6d421e09b9033114b421c0a747bda5e61ef4452535d8afe438a9adc53f0dba19149acc51d0b754d5e2478416a6ab013403353538a3a191a9a8d21b0acd48fe91f81d8a69f162c0468204a69b4cc4206534b805a09a442652f9a5f222ea9a4d21b0ad14d1e2bb8866a68b15e41cb5343a2524d0600a8804a67f1d2c3cf81d8a2a703dc135933522a622fa416c87510594cd6296826b26694cf64188808a43b14c490e884ca6771d5c3d253398a7609a40ec533789aa031c0c750a381ee099c85153358c064c92511c14b14454cce29d8d30a66320cc3d3532f8eb21e9a996c54110094cae3d481d8a65319bc23d43458a9a0d12993c07d0af20e62992c6750c614c8e2a1833ca6430f6c402531f8c26191298ec2f705f24c6e087861f04c54c6635982e4a62f0f6c19c531585ee0bec986531385ee0bec90353118c2a097297dd2fb03b14c3e34482aaa61b020c0fe50a38242428c426530b8cde0aaa984c54107ae0cd2983c3750a9a01341a55305806e4c0e09090a303b14c062fd92ff85f60bd411f512d885e44b297ec60d01fa103297dc63125f322143d252f78c0618c297ad15b08594bce2e385f0a58b1164962469785de1a5c43652f18faa1faa977c733239306f48e452ed882a112a911c61d24454bae34b86c2a5d302740d88178a5cf150c85052e58e8646a2971c705089148960639224a5c304dc216512389521a5439381b52246483a96fc067217f42fc0ec4325809600bc03390f906494b7632981370376053c3c08837085a4b6e19f8384a5b305ac357849e82a706ec0308152a5af03240658024a49b1cec92652d5812e055c0bc52d382b21a5c15a489f838a227a968c66905314b3e0e18812a59b06fc92052cb837e13a2964c1eb24154b1e25a8178a58b04dc329842aa58709043118284a58314f419452bfa56a009295ec5c50be146462578bdca20306d40ad84ab232213925f3c1350caa0a425c2d10117ea168c5d34b7b88b22f22523cb7b149e287c22a8a4696f72e145bd8be6a55f4abc52152b7a56e2df295dc14303554ade22e92b6a5731a548924b7da5722df422f8a1aa57311442298a22a56f116c2278a48a067194c33b4fff9c5e22cc7ff83c320654ad60868109035529562cf8a54a56712d42598a32a56311745bb52af88b62862576c135026e2bb2956c1b90605494606a85d524a148e60309238a3f704e432c91fb0fdd496610085d924b14aae2f080d707fd49de09c9276a55307ac8dd52a7808204a2952ca95163e2fac527873303d61a740b081b925470adc9508304a32b07040f5869d02c2465415b92a18fc21fb294fc083253949869308326a53b160410047b58b8e07ac10987b50f7643ac3f8822103064672876d0ed04414a6e34e81610fbe0ada8dbc69d236d4a660f582130f6a1eec87587f104421bd41825297874a05ac8e082d2a2c321b48b050dd83621dcc3c790dca52b483c949d07301c948f639881bf24794a4609c8659031e1f74147521fa43e0392940d28102ca096a947c53f0c8d4a3602581e6a51701840a85281a1924a0412e52898b12080a943c11d035e05da942c6950d85470e8e1817ca50712d425b8ba8a503187424f4825904a217a93fc243056949f644885f0a4f7040c12d527982861122891d1230d8144963939124a4d307ac8869269056d49de32c828e874b0e940b484a0a46f17143b587731042224491b526f873a49ba93ac72503621674939c09b221549c63cb8828a4df1c0c383926d894206743d8526b916e05e2934c7e10f7d46fe0ac8697237e05e2933c04b0a9e4452932c03d0151498e0ce84a0a42f0fcc1f8854d242e0e620aec15d056949862b5925f90ea1fea92ec08d0401496e3c187ef060949662c587b0a4af156c1b252558a1e147432551c1840207f42c591c0a4a708f42dc4889911222f2928c35307fd493e38785faa49b130427b524ba0e64842924c84b10b5491e182924582f2490e3c787f2a48302f4072523fa3ce0ca291ec5c5017a) (q (ReplayFast.packedGroup 6 0x17a3ebc2a708f503ee82e8f29041a399a037c31701f601bc3a547cf88f6164c39f871e8b2711ec32f847280bf337c02f85931bad1de62a7804b03c9164e2c98ea48eef180407e934d2695164e1068e70852309a4743416f80e615d4995405f8a1e14a42868027002a004c00893bb00be359c30080f9062e072c13680971a9605bc206840f084211f41b283ad1a7e35042a6857508fe142c6a38885217618ca0b7c26d26fa20d204bc20d1b6d017e30080f90a2214a4286877900be025c13681d90f3e1e9c3d2882b0efa2214206840f117e18cc318842108fa05cc359866f08ee13241069052812f180407c850f0a52143418b8ed903a209ac0b7883311f20dd40268b61012e1d62102c54d06ea01341a4416f9136180499286310cde05bc3bb882b277105be44d86010c6219c43378f130c661ad499280f9062e04840b78147224220c476c87cd03a2092c12682ad0f5e0a442a7804b03ca142c10b8577040a3b2a148c2910fae1f8410582b680bf143429487cf0c0203e4288850f062e017c132825f04c24ef4406883510f61034207842108fa0d941d68ee30a9a0dd402683490ad224fc5b0838d0f3a164c7844ee39dc63c0415c8ec984163b229dec2870ebe2b9c760820b1d6e0ae475948f9881a10841b28efa80bf143429487cf0c0203e418b93bf112a226c44e882b0efa10340908421277a0d941ba805f11f23b8a9dfc50d0a521f3c30080f90a1e0c5c99286310cde4ee441a877f02424ef402f8ee511f309c455c88f9012e003a9dec0a316c14ee630080f922431034207842108fa0d941d684771e3a3c1477e83bd06ea2d823e7c60101f209b40ec879f0f4e1e94415877d110a083420688bf0c621084051866f06ca2d8423b8375204d1de630080f9062e1de43e7912103b21e7c3d387a510561df4442840d081e22fc3198631084211f435984af0cde132423b8e5aa2430c5c30087cf2242180407c8835081a10846f2836504e237a41ba8aaea2431d7c890825f04e237929bcc6a50dcd44861438ddf15cf153c94647cf84ca09b412f82611be2379414382b91bbe37840e6854f009615dc890477b8ebe1e723bcc77904d609b46f147798c0203e43e781210eee1de43bd882b0ec61e94206884d08420d949bc8de88f9f18040a587cf1cbe37b470e93b903b24ec43d2847d110a18cc45d86b30992396a3e7c149028e180407c87cf06ea2b9c206842106ca38f2573c8350f5221346f547cf8c0203e455782a7054a0a7423b8b77164a2b9c21086730ce20c1420687ef0fe620d441587d90f1e1f3c3d48895051e09344268633230a1af46f853bb9caa413c1068f14a6570ef41cb459b8b362dd266fc5110a1a009c00a80111d46337c826932b276f41549dacf1b041a3972995c50f0a52143401393b51e4e371c732826d2656180407c802700260044206840f084211f41b283ad205240d40268073276d4ed69da8e50a77309b4995d32b10694ede13681cb0c0203e418b874b001e225441a93a8a76b083478853a9881a18c4210933f8cde11da66fc44d0806337c1b28421214e4ed49d48dc7267e41729dace671a924cfe0a5933ea7534ea40a5820d1ad54ea699f820d1e514cfe07c8601081a20d43bf812104ca09ac136825f1db9337e66f8e411dfe08348144cdfa67e0dcc66f533f9432052c66fcdc71ad632e61068d4899630f0c1934ca18c861b9a630c38906bd314e019802d1a7930d684287a0984f1cd42734adb8a7a00ec0ec41ef85ee0bd49d441db997e076c0f78c5291871f1c3cf41ef98e6230c6588267186a0bdc56d81ef184e180c1238cdf04fe2a720f7c8c3196230d456d826705ee0bec5308a6d04fe091c0f78cde984f4c5465082f703de337c13f81eb153907be01b853b03dd2b6e98a8adb1941076e65f8c73118631840ed8c26988f1a24617c27f0c91076e4618c2f03b630ac07b82670a7a00ec18882f705f20bec65c8c4704fe2a6454e8a61048e07643cf87a903b932e64618c2f04ce14f401d860303df32e40ec41db81ee099c29e803b062232440e682fb05ea076c13f8c470c0607bc2a790a303b21e7c3d387a50f8e219c4008885049a0cac31981f1035e12dc99f8a72a7670c0c9c2c75d0fd5076e64882f705f20bec54c8a9d03b6298298cc27f0d12444a8dfc27f261d34c60d9924698c34c546308ca299730bdc17a87a5110a4c643194c61996a32e429e803b062232440e68c6118ae03dc698854f214607643cf87a70f4a1f1c4008885065606bc68e86030c6618c4433824d096e1c8c2bb91be9a6332e462b8c6103de34c299fc24d055e1e2e0bc9243060507be29e803b1922076430180f70f3e1e9c3d287c70efa2004442824b049a0484194832b0c6618c414582af035e118425b872302f219ec451878a83b707bc0ed4c6184d2099c6304cb985ee0bd49c28cb9267e099410482e10dbe317a99fc2f705f609fc54e81eb14c132e603e8c9105f6082465c826701ee2b6c0ed827f14c1076e29e803b062207340ed933e95b70bdc17c82fb15b607ac5354cb985ee0bd465c93a98dbe0b929c2cceb04124ea462f8cb90a7a00ec13381d906221e7c13f9384a7531b7c9d453b181fa183420753af8dba4eb629f864ca70b32440e682f705f20bec54c8a9d14c2091c9c241dd9922073417b82fb03ba076c3ce874b0ae2) (ReplayFast.packedGroup 6 0xd0c97dc26d080d48fe1a1911184ca15860938c5a868715342a785470686325c2b08c61191a1d4e26d84dd07020d7a38bc03906521fe43e380f704962f9c88845618a9e0d0c64b84fb080e404c01d8c9d247e13ec281856125f50d0e3a9854f0686327433a844d0e2e1c243468a428ea71c5c226870906861a343a943438a9e0d0c8978c948687135c26d834326e62b242298ac4a6e74f2c203854f18160df42a1844d09f6151c01681d90f4e1df43b38067262e00249818c5b00824dca981c03702410d0e2a784fb0502101c1a1803701f24c0c0a58c0aa797318427d9347080d4f263fe93c3910216929dfc281024d4d1e01d8377247d4c5e26d84dd06be44141b4804500cd4b7e1398818a5bb41ec3b05271807648fa87dc04b0ad600140f2508d81060802809c6892265357e3b4880c9a5f00b402592de95a334bc56889ee9a5f114422f89ec9a5714fc3254d298a8200fc98b4d23807e0cea680c4d909ba0f3c8784cfb8cea2e2267bc1cf0a564d1a679d25b029d33a607e860d273d339e11e85b499c3007c009812480df01bc63b4cd7895e333625a8bd08f231e443804c9b8a9e326a65ecbef09562fd263dc22d047d01be03793f3040e329a632c0fd049931361bd88628d7709f4093406f80de1aec68d495b89ae13649f646bb841a31da037cc5b00de4ff435d803312b51aee26b84d90d761b742624c018a9e15a235dcc4d1a264ff460084d709b21aec63293c3199931966898c6518e31b8c637c30904fa0ba2632c7fb10ea3194644854f2026304a632c66f0cea44cc6624c4da7fa135c26c93c319793006298852f18dd256e01a8c6e9183160410146bba7f233ba203c54f18c90e3e3a5840710cd01be0378c5a8687153c62641a989562ea2037d3c900de34020ccc4d709b611ca037cc7b1a160e3c677847f18e2335c22680911a2606a426b84db0332133426c84dd17a22f1c5d9895b08e628f41b48381037604dc077814f138e1e0c05e885d1a42339c6008c1d0f2613a41a1802900de1aec4604cd7a7921c2438b84d90d1a4f2c6804c719a1631ec67793c9277e135c26d84d918e234a46954c719a2619d49f48d2298231af45ce438f9a1631ec68993c919aa0c44297803507820e3c6088cf319f6180419587f9191e219c0e58c70991f153c6474c119a2614bc60883c1006a357c408832a871f4f241c78d00999f1e040a84c11a79234021f8d27107e10e3e1c78cee981f209c1f8438f98f634842848d0b071e33541e080351a2614bc19587f9105611fc207840901e250242bc87fb10ea1ffc44285710a02024466b90131822304c6078ccf0572004c1014cd78cde113426b84db08f20f8426b84d917424b745154ccf8c62322e132812298c3153c6454a4ba11a225a1c7cd0b18f6344c38487170d1a0e3c6678ce119b219d4525847f2792335a525c4d917a90e3e38b8c7b0e121a346858d13071e337c33a8d06871f344c1c7854f19390e3e6898d2b06ee00d429793dd0ff2427467d8cf70e9a0c4438b87090d1a136c26c8cdf281e34bc28b8c61063e43ec65d81d110ce327426b84d92186500c2288459071e292a630c4db09ba3184674540f9a56135c26d84d91a5334a423f8bd108a22f1a9e5c47f17a934be26d84d9279533de26d84d90a1217f46af93cb1a51337e26b84d9198f2f542558bda9987040c1304c998a9e326263dc09118b6330c66f83e118f532a6a0784e298f731ec10682071a5e32a4663853f2829337e67b912f0e22504c66f8d00a82b1b7c49f541381220f82a08c5810b69503e8b885f099ef024467b8ccf07820f84a06c4d709b2502e5ca84ab172d330e6618cef1a1644bc68093e988fe135c26c8bd109b62f1c683845327d1330e048916507ca330c14186df2749502623f93b0a80f0f449dc5405914621ba3a9d40509ae136c3a98bcca80b135c26d8b7aa80701542ab8348a64300fc2a093208ea7114c5ed416f8ea620540b74b7b88be2dea028c0510e95500641c87928eaf1d5c3ff53638a1a4d8a9ffc3db22c94ff61eb93fb8a82459a9fcc3b706554fde18482e4a7eb135c26c8bd709562f729f9c4d909ba4fc6046858b075d4fbe30a8260a7db1b8426253eb803202a29f4c4d914794f9e26c84dd07520e9c062c0130a1e2012060c0c1018a1d2a9f2c2b905c14f6626b84d927b14f1626d84d927894f8e00c83aea7c30ae416f53df85320aaa9eec3c106554f6e375827f0dc94f6651e84ab147d4f5e30a864ca443031c91053d588ca210c3fd50ed818e173487653d381f2180488a5187a30e0c129e8d1710be5461e8c387f0a79f135c26d8d07279b115422d8bc8a797041420f4ad188b22b429e4c4db09b24f22897c613225d4f260828418a78f1a2423a53c5863e43ea9e1c6e309894f0613681d8a77f19bc89953bd86120aaa9dcc4d909ba4df62bf83a6a6f71abc0b582d2a4031ca434a9200a69b0b6c89550b98e7242e292fd25f0ad14cae95a9128a35b06448d653258e8246a2890c52d264942ee15682029dc71df4419812108b21032743c05503c9357e03983bb26f535466a8826904d6353a6a8cd5104da357a6a3c51d0405350641987cc9a7f1c542fd4cdf8806129424d847f07762e5249fc5810b7523e62c085b6913715fc1d543339452117c5cb43318b160eb202fc03f0082150c2a083330662)))) (q (q (ReplayFast.packedGroup 6 0x462aa57c4b3175952b6329842ca95704d40a754a98e621382a53cfc31ce950a62b294289c8f12f42504dab9c8e36aa85fcd671de20dec7884063a17e018aa14c45b285152962a6921ca947114c5e554a180760caaa4fc04d28724dc2571cb590bd62b8aa4ec71d0e361c5414c82c50355526e22e845f165950a6398942909d152661a785e2a92f042c0d55495819a5252362c6c50fd952560408085269251741fd549382d6058c20e5491883a111a3f4c7e91121523e6db904b06ea4082a46c0831af9522e6e3901706de40a2743c5571d0d52267bd8f7f06de35f2a43c373203d516e085945aa58f4b743bc526b90961fb26c7d2b50839356e0ad926b250935466a88d5b04ce363a0bdc17b02fe05f23c8c4cf0f224b1a650c70f0e0e3282a42c18702ed520e3ec9400a90303dc45f547f88aa28ea8eec1b923b951f61ec8336a8f702040545479973216745ce54778b3a2ceaa3ad45f17bd51ce0b582d4a11319548449238a8e33b04a37c04b285d51b62a7877928d700142b44d6f9aa235baa34c46f05552f9e39781b917cd519e18293a30cf551965a59463a8762f62a30caa9228a2b5aa2fca4108be2f626dec62917c136ae6de8dab1b45517602c843706c9516e15d8260a55f4ac495754598376117c32a81350e5a13a442e94578f061f644519401029e09ac33b545588be1412a29c70f0e0e130437254518caa04d4887544f8d121512a26c72d0376117c27453eb80224faaa25c26b1d6951261da8862824700f4091480b8f5e202c861544788b246baa1dc1c128754bc604080b097cf2f9c97883048bd71cac2f554458056358aa1fc1b9287d510e1a0842ca883053c0c38174a87f117ca1d543d86ea0dec7fd543b8e6a48641835439a13e0192091c123286f007c05451c3823a06bc8e15435a56a107aa19c68908f550c632a867aa85f00bc03290f9a1f2218aa16c3d321c55016a02867a8bd719542f5867b2857228c445542990be22342f5542790023132a12c10704bd508e169816701615086017837b283f012c3bc941da5ba0192a0dc60301ee093292fd25f064d078e83d828703c5506607b824aa65702241004ce9862e33a2897d12f2655421e22c9086a523134c94851698b0645a2291c6630a454d1e2979346a57312a495c50a3806e428a0a9c45d02a51ef62e387bca58f06d49635239836e48e294bc6af252d472e0de91ca8ddf09ac37752fb836a4bea809c1bf2025323e2558c8e990b114464253f9806a4fe285cc2f721714f7601a93dca66f0bcc99b519189564642958c45f2561489e0639226a3bf05848ef5417837a48428c6c1bf2319314e01d8c52a5db198c976541583660c0a907c1b5241d22c618888b0915b0c4445654138a9a153c7a84c4d8a5e3132a07c03f079e460aa03c48f0759148e29285230b7a00941ab844887430e8406883faa4f319ac93c54038c2a09d432554018caa0a3a412c4e7104a0fca9f4c583075d4f062ac8362a71f015c0d54d9b9b364e3c9e0837520114e3e9c78d9e9b374fa49c78d9aa7d34f047fb53cb86da3bea9e2c54f03c90a461488fb984ce09b47dc429185223a9a7e1d3c51f8609b474553c584d2099c75853c186f60dbc80f538f9b6a0db46d45373a44609829a4c4dd019a06aa98bc1b9029d4bee25584e4a4df2a8c08e8a08a48f090c13751cd8b8a02f43f987f10ee6209c44691cd01cd48fe7508f0f04da4122882c5d90a4d42ee25d839d24de13dc0c8819509421c3c3d8501381764a4c8844d01836a1cd49234cb38b3a1c942f84c9d817a17141f94c9b838a1d1c27a4c998106080a64bc7070e1e1b9264ac7370d19323e0ad8c8a991b06d40bb4c8b836a05e2644c1b32309321e20c85112681092e301824a990b1cb40dd923b25893186136826b18cd30a613f83090dbe0ba2605c0f9271d2fee13a825e8ea712ac4e34117822e1d2a2f4c6150c8d152e0378c3e881b14fc2c0840c8a0f40cc41b88a08a0b1cb48804489995e099c6354487870a11ca240d34903b1103636f85b4880f00dc9e043438f8e0744433824d0ae242ea024c54f18160d0c2a78049190e4f2c91f40498686153c203804925f63272024c6150a9e15349e28c95080e03e4024814b00560d0c13285050a0e151c6469105262e1034644804500361d84614874b04c201c415c8c84881b153c9e28c9501f201240a5802b0686099428285070a8e441498b8c89008a006c3b087690e96098440182b9115a3214630807d1a02323a203c54f00de316c6148103007a322c1a14049868609942a78cb3193a01240378c5b1852101c13490bd190d01262a6854f1966327464b875318c20dec017834317f6152c27d8503099a09ac19487f9100620ac3b48c87278a325420680f9009110362a78cb3193a0d0c1358c87278a325464b875318c20dec01784fb06521fe44158503022e103c0a4854d0a9e325c3a98c61196632741a1811720262fec0a384cd0a96140c1bd802f09f60ca43fc882b04d6321c9e28c95081a10b441f879710721fec43a85490902121c2448c99191e21bca038673193617a42b7501386f600bc27d83290ff2141428380470e9602dc9b34cb38a9e404c64b4049881a103c0ad806b00ce06c40248047280210b23a9d23f0a8e1d4c1a182650a9a153c9b98c9d0d12150c325861519664f2e1338406a6e7) (ReplayFast.packedGroup 6 0x41842508765ab261954a18867710da14b42ff876525f628f23b2c72f17ce04d48ee804b00ca18cc4428764ab2f19bc2bd870f08ea38bc1c283db079a46b42509595962a2f449548a8cab231cbc337870f2b22188c36e867708ea195457995932b2a46b4250849f079a5552acac3db07aa0e14217849aab274bec57855918af61c3c38386e907ae11d4ac7ce2f070956362d9857b0e1e1c1c16d950303aa094c13a85270dd215641eb8384ab170294053813e88531c3c38a910507f6188419f84030851540e8a19503225555960b98e9e928f1c7438d87150b7a0c7c0d584470ab204342f19565004924364868946ab1311ec7ee5587840e3c62ac2c193034603ba486c72f12e653c44864f4387621b8c1eb847b1dce3f247f48d952a8a3d0c298946eab0308f415394970b1e16fc0d99581184e560aa57c73509d1309e3f8888d184e55f439a85f1295d560e0d982fe984f1fcc3f88861111a309cabed57f17e52c76a4b858f03661cbc18287f1111a0a9c11e85bf163a08f40d9872f060a1fc444685bf2af92bbe3f9878f10c21fbc451872f15ba13940518aef161e07ac5404a1588be2852577c7ed0f6e1fcc43087ef11461cbc272821301462d9457794f1174d56062bd8231292e08f42db92270a820a9c2c781b3047a56041c29551071110a63298428ab031cbc18287f1111a16fcabe8b1da55e2c72abec72f28762c765ec85ed0aca2dca56ec72f09ca322456e8b0b29e22c72a4bc23d046215ec3878707038647a42db8511244e0a9c32180cd09ee129437190fd01224234a908285053a525c16981552afa2f7c3998d30aaff1ccc2f8557d8e5e34c2abdc31b06320e0aa4cc69502b612bc2455497a92e098a800c26305092c6e3c78b1b02f13ffe6448b1e9c5f1564a4c48b39c5e3ffc45983c507824002607cc0f0fe555e602a81e6aaef1164a9c506da0da482a89ed13d0a4d55d61a7844aaae702f405d8a8682fb04740be5513aa262ceaab8c4b7095a2f5a9d1d3a3206555be0e084e8aadb12cc873556ba92e00928c5c735231555a6087841c904b1c9c4125567832213daab2c0d50b7a0d761ae805aa88306bc08e9440830f061c28f52b1a55e4ac42308b72aac70d4c02d5561823a2a62632c60318c9557e1b69370a92f1c7438d8107292d557628d85210bc5146618d8518966712ac599555b9dca3e7c1348fe4aab315041c255578c961b92aaac42f0709554e2ac8366aaa30d3c23a554f8c2a097a28cc31d0a32553606683faaa971cb43978b56a8cf1cbca3355498196016aaa3cdb120360dd481f55459fd23f241bd8d94aa8711645b7547fa8fe115c2308bcca8ff51fc521554189562dc2a9fcdb1200a0dec81f553da4f2291aa99cb5703762842a2ac55906bd4ade0e184f4a44f1434a994ae982da4d22516d2271459291e95b8a46927304dc09a8ae891cf239c499893928aa24c2a9dc1af141d54e609b94eeaa6f047456655358e5e1ccc5c4417d8602490c0be4ae396ae2ca42b28ae2aa67143c2f14b1b82b6056458d5531896e12bc5d052bf8a6a50ba28fc1b30602490c0ba431f8e3a1c6c38a805b08960c7c95f45198a32147aa97c583075554b6040807f035554ae01f80a8a15f1c7438d951729ae42baa94c05706c5549e2c28200a96702240d54a3b88a228ea873d0e729655496008801901614ac69588bdaaa47050ca728298aa4300f4058801f0249547e22f8b48aa3b074c0ea893128e62442836d06d25d5546e2d89452aa3300641b148b78d2a12bc0ad88b6a11712ac0ad908aa9ab5354272542ba85619e2a8bc58503fd49762c2925caa2b20f43f95513895e2cca55fc59d0b3e2afaa88c70f0e0e1b9c1ee86e8aa1f18ec3105457826a1954a2b550d83aa0a62a85c82123b5542600e8362a90b104431051df8a2e14742f1484b89aa477c34e884aa04b06bc18287ef0fe61e0c3c79484916f05dc45b9024aa0f064c223550582b24cda995c2cf26560b42a81c1670401520ea418792aa031c3c38a825729f753ec14c451f8a3e178a674c1d119d153fe0e8855719d153f623792cea9f7066c16a54f98af616d2a7bc58521195216a42814e9097212c44154f58af616da882c5dd220953ce39994ef837253baa78c565286153be08e8cf2a9db00ac434876300c953ae01e8124a9d3111c221814106c5539e2af8866a9cb075418f861f0a4d537e32c81390e1e1c5441c87d929bd538e1358edaa9c30ae47e154df885649dc20182410c4119f6309864a8cf319f43798678a9bb028c64454db897e12828c5c1c12315536615c94c69917322c27154b9889252e422154d7810e0802913cb6508c22ea2411d1df1046489aa6ac85b01461e24a5946c58e4606e43628302a9a704dc8ee54c59146226431494c4a9a31f6414748a5914a19daa67c45f299b1cb427450e7a1ce138aa65cf8d06f63deaa64c1c52499530622d85eaa94f04745655147a28e139a7e1cfc3294e530479454c785223c54738826b1db1322e8738c8a9adf01349838d5f9abe01926a8cd511add531635f86f90ced17ae2b285eaa987350c728837b1c615306135826d1db952fe4058e86a97b2f7c2308b74a7974f2c78854bb896a4512a5cc13d08394f2e9e58ef0a96f066c14c5401826a5002a5ac0650e9f1d8c3a754b3836a4612a58c4a109360594894518b8966)) (q (ReplayFast.packedGroup 6 0x83c95d52e79c56083477552bb9fc64776712917b841a3b9289dce4d1f12081c7864f4382d609d49a644298e1e1c1c10786e70dd62b7426184a50c4610a4118809101da53dc991937b071206cc22684751e86560c3f991450f1e3ffa7a1c44d0e5e1c7438d91451a622f9c0aa92bb15e532a68a28bd895bb10a411e8231041e1c1c0e192cf08d203bc27b9525097a2b8c6448add0dc232a49139553067a0e12654c5d921b20fec1c08545220a09c49584c898e3a1c6c613d2b508311ed62cf87b495bb2b8ca92870f0e0e1b9c650863b26464414aa9838488532b746c792af0851196632c8ca888532b746c7823d047216fc21485eb1912560c8ee8b7295df028c2cf8e5293eb322489d45eb99522ca45908a0316561cb40dd84e58b3e45ea214c20f0e1e1c1c9ed8add1b1e08f41188429244e11ec19a953e89c707ac9104429894a2b746c7823d046208e410784290bd616fc27282db2a2e138a272c5d919423d0c27245eb9b1e11ea272d5170b7e32a407785eb035a1cb44fa84e50aca4f42214c20f046208f456e8d8f08f606cc25285bf08520cd419b8ca100260b6ca9391452b062bbc61350e78aca17ca577ce4d053a2bbc105890d841a3b3a214cadd1b1e130c107823d08f612943878dab07ea46b425184290dc25512214c1b30bba17642df8545053a53948a295830fde20e4451890d0a4e104461383f508522f22613cc271752167c5f94d8f838603ba585ca192a862dda574c7150ab253a4a2a4add847a08c411c820f15d22b745854c89838206e450f4b0b99124abc23d9227214253dc04895252782366c5858b211656167c8204b0ba782366c3878707161609fc3754b0b894a1b84261937b1615322691390a129ee024438787070b7e1b9c372952505b612949e08d9b161632a42f58afd0cb206d48734b0bab061fcc3c791f719122c2a56ecae915ba190c31d910515c7005c01080b095bb08c4a7b80ed047a08e4107870f0e0e16fc37386e505b611ec6c792af15ba138e65484e315c606d44fa92e70b3e2c8256ed2af08f6177438e81b32b061fbc3f988a310c21e3c25295250122451456e942906ca0feca078dab16e550a6853814309264d226c7c20f1b1d196632c9429140532a697a8ca8a853196422d8a0ea5eb2ce42cf8b5aa5cf2b8c4fa8565207d363e383870f09861b9256ed14515ba3ffa574c23129ee03b4048823d0472083c3838715259e13dc23b84a5097a5494a1486e10c8618ec9738d8f15d24f046cd844b0336447c97a8b2495d317647a18ae8a853549438384f7097a4b3c38786e705b62ba491390a12782366ca144d8f8e3a1c6c6c75429964a129404892f583662c2617f87f30f1e2c6c3978d311912056c5844ae98e3a17642ee90d9292a0fec058945d002a2ba2646c15b095632324bac2ff0fde228ca1d890d921a25d2958c70f0e2a543a957d2af256228fa93bd4a922e345c42f745eb96ae17ac5ac4f4385b6540c12981d52209094e16d82532a0532a65098b5b16b206eca4d821e94174ac49578a0e8fbb2cdc50594d51605138e2718ca914262ce45ac8b0503761f72654cae3036a1cb48bd89f495c72d5c2f5ca7516522c042b281eb1f19138e5718659141e06d42f5421f8e6245ea107c20f047a08c411c82a7053a087c8f484e316a32d34572d51f1411138e5a68ae50e5a06d42c785bf09c52b968f48b4895c7284ca4d8b588ecb1cc40d7917a89c745ec5a5421f8af6163c38787070b7e16dc3218541043e138c37482db163a1d92505c4b3166d1d963b28a1316722d6458281af0966028ca4d90e68ecb1d9432c8ae303761cb4a67885f111a17c44facb3716061f76051956c89c715ec2c785bf163a12942718a1316b62d6439881af293632a2271c4a50eca196457181bb09c61cb442f888d08f617c4a9f8b2a8ecb284450189f52982283a32cc45f08c22ca22f5ca112852280a10fc57b0b6e489c06686430b1e1c1c2df81c3259e13dc87e844d0dc612f486c952107f60a1419f8241043e11a42f58a1315ca2d4409a86590ec917ae2f589f51416195409c8765a5ea49da2f5cae10caa04d4a0087dd107a10b45a2421f969a087c5088a030bd627d210fcb4b0e5617c444587d928022b82107cf4306d21d94a4b81b32b0208c411e85190af6163c13285bf054e0bfcac687eb0fda1fc487587b7111a083c10f844d070e38bc2f6cbcd08a6290a10fc5bf04ca163c1b485192b1a0bfc3f590eb0fda1edc3f8888d2876083e54a8bf3163e1ccc2f681eb0f6a087c10780a12737153c90e4f439e861d94a4b81b3047a163c2df82a705fe1fc444692af2af9477639a9218a067224c8ce4f438eca525c0d99581046208f42c780db054e0bfc3f988611e86562416d827d08f652bc54a8bf3163e1ed4ab2903c97cf1cbc32a939a963b0e141c48e2f08e91d9658e94970366560411e82310af60a743b2844d070e38bc51dcb7b147628fa3b2c57b0a32563439783050fd61f7c3f988610fde228c1b485b305da1acc13280db0e1e1c1c2df8be707120e1c1eb83db079a156471791ad0bc6128481986e904fa4184aca84cf0ec940ce311863b0cee40cc882865512112f9e28c958d0e5e0c143f587df0fe621843f788a30d660994ac886e304fa565c26783690e5e19bc176857b01b61c3c2df84751c5e0e141ed83cd235a) (q (ReplayFast.packedGroup 6 0x38ac1038f769f2b2d242558b4690a344741f0415182a245e417f47fd897221443fe4f81876639127bfc4ad09662f4273fce7f040e374a799c2071ee13c6e29e803b26d9397e04283d5016124364868e5e9e1332247c74edf8e56421a769c1c321f93b3ea518a409d731cc48b985f09913322410491bc991332246f54d5d8a620dd402689469917082c7624aef9aba2bba486c90d19153576105820d1ab9397e7ca8e5f040e3c72709ce132339392691394f49c8318fc23d4e13912655fa707c07d2689360e7138ee7040e3dca6c0d14f113535fe025941c9aa71504a7a4d4b80aa44526a4c5391e5134de1ec86e499531c3c383833d0dc92da629a852f1e4d29a629885370a7a405a50acf13076a3c0a3a7c6030c65176630086328a33190c31d9140885347ac6cd4253942a2da2107d4cb1af904166c98fe106f63f1a059c20f14d210a410781050bb208c411e851901660cb406d82530e9d2bbe69b82091a69094eabd836904ca0e1c2ac825315de32861068c8984163b2a577cdeb041234dc58e82091be91d3e214820f020a1764118823d0a3202cc1e5832d01b655ec1b483870ab2094c585874f15de3224793852d1e561b847764c898a622c261038f9a95df37c42988e648e9f09945778b09040e1d3c13e8eec96133b4c5748f348e9f00a40e78071040e3b047848e771dda012c18a827100ca1d3c76f4aef9be23804574c04b128d094e0e9858503fe094c29340b3870602cc1f1490d8412383a28cc429054e47a4957823d046217641078429020a099406d851915d224345778b092a4e16140ff801305b6328419d4b0999122c24645cded04163b3a584cb1d161132266a2820b1afd2c76025897496133ccc1038dfe95df41547b28f1d1b7e27d60258531128d2436aa38e4d0ab24104105890d03a616140ff85e305b627d2574c3e324ba44ea38dc5370a563c6a059c5590e3602ca2ecc429014e0294107810523d2036c11c8231047a03ac07685190bb125d629b8947805a43040ec48e783aa55aa2ecd4f707620994153829d14d212fc1ec8aef07124abc4ba85d923be251a2ecca6907b20e2495784bf0122176447389f48bb34abc13888e70bb125d6820954712ea2c2480249759afe08246b44947a7822ba400d841c91cf2b744ba88e68bb317644a3910519124ac23c3c03921ad041615381048c5b180431647638c3e55a238dc3f507c50d2e01b8d52863f14dc0ec41058852083c8f4847b063e5614118823d0a3211d4210836904ca036c38a871b065e0e04225876301920334a93955d25ae0414830834a8ec708c411e820f0852036c9ca826514d2418425f83cb07f6477c20e801f2a4e0d2e3c3834b0ec629d66a18d67040e35f23b1cd6f14ea2c7475c804b0ec52c761038f7e94eb382c1048de8869729d41a58d811ad6081c6a44a759dfe3e041038e40869701341a547878f0e29d46b78b0b9ada360c1038d4a94eb3e0c78082071c851e1e7b58dc7205201541a5471b963a160c1f1431f846208f4214820f23d211ec28c84750472029407580ed014e2c2c23a955d0b7a024438d831e8ec701943b187a1109a3bea1a5c0650ec21d8c3a687a1069613ec0ec8f108e9f03dc3a7471b8e3a1c6c23a955d0b7a06ac0aa8add08f6113419f8559070202cc1ef84a5195216fc0bc8c8b0f0e2cfca858a7499532b74922958296373dc41048ee4963336647f98eed1f9a00bc9ba8c4c961710a48f480eb046208f42ec834f07f60f3c58e4b098a6a00bc43192bf1006013402587a903b23ae2583c04d00963d42577c6430a892b96a3f8b0a95bb06cca1449f58e1e1c1c3738ca10c764412214c2a708511f762558b948bd705646984429847a08c428c870f0852067411880c92a4e196411e80eb0472083c2df85eb13ea2b7459c8b3515ca1f7256ecaef169527d62f58429033a0324075870f0462549c32c820f13ea29a6387870727b527d695d86e1195117ae214819d032a068c06480cb019a03ac2f5870f0462549c32c823d2a5e02d411c820f04ca1c1c967846909ee391caa989f51662477c20b922721b620148b380271696028c2cf8d4b1c2637c472c8e491c8639946ee804d039e213418b80f900fa4cba4fac4a50b7e0a744fa8b990e660c043f987eb0fbe06cc5868159172a0bb426892a9031e277409a8a6893eb27d439983010fe22234a4b49f583660bfc3f9878f13ea1cbc05194dd1a62056c58c49f581462c6a32cc2db05a517ae118823d244e54bc11c85bf27822b744fa86590bd611ecaa349f58e1e11ec95783351b562dcc4fa84a50942550256ed3c1046208f491391df2a5e08e4107870f0e0e1c5496784f71c8e0cd423b84a51b36112cab4934d15ba436c5904adda782489c19a8d9b03662dd48ce87eb16121f7c0518b0714f24aa45b1442995ba10a413f82db047a08e42df8ca916922d44a1487dd25e9139639884e48fbb50a43ee872d09ca2cc2654c7070e1e083c37284a5047a560c3f987f10f1e223465491f727a22ea40518ffea7a3517ca4d8b96995308f425295830fe2223465493d1293716fca4bc59f2afd4f468a28b969e8706e48ce44298e1e1c1c10786e70dd62b7411e823909863d0c2148b51285216fc9e88b5925eb2d6c97a821ea7a31f749e88b30a85306d4a9d53d18b3e3f8a3eecb572a66552c3ee44298852) (ReplayFast.packedGroup 6 0x5b2b06d09f0ad5582e046858b04015826ab2841cac0f150c3264cdb99b61e9ab02c6131f53123c20e4e8584d209b47424e999d32099c7d45603813603929b6c1bd01364db29a7d19901c5356e2578d5aa57b07f4068934e8497143c28e864c83bf1f1c0e6860301ee219c3a581df049547b63f988270b8a02f48f680bd0fe61fc43b9888d01ca4af4048858f07c948a626d9228aa9b488c13154d5814634c2a4ac1430cd60a622fac44106cd0e0e0e1808507fa1c1c38e85dd292a4b3a0c1c0cd0bea0d3cac28383079e5532074c06525ba4a32071c0e3030603a233dc72b0fde1fc4451888d29aa19ea3cbc2f1026a1e5ab00c72902b612bc698524989ce492424655f98df20ad28ebd1d72bf157fe1d194b0a3af08bcaff8a290472261411d8a412c0228fc8eb8a450136277c495901313fe129425582d9252e28f2affc239130a08ec520872b013606c4aff5601ac02071411d8a410e5608e44c2889f249a129425d8a45147a16749765601847629043958239130a026c0d88a292bff167c909822f13bd57f61a7954cabf714bc1bd9366a2e345c488455f98552290aa59c1fd010e52caafbc45d09d1478e3989233259524ae0d891e28923124420b4929925624a401255f58cd611da898d1311e0557ce2bf83acabe3148428985baabdf0f84a5783e8abdb16749004d498a5e3522af5c3c31e2557a62cf85a317c13df62cf85a317f138e60e9822c9c1338247be8ef7040e38e24c4c1b9037a2622af3cb9d096a2e5a038c1cf00e21d2a6a5c1cd1a9557961418126a70714ec9c185d88d7f1ca42ce86bf2389531639483030fde53143f655e381f2103e300840ea1a34b2c868919cabc302ec90f55df8cbe110aaeec2fb0bbe1c7aaedc5b10bf5576639d84bd09e105a625e812c82cb05a40b255d7abae17ea18ec6a7063a1282aebc73f0e721912aeac763214d574e0e184f2aba30e04ae555cf82d61abc16855cd8cbe11b486655cb8a860cd2adbc5dd06b60ffa18ec31d0a7e56daae4c19309e5166e5bc859b16c105960b28024aacf0e8c25f85ab07bd541e922865f2a0d533e9218304a4c7533c29351d587f20fec38792629c8f05ac8ea46ab8e7612f4ab38e468d4f1a9c3558526ab8f17543d855c5819a0ffaae1c041067545ae29c916aab83005c0118124ab7f10bc24794070a3a105aadec74109e156ee2be857f093556e633a8bb8ab6f15fc29355b5806a0e544088326ab6717dc38f55b189aa134403e8579073556be39d92ce909f565c427959cab5b1cfc2fd55ab8e7e56a632f868cab4f006c09255a58082206272fc03d1cbd568e04280acab4309b48b9439589aa13441ca559d89a2133cace516b865245ac204c4d109a61804204559f803644a2acdc4d109a61804acd888eab3b1af425c559ba2d61022accc4d3099e052c23295931056210203fc07f010a1ec2acbc4d509a215d41c9434589aa134c1a2439580e60e52acad16b2b27134426980f90815213e84e884eab230f6c057513d86320cb489e558d8e8613c2ac4c74321a956060268346aafb15d41cc54838052019288bc5d5222e4a72079c0f501e603dca41534faa2e4d3c3d8557b8c6e18f4882466185f2198438f508988c24222198c08d066155b600b802101594cee29d933b03b14a261609288aad7488c12e556996f22abc3148b76aacb186c30b871eaaaf198c38f861b0895552e5ce8ab90c522e6a84dd09b26e155161e08c4c930306bc0d88980aa871844307871ea7471cbc9d18304aa7706c404d8178aa671a9416a5273836249ca8b6c0c722d9548e32e865b0a4d496e182818b0fde1e0c9455239837a496c91c46bf8df61afaa8fc581193146c60de91b0aa1f194c22c867aaa17197c1a790cd03460ffa8d8d1b101cd52b609b845929595426234834f070d51fe11f80d70bc251fa945c1b7251545e68bc919ca9fb1a8c34f870d08da325431e94b906aa4392965c731259553a639b86e4a9bb0d3c95554d58dfa17caa67c0210759532e31b8c9480d7197c224406980d6000403454c18e8211bc27854af8afe0ebaa54c55b0e3d525e287851d292d528e1f283e12937150419d54978d42555aa3fd067223a08b2a2fc1bd1c2550ae2b2942b21cd50a602b8360a83b06f418251cd837a1ccc8e68304a1cf1cac87353db91461dba9c8c53f272216d29e8c613082d4e7e28d9508a6eb1714709536da36203a29a2c5c523894cbe05e92eea5eb143428a85b4a5db06c404d8d5aa57f161c1d352a38afa16d290cc72f03820c1c22d921882ff07ac39985c702fe08840c18189254505fe3df90eb0fc21fac15b817f233949769109225104e1f0a922c7411025476e398872716b92da629e8b688cb31a9432c51bd8e56552a723c6a31c8d460e2e691daa2e700b442651678e8253f2856c13d25d90e3e18b838e87e313541f84ee383a24e7a5d6c0f91dc504c609a813097472e8c5d64bdb8b4a42b41914ba3974e117c51741a983522e8a2f6ca3b0bda2f6a8a7c0c701464a625becb7d16e53c266448f091ca6081c7894ec787a6460a704ce09041a082c7634e099c1208246f34b099e4e2c247325115991637941048e069917083464550d7aa46429a860d0c11fee0dc480450c186ee0dac80f5087a00a0f04726502b9f923c6c7734fff9c9a40ac1db90049d9f3b3c5ec4f9b9dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca40d98d3119164802145c6c303aa074c1678703106e25a414584a5235212d43c8428b83aa074c166879501220a2c4b4872902aa34c23cacce70d870a2c4b4872903aa074c1668191059e1c0c34788370042005c0549415222a1fb444c86c3094a13dc361968b0f2312bc4b6428b83aa074c16681551c7220dc4b488f111ae0bcc01080171262241c26884af0516234c054968d01361e546fc82891c2d0a2e47881d503a625a441b8931095e134471c8907059e1a3c673828b12ae25a447881d30f223de42ce823d12691e4647888d712d20bcc0ea821b047a24d4392859d0d863e9c93988ae851707540e982cd15c602444788969106e24c42578e39120e06440aa82cf0e061a3c46b82f307ba13dc7d18f751e8a24cc145821b0e4e1e42673c5130a42339c95d5273851621b271cc1d503a60b3c166870d296d255e7968eb704123d1a478c2390476144c0108521002e16d405492ba91c757c495d48d791ae23c44ab8231045e234c11988e32d4a236c2e281c10042074c00b96aa92af255c46b88f12d4a08cc1178935125a036c01081d3002e5aa405e85c50e6249ca4abc8d711e2255c0df80db0042074c00b96a7016a38e42df96ab9c265aa60548c88ad4f026c977495792ae02f4887c7351943026c8e44957ad4a08cc4ab48d791ae23c4b528953046625cc1178231126623840de85c503a64cbc6508e1285630ac4144828b221d5a8e8238f0f2d4308247c5569faa660b7ab4ec7292839576e39c95daabf30ee41e28e4492f324d439a89791242144c29085b505ca4aec25a969caadb257c255895c91af23c411888d692df55b44bc960112dd55b6399859d12e2056c698494b837a467249ed49508ed235eafc893d11ae23c439d82330a2614842da92ba927b075446b870303a623c4383822d033a0b543a3873b05c9235e478956d0466008400b88d7045e02a449e8233129559b64ae892f12d2026cb00494b8a2614842da969e927b005c01080a92d4a1494011852109824934b0d81ad032206542348e39225216fc0b483af07ca163c4b18e13125d235eb52939f046659b40e296a31b3624f446b894b2d42249ab51c0170a260ceab36d6a50466144c0108521002e493427b84bb06760ebc28980210a42005cb365375837a4dd2ab6c8f1046223c4ab682332d455a9606b85e11c715a8e29085130b6e5a7ab50c09b265d5a7e0e98f089e673b947998e249ee3074c7b8569d812217aab47c6a30dd11b0625786c0abf3008400b80a8a88757e414752eb8e4a4baa41bc16b2d1d176e0ea81d305b6450a1f9c5db04590d061a08821106e0fcc37e9442a9e3095416a52c38caa04d43c187d91146053ca00867702264b0a0b0c1610d3a0adc10987bb0fc94f262c4908c8d0b1184a78467f8cfe1a1438f45018a024f22b4dcb87095e2dfab4cc54f0a6215aab4bc7150e0e1a32b4ac65d0ab9430655991f7153d36ae8608daa8aaf155c6a556939c4a3f7c0b98e8ead2306d44d5c1b3036226aab47c1d503a61abc16a568d836606c4469568b896a1b0ab44c4a3093a1a8c26551878e66461ab43c5390651595639992388633595418c56859056302a585c6dd0b752bbe5778b0aad071c3c37453b385da056c9d9479581761e54a9d50f9805e43e24a1c2d9047d1a46349869110d10c6618c8942ad03195433b567f8e7613dab3ec70d0dd153560ad84ad29a959ee05e922e90970bbc395884aacf3126c0c8870309ed59b6054966ca1131cac2b2908890971714425524b837e533404f924aacef163c9014c8d823a3232404c52d1012215a8f1c1bf23c559d618492baace71954a0096210ced5346a6887e2ace31ccc2f95013813a404ab37c1b302b605da360c6950e521b02969d2a125a559b62da83e2acd7026c69841a183421c7ab34c20d1dcd599e3ab8322accb3f4c1b68fe880a301dc0285663801e206c1cd56618ee6505aa24c535289143e687c8066aaf3155cabc431b8e1a1b9a18cc31b06320e12272c5c709c9129e2538822acbf06fc0725293837e4a4c2734e998b8e3ae2742ce851d3159760df8eb88f1b1e3464752eb8b3a4baab2dc3b5205959662e2821ea30b02748c2565788de586ab2ac31b0632366ab28c1eb2ca1594e2ea83f8aca34b348f092208803035c200564f845e0802b26c2330401592e9f79099021604b2b24c61b082d591e23695aaac8b116c5a656438a7e16dab20c64b298d3a5e74b8eed04da3fd224cc71f09325822b1fc6d70d9a1c7a4f3c9e708c2116c4f749e79566117c4f35147836a12ac8a35125896a06d48925245838649122bdc57b0afa1c7ab1ec35521af19ac86b4eab8c261932744ceab1ce609a4744563b96962f64a5d8be0ac733f1c1e08e24a6a7143c9a95637a92a58d608790a6ac6712fc0965631827a58925b4c613083929a65348b691dee14ac77a562f8c6e18f4293562d85f6033c04581aaa6f31cf49bc562b840207f42c482d0ac53156c32f8366ac4f0d9c28a83aeac4b197c223535d87aa4d72b11c0cd01920eaa20ac31b06aa04f420a56218c06093220ac447082a149ab0fc0352c3b14bc2a7925eac371cec26084f09413475c50456199bde05cc73a52718a7a49c202fc33700be0cd2b0bc0cd2b8d58560da84ab09cd584e2cf84b31d7158463a0846b259d53360df94ccac1f0d3cae24497892e) (ReplayFast.packedGroup 6 0xbcc0ea80210392005c881820b041202a490b8de30c16405443845978516235c4ac892d05b224ac48b4443837e235c05d87732c0504ae08c811f11ae483c42f888d1179047e46b821702321794aae8021003a036408f812b11b62384468815909ae235c2e3917703d6239492e92210e760e2c3df90eb0fc21fac44382b7233e1bc4347869d11a617c446f82f5038a163c25e849b0e3e326c3728431126504ae095811f27ee0a2a095c119023e165c2218021002e02a4095873d003a146c1b4836305ea06c446b80bb042e1794aae85c70a4a026c4959211123e245c3b5877309ae2084448917f21ce246c491865f08d61c7c35194b88887235c4958910825706c446b80bb013603943b590eb221a04ac0f5891082571794289852102560ec42db967482570a2c16e88f111ae07ac48f8915122604ac221459791ae154e05d96a6888714940ea85132cae590214fc135026e15b208fc119023e17944b4828b11ae085c4a1411f823220dc46b85c7023e02ec93a411f8e4a235c46f8695095e167444441198232247414f8929088606fc46b811f013648443b8885f0fe2483c183893b12221a94a8e444391ae247c04d8837036248444b6876d02b61e24ab6817887231e24a9d411f837e235c04d878d2421046648e829f0516235c17988db118a238446881b509aa031c2e6883711be056c255894f05b20b5c47288cb241e1c9c95c8695104a448c42c8443228e16842cb886d0c4e242c1c8811f0232154c6a5494fa3ee234a48ec8dd053e235c48e895303d606c404d922123c2484248ec8d70176258c11d891d221e24b248ec91d11ad24a611d8962923b026cb28429f92c60a7c01081d3002e02a448e8f08905320a43fa82fe923b008400b80a90e860a2c46b81d50046007429081d30b1e1b3c2d886e3075613dc44f86ab035a064416a891d129e23644948915018e026c94c491d91ae247446d88d1229e234a48ec8d703a6027c70681eb122e24448ff891c853f08ec14f968d11a62394145802103a6005c05482e5106e237c34a84af1912480a14fcec70516008400b823b01520b9441b893112e2074c644829f12b21ca4976493191ae02ec49d89310362026c0ad84af23710a7e4b8815b053d25c646b80bb12e224163948ca0853f13540de88d701760bcc0ea81d301363284b008e0d243e386c6fe872f051225ec14f89049d8f08ec763536580b24e3a976c4af25d9493e04e90dca4571c0c92751ff817a06f404f91ff071a039437a922b0ed522be2e288ae9daf3bbc1358ed6a5d7035401252e589664512924d4932255110e0ad81b52491048622192790cc6097a000c001001204821a4d36506914b5e02d8024a5431a8c3735291a5b250b47235103836a584a83bc0a501dd202e0db80612206439a2b7c04120ed15b6405957889f715bc27d856ca4e700ac9d545598ab252a218cc3192c5d0c7618c831ca4c70c6493146a786321a9a0b2c31902c9485618c94fca3b70c64a915151863255ea473c31911cd146618c8518a2830c64ac5510586324412897c31925ad398e18c8e62a20f0c648a850e586324502848c3192121434618c9106a18f0c6486350af8632439209fc319027d16f618c85bc804b0c6401245278632149a700c7ef0fd61f643ef944295a32b44566490b83aa09b4a2546078e7e4352098c6070261241614588d703d62414700883705ae242c85789069e6b08241068df49d67377c1058eb29a0312ac6804e018516241416d890e929b03dc3018ee2928b3cd41038e00924f25144939601129942be0d984af2c02082c90041518372054248cc54d19d1238e47189188343067c0d0506d88ea0e1a7d1c5c72ce13de60dd95f69ee30edcada41c1838243427a2c46d2a153b36397957692e7089c4b94ec785d20a2a762c16329e1186e39a956e8beb156c2fa44918c36124271cc6a329b5385e29c93dc9a9314f46a4498983822622703c46b2a0d35be1ee80ae8cb7196ca654ce78e6a476a645c0832511034e18c821711ae034a4bcc2f128a104c60e8813082fb06e40be49738b0a42ba49ac3751add24ce309912e92430bc494848f581aa558a478c8d703d623d2471c8d712ba24bc8ca895e915f167c70947e5883a3b323cac0cd0f611e4604f859f22151b0e22f944d25862172095c023002e04aa2f5c73b2429123627b819305310b3e0ac891085173dc446b8021002e07ac772820704120a2c0548e24851708f446b81d503a60a2c8a189210b8e08e48e28910851723c41678017004202a44b488d703a60a2c0f58e07091a026c469448d91ae50543f587df25910a2e1458918859f0b3c252828b11ae123497285eb03d624622f5c5130a4216d4145896911e2074c7bc859d124224d490592a128291236167828b12d2235c2f581eb047a12322f5c4b5123d1236145896911e2144c29081d30b6a3de42ce897912e50b3e167828b12d223c446b81d30bd624440f5815925923dd43f387e50fbe1e3c3e088af2a764bac4698935091a1b0a2f5c28b12d2235ca0a87eb0fbe4b2448c448d802e0334b0b906f1d8e238a167c28b12d223c446b81d3059e24c448e872903d641b42f5820d1d890b3e145896911e2235c34a815b059e24440f592c90fce1f943ef878f101e1f04457953b091a4bac469838b126a585c361d22112590b3e0ad896903a6)) (q (ReplayFast.packedGroup 6 0x136e2968a4b0c61135e3a0846b2b5106662c081ff00df582c8d1404998ee307401684d700de344c024913303320da4337921c89af341c26b8c1c849b183412644d789d20a9c2b0814b09ad1366016921c89af01bc4f544cd96e62dbc2298a18884714e426643258a2e192a037c265024e316c0378d2104da31da037c06f064a256c685406f9826108c03784d709b64f1c66244239a2601bc2118265064a342c3158c670ac2185408993af09b214ac63f462b9a26099429884d9022618aa26ccd1306fa1ef402484d709b6316c9398a3b2c1901be6908423195e31ac1368c510206099403790631865122600f82028847090488884d909110dce1b9842289b344440898241064a342c26b84d927da1f0a315c12718a1152e13b90bc899b09ac8ab44858d6618aa211c423090a4cf497e44858846430a207d57d001a103a241c53b04d21d3a213c57119310fb6297803906550c96242842719be0fb464981cd1a26012424186230c820ec426693cf0a9633646038c1f062222b4297804b005e0c943fc87fb26ce41ec43a81b715ce1de42b481350caa02ec39588a50cee03cc45388a10e96063c87580792219152e2138cdf09060e2445e44e989ae136c2f64427884e0fb431f88c727b2049c08e8c5a89bb2b6c29e91e72941120e2418c5b090a341c9ec814b1839120e08983ed084e190425287110e12049c14184830dd51216899868907d9120e1ed854a87db1c2438884a5084e1b941f693f309ba4d746538c3f040e31da213c8cb27e90fb667787110e12129446593f50dd219042d8858f09ae136c26684d909ba120c25581b5178e2ecc5e987310b8a384c7ca82d916260bbc0ac848507da49f4430818f084e13a2242c4d909ba2ecc2428891104e32748c189c7046a2a2a242c4d909ba2ecc2e287310be1120e46593f50c8216c42c784d709b213745da8bd117b2120c24285c5119e47145a448cf89ae233c26b88cb27ea1c4438484a50dd20b6458a86410b622f64934822f1519233e11c89c89197135c26c8cd6918f135c26c8ac909562b1a462c0bd0b8a476245ec4d709b64f345be488f80264252444c2ed017a5a740de9384910f217c3b8965e90e3020c11981fc904b43dc5c947e5895612d45d247c38f86318c6258269189d1f0e6308cbb04ce320a320c64128191db628e85110b6d19063208cef076633543b6864119de0eec9908c3e8f7f1d9c9394641a77219023dec04b19251e3631085268eeb00449c3476d8c82346c1dc8cee8c83136426e90f127ce190466e83c5186d19061df83c1188918e6b3b85fa8bb70bdc26b873b0d4a156228dc337066a00442868362888b12c48fb42dd897a46a216bcf2d1bf2081c75b42d18bf256ca167c5a90b5e149a144c4d9016618fc39b86a30dca1c7c123c5ab0b66476a0bec729096e02740be42458c8218e4293422393be117c54841c98a720efc35e8757111d05e6131825f04e24dea090c121027a111202ac16b0d5e4dec168960b2192391a00ec2230516235c3b6801d11ca232c16e85db11a623440d9815900aa1f9c3f9917d23f901563c788d7051202fc061818b04460074465828b0eda239416e85db11a205640f588d30366008400b80a9118a07240e9827f053a0bfc46787ed1c021edc122824700aa37840bc81751c2a084c01b91591175015600e822311961db447285db11a20a2c46b82dd11a606cc17f87eb0fbe4aa446f8289016a015410b80a311b241bc11f428984460074465828b0eda239416e85db11a2056446b81eb11a606cc179878d053a0bfc46388cf0fd604d4875818f0dfe088200ec76d0446015414582891206007418488f6803b0a2c00e80210a42146c17e82cf0e661cbc39a8901159a23fc2ea95db05be0a3441b83ac859f0bf414581d503a650743f9878f05be026c41b953311fa05540c88c8f2cd623fc252967e85130a2c16b82dd0bb6008400b80a9051206c417f87f30136598446b42898362235c05d82f303aa074c1678911013607ac3c68c2d1c0a37d40c78289053a241a16bc1b10eda0a2c3ba8925106e0b5cb3647758eda056446b81eb0176074c3c68ca511ae0bcc0c78775053a243a3c6c8d703d61f0c3f3878984421bec8fe4775826a23aa3b6c8dd0eda08ec11182a50d660a2c48082e70e4a167441b92ed11f91db614586b305ca20dc49888d701762412221c09b2529088e132828b088608ec17482df0e7214840108055106e074c0ea9533033a43542ea85b104451a761058f2a8b4341ec43a8ae7050e4e822cbd495055515b622c94d28887235c10b828b084b0c2411f428d8e821ec41fc8195102611bc235836484470eb43d8411f825a0eba08cc1b1096e461202ac8d70232171c08f88dd017604ac02a945f25de0c1c3f590eb04164432095c1bf0e621dd202ac119025623742cb9189193a015423e811f11ba06fc08c8731099e235c292802303a6478c91984e70906121423f8223051a083410587e4851b113419f88d70b8e0bcc0ea87bd0be245844488651084a4cdc097828d053211244844223837e235c05d8731099e171c17992cd243e1dac91b842721d621b4111828d0ad9015646e81190256165c08f844311ae02ec2e387c30446327402a910d231201f4398889125e60c542d046278966404a2d0c8d70b8e1cc444885f30a5615dc3e18223099e) (q (ReplayFast.packedGroup 6 0xd9aa28c8a50c89512e23a83888ccf199c2ae50138cce404aa21cf932b0e396a898d1311bd550f66a49666a86b39541038f90a85b1314af7541985ee06aa7bbceeb04123dda031c02d00c55036aa0969aa7eb1c2c38e85faa7e742fc9f6c209041d4f9e2a7946b15cd3cb675b82091e5925164a28ec09a7f1c1469f433386662e6a9eec51506cd093e17282e9049e0b529ecc03b2c393846104820d1c2135e66b082091af14f3e7c682091e214f3649282e4a78f143c19d53b9880e3a929d7c0a700494eae26293a185d20b9413891e097b714d435e8bdaa71f3c340a58e70a70f3dec778820920154e166be82091acd4dde55d91451541155e189855686e73aec76c8d671df60dcc78553738c063c529b2c5890e1145f656689e908be2aea768cdef04163b42469c1fd1a96234a165d2e305ee312c1658cde9897012462581aaa2ef130c95084ca857f45dc17c9159057e45f28bbc2f903fe234c2c49176a04f36fc82a8f1d1aba409a92bc1ff03fa143c92b533d96ca47dc59044e9a2b24b8c17b855925c60afc27452f38a1e0cd2977c51504014b8e0ff81fd0a2a54625e0c8a50f860a1258fc5a70b5a42bc8884a9597d62f0458f882315294b762598ab2856707ac15952b9972e47dc59852b5964250ec5b252958082526a93ec27d024549a615c825d0a3a326292fc45f159149760fb82b923ff199414c50ad85d247fc17245238a4610548564bf58e5a1c8c5fa5259914a192a356c2d50d521ab292bc013067148de04180b0a44709c413e8110a0f312d465e474f85ee1c243a7907898cb230c6324d4198ca350497e52178d520b528f3c70d23cd342e68588d2a423476c34651ff84e20b528fec57b0b6945662c49158a3cf163433251e18d5e51ca8eccd130b02535c0d551c78a7e4d4c2da5185915602c28bfc5b30b561992290c5210a2616d26a5c0191a9545f60d59177852e1c228aec04906cd22de08e88b6a2b30b040ff5157914e44a28a7d4a71481247e21a847487ef247c1fb81aaa28f01241b251338a1a19b248cc52b12313b263688ec8990b52c420b499d990a2672891c5a70e7216b436791118cca1c22887c825172d443628684e8a1ef01241b050d1870a0e242369552a19f37ac9388e30a1731134a9e4121a192048284ac57d20f31aa4293506fa452199c2934e898e464bb24a1ce891286538c78f501594122d142298b48a0270d542ae4e3fa5ba019a5bec3751c7d14165be8b7716e614145b84ffb837625fa7ead1c705aa1ab635685269f8b471c16a86af082d3efe17d855921e5381628a8e049f631a9ca424f838862105a76bc8a70f7b1ef48944ec98db61c2252ac5a314a93b1e95593f09d570afc1724e858ab20d8a732c2df05d21b644ac95328ccb19a433285269c871a9c706c1650941382e2c387089c0b14743364ca9863232a26f8c6810d0e1c226f4cda71aba3fea6f1c66d0e1137862c085269a97007c0a24d2184d2386a68dc6e305d124860ad89209a270afc04488c09a170afc0d54d078d9e1b643844cef8556337e341868b0e11247e02c891e99bb33747e583711f8933761b583771fa93366a45943d1b4e0db46d645bb8b761a7c2934cd59b2633547f04cd7aa822dca66ac3751fa133162ae90ae997715ec46c85ba995f0e1421b8388994f10c43364c938cda2362647c7ad21b50d0e0368342990731442da4c7f8af6149a63bc4332d12130a62dcc5b1f8d31ae39b86e698cf140c2b44c6386ea527a585c53f16153186136927092e325c47f24c5b9fbe0ecc7ec4c51a3b61d42627c6d31149312e21b8360988b14bc92f4c3f84da38b261bc04b0a9e4dda619c0ed01d606aa616c5431d55309e4c2811d1331307e60f8df10a5637ba60fc5310a6e399260ec19d03460442609d0af0dc9279e4f38acc980f059424f441f8036107a5d2c6a709352b6e0838144954b1c4c25044078a76101a525d09d105655f4006840a92f72114231497184da3a3a4b6c26d1fd9256e7269041041a3c324acc7c304bd24a649489591c86081c7c149598412083470543af8b0e0eba4a9c2cb0405253e35384a08a171804605440f8a6615d418a847f0c0221ac28588151062103a4a1ce8904da099c7df493b9e1e05cc6f549319e1e37ac0b98e70925b3a7c78682671f6124a66f48ec91e0124960b381630049248e2278aa4923f110492b491d81160eb248dc4f309e2064c971491788ba50ea077d12f01dd24569bd876292273a1476b8e6c92230ae484c490f8e76130427a490b8a7a5282069c0d3045924261bd9270920f14b483c4905858a06aa481c53922b92406135941891fb111c09e812891e31a9416c86e891d717543d8906729ad239604481aa91c30eac1d48587093d092e29f93ad0496183c30882d10b69012602493648ab301242ac42d180920b4233fc0490cfd237e024956a91bb0124b16457b809215ea24cc0490931236e024960891b30124b1f48d3809252ca468c0492a99233e02495dc9197012461348c78092555a45ec04926e522ae024952c914f0124ab248a58092550a330c0490cc1228602490b88f9f01243e747c38092488a3dec04925691eae02488aa8ea30124868474f8092433a38fc0490ea11c4602487aa8e13012438f41ab809206aa320c1b3299e4522315c0492aca50d22b0d06724b113a6024936506c5) (ReplayFast.packedGroup 6 0x189e5308acb1592189c4cc49538ab2149a468c09b139112260448952858f1624163848911a1449e5928b6113662de4b3d8b6a9b2f012c2a791269ae3365c6b8961f1b21110e0df8442ae074c6c3578762ae03168c31948e5810e2392b7fc2091d014f0e9e187a2a86f0054a1b56fda9ae342ab7dd1e12c16391ab7cce25135f028c4d756f788de0e22b7ac4352b4d5bce3479202ade32d1c2578b4eaa3b271c25789cea9131304a8e53cb8176328266cccd9291208249e555518c0220229b2c09b13491ac616386b09af335e46cc435d828203541ae5315a62a4d9464c489baaa2226ab77cc4f0d8e1564abd56ed8d4a0b7ab75d43b16655ba62ae874e920b2b6c4824501864e140462256e7a4e2402a5f5c4af17d5281659c8b3508be2812893d1270ad15b964538416adc700441b2471f81b21c7ab70c0a3013626f2b6fc44915c95b7639d86e309e11ac62c486b0adb7041c12f428385061922b6cd12925b15b5e1ab805aadab09dc9f041f983f208b2b69cfbf07e55b462e283f0a84f36c47869041163a3d62a10c77928421ebc04f9426ad9f45cc61acc350ef12d962f08b649f133c3482082091f113dce7738feb04123dcab66cd6906ea3bf25becb7d1a892d9606b822c818b07fc06281fc84a7094c5b255a78e1215643364ed58022569a34ecdf30d3a3b52519c19507e528be517859d14655b2e2ce8a56ad9353ac670810101fe30cc9325477a8ee2cda4bdc10704c518d63ff867512f518be2e28bb489ff18d427f862ead8f167439292ec8e2303ac388521ba43645ca9d6d5e727595b160419527844e549ab61d1050f2927b6227845d13d95b062ce85eead7f171c10f56bd820e0982b5dd10507f159a6b348b729f3b099c7ce4a27813a289a51eca3d08a65a32973d2e71fe512561f483e3092a0ebaaf3c51d2bcd5ae65b2914516415ade7da82671e2159a68a28b249c4f3facb348e269f3f3e7c1338e8e92e325c477256b597c646ac5ea4f818a62153c2404a0f941e0eee7c083baad67197c0598737242a1c225aac46d24f12d0e7888e51041a412a582cb4314ee2d544118b04ad6316745a752858b3a4a124edc2ff23ee276c3f556af88da01aab56cf03077a3c4a9b9d3731db15aae29d905ca22b44547f1566785820b82931d00d04d23eaa2c1c58324c60d44b3356a985260aec0d556a7820e4242775ce951dd55a9636986c72221554e2f09552ad3f0cc48334f8187823e02b4dc7231ab55a365e784a9178d5a2e3a0947d09ed5a0680292711e1905960b284a29fab058c7ea556f8e321c2c34651e78e2a479a083c1072add59feada85b8acef404c8575675859e174c2ae56718e821cec324566d88a62a22569c53f0af61b1c2da49f195ae27c42298ad2accf160c1d35663956650ec54f4fa9a80e14747d45661aa9e1854a0cc10b020e506412e56518b060eb2b22d1512d2d590625d93249c17286408e8aae8b07160c705563f875e4fa4330563d959245145514419891e10621ddce3107763ff2b06d0092c1a40bab17c65b1cc655023a8c7511a0e0a2ab16c5890b0a37c2b0bc6dd238d580eb01960a9bab00ec6ea56138e6e1ba2888c2f9222158361db8e50a6d30b149b48262ac130e7c1b35603a5561eb26eac033006e3752afbc70f016642b2af8c70d0e061a32702ce050e11550639b95408ecb171c3b242458d0e0912af3c5110b69577688283feab6b14fc369857b0b6d56ce5988b9b14522e4c2b6c72f0ad956a64e68be325da2f527d2c0b31a0d3a567d282671d2941e626f9078911313544444051862601429d9c1b32765562e0dc94128fcb12cc3f2553d8e5e5a0283bc0c920ed187630e953ca8fb00fca3e4bf58e562fd2858c1b521612fee30a8bfa91e31cf447842dd8e760b72960c03b25810b3eac582ce8beb01642fa558b847a0072ac3c48f0796143c1d6801f0a221072abdc5ad0b4e08f400e8526aaef0c54b3153b389a24ecaa09c5c71c2533ce0dc8cf281e70bc407946858e661a1294dd63d24f140b6872855c991f504c2b44ba18762323a45bc1af116d2cee0ac9286961f12d459d4a0fa05a393c1db900693f7047450149db97424a6c58744a7941a27ec50789db094e281aab7c10b0355490e25b8bdc9fd3490c0bd4fd39d223b9c1338fa09b2b3fa47738d951aba3f4a843d08720794a8637692a1098555aeb228b24aacb229c5d255638b7a111a20ac0230829557626f84b32bcd555e2588b4ea20f16b439c9107215e48a2837d06f0e1155360dc94c4aa8700f40585541a3b648443638708aa7b0af412e553b81160ea2a96d5150609548e19f94acaa3b1ce4aed85b12a331c3c375550b8e5e0c02a83c03f07b24bc2a7ed69f05d153c69e68c32a9c7526c9fa51478ab2451aa6dc5fb21aa4fa2a67d1ad299e0f92a69c03f2309533eb0582d4a74f0f349d354cb8e1a42b2a5bc3751acd390e1aa83571c8552ce0b2849c954b067c55254a9858e481a7bace231dc2081c7b74c9fa626327a122c681048938a67ba8e29040e3ba2a50c53f0c89527e17c813f004a06ac0858298a8a314fca284c9f98d230c41038c9ea927007c44d5351a6a2213251eca3d147e12a452242458af609128aed1ad21d243f48ae548b8e3e0492a42ce31040e3deaa39cb3128762e5a3eec4b30fb951ae25684ab16c9445e88b929d0032)))) (q (q (ReplayFast.packedGroup 6 0x446a1a9c3530e061c1c169819d18f50d4e97a84f703224834164422b8cb211a4a34822b06a60e1419f952c86a7189c1f0801d1226106c736911d04aa010c1a942c9847e43cc1c2422b8c4e1964a34858f094a13ac27684bb2c3e579c17c8913052a3a441498e6d04560b2411f4e6d9fb239fc7364659824e1962af9d5ef06a20e12a57c35307c146d65b2823e97e3549c3844353a23a0234b0592d9295e00941a992aa97d72fac25a84ab17e11966313865907ae0f6cb495001a8223cca5fac2f923691966313801d0cb240045fa85b31bde1cf437490af202611d25fad0010cb257cc566822f13322fd42c781b115965a4c048921314c157ce23a95e70cb255d615082f5045e0c3448990c904be0974b6d801f0036042c09e929d01b20b4c3869574a00357cc1b49000abe711d4313865905ea0074af985ab0b661b5c366906f2b1f08bcac755f3abce1314150822f1226527602a825ca25b0bd42d58def0e7a59da800cee5113749c47e3465992e25272313c65927f60e2431382a5113611a49af85b92cca196467095f31daa4fec88d9067047d226e31382a5015e19649fd844d070a400444d8a0f2e0d226e9fd889b070940063b6912d015e130c670889b1c8e2304799489b99c2226a7f8c5812a06481a32cd71b0712189c14e935f0eda16e432c873b08d219b48008541100a16dc7f882f70af55a7e1638708a0031db4313829d26be1964234866d0b72599439d82a5047e0bec1428385015e40041b3801b229a1c24848c2271e654006b4f8b648cb3189c848854111f253d4152829d0b721db411f822d033a19648005091ac9e4c4c3138285054a0a743b685b9047e08941c280af038e010c0838263229a42441628048ae831b5c36696f511b1562e879823e8c4f049c31342c9844a0b22313c5b92b160bd43b68627038a0a84117964f29af160490394d72db6540ab27c0af1e65189eb27958b045e189ab9fc25f04ba042c88f564fab161db42dc89130542097c12e801f0216447c2c0964eab17562cb8dc541015e5a3e47c8f32ab170da42c789712b15599639d84bd2d1d562e057899915962a8cb7081b10e66465c711d2711c4555965658ab915462b1c39994d4a93b5c6c566422b85f208aca4e96bc845708aca6b4229845208faaabc03d015604a2a9cc5150cd954c65078ab8910f221c4f55419a9ba11d25b3cb6714b2555c553508f8e0a5062824c65904c540de2a08388a03300448474fdb97322e6c5148b3117261caca9c4bab820e096a55ed531175527a64f48aa114ba562c55e4fd99fca09b477243fb9fbe3f647ed847f2cf90fe61fc83fb0e0e2fb2800c8051fe3005402090009f9f4e5448a82849dd339ec7388ea31dd24e6a697ce8f1fba364c0a58d2e9dd33a7c75386751d453a4e7498ee904da3fc2697c9711a5d3b9e1a885dd07f12a9628b8aa52ac93a4617c82950af534be7728d931fca34bc7a0496d9d2225b47734fc98f620fec2ee83648a0f034488287b0885b116432981370a0e10b23bbd049206e3ecc8228db30eee3c3a697c53b1a5d3be615590a7148d23f633188fc99bb3374b328fc8927b24f41554ef587a256f26a4d0191a923be42968ef4857b0a5415e87089d1b3a341368fcea4c7498c7784a3185ee096a516ca2d08b61174518573d99c24e54ab15695ad2a1d4292fd47524be2d42b9dc2f52ced43de9a490f6ae731cec8d4430b86161d22035c4f5032601aab9bce9b1d460dec6aa4bed832a13da5d5cbab095a2fb2a09d0952826095c16a4057810e015c06c525f9312384a4cec99b133a25f25f5cbeb17ed1b0e0dd86c2910f497c56644e1910e1382b3bd67720dd5cd639585f08cef1cb433b573396c212b45b852178322485ab98ca7b23de2dd2b5fc7412421353e01780391a9d555eb5f8aa8a5bb2aac54f8ab325ba47da587d557161d2ade55b8a9f29762acab97c42f08355cb6551943b15915cae15197298b2e11d2b93d3532d0747fc155567d9766271c5a3937517a554fea1d8b24a827066c15d8298930f54fc4c3837706fa367a4c3d00906f236d222ac46108aa261a975c293052a0b2616481a103552c161fa838494e329c4a1d8e13174d129e8fb8b0508be129a068c0d125d538de826900d06f636e2661c9711986556a6f7c7072d052cde6f784dd1c6d29c659b8a712d7e2cd25b3d43b15ae504c5324a7996ce2c848f78a78a6fb1c14b3e4d819b024df21adc35b0ccd524e20b9129292652c2879d0f304595c96a4a9705214d54b656689eb15962b1455181af0e5654b4a564981935247144e5492194fe26f45ca8aeb1726260405d8920ae47023c2de5721a92a429c25d8762ae3f40bc1bd8daeae3b0c4418b9002ae3727ac551943f15915c6685786e893df2a9c53289ef2b162b5a164c1ab05925af209fc13f05315c5e21796e4ae2b097448956498d465922b89c67b1e8540666a4853b0a624062b3bc70f2ced5c465bc84af16e15c3ea8a94aca8172b3c2548ac69127224c8ce4f7f9efe502ab86caa323ee2b22b83d707172d5c2e35288deae13041c4ac570797322cc40e089bc8c4f189c55c57058ec64dec84c55e185e65782b3dc09d01c5224e44985eeac3f2a8c5678ac7036648027f6c41723be5b927d0cfed1f4209a477354198e1a1c5438c906e923b15fc48e531ba832097a48ac9152635) (ReplayFast.packedGroup 6 0x2d345a28b3d14e628249bc872309a6194ca5685cd05e60b4441c868f10dd28c62708385071217e42fb823b1462512c1aa972905560b3c17c87c298cb0b8448987c31922334463493d919912f361709714946308cc00e85f70bf213842d78389070a11d421a83550e9e481c167823b06d22f34140827d04e628c438996c91e652f3613282e526f22f02314cd491ae113861c2833f07121134119823b0c520a8cb7b846d09c22f34a1d8af2979b2c3c5a444e1889a13848a28af3947e2f245ee8af323f64ab2270c44d24be2d245398b4f16621c9c04f80bb09c118a69ac9363070a0e24119823b0bca0da4632928f1a923864a348469050e445c31482e9015e35c2314c58f0bee17e41c4844d070a0cfc63286291c3211a431cd0b7287a0bfc3f78839148a531431c8a43179a1be49704a4597c62914a568bcea16f2b344cc872f037a0c143f788391c772b14a5689ea9c3318a46328389089a08ec2c782ab08ea0be433582d10d1e46e44c492428c5308ec1c2833f18ca0e2470c8469085b2a8c5a68b4f168a28243918629085938661c4844d046608ec70c4d7185ae58e47cd854f0ad221cc83d928d1ae234ea719cdeb1caa09b46eb4c65871211341c2823304760da414e8c6504fa38ec23484351c3238cc057943b2c722e5a71dd363222e54847994e3384ca163c9bc943d25865bcc1684e23968a2d344d48a09026e52b40db90b698cb4d64a508389089a0e14119823b06d231941a784691c3250ec4e48bdd2ae648bc5cb4e1993522d245a68a7324962cc2632d363222e4d64132858f1a9202bc8308e2304e20b949d082ad082e5b8474495830fda1edc10a927103b238ec70c8c651c653a265a68b4f13523a245a34e23815e0994b708e231bc94b0ea1e8be3139e291457c872f25861fbca0e543d837206f44c2515b969a2d145708a0922b652b2a05d3a109913fee0df8ffaa2b7456ca00537999a249c4639525fa4be26a2518c355085e18841674959946225629b4c4752e760aaa4a9c57b12a54a4618483f89bab3dfc71444819a9244c4b068dd509014a0e5e0974098ff2f043368c7ea4bf27244cf89c524bb47ec1835251935250ec4e45243a28a480c5ee520da86e53aa5fbc57d2dea15ea467d3a1098d19a633488ce95b315e46744ad595aa114c56c4bafa5062fdc5d751d59d42411478790a31f65126e18c91db119d0eaea1d8b0e8117127c603849b011649441d551b9aaba490c5cb4bf7a50612cc5fb4fd5954247dc55d44b195922ae42588ace983b08b460e80d2963f46047bf448d891a5caa38fc7670012019a092cce10e3e049255ec2f9163d103e1dc840e918b1c9446247e58fca2af2080c101024939b604493688bbb008c7ea435b883639b20fcc5dd06b5033e06781f89bc30b649bc4ca983a637824b1c01d047a258a177c51719510ac617782b0a25b188ca1e41df84d6077a291c5110a4531de0cd8c76a12306c48dc434986260d2258fc739163d3f160e9925c851312fc144494d84d6253218ec53f06392f6e1df8bda87ef1c641fb4e6d821a3f12519d5e725461d246f1462f8c5e4712478d40b1591189ea93969e87f339b4115862707f215041e688f1054a08fc519823f20ce163c7ee8b5128ea497c800c5c5146923c631383f907b61504736822b003a400487f822f11e2049c6c185ed110e44b4af3957491e3481c4789410a003189c1fc85411cda08ac11f82ab200228ceb0d84f30b6a504451950018c4e15041ed822b1e66160494d8fd98bda3f7251aca35176a50fc5dc4fcfa3461a8c1d288c09cff2cf45a59659169139b631383d707f30e24115c22b003a189c2d983f90e76130437490af26fa49343528def2cca065444f8e6d07021572736c23f070a0d4411693f12a3e0f82115c22b0c4e09941d883691cda504419683529cdb189c11583f908d20a9411f92f51e660f6c1ea93eb1cd92f565a68bd517be2f8c39992ec9ab70f747994cc59c623c6c6f543f9998a0fe25d2d00d1e363c5246ed0071e363c3a30fc19b03465c8a1fcc61f0c4e0fe4115829d08ea0d3c1aa842f286e53ac1ee828507aa163c00e88dd174a0fea46ec3d507ba163c287851104c64a441fd461f8c4e0fe41ed838487f30fe423a81c70456189c11f829d11ba15041c0832f1ab60bec9ca84331f9e0a142c091550c3e5c0c02d96a69ab70074b4982731ab6400246ec47529ba071c1f08385195e10bc46e95ef25b24474799478d922a1604a7243f98c4e0f5c23a822b003a0fe41428ce1070a0d5421784351cfe16ac2d986cd0f1939fe2628f332b9e23021fcc62708ea08ac11f82fb07ae0a741c2843507f2424446c43f9847e0bec3a483f89ab716ac2d98def26fa1574857878c998b0a9411546599eb652fc80e43f99e66089cb4f43539f8e3c6c772422b8c4e1964115889f09761304093897113322b2c56796c7158d08ae32c84690c4e0074115854107ae0e041e683f928d20d4c2d58def26fa1cec662911086a7163caf392a32962105c1fd422b8cb2189c00e94690456130492685ab0b6637bc39d966503264444352869f215e4b44130801f286e57ca115c1270cb211a4313858f045602441ee83d5286e39fc1a98acd15962664551952d159e1cbc0d88d5b265e0cfc56391d515810d4eaf3891306a6098273fd3eb07aa4bd494f8e6da0ce)) (q (ReplayFast.packedGroup 6 0x4122490cb0912423b42588c54111f12c36b66837d06e23592490ce1116111206240892095f34b1c0344af383b20c7cb554ae19e22412c1048f8c958b3c7433a8f2a946736e46b3826d1aa928c66e48d5704da35aa4e2c1ab020e39b24c0cf9f1dc9254e7878e4f040e3e2a490d4f925ea28ca46ec5b9170a3fba44dc4ad17d1223e5f98b5717d246f4a6a483f895a2d4c5de81b3115d1dd62598b328ea320e496d94ac8dd3068c08880d08d3f082470a46298ab60d9a307c18b01c112361048f6e87f706dcaf043ad8762132a0d6c5d32025048693c81208117163c04581ad075a0a8c154838928d21134341860f25fe08fc1fd8d070bc218a21fdc3ad07121a0c345808b0c1e4bfc344846d054606b415483850b1e0da441f8def0dd21a7c35286a32c9251fc12e8775076216cc3a88359091a223cb1383fa8eeb4d7c88d8d810eea556ca98483f855208fc97f88d9044e554c6ad87751e65183e1d682a9035a0ba404581ad075a0e24344844d05460aa4a3495e72e5a556c8348970891b244c1a943ad87120eb404581ad238e1b4cb0b853f107e227c325940328d2183c246483f875a06b429f84752806165c04583ad0a7e06b423a864b0a3a471c17a958f189d18e6b6e90ff05d10eb61c483ad035a022c00e844d08d20fe4184946905f218e439d86cf0dc60b7c27b8193070a0cfc2ac823f10aa049c16f883f2a59215636785ab0b6644442938fc52a0120fe37186cf0eda3f6c0578a0f0e4e53645b24727a9263602332c30905d10eb61c4808b25220eb231cc1ad0c720ba404583f88c73022c948462f9ec23aec1368e7a8c53519421696911cfd160e6fd82071e5d12a67d0906912d90c8e1918f1b0ffe1fec442887509523ca497b8edc895315ac281854f0c623b0a240d35f0eda53d43368d06885b50ec31741ad81160074152829d054e10b40d6853f0da61b1c31d823f07120e1417d8e632dea254a164c34f2d7506b6216808b054e0a74152826506d20fe436c86cf05b61b8c0d684df09ee13c40cb844d08d208fc1c2947f042e15641b3801927d62304b6982c90d66007424083b10b6657bc293847d0bfa12a404d89c51352267ca6f84fb8fde560a254cb37095238d46fd8d3d09721de43af885489533c6c8968df289035b8486741ad81160a9c1fc842d05b60a942c7838928fe11340d6442d81160a9caf394a10712022c15383f9085a4bd4af3829d054a09941b4844d08d219b411f838509020cfc2dc83b125ea579c2c793f7095242ec46e951d2de22f54ac187ef10723f2c52244a986ce006400d93eb2db257ba240d2f505f616e41d8858f07ba0f4427684eb20ce4fdc1b38049058606842df8cc501362602216c38901160a9c15283ad8b1e113423a823f29ba06b6b4894651cfe50ec51a93751391022e00e823b0bee0e241c2842d011606b42368355157a0aaa0d6c42d0b5a169c2d88385071217e42fb82330476163c00e83ad05f20a8cb528abd2246199488888d908ea176c1a89665257e13dc62d81ad09022cc21d6c08b085a16c41c4844d0bf217dc119823b0bca0da4a3483ad0cde1a243418d491142481cb9684a92aae49ecaad8d0719a24dac19487fb10ea13ec63e84e19882081c65544a985be244c4ac88df0156327a1d6c3890476022ca34842d0b5a169c2fc85f7003a4da2045c42d070a17dc1b4801d04ca022c1aa9379220d022e21685b107120a9c23a80af053a09942d38385067e11342fc85f7046608ec2c7836926f25bbc25481b3011609f41398ce12cca540c1d68481113644c2240c9bd14fe2c3405d96e12531022e1c296ef0b620e2423a80af0b5a169c19f844d0bca007402184810d9e0b6c3718d072b06569c30b87ef0fd6022c41c87df09c238648e88af689c32a2458892a9178d1206057826506d200745e08c7f2cca0a142a3855b0b060904240892089532d345a28a7313522824570915b1c46134c70c80bb035e0904089883f050a1e5c16d815915fd10b61c2833f071211342fc85f7047617941b484e1085a0a8c15396f708da18a44c484a917ba2be492e8bce89531a0c34483b10e520c143f78839089a18e4579914509521c9c865812718ca2f32393d0b72d1918e656291d1153118a611d8b4f071210b423696f705460e1419f844d04762d145a48ae11ff61c9c91d91d0885b13841c2833f071217e42fb823304760da45188469188a51a42168be30bca0ba4143842d03661ca418287ef107200742d485af22221994324844d0b1e18e425284f7091a064420d94a90c520f5424e95a9298a38ea622c4e114620e242348385089a08cc1b48cc91ae20cfc6228be2833306649d04be397c62914a8a950a988b06cc19f85f90bee08cc11d858f188a145c88b8729060a1fbc41c829d04ca4de43e18bc127ee4e8435482d5032213dc2529201178e42de8e88af0988b0a742d783b10bca163c16786450a8e06cc39483050fde20e4132833f26f2569c3479203188a45649d095a91f9738642578bc69c334744a5689f8988b09949bc8d49050a0b1c6228091232e3c6c7e58d91243615a2622d0611f3631147ba4cc9846633246b8c27d19c2499494e8f3299931384518838908d20e14119823b06d235c46648b4e9ae317e42fb858f0a2e445c13293791d124e845e04cc984ca0e1419f823304760da416783510ab6) (q (ReplayFast.packedGroup 6 0x342c9d091b90fd258ec2cf88e080b301640a247dd87560a1401f92370fb923866e28f2315d23da23eec23d0b724e843ee87e5170a411a3eed3a10fba5a8a1d5c3692ba611a41c083aa911f3d3c77b8ae91b4d1fa65ce8b312c022e52346d5e928f10eae142826501da03ac11e85b92a4a4dfc0a28d0b11fe57a454096a2835301bc1188285054a06a41d580430d1a46b4ac281c32ba62b4c555842f24450eae14282a5035201bc11883ab0d1b0b9411e85b91e12582c8d187e5208e393c1068f0e87573b4c28d41a9850a01bc8f5823d0b7208c415282a704ca06a43eb89870b364abc82041a981da03ac11e85b92352574c38391eb03520ff4b0583ab25e200449d090d90a2a0d94210842f0d1a1ddc85f93872ae213721d5cc33086e11da0d4d5d323d608f42dc8c4b1d564e849c396a32a765cccb8f90bf07661372037c231050a0a94153826500de06a41c283ab047a1fa4b018f090a82434a3f4c0db1da246b4b9c8b1e87575ce406d803f281e4bc48c08f9e835302ccae282db04ca0eac92b81a90eeb46cc78443ab816657146cd823d18fd06a698680db2e7208f47688add1a5200fca078e0925e246049e783ab13ba167c0d443ab911e1dd43f48b5680df08c414282a5054e0a74132806f070a2a1417282ad235a56141c3844d06d208f42dc80db1da238241d58b8503863b4c6c791a908d21c0c47090ad094257e450296fd2a2615d428e8a2f082e2bb40a88919160e25d2542c265007e48dc1c3844d047a16e406d8ed11c122a145c28dfb28761af4a3b859f16b92a1606d823d0b723824768803f06d246a438388052b8a143c8718a0507722a066088dfa940b3d547818b1d1b5d01be1428265140a2a14172826501b63b4454a8a8100de1f9254ad1ad1b1e46a438190ad25e64552543c3751c792a1613291eb14092a0611e85b904ca036c7688e090b362e145178dfb279e1174a1d81bb0d7a1fa45ae4a05847a16e406d8d9b0b36382244dcd771ed63b046ae8f52909708f44f28ba684a3007c12888c0835308f40d48b630aca2e8a41fc4b315022d22253cadd047a226c4ee883f140a129c54a8a81167e2c044258b52940b08f459a91f7140920fe41f823d166a28148e291ef09561714542489ba8862a1c41f889a950f5bac59a4a81a68a384c2e38a8694ef392466f4a6fa4e239da447d43b111e1ccc5f3856516664ad23f4c7e90aca4ad459484e514dd1fa659c8a7709ca2d621bfc56521ce1fa41bf4a2b852628aa0a1d495028628ae04481aa8dcf1cec8a686e693cb08f44f791f713ca29640dd8e9893fb3c046f44557a04e155c9da8b0d041a2df24eec23d1746223c44d84a693b72b74502919f13b61fac0d490eb150250fc4fe8a2b232a2772540cb9124422a0238dc06f23c1155e8309027121a1c6cb058cbd041a3af476d8f1f1ce63bf4782860301ee01cc2ba8556997b37fc6a28ae91bd92f9ea1d92a495f708f483c8cbd16ae2bec35e8be697df35c40d549299252248449a8aee94ab168c2cf8b5d29aa2fba517c23d14aa08f45174e05a2b2342c6a595271c0a0802835c5bd010642b2780d2711e4e3c046b6804d2bf537a680b8de91ded41262cd8e96a03b167c9bb489b8966226a808ce3925ea253a7fdc4eb2e2d391e2de9548943f11d4aaa847a9437131423a84131c8d1ef621987bc93ef08f44fb91c3035e2ad452d84e5156527de11e8a212206287a48fc6d11d92337c48f493981ee24e241fc4b3107d1ac63e186b10e1124e6189804d2969107e20f8366827324e450d813913ed079e2a781e68d1b2c942cd97308c2f5a5c3468959003658a221dc43b0ab6185c3364ff3aa92112c20980249fdf50e42b54fdb841a3d7a555d0fd273e03ba3daca5b156a2a6c54f87b515553f5e383870f0dcd324e3b6935f19251146a6384509f975ac45a54fc5a98e5c32795c23d01b6166c7958eec9c4715641b24c7f96ea2c9463f8e229f5f52549688366942b28547784f9f9efe3b42470c0c92c462384287851d26853e7639d86e70b121a948354f6f81223dba7cbc9711ac93dbe8f581db18653cbea9f8b728cf3159433c4f2b9b323fcc6ae8fd692333c4477d8f0b12323b62768d0451b6640746ae8f0e9c77503c69187b10a1a0d7a71acfc906c1388e9a28b6a9c2b2c94b888d30988355246204e119e4208247cb4e09a04236dc7898d5d209537ee7c882091e2935c6aa493cc96372c6c7f14d659dca3f846c98d5d1fa1356e2a195c299d355b49d78f7e99932d245da8bd9151a43b48cf42cda9fa0b32662cfaf1e9e40442a78ce899572bbc704837b124131fe5b0859f16e90c96286832498fb1a8ca5842c58aea2532044c089058a351cb5e4c658a86500a216c23d085a254a622d08f089510b6a32842d1f292f8e0838be298835434a4f4bf39f3a3b8247fd6e71e2523de6dc8d6704d2361a228c8f711fe1144a1d4ab195662a7c6808ab097d33fc4a084be3adb6477c4ac436b925224341b58e0897ab08e41744b63a67a51ac5b14bcf83fa07fc00c93dc979b08b45b294548eaf14e43ab4ad3a35a43a487b48fb8e1a1c0c5694451959a23ec22888fe978f2ef479385331e512ef6298852d0a563caa5d3caa923ee2b5a59acb35174e4d145c84923a3ee248c54f4b378aca19ea599cb2929aa2dfa447c88f174d2c262dc876d11f2) (ReplayFast.packedGroup 6 0x3b4c21983d709d610fc0d4828505ca10cc27583d7094a070c27483ab0b372de411e8a1916ea2c945b881af2bd913a676981c3050a0b94156958504ca0da478496fd09d215c4a47820d123106a614282e5086613ac1eb8ed303865614830823d01b606a421fcfed084210bc218892922b225cc38441a9850a0b9421983d709d6070c0d483ab865e0eaa0d4c28505ca0ab4132823d08ee108421f859b03522de42ce8e691c42350472c459b9da6070c78484e9150e350a21fce571c3e35047334433838646b4ac291a90e0642b48ec94ce841f46b411e90ad2822533a0b1c06f04620a1415282a7014a0b940b1820f23c25bec35791c10976287a107c2a7054a08c40378163014e0244142820f08f611d41c28caf087e0d5ca78420f853a0a9c152823100de058c6a4828505ca0ab407680eb089a0ec4132820f06d20e14234833f119610cc1ee84fb86d2036c314823d1f9613ec11e8839148a16745208bcb0ea22f7a219c33f1a92024406d91a90e421c1c2c9843307160f542cd888f24e208522cdc23d1f960c043f787f31072203c52296b50b3a38645e54433876208f406d83df0f62163c97a8367008a10ca2c9c7b90f7620e43f88301168a38645a644338426085478d89471b4a36146b98d9d1b42153c56c420f85ca0ab405380a501da03ac04883b108ee10842198c331a16164c0aa842f041e0f541e991a90e4238549f986da841f02441d8823d041e0f742cd81a916f21c9470a459b9a92166a107cd49076246a43908e15041e38dc85f84dd0f7a3ff474d8f4b2e3a3eac2bc854f12991ef68078d411f591b6e85f84dd201518a6447927128e235b22cdc20f217e13747fc8209198a405a2c9cd9b124e2fba219c5bd086e366c4934163850a0b9405380a501da03ac048826501b60f3c1ec91a3086611ec23a83810b2630ccaa4816319d23b422c9c43f0b7916360e984978b7a342a219c2e507b20f3c8d183db055a029c2268433211a342c2b8850f0a3a04bc19d87bd06d20e0406d8ed11c122464b788537092e163458389468b1b361c6aa81512145125e7da8f5d207253fc80f44419b7241341ba902288670f3c1ec91a90e060b948d180a7012242b40cd843307022fbc21fc96912ba580449744338122029c1ec82e5079e468c8d487070f62066c0aa872107b60cec2898bef067e385403fc23d2d462b84b7883010fe61fc4413888d0866159403f8bb888672a3c8c18bb687ef2cb45c19601171906a65958b812c022e2a062ce1120b101fe2e2918319662a5a037c231050a0a94153826500de129406281a9130e0e241b986e305b602ccad7807f07ee4af478443f79e122e8499e407f930e0e241b986d11d921b6c37184a501da54949bf930d0866571403f8795092e0fda219c98707120dccad7823d01b63a144fe9427267a4f3c6fd859f19f50dce6a4823d01b616e42cd888f14de49c478e8d6d1e4e2b1451141a9818a01bc118828503521b8c059854506e6010c1fe80b31d921b6c37182a7053a070c16e8ed31b1e0cf406483a921b632ac5b0838508d2156c8ae43738da202cc76482db0db61b8c5719525261a0dcc1fecec90b26247c1c2437381660a9c14e82dd06e657141fe84352b4e147486c4373854e43c42c6906f08ee18a41c241a9818a01bc1188285054a0a9c14e81a906e6132a1d5c33d1e110dce02181c309d6502c19ed1ad2b0a074c8ac96fd12e603bc28a851d0e12329c91141a9899613ac17280ed0756132423496fb02d610cc7b740c580de08c414282a5054e0a7413281a9067a1b8c16d80b31d921b44ad783730dc60314784437381b603ac01f92f1281e54949bf84a70f62051421f8441094638243bb837313ba08242cf89da8eef551ca13433d850a0cf4265958504ca4b3c769870509020da411e85b901b6509c5a193bb0cea2e6c5a68f7d17be47bc5484775940a0ef46f58d43163a37f2240c51b08922b9411e85b901b6551c2cd9026867b00fc9788ae32a4a4dfc2539237028a41ac4678703259d06a60378231050a0a94153829d01b606a41c084810dc60b6c0598ec90da20cf423a84c3084210e421884a720c246b425196031251129e01f92f118650cf60e1846911a63c248549133067912062658285038611a427583ab2b0a0b9426491e12df61abcb7e8973114e54e438443ab81d63814a0541a9854e036ca3e83370fae46cc19a847720c2004c769850f0842146c100892880df08c415282a7053a01bc0d483ab09020e24226973915ba08f450f847508420d3ca39877728ca167c41f4481850a0b6c3ba91ad07020da4b9c82db04ca08f43ee858f1f4a481c2a084810ca210ec1a7812d094d1f768d6973901b61f747bf91810fd3582c78447dda08a36cc78787e91eb51dd6b9c930d007e503c97891811efe4c84b5143ab83525ce415383ab0eea1f5c4c392af210e2d823bac3ab03520a1416d823124ae1dd21d5c1a9054a5ce415391eb0fae261c9578f2e835301bc1188285054a0a9c14e8265047a16e40d483ab0fba22e41c4844d28e646b4ac281c3235211a4381915d215a1454b7e47dda0c20da41c095d3047a16e406d87dd170a36dc8258f5f1e261fa65de8ae88fbb3ba43ee903d1b66052c8ea47dd961e4acca1f8bae87570da411e85b9050a099406d809101d603b41d587dd1a920e242268475195e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c10a9271128e3642162c46906b60cfc1c081a99a920ec427d417984e208f40bc8d8f1da603240d495290a2a4bd41d541a99b1e0324ac281c325764a7423b891508961c1427b84a507ae0b120bcc1c304e2075411e809101d602940538107004a06a402481551cda10541ee83db2bce46a40bc8721020a385220ace6d16350b1625d81050b3506a6aa4814108ed05960b2829d054e0a940378271035210541b48387071207ec265823d0b72099406d80ed26fe00fca079185100a066c02c843d0a525a243f288dd11c2339c1628a5506650b1613282c4882b01bc13881a904ca0a9c1b991eb03f708f42dc92ba82cb06a496787052ba6099414e82a700de09c426481652b0a3b4c0fd83fd86d234ba0fdc48106e50596967870303aa54940fd8387071200fca0784a702ca10f456d41fba59e1c1cae981c303f60dfc1b9c98706e50dfea0790a12a0e1e5488641a9854e0a94037823103522b742268271047a0dfc8dc847b08ea132c46e834f228a3f2c73f437f84ca036c8dc84cb1da106a611e85b904e206a46c78ed30192032c1bf80c50a2a0eae100911486ff09941adc0db1ac907ee11e85b908523caa0d4c23d0b7209c4132807e818b0d8c234836680ff036c6b28ee51e82364c7f18b1d06d2041428d803f070602c2037c2a5054e0994142823100de01fc16d80b3018a06a41ad838906fe07ecb0583cd1e1107ee8f485ed03060e2419691ad01660b6c71c81fb11c6083a0fdd1e9047a2d441f284a523ee07ea1bfc36905b609941bf82c486b747a4957835b2c1644ea1add1e9050a4abc05982db04ca036c3ca835b06ff481c89d435b921a4b8c2ab420f8db21b3c2d5906e835347a456e81a9070e0e2419f83db079e1e541078b5105fe1fcc4138b51047a07ec51a91830445083e1b482c4835347a41d880db255e083c6a489870351083e8f492af261a0f6c7c441fb951a33240f58b14818b01bc03f91e9016608c414282a5054e031423d847503f60ff41c283e9086a3e920fdd1e908ea108423d836920c20a1413280db070207ec3718b432776382429684e9041a083a0fdd1e908f60e041968475084202cc8d69061050a0b6c06d81fb0db21b3c2d583cd0942238cb3b42c3840e3e620fdc3e52c1624a20b1c7e907c90316142807f00de47a416d86b3076208c41538265261a031423d847506d20e1421a8fa5270e2e94938937322590316142807f05b608c4986806f089a0a948f482a707b60f3c1ec847b08ea0e0489f80a7014a47a4b5180c51c72066c7f9895f287624ba062d56d0b7a30cc225810d02d901fe0378231054a0a9c14e816300fe03120efc3890343261c95781a8818b0ec4142826501b60b940628d490712261c0d492af235a56149678ed31b1e1c1438180c903424bbc16a41a983523c6c7a68ae91b4506a67798ebd28de35a2062c28505ca5614132823d018a1d240ef85ed03524abc9d584c5065e0e1c1ab81d32df6104c208802503f644f20d4c5ed047a46b40d4958507ca533c2c3870d0e1e112422392af09320cb420a41df847a46b4172895b03534bd42a0852128221ab2062c2e5055a46b4ac2906101b6070cae992cf1da6363c1eb83cb0e0a1c0c16a81d32dfa15c428a80c503420da419780ef01e20eac0d48bbd03be3aec76c8f0326e6153c18a8ee283bf2134106879f0f8e077c7b68ae91b95077e33a962127363cea0d4c23d03522f1c7938d6b1cea3ca476e86ef0296167452041a9841a2bcc81a8fc120ba3dac757879f062a01cc29d81de834354a4b6f40c581b603141b49426818b54a42ab407f850a08f407580ed014a029c172807f0712261c0628749034225049d584971c09068638d940d0b350316ae984a50976166a03fc28505ca029c05280ed01d609941ed83cf07b2468c279807f255e17b45a88369070e0cb41aa83570b1a024411e80db0bba33a401280c512de2ef4470407f84ca0a1407683d909e60b941e791a307b6029c05280eb058601fc1c3832d06aa0d5c2c685dd19d20d6a03fc0ed09e60b948d183211a460b140d0850f0a26551c8469563067e1c543ca81a90dea01fa161c0ed09e603ac13282c305890d6e8298f1904123e4a161c32106d2551c19f835b1c75068611e80ed09e61d2417280eb058a551c19f843b06fe10f461982c306b606821bfd547067e08f427987490c560d6e2df81a8858b036ca1341a9a08240f456e8beb06fe2bea0b1c06f04620a1415282a7053a11340b19585235a06a402182c5143e11ec23a9223070a0d3c17296fb098a50b41f480210b1e52bc216433d867a3c6c2c1820715d235ea19ecf1b0b062ba469e42c59b1e032c0648ed3038646b4ac2823d05ca10cc25284bb09d60cf416a95f7092a1484012922306b63fec2348d9b0b3506a68d6958520c20a14132823d01b60b9415681a9106e4784b7d86af2c1612841eb84bb0e9211ec23a8a1b06d20cbc196838108421044218850721963fcc2c2806d0bc6151c1d582c5177a10fc274cd67126a3bea21fc84d041a1e7c44d874d15d2430c6d642c5887e2f1c77f8f271cea3ca47838edd06260b1221fc1cb041a40a47e08eaf1272371a1d5cc1f041f37ac6a18ae91bf906a614282e52b0a08f40d48749098a11ec23a832d0702083c386870f0582112c80985dd11b506a614282e52b0a418411e80db0386) (ReplayFast.packedGroup 6 0x8e407580ed0556016c515810705260a544558165057e029c0128c41058a0114177896d2e4a17b2022cd49008a0ec406d82d285df11d41ab847a85a70414052942f1e363582162c3db07b21bb215fc05b05560a4c4558165016200fc4b882bf07120cf215fc44d2e590aee55484e514b105968f482dd12e201fa097ce8d1dc1016e1558913292a016cad78ad11fb9016e02d91e92e51016e489805b2e5102961628ee080b708f416e95648093015403782bf04720a8c39b82df0d4a08c407580ed00b6075415d8107263630cc4ac865b025e47a405280a70596239c2de8049090d04be32d844d0b7e04bc288851d03aa1cdc048823d2a4a1db456d86e505de11ac2368437094a366c4fb96b880b70b7c352873702ca56bc64a865f00b60b2c4c38389099a0b4a02dd5af05be0244a92937f00b6051401f8c33130e0e240aa816b156213344a1416585be1a940b291e906b6163c56e823d298e11345b3435ba3d21cdc37284a5298e0ce6226963c82cb0b7c3528cdf29ee47840b242cb87b634da15fc05500de08e411880eb01da0b7c15586a52d52525415f86e3253e5ce4a7d9729067211448bf42bf8556525416f86a505960ce41ad87050e2a44fc15f83d907a6261c1c485451282479a1adc29929f6074c8a04339ab5e0b7c02d803f130e0e2452382d39286598a165c2cb2e51016e978805a859747a416e8165a98e01fe11e956480b702c4041953280ab08e4085816503aa0244037807f046203ac076810705960294053802506720a8caf8969721924c6c5d589590a2e147430c80550e424234ab182d302aa066c02d835b130e0e2470a435ba81e1e541fe835e867301bc0b2810b00fe0b2c19c835a867b279c7ee42cb80de0594085807f067203b4075823105960a8c5d58055098e1f947ef42cb85560b2c14994d28673024492295d3259e0aac390829318660554a83898707120b2c25d8e1485970e244c3823d0b7241241b9407f80de042c0b281d5047a01fc05280a705960a8c3458683046203ac07686272636041c5d58be30d5200941ae82d3033623d4239968b020a25c455742cb80fe01bc085816505560a4c61980eb01da02244b883b103be0f6c58d407f889a01bc085807f12e208f42dc84b128c22afc7f1407f92e208f42dc807e82cb042c0b28fdd035334bc0d0cd9306fa3f820b2c06f047a05945ea89130b720ec41ed81de82cb01bc085828b1226059415082a3292a06848a082990e0a11dc1658385067e06a2165c3d923525ca20d0c07f2e510596085891300de05940d082158762077e082835283433524226823d01b608e4155868b020a01fc2589461157e45dc47041658216244c03780db281e059405283d9047208c407580ed05564c94214844d156e335458d85612a4e0b2a0b2c03f2a4a4dfc058808104720aac619814508da47aa085cbd500df05940378271054e0a740859585235a08c41d581df2b5e06841c4833d079a0f5c71c937d0ec6111c7ec41a1ab5e099406d821507620ce46a481a0867356bca4d92af00264a746c14215ab5e46b4132823d01b608546a48987255e0dfa0efc06f02ca042c1d59585016609c4153829d03be47a419c8363070a5a4c36b928286c716cc1c083d720da199c3c6937d08950ce68f487d683bf1134037816502160eac05982a5054e0a7411e876d03be0ce419e83852e8211d450f960f1b02283ca39433d847a46b42a0934116110ce614e82a7054a01bc0b280b302160eac0ef87d6842b150419c80151611077e11e876d2e723b4c649974108d24c246cd8c7e82f3363c7ce9114821705940378271054a0a9c13280db02f20ec48f480a5014e042c1ed8d4903be01bc0ea82a70fae03ac076833c8217029c05291e90dda12941ec810b0712261c95796688217075423d8475070a32bc085417982ca02cc0378271053a099411e817906c654949bf876d26be45341318231253e0b4ca11937b123a00fc3ca838904290dfe7ac8f0d15d236c21b1c17900de09c41fe816500de09c40bc86ed2b5e02cc15380ed255e099406d8363130e509a1b1c0db06fe1dda0bcc165016601bc13882a7053a099411e81792a4a4dfc3b6935f229a098c118929f28460b4c9bd803f123a04143ca8215070a5d0462d8352842b036c1b18d6482f305940378271054e0a7413280db0dda05e423d847506d208c407580ed042a352465789c512ae35e45748ee4842b503c63b84a682f3070c37380eb020d05960b2806f04e20a94153826502f208547ee83fd255d0d6e05380a503aa3f7495785ed070e16f4085c357004a042c61942158386574c96784bb0e0a1d8c10a9585088e0b5e1fe958501b62b4c5728d94842b12941ec8389130e166a0bcc179054e11d420a835b05ae0da411e82a50e9208c40b283b100de09c414e826501b610b46a48385086a0d3c8fe92272d3e0852216c0db08530e046b2441586b601bc1d5c27125750d6e16b817902ca01bc0ea82a701d603b405280a7067b041c012847506ae391a16bc1790fad0b1679e8ae91b2108567ba833d05ae4e2c6b04179846205940378271054a0a9c14e8265047a070c0bc8469042a4aec97a915d06b50856037829d054e0a940b2823102f211a40e1907706d2113413881d504ca036c04880eb014e041c0128045058a163c1ee83db235235241c28721067e)) (q (ReplayFast.packedGroup 6 0x4d3c4a540d181a2468224bc7390bf5125689a8446890f0394b2f89aa89032624182431b8e0a0c6a070c1bd01c111ce19a83370a1a5b8a228c5150a1e495460944499cc608fa21fc2a708ed07ee38a871d1bde56d40fd44338d12500a216cf491d6e09a479b4429a5d64c6a20ad0c925b24a021fec38706690eae22e861a875306dc462437f8bae53e21b9c13708ae4a2a1b1c1b908b24e8a1aec0bb0b8e202a1adc4a529810d060db806108c21cbc92d91b0867b02f486283410ed50cb61ce83e124da3b9c19686a6867315fcb214323a1d2008a177c25b04ba007c6a342d7a5122fc2169cdd11bba08246e642c5a5a6505215fd0331f450aee8058ffd0772401a12ac3bf2cb507ee383951882f31c2414a88de82db09dc40c4165813626e20a2c26b2835016621b80588217067437440e996ea2c945b593751365032e39686c2814b1cec26085b32e31008e0658023046203a40528ce1253a03be13e8f32814b008c09380a501d35b2401140cb824e008a064c5c7285502c62c48200814b08c48d6802304e609f488a8ce12c5501be6c38fb506f63eaa02dcdd3187e3792022cb9b08c228a2011c06f0162008c02d91e9008a11340528971110d02961458c952be2091c6354045808a008c11c80b100b608c4037897123d22b7411e91dd16cd01fe39b8fd72e1631aa02dc045004602c4118823900de016c226807f071225c422695af047a029425284c3110e1a8c64a8c6b0cbe163c4f289f0814b08f437685412d1d01fe11c844d2b5e01fc4b8844d13ce32549be865f094a248a03fc231047208f44b88abb15ae29948f88aa680b7011401180b1046208e48d6806f047a016c03f80a50b1e1db4077891312da032c06484c28197244c0658f7f1d25032e35184a1093e582cb8240c981920a8ca4e40c98dae08f41558475052a3a4446c85b71c5e5562052cadd0dda1294052897102da2aea052c23d12e2451415d937680ff08f406d81c32b5e5ce4769946908d205e49af8e4922ba236414a89131ac9016e0228023046208e4037805b2576163c4b880ca80b7008c0588045046208e4037823d2b5e5ce476981790d9a392446c8cdf2bea0aaa011c10b089a01bc022823905be032411880b100b646b4ac280e907120e1c196802300fe029425284bf028a325432f91f72029008e22682df0d4a1b642d5855902ca0a8c32d969718a232a40118e6482cb113415590d70bd902960378045047203a41b480b10462016c0528ac8828b113415581450bd901fe196844d0d4a0f94a74807f055617b412b8255214e4a6c1d1841c81d3042c058806f008a08e416f80c90462016c8d681fb02ca03a422689e7192a197c4f684cc83f7113435286d90b5616cc0fd81d524220aac85c8a470ab2435a0fdc44d05aa074c90882ab292a291a0b2c23901d22b22085c16500de011411c80b102161b8ca638e33247e4f840b98e81040e39c20b2c06f008a08e406482310162016c56e823d16ce163c644816327c212947e240c980de011411c82310162016c0648369014a05920c3c18719e5029683080db0c5e28cc0d48e330096153ca4180a50ed20a1c43d82ab0cde241cb4c8f1482cb46b411e81650b1e1b6456e8b67089a0e241c3854111f216dca7a94fd0afe3a443ca8617055505961b486b320c2036c16f82ad0d4a05940b6844d1dd23c249dd8b4327c2582c29686ef0eea3eda0b6cadd06d208f406d8b670fd21dd20b2cabb15423f54a1d84a529d245f2064c0450162059436786d90b1e032403782390462016c11e94c714664f84719816d014629e20b6ce330352531c16f8add0b1e0df4051816c83533a8c826826d1e2105b611e8a71227616fc66f82bd05550596064806f008a042e11c80e9a98e4f8478440c980de011411c82310162016c064858f019708f442589ef096627a2064c06f008a08e411880b100b6561411c82df0d4a08c411e80c913ce53a42528fd5174e167c42540c985be1a9456e823d16ce3c249f0807f094a4074a30407fa27e53a49ef405ba35a561483080db038656bc8f4973905ba363c7698d1b05be032c074810701920da4a34828700b601fa064ced31b1e03241d4833521b6366c5b041078bb60312074c6d1047a143c91396fd1d92337c07494fc81630114037810b016225c411c82312576041c22681a8820f163c077cadd047a2d9a058c0b1008a08e4037810b12e2363c0658ed303860a2cac2810722ce0aac0b28389070e0cbc7d782d72c6a03ba0b2c3b101b60da47cb838106a5041e08392452ba63f74155972115c90516aea9494820f363c0658ed3047a4aec97a80c519aa2aba074c295055502c6022810b03f5029e15c8f08814b18bc519804b01d1016e3178a33009601943b0907b2af22b9c80f405595ca2432024cf5f1b6e2ba4789404580de036c02a8049008a19bc11c82a30e6e08c407580ed00b60ec4a8882c52e12244c6a481050646029202dc0ed01d61cdc11e937f014e016c98d89590eda3f5a02dc0ed00b64dfc04889130162020408386a522864a7c6354107847a05b435181052c261ed42528339071102c6489937f2a4a30cc0a28caf020a4b72053d37f2a4a03b40758737047a56bc16e84d722ce1a0c0a28c33115605b4b2886a51f9229dc635405b8e6e00fc05891851a96135c99092a0808b0124145805500de) (q (ReplayFast.packedGroup 6 0x109235acc9106f600bc2f288a9013e30da32ac04b005e14bc2a7837b1fdd076e0ed80910a92083463441db83b6112c61845cf83fe328a2b9cc3b0896076a2a4cc9f19951236217936e884711b41c34419891a3f32178c04b066219d4178433186fa49ca178d09f120d01d62178074808f14cc301802b0eae240c3c386b90d6a1fe440187fb0efe011a03ec31500fa499a15bc48f066101d620c801f2b7d011e21181af0f8e05140ac89010c0603dc0e88039062222fc17882b70aee219c02387970a9225e2023c04700ea1d2a178c65505e204d407b81d100720c443f187e70fc21f64451818f11061c5ca1880c10a92179c2b9821d0b9d232e23e841c91530decb0e47978f2e22a4a1847578eae5a1a45cd11d2c16573c76348ab8662573c88e48a7809600bc1bd8c370b3e50ba246c48d1dc1226e75296ff1ce11dd63ba8e710056359a3bdc5790ef5223e0aa911e90a344fc64a478d8a4e42bc2bd86ea8d9b0f6405745d9ab0e201400980151f51168e29b882b112a168a1a6c79f0f4a1d34442834d0a0622ea080c6cd205e0ed4804888f1e2240bc1d89323007e343c82685d9207e51f4854836907021e3475194eb020203fc428478d9b6a407c026802d03960c54203879f0e9a48dc7c6807d0e961e3421090c31eb917664479323209a3c4429b83b123d60da42ec8ea3035236d40a5871f806e101c982871f0f4d176668796c88b47168c2ec488fa05e0ee48224851986602aa425c26d0a661804af1882b112a5c0241fc7a5110a1e9c01b826d0c022eb422346cd8d9a3942291c51d0a45126e36f849a819f0084067462f862e18ba2edc19d0bb51496297955e87ef14941fb42c78e060b1a058c0b12381163638a858c902716048aa440d847a1032091c44b024517a62f4972685631444a0942af855e0ac23eec44d1df1140629585008f7b137c51e46e985f658ba315c265198515862a192588a47149429143f78a2e0fda163c70f058d094622596c882c30c64a744111835e06c40d9897e820f041c26083a1262604440b0825119bd05861d081070b6616040e98161211e11da12ccf11296e3bea128c2270b024a7c3ee4161881a130444f873b020e044411f9313044e1c22088c4c10ac1041e92681910982227c2d9858103a6041c374911d0b0207fc833840d03d2163cb3e81112b061fac3f687df0f6e46ec109809b13450446b3e8aff1352026c0b04107820e0f34206808a820f130444f840d047e0e84260840d020e0f841c0832f249a06540c981d303ea4b5c26083a11f9e49340c981910e7611a423785b32626094409382590222089cb724259881a0ae412c864b0455041e94f80832a564fac833810707091586352951f223a1ef446043a1ac360e82128c01f04a24d3446043a1a1fe10342c79411206e15044c383a1217603a21d0c3a1282213c439090370a82261c206858f13662dc49768b788743204c0ca819321fe0f5c1e884c109765044af39037130e20fc3d8856107421c5400c801f292218aa41fc40d0b1e03a2409d0ff081a16042c7890f282240dc2a0898709e6204c1e8870722aa1ec40744837aa3e214220fc42f083d202e84791db08f11036989840d00451f962c093132df91f76100960b0f7b004ca51449ba626313c30a82271fe11036118840d0a7e504424d940317d1126e31f81d30a7e1cdc2c086c709362fa4100801f0546553a3ddc73b08d2378a3dcc541274d1ed66fd904e8f1b03c407c912920711dde1d983ec8eeb00b401b8d54890f06fc8f284868e37009c05490608e331c64788852f1de11c66298853d20111bbe1048e828dd3326488e901107c91b9e1b78e870db74e3443146d79a862a1c72846cd877a40ba362d4351e291b0e82d8e6702e63ac2354d6191e410fde3318fb082cb05941fb469996ca50a45e642cf8b5e40b41674667956a264c556923d156518be0e893608c570e2471a45a18ff216843fd437986f214d487c44a78e0a1c3438a84a6889731cc2258cd12a42049c1d8826509b9112e3858197089613dc1ec9520889718ac31781a50e3200f423d847507024e54225462f832e1c2c4098d030c561c6401e95c12e7a17b2315c2a7024d18a6990808a849319bcb4c4007800e2b9a0aec6990492057230cc1210835185e4e491f7135117765498bdd17c2478c4e745db8336067c68545d7992231cc68789f5183110a63e184288b7b3d1c1068df88b370a2c469859b124a2414b1544e98afe13a22ddc1af2a09033e2938e63019d166e6a588e48b271a0c23b458d8e0a0a544ac44478c0218c20bec743047a0074223817d0b5a1b742d3921082fb111c11e90ff2612261c4d98b7916c22c9450c817d054e2aba223cae50e86204c0cb823d003a111c2d685a70d9a17dc8374447a366111c2644587965e5a6c5934447a1fe161c3a19359047a35bc5728813032606442c794a116ee08f44d784a5088e123c2c68b60888f08cc223458dac1a19d472a4447888e1c345bc8b251432128c362960b0cea4e847cd4587a612261a2c1c3cd236515f62be85ba8aaf007c00981f501a514862a18d228a370de493845078a9e14c4016804b0ad621e411f8767216913ee015826d270513a62a083cd0b6d1396132891302471c4409143dd9ade0f743719252898f1b8c1eb85b889874264a4a44a78e1219fc92a90c6893f) (ReplayFast.packedGroup 6 0x1c21448d5800e5aa20a1c0070285022600380888d63001c35842bd800e0af2469c00717ed233e0039450824b001c0924627800e189a465c0072d3d231e00394d6917b001cb4a42c7800e0b1a2b0c0070ac1229600395a69143001c8ab4883800e5af2437c0072ca1200e00391fc8fcf001cb5947e5800e23ea3f1c0072c591f86003967e8fb7001c68347d5800e41ba3e7c0072a811f0e0038d0a848b001c12247ab800e2f023cbc007228d1e4e0038c4a8f0f001c7644781800e33ba3bfc0071d091d5e0038df08e3b001c66f4717800e313a389c00718a11c2e0038c828e13001c65d46f9800e30ca125c00704950a2600382888ab3001c2ac42d1800e0b4233fc0070cfd15ee003857a8933001c24c46b9800e236a34dc00711b119ce00392288c5b001c463460f800e22f22ebc0071149173e00393488b97001c3e74579800e1f0a2b9c0070f55159e00387088357001c0d54549800e3b5a283c15b1a0113861be9486890f026c4d9444b817a121a223cbd317c258045a5443fa32233345eb441f93262ad454d892b14b5103e0db91f885f75cfc8a142f9835e52aa17bc2a5024e094c17542f5845e2972175c3091d1d0ace0938e8e855f18ec321852684ab049c129954b0c923a9a129ca29023a2ae210ec1370e6a114ca77421b945a094a10cc007085e24ca0f8c40d015d07be12a90310766411a0f6c3cf2b45077645093148047001c01141a79c5a3bbc1068ff4834b01843c287730c1e4a2a0cfc11d1fd2560a0cbc8cb0731057e30080f9275103ce0db9179251502fe1bd904a80cf1f141c240278f4a2214223400798e6069400385430ae60bdc17d833b1a46004c38b81fd004e310c0f78c9e804f081c2a481ef1959001e68e8d0f1832067c6398787004e00b4225800706ea019c05f80f304d2315c9c08cb481e732442a781d90f3e1e943d0888510ea159c07981a518ae338c67e856f085e10fa079c573034a32440e683170c0218b443385912936345a05fcc910a9e1e1cad087a110ea159c874840e80cf001c1ba8c731922012c3c380270aca19cc03380bf04da5684031879f20f61de4079857329c60692079c573034a1c740d382f514224864a0e815f149902fe0338673000e1594337837518e632440258787004e15cc0d2871d034e0be417d82f5017e03cc90c82ab13c629341328063283a057e3f98827230628dc19b81970f6103ce2b282f5142102fe2b981a518ae4a549fa40678ce6001c2b2866f18e6112c226802d19221e1c0138573034a0be417a8061055609940ec879f20f62b9c3bc813500ce33cc05f81eb278e0bdc17d85ce817f0bdc17a8b03047a2682033cc91005a07643cf907b0ef22b9c3e387a90ce6012c2a782f5029203cc30180f7028a02fc15983050fd61f7c0af82190436019a0afc1d90f3e1f1c0a287a5110a482c24140bf99220734433874b03ba172c0f8869b02be02fc5fe897881e70524648802d03b21e7c83d8ae7026a1de43d288850ce219cc025854f039a0bac17a94010fb61f543ec87c10fd60c1415981ed083e0abc37f821d01e642943c9441f9922073417588670b9608840c6886f0d2618ca0f6cc91039a086c15781ed10cd0ace49b823d11a90abe17585ff0c0221bc602931d17fd001e639844b089a00b4648804b0f0e001c20f81d880cf324460182ae800f0be417a826504da09a498582f51922012c2a7802d0ae60bdc17d80070ad6141c43c85e50ece30dca368067036e04d40a787810f061f543ef87ef051e0bfc37c82b315f9112e648854f05f20bd4681956f06fa19d426c82650555067e0cf8c190ae60694694844b0e261c2ca3e86e509c2317c62e86bd16f11386648804b18e61e1c13695a1083f251c3d080db10ea3004207c5e525fd067e6398787004e067c681837d1831067e2b981a51a52112c648854f039a51f420f840f18ba34b46108cf52b420dd418a85750f3e067c43386011a49103e2b981a51a520bdc17d840f261a175a207c41f0ae60694694844b06ea067c2078d2718be33e430095a12662302a20fc573034a0f3c19b440f8d7a112c648854f033e103c67884fb18a9103e64881cd081e33f20cfc713033e06942b9947d09421c740d3833b19c61ec42868511083d009e63987570d7206942b9871d0e1617ec2c181a50082315c385871d0bf64c4c3c38027192207343bf8cb504ce03dc0ec87a909c2153c3cb8c25182a303430183150af21e723cbcc91039a34746518ceb0c0601f2270c1a5007e13823c3c53126651dfe0d2803f002a0bdc17c825b04e215223abc6b90b1e4fd238bc1a5007e004c17b82fb041a08240fe8c2a832f06943858197079613da21fc573087d1ae60d2803f21d24bfa03ec57900f9195629d85d984da1c7a0b7c31500e605ba2ebcc23041230322b9c3690bb215cc132930101b6175a2b9c5d905ea15cc1748cbe8ae70be417a82ab0e260bdc2b982df18d515ce2b981a50e260bdc38582f526460b7c37545d98ae64c840d24573987643a498093131946081c63941db879617620d2c5730caa076c0d2819705f6302435c8c230fca081c60646b98caa302410685728d6b14bc93046558ae631b4648804b19a200bc0ed82f905ea343c1bd86b501b61954032866f0ed2200c155826504fa09fc4a38c491206320235accd118da076c68786b505f6)))) (q (q (ReplayFast.packedGroup 6 0x17941b48a832a122a2422c8363295a543c8d7852d21360812200c0cd15221cbc650898e816b02d4066823e816b2a3c4ef80b5151a108c54840b5816a100454140b5819a263c0db8a910e5643fc44f844d094a0a941508a6114d6147ca2b8a7f0ede207c445809f0b3e0394b9a83c7016a16fc1c587b08a3f2a44a6490bb152622dc5454401819a263c0db8a910e5602f42e2879114fe53242004423854a0a84530945914d5100693a8a92875f08ec5394357875e2a3c548823b14e603344c7835714f50ebe53d83af14e62a44066898f054229ac84489de875f03344c78a7b15220d5e1a089de85130e2c8d14025804a104c60340cd846203320c1c5890cfd03361d78401047a2a3c39989df0372060c8ce8a8d0fda22640668a7f264a59048f484a515164a1454940cd8802277c0dc823d151e46743f8888d0fde20e43a0859f115e55fc54186fd0b7e033496783ff2c22113419f92e11511060e4ef8401030629fca1d828908ba29ea144c23d151e167c20089df037222bca1d8e131506114c2df960f1511060e144818314f50a264ef89170801060e200823d151e1ccc4ef81b911ae0c143f9886103062a2409b845329764beca778a9315160a245304183880208f4547873313be06e418287f1111a1fcc413886111ae11b4211838903060cfc1ab832f1506171465991f707de2a4c252838b242a3834b0a8a8a875f100411e8a8f0e66277c0dc8a910a3e17ac2b1855f075e0c143f988610ba2513454645d1880208f4547873313be06e418287ef06d223bc47980db038647a4549859d0d2646a4279870708d22a2426987510ba20e042e295c515051a4e25284bb24022a2a2e8c1b9060a1fbc41c87830fd60bb422c865306c604dc8d794ad10da189498b804d0d2653b21d7c51f14fe174454689df08022a4411e8a8f0e6606e42cf83051c261fbc2df85c510722a0c1d795232b89088e111943a8bd7277c2008a91047a2a3c2f58a8d04465c4a2f5c51f1522277c200823d151e1ccc0dc83050fde1fc4451888d2a1e45d41d745d19522277c200823d151e1ccc0dc83050fe62184a26451f93be1004548823d151e29ec2b284612e2514665658dbd17bd12662ce8eb8880308e41188a72875f0ebca84823115050ebe1188a8882f308140268d5e82d311a4967413d8cbe1784866834f080204f424c95de82c30ae40bc408d811a23fc8f4801d09821cec1d785b109ee06440b0832f2cae522486a95db0a3219f4355812d27e21b0a0b0c3af011a1cec2609205002616c429083e509ee064447f91e9003a576c91594db0ba6174428c816902c219f21d7d61b011a1a2445c8521240a11dc009801511f618ec13f808d11fe47a400e84c10e7613dc0c88193032a0ebc28f85eb0b560f34622901116d117ae260873b0bd6239437543af886a10bc3c6812d0ab256dc1d787e507c923ee04688b90d1211dc47f84332992165a45cc08d11fe10cc34491e9003a53249268193117249548ff946891730e0404688ff086613048f4827f11f6041c45c86c291f747a447f808d0c7649340ca94c9113b007411f8e6318f51aae04694c90d56446416f46c3865e42041f246ab811a23fc90296570c951aa66eb82071d011a6637685dfadda1b92165d11112b10b0e4268af284573abc73a820d1bb504e67548dd9041a39ca046c73b098213dc0ca822b0272099447f91e9003a5324359808d0b560f6c11f890f020e177c293827d0bfa08fc10b906105961a6475386a9109a1e7c83d82c31a9a1de470142c382e60b0a354cdf302e63c9234cd0610a5a18cc44e87a9109a24c2165c6a926761b0a046c73b098213dc0ca822b027223fc8f4801d29921bb43728c1305b61a841658203191602341f2451f97da5772165c5df047d08aea8d95da827347a400e84c129921cec34c83cd07b616c427884f70322064c0ca813905960cbcb2b83810456041c36782df011e3b1496b42cb8d3247a41e686ab0b62163c16594c911f62abc5928a1916e226cca9a811d02b6026c28f48fb8e76130427b819509e223fca6491e908d60cec07480111f9104e639d84c10d3213c422685b10596532447d82ab08d62abc5928a1916ea04e4a7948fb8e76130427894c928d121564c98a9f156a4cbc55646998982183e39d88fa859723fc8f4801d09821cec1b482cb0676005434c86e5192e304c352860f249a064c96846998e76130427b8195032616c4a6491e911fe0da40838d2305960074799823f05be177c42a44418d3208fa165c4c10e76532448782df0d4a1b941e691e90b6208fc83384f7032a0644278844d0b560b2c1b488ff003a041ca9995a50bbe149c2bc82ab09ae2414a2a844104b209b453a81a906ea3a722efc5df0459243e8f484c129921cec37694891bde08fc27b8195020e08b2482caa313322b2c4f5965515310ad60ac82b491ff53242d984c10a861cec37286a5192e143c8f484f72456065447f8c9918f523fe1f2911d1e1123ee37286a50dda532416f48f5a2e600b466d48e793322b2c551932f158123961d783e491c7047474748e18dbe233a3ddcdfd07863d7a003c0070f751e36003878c91bf001c4bd459b800e166a253c007094d2376003948a89cb001c27242d7800e0b5a107c007041d1c46003871080ff001c03f4179800e05e246dc0071c4523660038a2a8853) (ReplayFast.packedGroup 6 0x43615b8d191a2207c46728075043a33fc61e8017078614d4309832109a6133c246842f021a4d5c2488ced07c63dc45cf836909d613b43cb41f1987a005c01a836d03e10ade688821d19fe30f40e180170a5e01d461e82b719da3dc41bd8c1a856f0f442bf9407003e581210ecc3d002e01d4ac9882f106220543ff88b11a32087415b82c9076e33b42bf8b0a85930fb468842b7838630f210ec3b1072a33b41e881c2802f30f403a801706d2334c6ad8c5902e6342498483c0802f05b461e8cd318b2005c0e1c1731a11005e00b83d70781005e03a854318b2135484181c32b96005400b8d051836052cacc8cff0c26076c5b4936f19da0b2410e95d9263e58445138982843b01d426a84cf09962e4436e83bd1a31070e03a8c1b0a86574463a8d1119ca0d1440687a922e64c643449403130105b6093828100e904261bb852f0651034640a959681571354269958080eb0d342028c3d00ea346468f82b719a602ac67f8409106a1ea41ec803f09a2100463a884b1a223164660816d18364d2c65b40ab869a101461e82b719a60f6401f84d509a2134c26781db100a0cdc28980ab176a2f445e4841301a102ae15b8cd3069a101461e83d9007e344419b8d1f09aa134c0558bb108d2135cadc8d04815742a41ec803f066e542410e91290156124c08481c30b9d0ade1a68d1f00ea34642998405187a134463a803b082e33fc15b832b0ff242741d78ced07a60e9a15bc41719fe0ec41da8ced056e0824652441780761344204959b1096168c62c8269196e152c660434d9a3e01d468c8d09069a334c1df959d10a61ffc20b434d9a1201d468c8d1f0d7a101461e84d509a600fc2118c5908c60cdc63a826d1a22114c682838118363394ad0804d0699118e1d883cf109e33b2229cc1b0cea134c267837d08c621144218877112e41c2211c40504a230f2202c07507830f0468c440189aa134c267805f171e2e5c1fed50917250f061068c74874f123c5ca41f18846100203acd1f03e2160c1d38cd30a720da461e8f7119da01d41e88d0907821acc28f4075806a344403a84051a0901d61b4803522d633fc29c8f7119da344401a84530ba233943598075078234221d3c58306d207c468f83a7070230f46888c1b19ca0d1440688070f5220541fe93fb18b2568463a43fd87620f341ca8cec874f160c0f88d1f187a0e9c1d883cd07ae0cbc6768d09072a205c418840902e633fc9ca8c58874f34140f88c3d0a82160c68f83a719da01cc1fe86751a210ff61b484d509a2134c26784631082210c84e88972b620e6c65284fd0a12121449f43a79a0a07c461e85410b06347c26884d3099e15fc27487b9047a1ce400e8d11242219d41fe85eb2bb20e9c1a78be48bd72ea404f89d287fb15041fe45838bd6334c2c18d1f0a7212e40f88c3c8b07160c676440589a6133c20245eb83e2150461e85eb261234222f5d5c302e631622c1c1f11a3e30f42f5858319a517ae68885d10d660f0468486e31981174628f8d0907a200d42298ce50ba21ffc4568c1a8ba3134c2678831108a102467f80751a0a19d41bb84628a3f33040b98c6f18b10f0626884cf1c2e0f043fe44b9876e0e5440893f888a70db4b438423a1660d12202c3770c6a5a1a1d9c53b107d07c60f88d1f2642334c6888c751836397c1bd8c6118b107c69908ced19a607c465295b1102e214c20284230d660ecc68483dd19810ece26884cf076612e2211c5b907620f541ed8ca519da334cad8909d0ff2105e4858c74880b4c846698d1103e2329411e840319da56c484e87f9198235bc93e8d090eee3162201c23d07aa02ba0f8d29f081a02442c786ff09aa13440c2818d0dee10140f883d520ce100c4e0910b177d1016119929e8807547c2068d6f2345100629a8cb0868f1354269804d06de0d1a1d7c3b52b2d0dce8d6808e86af0ba408240ab815644a2171c7bb1e95088e35e8482843b321c20b40b5a55608fa04ccea72e6e55a2049c09314e60aa405a4093819a263c4ef81b705fe1fbc3f987830ee6203c10e809314f601841b98a89218a038c5418099013a29fa04cc0b508d6586c85d8e0715262a2c2019498812703344c7821d0126542454180bd13be06dc8fa4093816a0874066898f13be06dc17f87ed11321fcc544835b13be04dc05a846f101e1e3c33788ef11e603344c78223249e024c04c8a7f2cae2a4cade872909762a2c0ad966f29321a5436093b3250e04542029093239e18c2111c0cd21ba263a10ec21d14c20a9c05a421d93be03344c78a8d122e29ec39a81b705fe1fc4446821d0b1e0b8c5448223016a197c066898f11ae57341a781a321ea2a3c1ab945f152616fc39b92150acd0b8e4ef8453287508764ef80cd131e06dc17f87f310c2186cb3680cd131e277c0db82ff122e29ec8fb84a50fe2223405a88d70cbe08741718607151e0d5c54987370d4a1b948a8856686af02d465985bf1e890b8e39a80cd131e088e54180bd19410876066898f13be06dc17f87f3122e29ec413878f0fde1f44536826505fa277c05a80cd131e235c093821d023a323459d8a891d1e2a2c252865f05c61a8c39b94e90ace188c31b863d22a2491c8728a8314d62a3c64e833f16a902d605a83af019a263c11180bd0801088e066898f037a2a4439780b504462a341ab83050fde228c41c878313be)) (q (ReplayFast.packedGroup 6 0x67485643d1854a049a0f6c03f03d90f0e35682e4878300b46db43bd9fc61af47ef43b7a86e420406940e78176039c8b7922486d73cd44a24009a60a1e9c00487be84c31b4c2b3413b85723264934851d04c2516c00a813b0df242021a5c2c9199d0cf625b8fe9282900d601a802f007634d2169cf33081a4aea0f5c15903d61e2215dc137036e018419e428d8d12008a06ac7b101aa0a32149c52d0bb109ee33a803704da101c90e87a50a062214890425f83e2599c3ab425d837a4e7211ad5df0c2652e20f7c72f239101160228b6083ab14dc20386bd278504b622a898b08ae2742090c2711221043e016834a81131ae445084310111033e01b84070f3e20ac1369383095e578a053c1ef05750226353856680ab08e413a801b00aa029c1558293019e0224a0185290a7e036c20c81051af2043c9b3804b1e8d043e79688a71eed033e13a80a70c2a34ac00d92ba814f09d400d86150d021cdc15180a680ab09d400d861518ca1cdc3408055014f097cb9f801f0c4d022607680eb01121be202ac2a318c9006e053805507120154053861504f2516c37086df03aa150c090864b019e509412f90c9082a589400a801f0036420c37c83e5076e07c48ed865d2c120e1a067c2790c2a0a8c325405580aa0a8c36f80a70c2a09e4a2d942526220ae4087812d019e2432096c6f91219043e02a863d0dc21b2c36f861504f2097c00a833b26221b5400d80a721925094b1288db0572516c08792b7099a1be41b5410f8d961b7c02a80a704f2432430a94252c4a4c4431e825f002a0cec13d86d50036236c15c80cf06d62bbc4d98a190136052c169405584f2015498882d90555015602a829503e1015636f82350242033c08780a70c2a09e4a2d86e104ba143c20d812d00aa098400f83b707ce22cc16f82031936086c48640558572015211ac6d5021e029c37086df04724adc523861504f2516c14986f927c22432087c0a704f21b8436a86df0d9618540ea866b214e49e40f8810f21321564228841d23460fd411a823d0462178a11ac66b03e2029c93c8279214e42643708615021e10748d183f50d961b543bf80192a5e1b7c3258543019e0fa2053c6e10daa029c8d49433014e0f0430a827928b608d414986f8846b029c36a86e1235208f41e0861504f207541e182612c96005400f801b077a019c11a86e10daa1b7c23a84510cd638bc0f84235846a0b7a1dec6e10daa1b7c365866122a20ef486883e521050f0e15c86df1e11029e13c907f0dbe033c05343c184f24c4416c930e84df10d4452425d8c2a09e43254121819e09e4370861503aa150c090826104ba592c00a801f0c96420c1de83e48243150c30a827903aa048487285432b5a192a090c61504f2150c09081f10d02192a090c61505b2150c0ea8448819f09e436a86cb0c2a0f0416c943704be0f4411f86690242150c067952a824309e41e0943705b2185412f83d1057208fc5b293eb015e0244a2d86e10daa1b2c12083df010a0fb43bf826f09e236ac30c8121025a58fc282426f8c4611346cd885507f60f0c1378c2724de4cbc5b543fb944204741e1826e87db0e2430a827904be516c37086d5070a0af4246812d27d10f4630a8279078250dc9f580af05b20244a2d86e10daa1b2c0ea86231a7e07c487285d50a860f7c04294db025a0f441c2848d07110f46120877f1b3618642268aaf078609bc08e8a1887871f4c3e8878f0f0a1fbca20958314050f0630a8279286e09821dec6d50d9619848a8963e876f18540ea916927d2150c88241fd844a07f21d7d07325950e9e52d8ab31326478c55a4395847a007487240b5ab8a02d21b7c21711ae398a1b6c2272a2d005e00b9404808f005c0234357802e0fea1a6c01722c10d1e00b8696868b005c90f432b802e1e620c7c017031d0b2600b875c856f005c380421d802e21b20f8c6d50d96159a0e1c54f0b410636081858c830b0fe423d40d199420624b3540ab96e612d45bc407580ea02ac39f86810af61a2429f823d003a18dc87287ce815701d4153824a80eb4c842fb873f047a01d42bc82a7054650dc12f4075854e08f411d80af076216c4174835709ca0d4a01ec4291225005e0558ce5007a0344669801700ea05b601f81098702481201ecc1b007a341463a8d1106f605b462c810919fe10bc20d8cb704ce49c2084d59511590346682803d9a2200f4068814b1835034601e80d10072134c267837727aa0422068ccd3007a005c03a84d3099e150c01f80d106d2306c0a5846510822014990905f213a0ec468c959719d900f662c8185002e00f403a84d109a64e5466993ff22ca0f3c60d8ced1a3233fc09383b114963444132879f22e631d20c2c18518b24e5c00b418598b2344460d83770a5e00bc19487f91056063400b807509a2134c63c840b050206120c6c52f005e0ca43fc882b002e1344269890904ca33fc205818581e2418a055cc1b1a2202ac66983470e9a21cc3fc880d0ed201341b7802f0dfe06140c686f7189a01943c88524815702ac068c0750a86348c00b40ab86d2005c01f80750a86306c05593212106417c4038d1907620344676410d8a7e1b4c2d585590a4d005e00b816d18b1005e61e81c3002e0adc68c853500ea087467f8613187a13542688d1103e233940868d0506ee12e4676960526ae123c877834f16e1) (q (ReplayFast.packedGroup 6 0x364c7f0837d1fb912d6996808a8913307411f40098a6e052c004831e884716b42d391db0fb50e461849064870b12d41c8437383725c3c9cc431d8466024a18cc319137608e418e4319863a2e1c22f823b17164b2c43287f506310c765c38a25287e2cba18ccf43165e08bc8f18a7c811704fc04542b18b121222157d04f0d3a083434f4245865e108c89e413f827e008a0fdc2b106dd04fe12286df05161b74b9c853f047a036c09f8689055e4d7c2db876d03f60e0419a9255235a099418e8f9e83f7091436f823d055e0ce436e81fb0f2a1f8429f85b7027e1a2420680550da60e1426a85f51f5e549479942af827e1a2412286df05161b74b9c80550d8e1b4c29f85ab0a5211d411c8596827f091436f828b00aa1b1c369853f081a08f41c383890ab213a429a85ab07b60cbc18c82af218e08e41b9813f055514d61c4823d09d20e1c12286dd2e721b7c0fd87950dbe08e411e87e10bea1b740fd86c70eae14fc2db840d00aa14d414e9321087656ec6ea4535a2ca13ac15590a71f5e54946c1898115a114a605987d508e9091629f823d0a520a2c29a92f52bce09143224535847a4eb2294c23d04fe4eb228bc28b2e310d861af83610a2e567a292cb31173650fc5cb45238ea62722279c4b7249d042e021810a88b30ec40578a0e84bb5b2c529418183623b3405c80bd09e6194c22c856d0fde1fcc12e946700c220e40c09551295910aea0a926b23550e761ce95fc8317020c16b4181907a1dcc215818b0302039228fc4b70f150ef61de8fe480eb08f403a862908ed144e9c9828483bb1ce40ee450d824e309c747450583b2230c0a241c997b614240e444fd87b20cd215dc457057505060a096d689f300bc45444238cc6148a0fec7330845021e04381fc821f00ec08744f383724e62275c5430cf913960c885da87ef14441fb400788de001a0bec08f02f90ac628b82b089ab1474469420f8b66083a052c28b0149134e05e8bb68887237c14243918886483c0c4839110b512660da84b50b3a126437d912489a311349674333866650ea267c46f011d132e7c08df889730c249d0449d8cca3cca1b9c021003e004c8978372892b020ca9544939a7635841068d98892302eca0b91c90ed61bd48d242cba40e4a747f886a5003e0b2a246c53b0a6e413a242c543086511ce9fe80d888cb00a40198d66806b00d46298d630052379a231c737048e159a22ac69905d1114e2a1861507290fee125921086ab2e1c8a28b2e83d743ac3ef81ea86572de4592960116e10c8e8a78c2716e25b1c5bc426b86f600bc29a87af20f6200443983270b3e3002023c26b008d0bc63118022859f056493f42c18b622012149c39f2d75009e013840684c309e430a801b0c9908de0a5837d0525068e1be82f082530df448341258386385a07fc32b0f820882077c6c704c10366077832308aa03fc06c808b0a8253e495183fb070e1c7423a40d98116010467087b92ca60494119929d01b1049676a8237061a049207fc3230116115407784530082150400e80ff0b5217dc2fc908f025218b416741298326068c46e40ff811603fc02085410f720074a0883fb0c3e5abc19b82c1100503be191808b08aa114c02085410f7200741c080ff01de390c1aa81292c8e197ca0895e70c3e1252094c08f025217e419b4129811603fc0208541003a04a42d4857b058319ac1fc827d277904a6847852719c2148a07fc281049503be077845508c616a4191808b0f7223ac2fc8381011e01042a0801d047608cc5e791170ab20b0407f82a71fb103be2318323011611542fc85410082114c1c085a90476007407780ff84962064094921101fe5a0a231c32301161504a0892f529f20f44ac5445586464fec04544538c520c8e128823d06460a049d6445197a6056cb3544498076353a214c039006e5112159d4a70565108e397872917f110765298b8900c2275220bd2f9080d104e0818273254d100613890c886ff48ac2ea95890b950d96b3c849c86b32354441430b8d160c2a01ec26500790cde1878748866b02bc01f9083004501f60e7807c80bf0e048d98011866a004481d838100bd0cd61c0842f08e500461c091eb00be0cd4286833700220d942178e4b041a3c2a196c7870995023e1969037003a0e1c1c490ff011e56343a185f707ae4ff4384855b06b2169cabd8abd0dc61c4c3d582aa86b30e1c87f90370712023cac683d709f206542fb87430e121ee4ae3893f0e1a06449fe8369215a0d64b14935b1a5d0d6680c8388811f43fc196823f011e0dfc0468d52811f0cb427490ff047e00742008359098e13c427993210e0a1c0c39d8191032a16e4a0892f505ca253c047832f21e60b543b1956288030cb420485b92822579c20044098e761b742784359865a00741fc87412d7e135caf885590b0243ca196d5af0712574c1eb9252835b1cec2dc40d98bee17e404585a907b60f341eb832f0a820074204832d154a149c20081ad29621c3416783592966228400f80d9038e1522204c5f70bf2022c2d483db07ae150400e840905d20b9413882a70816104c90492170801104e21f85ed08ea510a205d013211e1d3a204c08b080b0f6c799440181160f5c1fd920903220f6cac68381003a100438682ce8803227c8568f3287f7022c1eb889f29821504af3941125464e441fc83ed913a) (ReplayFast.packedGroup 6 0x41a43ee865b2bcd035e04c82a908f60aa404c92af020e0c2406b854102d207142dc94110299041e1178309054a0a8415480a50132041c0b38169038a579c2544169861a08bc18480d71a520a9415093ad1b06126c463416781320aa495740d7854a0a8415480a501320c24117898701ae0714af38107255e12a2083c9e7074d035e15480d7130e08bc18482a5054202949d696170b56041c1ea813fac163cca083c3e1286e048c5fd95031302107a06bc0a50b720bdc0e286dd0672116206ad6670f01029601180d5027e029413f82a704ca34a404c810501ae0ec41a940d784ca04fc92983391c821b7462d92af20550356011853f275a03540b487170c95035601180a5275a1b7c11c87111d1e026456e858f0b7e453c709926e816b118c15540a58046103405286df1e65026605a809923d202960528022813302d406a808d01161304a6480990dbe14fc204924d0d1206440ca843308ee44ac41b80d70c76165a06bc53f1139035604c80a58a7e4eb4af382a70c89026605a80990a8202341eb889f2546504497a95e7014a0da444e91b5033a54a48568cd4814b029415f80b5013202341eb889f2bce1504a0892a307d9029604c80b5011a0f5c44f858f03f603a204cc0a5054a049c04580a523ae071405a82a505420aa444f84bb01320c8c8a78c272ac24224a9b40a58116007405a858f014a0354260810701ae0aac1238529236a03a40828d9b28aa1f6a06bc0b5076203542d9961b020e022c06b86b3054e11dc8da82650116163c0748d9b0eea42fc71b842f2706137480140d7a49a0654b0d84c10e76049c67086bb04a20a9c28b966508ee56dcaf740d581ae022c06a82650b1e08fc0d5870f044e077c637827127ee42b4156816704a9077e06a8265042a02d20d5c23f01ae022c06a8265016a0ec42c781ab055a155c0ef8c6f04e2095638d80e91a9207e671b90bf2e6e141403741ab85ca077a06bc0d5054e022c0fc847725ea09546cd843528ba08fc8da947f01ae17842ab81051a260b5c27781aa84ab022c05a81fba176094a0fcc0b5074246d206ad2f5014a022c05a858f055607e426b969705d203541af8cdd01d1035677a80d483f3022c05a81f92176049c1748e8f020a0c8a0fcd2f5014a0aac235808b06be163c18e413d8386218a052c13d014a095422682a3053a022c2c781270a1a3a3c8a7926f2b064dd40748b37177104f609e866b053a007405a81f90b66083c16f801d084a089c0fd41f9853a0ba2052c13d053a007405a81f904ae041409e80b503f20a74052801d04af0ba42d985ab249a1b3c16f85270322095c08382d4814b022c05a813d05460a740fc80a52ad23f9212ac29d0c72049c4c38d2e827b0a8c14e808b08ee18e405a82a3011611dc1d0813d088236aa09ec2a301162b9423b829d024e25b455740b5851602d4166854104a902d605a828b0b721b8c36782cd015e150429f8511084a178409e84d70e4e321417c413d851616e4371854101160b3405a84250bc204f4057853f038a163c23b82f9085e0c766cd80e885f336045078044816b0a2c2dc86e3027a0b3429f8541011607142c787db0d0611dc21a8d9b016a03a2166c28b0a7e008a145c28b059a16e439d86dd23510b36011828a857f023c23783f885170afc145825581160952145c2bf05164d7c2be94f50eda16e48d9808f08de0fe41c08007053a019a15fc5b90eda23e439d86e32e72227c27b81951139095605781052df1071611c82a1054a0afc12a81c504760c24117876d118e593a165c7d508ed09561548255057e0a94150823904760c34184822f0eda231c17d862b13ce04141d342bf84aa0a9415482390b625324184822f08f64abc15f8987074d0afe093896c84ab0c2439e91b307ae0a946f785ab1a52150411c801d1e6608bc1654253890e0caa06cc08b27f616c406c41ad861a071a0bcc54122c505a63f28756829b1014082413dab1a06b4278405980b206aa022c04516c225440a68b9902d22e5c24c8b9d027a08e409f8a2916624ae4292943b094a3dfc39b844d221e1a8c32f87e70dd6159c15182df082a59148d1816b0f5a0b3209ec14d173205a45cb89bd2dc204f40bc82f7166105e61998b96827b12645ce8731008a2d8439b82a9166250ec99791cb089a2e3c049813d104905a60a68b99008a2d840b4846f02f243fc5984179808a2d848b389bd0e660d6c0684169829a2e640228b6117361cac129873b145206bc17b8b31233e1fbc3f9883904aa036c06692cf02d246a415f82dd089a2e4cad984a5172a409409b94ad02b6046c99b817884ab053412982f7166228a43598b9917361cac0228b61137a5b84650932f03020ff45c7425384aa094c1528b3084a705342dc8b990d1a47bc06680af2dc2394a0a6c23d137a5b840d8823b16620bfc3f98773282e0c72022ca2906ba2cc402289bd00c214d45cc873326d9011629c835d166228a40dc853517321ccc18287ef0f0603342e38253008a0a8c575813505f205341be9186808b0d745988a29037214d45cc8733060a1fbc45183691736011417886788a730d745988a29037214d45cc8733060a1fbc45182a7053a2e6c3428aea86bb0d7411c89bc86bb28a411780930a6a2e641ae82a9173514d611d8b31047a26f451481b700c208cc04991f30fed14a623595bc89ab))))) (q (q (q (ReplayFast.packedGroup 6 0x29d402986c501123b2c75d8f111e06073c025854f278a14b418a877a81131954136814b2e59014e3548e70809f005c000808b0a8216e4a0883db0939005e000808b014a150404c82a7054a0a7400b85b925ea579ca0885b529f21d242399391065e15ec1fc866d04e21224218843b070d005e000808b009e0e0422682a7014a005c1fc86d904e2131c04c82a52d2215041b4801d0b1e08fc10b805308421964044820f0b7e0dbc95884111f2a384ca3140898a8220149af8d530b6e3dfc00a80892b75014e02782a7013211d2027c00101320294152823f042e005c15383f904fa022c0d1826526424184092853b03b21e7c83d804305b651fcb48858f28ea2d448008e1280873d6481f87791b61005e04c80a500020a94153808b0a821f9413f86d30c76564400b85ed08ea3f7200bc01d047e3ccc1b785810fa9000600080171a52356c984804304fe5a4a021c01700024c246ad8d29275a1b7cb494017802e00044c38689013211ea00bc00101ae029400b8719015e0ec402193ad0dbe04f2021c001054e026405280d7047e1c6410b87e5003a06ac9c883b10c760434957901b1b623d643739004802f029406b823f0002005c153827f050209d402196930a7e1b7498f941129f2307200bc0d700024eb436f8e2501461c6409e4001820e029406b823f042e040c09280011d763c446b387790f5e200400b8e71009e42fc4818ef0809f34a4263893a802f000404c80a501ae08fc10b8103024a3aec7888d670ef241ec4398129020e09f4b319295217d000605280d7047e085c0818125020e14ec00b80011aaa09f40918c711a8636cc01981d90f4e200470b92951b3d000604c80a501ae005c6da8c171aea08fc10b8103024a041c203879f0f4e41ec3be8801278a014c02780d51b660004b48817302e2350c1a58d29268e367a06ac4c70dc6077c6cf4017814a035c11f82170206049429d8107005a07643cf87a720f6200406a8f5d00963a1c0f081e5203e0a1c28185550aa207147518017208a131c371818d03bf4e242dc40179eba012c686853b005a07643d288850f4e1d9c04c80cf0c6618c481c86b30e461adc337843b066e005c401844d24e615044c341c5814a035c11f82170206049429d802d03b21e7c83d80d51eba012c0f2854703c20a1c3d38801020e007413e812318e2394482282071c2e3e348048581044e150438582aa81ab040c05280d7047e085c092853b005a07643d388010f3e1f1c83d81070ef207ec79c81c5044e077c06a8e7b18e23d6c94a8123031a55146fe40d5a2a624047ac828701aa1b3c3c041df8132029406b823f042e040c092853b005a07643cf907b0ef207ec79c810704fa39ec8a987d71eb1071608180a501ae08fc10b81250a7600b40ec879f20f61de40838f3103be09f41038dfd1a5207120efc099014a035c11f82170ef2077a0fdc1030132029406b823f042e049429d802d03b21e7c83d8779020e09c400f81dfa36a3cc410387790b1e37f43338d2906f60632092cf611e2a4134b678db88207029406b8107047e0994092801f042e077c0fd826d020635546be8123040e350a0fdcf61209a36e47c88779040e1ebc72a880103f5007e15c82151182007c2c641fb9a5202bc80683b11899040e0ef812504ca029406b823f020e09b40fd8e7b0246040c6fe858d042a081c79841fb83be049405280d7047e085c08382470ef207ec83d88730251091e13281a90246040c728858d040e08547c641fb814a035c11f82170ef21ebc40081df04da22b40fd9005252a3a7a0fdc12504ca07ec1238e331a523a6a123c123082638c20fdc0a501ae08fc0838091040e07ec08184130b1a521410ac2270fb64f920fdc0a5003a026474d8e810a821604113941110161f6a0efc0a501ae026411f8217020e3c5475d8f111ace1de483d887302523cbc85f85411a52131cae1893083a310bc1b041298cea04a2092c265014a035c11f8217020e531c0918c71252a05a447b82650e32498c09281df04d201bc0e841df9ec2508482641d19f6a3ce47d981c32a89049638c90bf1e2a3aec78781251e2106160e581d11db105a672a8d211bd5059e2098970820f035c052810709d2026411f90671a5215047998b11044e204ca0883d726fa059c7ee81690e3a22f40e382b10f2505a605280990309059e083854101ae0294a088581013208fc0b3801d089a1ba44f395c312e1059e04c82a7255e06ac7ee4107820a05a40b382a70132041c0ef83b1255e3ccc3d6847b1ffd077e132835282d3059c13280a5020e4d740b48d6f08b20d4a0e2c0d7014a05a4132823f042e35243ba81ab034607643cf927120f606320d1cf0d1ace39c478a8f1103463aea0d5c0990fad06368048f4b0ef2367a0b4c0990fae261a0b3c099014a041c2c781670122048c4b881050ccd059e04c80a501ae041c6a4823f02ce16e47998105044e1eb409e8a0f07761a6c860955b031a25c20b3c3b101ae3524082813d9b263f847a0813d1f8d041e0528099020e0a8c0c28107054602649578fdc820f029406b823f236a419c04c810702ce22ac1d88169130e0d4a0b4c44d0fae0414b314167814a035c8da81070132059c16380a501ae08fc11380990fae1e020b3c987155e0a9c9579680820f029406b823f044e0264132955b21920b1c3c089711fba) (ReplayFast.packedGroup 6 0x28ca20404f847201bc5208b4b0372033410b807517c20c0c3f987eb10c21f7c9648b170116582c8d184bb17b2013c858408b80de033403a8be1169629040dc83030fd61f7c9648b1702d61abc3f787d926f64784127824115ea50045ef9641009e58ea03acb4b00de47a45ec943b009f2f645208ecf08ba013c5ba406f969629044b18bd300de47a45ec84ab060e45143f98ecf28ea11743c78b75191a1f9c565406f97a6056c5a580cd148206e4179896117c2111c181842b095e02843f987eb24021e3c875820b02ee488408a816f0266030c0c7404f847201bc045804f07a6561403a408b819a2d2c037838b073a2edc06385cd094a016c5ec8c0f060d01d625f84bb091e58ec226962528e901be11c8b4b00ea129425f84bb17b2451403782a728e901d611c8b4b019a0e745db80c700b6468c5ec8b17060e07ac3f5406f84722b2c520812705d2238a027c04f00b711a4ae9404f8472519422695d328ea0a9c093914f1d4100d65a5844701c242ec269401f813a147a00cc159036604d41218e01060a1bc437994d1059d005e09b82bb08ae2edc0798b3c80271ca4176950f295a0d8c329852d26e21534312887310ea1d34433869110ae172415b40018002013c00f8013011612944c3801700b608ecb3440178002004c00f89870032013c371808b047608f400b84bb04a5005e00c804f0dc6000411d801f05d20994009898707ba00d4045823d0bca05f44d78016803f006402780010476007c1538d1a803f004c0458477002600040278019263235241ee803518e21b8c252808b0bee17e411d823d0b1e0264132827100de1a3c03a82ad03f2007a03ac019009e1b8c9fb406f809e004c0458001047617e42fb80190dc60264138829d07ba31c411e801d05a219cc21c826f0862366c047912702160ffa027c0190002004c04585f70bf208f400e804f00ea01bc2d385ad0d9e0b2a04cc2ab05c20af4a4a406f80ea00640008013011608cc2fb85f9047608f447082e90d764fdc1328271055a06646a48099021e07643cf87c704a638dc03781452e6d026685f825280eb006400085f7047608f400e82a708460ba2027c0012b1a013c02dc0010026261c00c808b0bee08f400e92af099a108c06a95aa809f000411d8013011656344c38f2e803f2c945bc943d240500660008013011608f42f2804f0b6202bc01a805b135e0064132801e8033000402785b1047a004c045805b135e02bc01a85ad0b4e17dc00e85e50132049c00c404f80260414000804f047a049c132920d002600d400085e5003e028c1a9405b80260412027c04f00b60004119813e80b7100c000404f800208f42f280130116013c0828e8f0852016c05785f91fbe02acac684f700ea064c047842f06ca5c42047c0010b5e16a411e801d211e17dc2fc862d2ce9016e22c83e1135e28a408e801e809f004c000823d0bca35bc01a81051c4a3f847a08fc70146587200cc05b003d004e06b80130b021504000823d016a24fc0478179046607fc94b81e90476163c05240138a82000411e801d0b0217dc2fc804f046607fc205929d0032004c409808f04760a8c26781c70b35035e000823d2b22023c79940d5800217dc2fc824b054e233a05ac08f000208f4ac885a7016a004cb268f32811f000411e8541046608ec00e858f011e07a42c0929d22b2004c16891db016a24fc0bc83a5014b04440498e89014a026c24840b58a820b04000408f800208f4ac880b520c230a402783690bca1b1404785b12dc2375c6fe8deb00a63942047c04f000208f4ac885410bee17e411d801d27ee12e406a8953087e023c27b83810322532cb7440d587ae132205ac04f000231c406c40a5aa3a3a244e39201139d013e000823d2b22150411d91b3067616c42d480132c9a013c79984b904a5014e1368f80809f00048d985a90a820cec009964d029a46cc1e680010bf24c2402784f7032a571c0c885b10a8217dc2d4833b0026593411e9591046608ec00e858f27ee0ba425c90ad212a0a9c386855d067e254c088805301263a24414918280a72eec2578bb2809f00048d985a90a820cec009964d0b624c2411e9591009e029402992af1b0612e421f9442814b00042d8823b0fae0ba40a6404f800246cc2d485410676004cb2685b1261208f4ac8823b0156013c3eb82e91c51013e00091b30b6202ac11d85a90a820cec009964d261208f4ac885e50b1e014c02792af27423f9a029c0010bf208f400e82a707f5013e088940d02ca013c8288f631cb636ec78c83550a6200a49b28d972a9a3e02027ca0b009e117c18c920116fd013e51292011439007e6f284cb1c55005e72e8ded1f0237fa000c0a50002022c2a0801f11f216dc029842507e606740278d530fb60c2400b94fd0b1a005425a405380020294314800101161504b47801f8002022c1eb83db003e014cb494099a18e03ba029c017024d007e000808b065e013c00b80a50a821b7c36784250612007c2b780530e2a0dbc96f862080a7013c36786d90b56000404580170a82029400e91110169007e0528017009e1b3c18484250dbe007404c8053003e089ca63820f08c62b44b964089a3460b7a029c0010116029427484250612013c36786d90dbe0f6c00b854106d2007404c80530452083c7df8387089a4944b96809b1c65014e10b889d0bfa)) (q (ReplayFast.packedGroup 6 0x1346ae8051214a0d1201bc175006239441c580f1109a1e7c3a68037018105d607c80f71c961d8c70d40c19c6239440788113260a350c983814b1c7a393402f83810d120f2ca199693011a30ba01bc421018200dc6a140f18a623942060c0f101f24dbc7254037806e07643d08875084238c42a181cb0f8e1d3461c9305035e04dc0a58e4d0d1210cc9e88e5108ee386c7258369070203f418b8e3d02b208149b880c12da105c60a58e4d04fe1a24275416f857209e4173416b813a490207fc2f301fd05960de969d233243120abc4e11b520dc46da41518a624d420a7c67f2b790536b5b8ea281972ca456f8b2d0196280a013c52d0c020c5c0e5826d2b4213ec013879f0b22539a09fcdeb1e260f1478740bf817e36da09ece0b1d1d04ce957943a826307d416b402f805e0ca208dc27f00450466730820d1e3d04567478e270296124a086c94506d63aca077c6bb000203ba085c04b1d7503f607e824c820f17f4322410384ca4e92079c0a70d760104a4d80ef84a24aea070c001163644dc95d40d980024aea06bc0971a8502b60568d4281ab0c24b6a40cd84ee5692062c52b1e25030e56a89f2816b03dc30183430e9502ce3a295270bf5029e000900b1de2030c0598f7b1de2029c1328fc702763eac13380d6814f02cc7bd90091de2367c8b9879f20f602d47e380a7018a1b8406a40c581663dec77890091b3e45cc3cf907b016a162c7e380a70a3a143c28a96c5201a031406680d784a23a6a066d00d1b3e035c18480cd05d1035e7789009046e401428e86b32ace1e1c27d8f83200503160598f7b01065b1480481d31de202bcaa1952501b65b0c74d8d5d046e3fdc8028367018a10d419640a781663dec77890091b3e45cc3cf907b016a162c00083df014e011206ac7e3272502d60598f7b016a4232066cd9f019a4024778826504fe45cc011879f084a41ec05a40cd800240240598f7b1de208f469f8d9f01aa0ab411980cd2d8a077484695ad1f8e0ae489b8fab1d36099c8b9879f0f8e0514806827f26a503560598f7b10e20336000900b1de2030e1068e30816b085c0c640b38166000480540b384123bc2056c001012f025c6b340ab87020742052c47d0725028e29884d90a0618c204cc37511e9023e11388ca81031474308861526550086010808301020f0a045cb1b211a4aea037cdb71ace0834104948d1a85017601f80ac80b710a4737404f8b8e1cac2f940358536110a00fd15103e1005e1538a3f00260aa45a48733159212043f9878f023a27240de8ca111a2457a009c013054e2b2c52082b30026005c3a0804f1396026c00082a905462d2c0cf84a508aa4c3c27840178026013c4e5809b03622f6400b8b4b0e6a50743f9878f054e453c0ba81892391005e1548013809e272c00b8013070a2f62009ca41002e1acc5ef804f1396026c4b0896312ca016c5a584472d3a1fbc3f987f51072228c3c7808b162e1abc00f806100ba01bc5ba8013067a05ec5e58045094a11a41d292d92346246c21e83a3048a0e2200fc04f13962d2cb4e87f30ee61acc04d81b10c9e00d40c4801f008901be52081150236005c02d808b009e272c5a5969d0fde228c3ec88390fea2f7c359806f04ca1c8c4b0896500c201740a5814716ea004c5e59509176e222414e815715ea1d543e596728117013c4e58b4b2d3a1fcc3b9878f01361acc22381b102b204640ba8045006a42ec0a38889176d016e00b86b3054a01ba00bcbe1011609945ef8a410132005c1528b4a802f2f8439d872f011e13c4397804f139650743f982ed013606c44b08965089a06945ba8469179604dc0c0805b031e0fac0ad8016813329040458bdf17b20a94a1f8b4a811702645ec808b17be2d2ca1f8a4081332b2c5ef873b01162d2c397808f14823b34159800105562f2c34c801b2929023e02789cb094a12f4228408b824e453c1754075889e50ea037c5190c92049c8a78ea6802f013c4e581bd27321fbc45188390f061cbc17e8017258a04dca5683632a1e053c29695e3105a4dc202dd3990fde228c41c87830fea1cbc96294ad06c6511ca87804d0c02004c404404f80ea013c022805b1796022c0378bd91d9e4b92037c06f1482459cad78bdf17c250543f788392a460e1a045ca4100b62f2c09b81af00de013c022844d05fe05443f787f30f06228c430814f0236023c5ec916717be1cbc045408f8966452a045c0db06c60dcca87852d18c5016e027804500b6462c5ec405b80de013c234805b22ce5424ad784a509922edc5f08a41035e013c02294150fe61e3c96a87eb21d603342e681fd12ca48840f4808b162e190459d82c50b760d1c08d813081174dec617802280df013c022806f17c208e45a5808b088a2f64b088a4104722d2c0378be10e522dd45e58457026e33cc8a782a701172904a5e8bdf00de2f8411c8b4b0e5206e418287ef1146022c57a82f12a79022e037829d0c92008a03ac239169501be5208b7500de113422e94bd248a2f62037c2391696518c39d806f016608e45a58a410372013c02280cd05e65ce416e84a517a6056c03a8bb70b9a031c1c6882307e22c5c09a81370d4a2bd45fa8bca80eb0b74ad7873b016657143ca8ed3070621bc21a859280df08e45a5804f008a2b2c8c58bd900de1cec268406f948206e4027804505fe1fbc3f987830f1e) (q (ReplayFast.packedGroup 6 0x44dc02980570a1e582c00780110eea0c7c3d3880100be017405397371c6e0dec86f90aa80bf0ec402f80a72e6e42ac71b405f86d2348a02bc03b0002020c9868d3f211a5b14ad685730a1e15c4b05823d226e014c0078011000200dc11e85e50eea0c7c7c0879f0f4e1e847aa8e7b1aea20ac4008875289215a4053850300ba0f641d88f5b03aa302c7b0931f1ead014e132935329b225c201dc00f002200e6106800c8057055caa3400f8022000401b922b047a1794015800d0466359c014803900a6029c007836904b20df4786805f076200ec78183e500e615d403c84e5014621f42d286b306fe02ac02b84a30f2613b426240a380be0ec484e839707d602ac9718ebb1e160ae4025862f1db101e6015807180023c2201dc02b046600043f4400f8072014c35d8e71014e00ac0068d67005208cc00080370bca003c09f96ad0076076c4398f0b062e03e4b058ecb021601c2007c0390d7639c4015800d1ace00a41198011000200dc2f2803b10e621ec84e820b1d96582c75d8f03039a012c61b93e728da365c18a80730aea0e5c00780df01ba04d42e680f501fd014e0158d67001a00042f295eb014500e606c802b80560944738402b9ace014c27e80a700720c440158091000200dc2f28ebb039a012c61b93e728da30046cb84f9026a085c1ab8879142a582c07a875900f23b2a051c4f91d75014e0158053014e00e4000803706521fec43a85e50075014e78780530002150c0518613072a575a051cf0f002208f40f68f03077215d4029802b000200dc2f28f0b014616943598ee5016621cc01d40b388fe000484e882b264e0e64a048ecb00da3b64059827927c9028e43e887f105621d46338c0a80a700ac0088001006e08f42f28f150146029c0f680531e05028e78a811300722f6c0e4857704ca25c4a63813b1d95014e35e85750772169443f88750077300475d402b8022000401b922b047a17941b482591ace42fc1bd837d03da03cc7868f031ce2017ca3e85210aea0ec47878f150d7a169443e882b0a163c2c2178d230a223212008c0011e2600ec053802b002100ce133826d1f6e1214827402b800200ec029836901e63a940198db70a6200ac7af4053800200cc6db8531047a3d7c02980b48067000482080a31b6e00340198531047a17947af80c1016b3a9435d80e0814700048208db700020df401685310bca3d7c7c080c104ca02d201dc5310002028c01d85310002179482083771ebe300443c8801065102d60918ea48147028c1bd8db6814700047af80a3007617947c08265024636dc0298ea48057000401585e50a9e014c1b4948f06f6029c27e8521208e413c13680cf02a240ec33780ab085e56242384053800200ac2f28f8127ce014c1328287209e3f8c184930e8023072c00085e5001a08cc78492bb01ae00a4106960b0d763a94818831500e600545a1804b006e030482080b502c60044a478c8f1b2e3e0408b887281830df40a58d96816b00045a1803701ae003411992bb002a012c2a78f092c16083481883150d763a9401481cb0bca4c649dd826d080e014c3cf87a506d241ec41580b5110a057c5738fb720760a1c20040a3846600042f2800d1e122d0c04b820d2c163d7c87084f8806f14c406240159fb63aea006c001006e003419080151e12582c86d83e3145100de10b800d1a8600047298e511bfa00c61358778804f118496040159c4a0054006832129861aec0134015801a0c84a618d4301b209fc72880011ca637ac29e80150cde0c246fe81c305563134143859f27cd009e6f5800d1c6649c200ac0151c9a37ac0068d431ca2028c6eb80271c662422013c00125761a240008deb04fe2b3413380311c35005600a8e551a86052c6eb80012bca4aea00acdeb000200343118d430a3638cc0b48f0901aa4aea006c0271c9a028c6eb800d0296350a006c0271c9a005472a800d0cea3942006c0011ca6028c6eb80151caa37ac20387a70efa38cc0138e4d260603dc70d800d0f4a2214423879f213a0ecc7258e3109fe1acc35e8e4f03b6391420d8763084211f4233957d09be0eb200ac0011bd6005495d4031803605bc78440159c62150c0518dd704c20052013c027277e38c46eb80270a8637ac21980159c36099c07b8014804f37ac7188e51004e00c413295a51c6500c67288037004f39540188169004e375c051c6bb01b100de72a8e51006238c401384131bad00c61b480f31bae101c3cf882b04da14ec3d2888502be392c018842f0dad00c620387a5110a09b429d841b1c364cfc97b40279caa00c442687a110ea1e7c3a68531006e38f4a5293710002394c6a180270a621c7c6ae9307040a052496280bd23a620ea01bce5504f639347188031109a1e94442879f105614c40898381006e057c5578e4b2e5e0a1201bc27b1c9a38c41c0833f006221343d288850f3e20ac298815f1c9610bc6a18b6f06121c7c0518373164900566a18037002a052c726403781e24c1200ace310062044c2a18e510a622134982879f0e9a20ac34484331c36005423e93b11c9605c498f9693097a12fc23a805f08424c1c71e40159c62150c72884331c3600047298689006221343cf882b0a624c140a381af0f52072c01b8e45062a15d4060801516d2392c97e860d08421e7423b854d070238f2060c3151ca2072c61c81091c7a) (ReplayFast.packedGroup 6 0x48520a4c01d23b504fe00e9150827b00748824135800e51ea08dc01d215d045e0039080815f001c0574113800e08fa085c0071199041e00388c88203001c4c240ff800e266207ec007132103e6003899a81eb001c4be40f1800e2632076c007138503ae00389d281cf001c4d940e1800e269206fc0071369037600389b081b7001c4db40cb800e2742064c007137d031600389ce8183001c4cf40bf800e2732059c007135102c600389a28153001c4cb4097800e272203bc007132901be00389d680d3001c4ea4065800e26b2031c007134d0076003801c80ab32642c29314809316740054023836e280a008c1270279002e0078012800f008c008800b1ace001c337800101b6008c78886891d7600dc786804b0a9e0df47f740078092002c00080b301b6359c78980231e2208e475d859f0b3a004402a80c1050e0aac003811b165e2c848f480ca80ab002c6b380b306d215941be8b3916be3c348f494328023002c6b380290021001e06d800100163c4c75d8d671e2200dc45380a7047208c401182ab02360b4c58d808b26465b1404193c90162001c7ca8f0e809300040058f131ace015426f80b31e2250ec8fb830704620df425287f30fd63aec41390eb0b3e17b42108049287e01944b380628093036c000800b1e26359c01b88a7014e02cc2cf80490bce01a457c8a290ec2058c3a6909d079e4c1c78191831c1e0e5c03b822080ab00040058f1301661674000800b1e2200dc0378ebb0462008c7898d670166036c04b88e914a227840318055114e17f476c80a70f8a1834305811b1e1605fc9248a00812f00040058f11006e3aec0118f131ace02cc06d859f114e28a405391e90a8623b4083806280df002c00080b301b6008c6b38f131e223aec037852b0b3e229c03280a700c6150c18b83151e163c0c98f81db2e7101be059800b00023c4c78885e700de018c2cf806480230034008877480df3d0c3f9882706260c544bb8efb06e60fbc2b2896b12aa0d3c4a440658016000478980b304623d0c3f787d91d761fac78885e71ace008c39982ed0bfa00cc785806515ce1ebc4008c4d014e150c275931f2806046c92482d3261a2c6a032c1350cae0874305828e80c7002c0008f13046201246b38ebb00963c442a781cd0a560bf43ce875f03ce0a1c155811b1dc901262ba85771e06582c76540338c0a182410e400b80de018c00580330046046c02480971fc1018e1b4806f0093036c005826500922c7408d8f408017008c0058f5d1b6a012c01981231d46188c3ba80490a6e02cc06d80eb01da01940ec8b1d00c61e7c0a5907b047240fc344930f159a0a1c06481e080cb05340628fe0801701bc019804901da03ac05981230eea14dc0e580db00ca39ec05480bf1ea203740ec89470f3e1e9c3d4800b0f8e1d9c034814b1eb21a2410c8acd1eae157c06f8f390c1a03f467b879d055a109c79840df80aa4e9206ec2671e823ce4062c61506b2598205fc033024639ec02480db1aba08241338f411e6204ec79c4065809600cc091877501b602a40608065050e1da443d969904724c2a054c03306d2025e1bd8521014d012601980011b6e412c024826502463a94136904f1ebe025c05f837d291e029c0b69040812f0004024803304ca048c75282671f6e09b4827904b1b6e00b406d80c101d60a1c0769660809300cc000804904a23a92024c0011b6e00b4825853103b21e9c3b380db009241040a5837d00d101260008db7209614c406d8e090066025c053837b0091025e01f8109004500ce00080b3001a0b4c04b8b43041a02a41b480bf0aca0df407980a720823a94019811b051a2b32019c001006502a60068001012e0b4c00a804b168614c4106830908ca036c02480c1290609941438769055621ec124406f9b2608e4011827f000202a4118800100460aac03780b50fc60802054c231004602b415180ed01d602a405a40c19afe2b9a05ad3851b6d02ce11e8012800f147428a9393000e56ba054d08d2d8a1f0c9a9829703e1012606d8048814706f4449407982963a3a039c06d0151017e000849680bb3b7470f820d1f81015e6ed820d1d5d014e000922a80430e2c073400f801e0004010904b15c23c44b6284972b5a3f841288053014e015c0d4823309ba582c0804057810609fc9a9964c80a7003c010800115c208f424a403b9e264ee48274021801e00045a1400f8466000401d800f1e1100461408122801f08f4008800f0076008405783b10412029c2f28d7d09f23cc2010c0530076000458d802126465a8c008823d03da003c1048f85077215d435d8e81245600fc02b8543006e1794a1b805d0d66125c2d2839516d221f42fe96851f0d01760009323087e5a8a010c5432646000411e8743113e17ec19a952b0ba6114c046802080af00749f58e0c80a7014c01d800f0022179402b80ef0eea017c02e80a680bf03bc0078011047a17940f682091d023e447c58f850aea0ee40ea405d84123e447c583bf0d7a140202bc25100a600ec0078001047a226c3da86cd18c2029a029c03b047a0da402981ed28fa0da419080f3001e004400080370bca015c6fd826d080e1e8c44096a10d7a105c28482090b4a0ee47c240578002226a029c00f27da004201dc03b00025b14ad68d3f211a15cc9c9803b261a42340008d3f0ae65b14ad6823d0106)))) (q (q (ReplayFast.packedGroup 6 0x3aec03e8eca802f4efc003c0ef000e4c848278fe50226085c0928dfb04ca04eca63400784a20cd41ec803f2642001c08b96a2800f00fc9908007022e226a003c335079e0ec41ec803f2642005c246826d080e1e7c3d2909d110a01b400580072062412c05283bd2642412c19a83cf20620ec401f8091022e36dc0558f8f2042382470783a90131001e0058407000e1e7c84e820903f216542fe811702de065c7c2406d819e40ec10481171f0d005e19a83cf0762425c7818575002e3c2c285847f105e20541cc806d02fd005e7888335212e1af41e783d9007e11340488135002e031444f822f02550316062800b00422d3c833932f1775005e0058f030aea0c54299808d1c721d8ca63818526e6005c45d889510ce157c66340ab8156419c08940a58016345427f863309061cac33885090bfe3edc1a687630b8a029201dcf5f007630d482541558c0607e20a5c27102c24f943a3814a80ab48c49168054809301245bc411d823a1ccc0c34153842e00820a8c3f527c64f02007c00f03a5053e007825c8297003c185413f801e06aa09ec00f033d04ae00781808227003c0be40e9801e03a2071c00f02f50376007817881a3003c4f840c9801e2d02060c00f178502ee0078b5a80d3003c03440b1801e2fe204ec04b066102260098850806b1eac01a407f852a1ac203dc4c3214d01ce6bc837d1ee501ae6fb82671b9d018e03d834480bf06e48ce805f01ba1594230867a80bf0d045b5405380c602bc0ef404585d216747f14021801e044a00cc09f0762006200ec0130e6e1a6200cc0af0019005e22682a705521cdc00080130d321294b1e40118026000415482a705461bb418d84a5192a113400894692c7a004c15382a3000201fcaad4011802600047eb805f054e004c00082a300fe556c153801300020aa4008831b192a113415181a88027014c3ab82a90c6e18f439b813d06de024c01084a5002e00640598b3d141202ec00e876b104207c419f8013164a0aec5a2846b00d5004e31b863d072a004c1548019016604f459e836f002e00842528a09012602ec00e876b104246241c581f1067e0004029965702960114a5884ad168d007615480b302d6103c0229657164900661548021094a005c088863d0c6e04f400080530e6e1bac00d836f072a004c0498715003a1ccc18287eb21d601cc0648101244207a434484f50322064ca9982990162006406040738c7a18dc1ca836f0126154c00940178c7e18f431b813d0002014c39b8021094a1bac154836f072a004c049801700e61cc4252919f0fe6209c9e581d1019248941c5808880e718dc31e83950026005c3988021094a0aa41b780930c7e04f400080b31f2a2cf40959189193a0e2c19f8c7d029649bc50481531649008615486370c7a0e540098021002e464c0c64021855218dc31e836f072a004c049813d00e602cc59e81b10176008407290910ed605640ad882115fe2d1c8c484bd0511008631b863d055201cc059813d167a06c41b780930002024404e804514121304b2b808d164a0f9c030802080e718dc31e836f072a004c049813d0c7e06cc8cf87f30fd61e3c8758073019248840f4812702a23a3c0bb914900360554a9980b080e718dc31e839500261ccc068401d855218fc55180ff00a618dc31e873700e6000456480e32316463402284a509561bac563813f003a026c0d2413f8cbe57fc0a440e38c6e18f41ca805e80e718fc1548073158e12f400780e3008a595c85d81dc81c72a8c009919f0fe61dcc4f580ff2cf60184a608aae80e7003c31f815b05522a8c07f80130e6659ac02982a90c7e1294a6081dd027e053a029c2a90c7e1b2436586a50d8e1a8c03980ff153a2b1c55181991592014c09389eb00263a3c39983010fe61e3c3b9880f036a05cca608aaf00c2038a0dac15925d234c48db804501220e2c04683e683330aa431f807315461a8c56380ff09564632039c1990fbe1fac36582a90c7e014c0888073233a004a0ccc63d0d421a9436586c90d1e0aa431f8737036a081c0938e8f04160b3c15a824104021a2427a81930331080608e89f8836b1a9431f86cb00e61cd40da868f0d460c143f9886109be1c3c02f801305460802039c12700e5082e08e89fe840f049c4718a3e84030bf456e873109ce1cc410082cf09562bc2100d615162505ae0d8816a83ff0004a2741fd80023782011c1bd0045071e28781c683f71a0412f41f984da105a0b0c27102c1071e28e81c683e3024c8c18b3c83db1bbc73a41eb91b208b20f3c09b01b507961d7965e83bf026c00641dd955e004c07f8ac1239a2a8a0cdc56524ed052e32f96af029611b40cd94e9094208d2087d55b217a25c202dc449021e016a039d26f1d1d007e14391be800f001c039401d803a007a0edc007226d0756003844a802f001c00b41d3800e0e9a0d6c0070359074600385228393001c24341c7803a0a4a0e2c007092906be00383b68357001c20e412d800e04b20d4c0071209009600e8024834b001c473419f800e22720cec0072dc104460038110833300748ff418f803a129a0c6c0070c2d060600385dc82ff001ca95417d800e1092074c00701d105ee0038c7a82f3001c8da4175800e26720b8c01d0bd105be003943682db001c9b24169800e4faa0b1c01d0fa9055e00e871282a3001c613414b803a) (ReplayFast.packedGroup 6 0x40406581b905fe471409b87ef107248d203bc077000a01f44c3408184fa03542cb407d80e6013c010800101ae089c01f81ae80ef11dc0278073000a10dc21a847b089a0084113801700ee4a2416b814b0e420a6457b8a43169a48e405f4077802e07d41724073800a01b60008ae1016a3c241bd837d014e001c7c440678b3a053c030806e80a3005c23d404f8612001411782a50542000c1e88051006605bc027825b1dd5014618480d8809f0004986803d000e01ca00ec001124201340864005803a2ddc00082a9054e00840018217000a0ba416f86e1009e1aec028803b1461014637080031c1653840f6404f96ee008410b800505d21b840008bbd0d76382c6aa8e7b009b008410b854f21f500765bb800105520a9c0108217000a00741744005800200447f08d9300923bb47a39699000a1de2022c033261900f66bc841906f63f8201ac30f061a00f401a800280330064514403386120aa401982a50c92043c001403383fa08bc16c808105420a9417d92552119009639284b700a1006600c8100801f295c00b8a4e8007000c00b800f15460aa456680ff00162b3c39581b1045e024c2ce809b2425003e001801705fa002c0008045159d000e0058025159201f40088acd001e03d4a1f8aa300da00cc012807d00222b34564800f01ea513442f888d10b22084875943f1546117c0dd80030b3e01dc17985c721ce022c0549183244245b406384e303d20a7c164888f01f900ce012807d00222b34564800f01ea513442f888d10b22084875885d107250fc551845f0006167c0858107011216542cc873101f205d409b94ad009a08bc07882f30b8e013c87380330abe21ac1a488152442031c912908b264d003e012807d00222b240468ad123c6019c564802500fa00440468ad12596217441c91e301122b34030943f15460264a56833f045e009403e801115a241b40074099845e298a046c089004a01f40088acd0006167c564808d2596478c42f877101320184a1f8aa305ea022c04f917b2599027e1178a5e811708bc0128001001e0d3c0e3808a8133478c033c9d92876019a046c02500fa00444434089804a364a042c007014d000e001807d80fa2b3a001c0250022221c0128003094a0004376862315920044566808501122a8ca1f80f4811308bc078876501e902160088acd037e533410f885d0dfa228c33b400380fa2b24398802501fe06fc88492330006004404c8a668007000c56480ff037e1cc48849233159a021452d822f2181000e56480ff221206fc39892330006022404682f526ed023656480ff221206fc39892332cba17140468a5f013308bc8fb8aa2811b2b2407f81bf0e624424919808922e200048239041012636dc955906707020f4c053800d28423d7a044cac901fe59742e281bf0e624424919807d004a0224566801114ce2b0ca6e80c281132b2407f910910ca1fd4b2e85bf22e219bc33a830715460c3c2268001209e175c3e2838880072b2400180fe810b116c0cd40038e6206fc884965d22e2027c83a885910b648cc37d85c50b86170494987df10921edc40e8189016e02e400183c707920c541bd852f01320224245839b2aee206c3ad808502ba1e6a044c08d0736427404440998396073c108408d871e02263fc8328810b1ecc3d481f322e6084203ec49915910096184802480db08bc078402595922a8c18387f310c201f45648aa3060e1fcc430861b15922a8c18387f310c21cd401289eb1ef22aba012cac915460c1c01091f7010a2b34252800101120a8c3f8888d0fda226410b836900da009406880c30b3a1afcb608cb30a5a170c2b584db10e6180c83d8d8d0ef23cea012c2a3094a0004044806d05c2008404681f52cce089c11281fb2026050447891a307ee009489c84b1065e1512046c4a50002022417091e111e10216337888680fb113430d406d894a10544784067845e2a8a031c779009638fa02ac715044e53ea00bc067011a130400083e901220f7c031924d0322586c22694c900aa1cec00b852908d2525c00585df0d9601b46cd8b25155e047450c406d885e10d4b1981510acd005e033808d098200041f4809107be0214031924d0322586c22694c90222015439d860f02de188c00986cb26de11dc00b8b050ace1944036800b00fa49bc5048b4d1dbe2d1203ec00b273a0474521406d959a4e74551406380ce130403180010dd9018e03384c100c6000491640638e760154033808d0982004403694c9249a064c03185b324624f7c0b793ee80c70044192811b00c501b600083e880ab000402a8067815e06740064055811a13041ef83e9249a0654a64805500ce18ec321813c80cf5324a2980e280ab1cec88e82db00a9018e00086ea80a313cc44888b52335005e92a811f0c91001e0038017277e1dd201bc3c11e25005e0338d9300ce00dc00b80070a420da401f81090c460cd41e79321089a0244242898100a214dc18f879f0f4e1e843a6876710ea3f847e893551aba06dca528205260e4dc405e865320fa4f6c072405183963a9468a9031209640847db8e09062a2134026809901ee1e7c3a581b7028e01440314067800e0cd42a182610d12311c13f8309011a5ca201bc0171ce2001c2a18ee504c23b6407b93211e2200dc6b38335079e3c0c01f81090a421a24623827f0daa019c0c785fd0316)) (q (ReplayFast.packedGroup 6 0x9fc13e82711e5239d40238edc804f009c1288e6b05d209fc1388ec3008e3ad2013c0231bbd003e02880450042085c1b4820d0412017c030800f006237d4113802704ca599c9f2871d1bee01ac13482831c05009e0228021042e00c4190800106d20b8c78d400fa4e200840008921044e0994b3393e50e3a01741338269001e0a0c01340619fc200c4033405f80a20114010821706d2017c7f080311e5a076c7478c611e92040c0018f1b04ea0ec41da88ab1e7d00be3d78801005d017e0228369015e0ec402ccf1b00a70994174405186d2359c01c8251015e0ec478d8d9304ca000405a8d550276013e1338d86808b0c24000822f1636011495d4049809e113402481c100a20084002941916790146027844d00921cc40284049809202ec396804f00420014226847529ba0324028c09b03a9013e04b80b300931134a1d40198016008c01a8b490042001400c8023089a047400182a7283100660118a3f0042002c226873122020064024943b234e2832024c731020250ec0ea8a06806b025c5a4932f1769009601080050bc2419ca6e92ab06a20e7c23a838103fe055a011c09b01420244010800506d2085c0008b43015a507c00a4005800a00940118034806f046482b403380663b6a011c02500022d0c011802506fa02b2012c0050046261c01181c500d900160128023000a08940364005806e05a40038023000200145b28cd9278208b2002c22f009200dc14e8007000209fc2a2816f000a19bc0118c8b2d8a1f5c23b801727ee3aac0fb816309de01646cd4049845e0094002866f00a20ba201bc071004a08bc01b827127c100de01b8023000a15940054037800a19bc012803700020174024822f004a09f4007906104ca00143378037004e085c000847b08ee005c17282ad028a1f343e487cb0f8e20cc84287a5112a4ce45e38ebf02be3a1c78b842f1dfd012600181271f8500de0288c46804f000407d4025804604140308001000e4452011c22f164a014c5bc800b000a039c4a587f1111a008c024872b042e00042f885ef0dfa158c012939d1ebe3f8c827801b04fe36dc78980371f6e000c0e1806304ce009c0798ea4804b002c00280e712961fc444680490bde0094000804e80a70124005800501ce252c3f687f1111a226401280010bde1afc027c675208101260e4804f0092005c005859f000a19bc02f8053094a12fc56e919d0fe61e3c8fb8add231e2dfa02fc21b2569014e027800500161cac02980e70046252c8f6805f142d014e0278049002e419c8d3805301b6141c06f40538016012400b8add233a1fcc3b980050e56014c5bf815b19ae34c2029c59f038250fcb2f849f001a02e4a078379014d013e02480170016167c07080531652013c8d38b270956464a027c01716520014337956b00d10096012844d000a013c024801700d250ec5b680db017a079c0f74069802e002c0708b23165202f40b681e4809f03a4012cb65009e1f5c11781e9002e0124002800b0e56044401283010fda1edc0e48212804b2de4024800b000a03840b68587118a009459191a700a5013e002866f045e0184027801727ca24f2032c00109264184031806480c3018406c4067800201962de8eb680c3113400281db000e08bc033829d00060184328829512263bac6c98e8f0c4604445f9939d06f627ea030c225045e0184033829d00ca005c00181db044e0014337806903d619244894069802e0a740c984ef27be432c03f4065844a0014337806480cf0014337847b000a19bc11782ab002e0994003800100ce012405783b11631019e003810480c308bc04181db000a19bc101851d00c20aac02780170a2605bc13140618106080c28e850f000e08940ed80050cde0a74030801700cb11e40d6814280c3000c002866f0002191c74b8fe11b2604bc1bd8048809f4ca4002403d826207dc0a4403380023ef41068e1c801f00041154005800a013c0108033001e0a9c039822703f5001601e844d001e0014153800300e60184093802a807b003c15381270079018602793e1006500f6002806d001e013c0198021044e07ec001806127ca599c01e4061801e013c0198021044e07ec00180010e6e1a6436893e1007b1c744a140358002256a019c00509aa0364007800500c2001c0008251006600f464c836d010e060c01a40618042001c007800500021a243458683054e0a8c01e808f0006048c489402b9aa23f0c1be8942801f00040078005005604fc03080671fc501860028017001e11ec26a402b9b26003e002800f00c20144015406180ea01840278005000236dc032806f00d202ec0b280b080df16745af91cd00dd0196060859d178901860278005027e01d40308065020203b40dc919d0b8a1fcc709886100ce0eac00b80ea80c3018450991cd147101d602780212556003e027807300ea020403b813f0042085c002808900c2284c0de82ff0fda22640078133149d003e00084df002e003c033807c8113008410b800100ca04040dc82ff0fe61fb44308899075603ac00b806700de01f635f8623007501d603b804f000a01f4044806100ca03ac03a80ca8113284c5248075149d01f603b813f009e001400b806700fa04b41be80610146284a03ec005009e0cfc03b813f002e019c0108217000201f40308a13037a224c1bd904101e6311c01d407d80ca) (q (ReplayFast.packedGroup 6 0x1b5400d82ab00aa1582002c0010345000e00182a5008e000c1528003000a09f40044005800e0084000800506d2085c3ba8d671e22018c75d400980023b92003c001271e359a000c00f0002005415280488003002c6c9800b1fc20044128800100160044003800f04ca45cc3d3876700123a3c7a3809d1fd5002600882510022002c747800f04ca00b400480071fb9004600580010926000400592e7007200047af800f054a099400891728017003c1528001001609f413f8017000e13f40108217003a007c6ab8d8b1b8e37240aa8dc2803f36dc6dc800b1aaa101c3d28885003e4cd46c3401f801636240aa8dba803b003c132800b005a0b0c3d387a50efa221400e904d0046003c132800b003e009445f80f71f6900960058fbb02aa414200fc00b1d16088c756401d801e099401682c30f4e1d9c3cf907b0ef200747b2801f046e39f200ec79f20f600b40078265003a3a9c02d800986fa002200ec79f20f61de473d82370085005e000800f04fe09f4132906105861e944428017002a0074005904f1b8e35646c693351b7d007600b8cb9001e09f413f82650002418416187a5110a005c00a820d001635346998d39266a3512008c79f20f6004200bc00f04fe0994000827d20c20b0c3d3877d0016005400b801d004741547e094811d5d007600b8015001e09fc132800104fa418416187a110ea1e9c3b3879f20f60a9400e801f9eda3a9c04e9056803b014c11b80111ec9005e00a800f04fe0994000827d20c20b0c3cf907b054a008400c820d042e0da400b805700124eda00bc7791bfe380c13d8dce802b003c15280468023054c3bc400f808a004400a800f0246001c001800b1fa63a546c9801d06fa00b401082170096018a007c01500060944011800f002a4c8c0108251000e000c005802d002e007c00c802503ae009c014814c804f009c0014029842e018c0268b7b0cde165a012d4c10049007e005837d0299005e005892c802b000400b8493001e005400b801f1ab60da402080310002000c7ee802125ce075c88a85bd009a089c33785610f8a59c447e8a3a803f0004001800b1fa63a546c9837d0042085c08a8064803b002c0174017824e000c011801f002a003c2a18003001600a401081d7002e19bc0098687003a00f417040178b2e17b400b8c2e80530004001800b0272099c019402780163ce41338e7a804b005c2a191132b9205c200fc003001e0da46ad801f0047002c0278d54803f003c1b48d5b0006002c0a6836906fa002c0078d5b002a24b40014015801e002c34493a5002e5ca2007c0010006002c00783091226048c1c8800b034e083401d400f801e004600f8048801f000c0078007000212340058fb904a235447e18ea7128600ac1348675009a39e2007c00300021234005800f003e3f846c9842d1f420df401381a6801f1aec00182910017002c0148251004a0144001801112e1002e184800f004a002c0288010801f002c00d800e8017002c0128029000e00fc0288819000625b46c98fe11d1e012c0d0802d04da3d240a98062801700a4010802509fa014409d8007264200fc001801500160a8c0078c9701a658dc2f680228017009401484fd002a014409d80dd024600840039321007e024400190c90c3a10540058035004648fc155969729d2034cb1887bc805300a430a805100b100a601b830900a200a430a805980b20092008c54300210166b0380130f8900a6014803780a2000c0b38024805300940668051008e006402c82a3000200a415782b927ca01ec00b85ed006d00a6028804700320164151836900021234001826d005204e415c93e500f6005c2f6405986d2000424680590051016e7b387791b81016615c82ee80a739f40948ea880a300941388051054a00841398275000a0da40038d2e80a309c4132800104e609d4152906100420b0c10b879f20f64b9c24987790b79012e03c8d92804b009400f838900090046a01801127ad01261c48018808f003400c403b84d23e9a018c4eb002630b2017ce8f04ce3cda014caef055e243449086750039009e33a804c804b011401040239e1a410c7ee826d0d763a7a00fc00d008a00660028020802b005c184800f84e20ba2006c00f001a02bc0b48007002e011400080150e6e004400982a70d06009434c90d10f0d00560078045002e012400c400d808a008c006400f802a000495d800f000236dc0228c47001e000401082170d7600ea00ac00f008a008410b800106d2001c53480151fc2364c7e68f47005e1de200ac369000201140108217001e001c00a80af0762007c02c8f4e803f001c022825100b60da40008021042e003c00a8a69004e405c6e38eaf00963184017905d003e0782013c0af0762008410b80010a9e009c6d38f1b064e1ad413287f90cde078c15540278042085c3bc907b0f3e014c0ec401594d23c9c7608ef71ada02bc3bc83b10db5003e000800f004e00c40148085002900a66238bc6802b003c0538031002a009c0228021042e00041b48381188e2d0c00080d70a9e0734000804b0ef251b43d790850b2a1d9c0068c891df61aec9dd948300520c4c738809510d24f4c9b981211e15005600080151bbd00c601c800f0109009e007808501b1003e0228021042e014400780271fc200c475b4027801e01440228021042e0da4013803105d2) (ReplayFast.packedGroup 0 0x11400c800d008a03bc1c480011dca0014001826500420ba416f80130d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35546 : (runProg 6 (evenMask 217) (s35546,get4 s35546 0) p35546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h22 h30 h40 h42 h76 h78 h84 h86 h88 h92 h104 h106
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7746,(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R Z4998 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R (R Z5926 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6930 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1330 92),Z5477,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2302,(R Z6230 u82 82),Z2302,Z2302⟩,⟨(R u92 Z3101 92),(R (R Z7075 u40 40) u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z437 65),Z4410,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5659,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2514 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z7263 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4742 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,Z5780,Z1846,Z1846⟩,⟨(R u113 Z2733 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3432,(R Z7458 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R (R Z7780 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z5018 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z6014 u68 68),Z2189,Z2189⟩,⟨Z2961,Z6969,Z2961,Z2961⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z3858,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5533,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4502,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,(R (R Z7287 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4838,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z5807,Z1901,Z1901⟩,⟨(R u22 Z2771 22),(R Z6842 u68 68),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3489,(R Z7583 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R (R Z7825 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1235,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2235,(R Z6090 u116 116),Z2235,Z2235⟩,⟨Z3006,(R Z7006 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1482,(R (R Z5559 u42 42) u106 106),Z1482,Z1482⟩,⟨Z2388,(R (R (R Z6507 u30 30) u40 40) u104 104),Z2388,Z2388⟩,⟨(R Z3200 u30 30),(R (R Z7186 u82 82) u83 83),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4562 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,Z5729,Z1770,Z1770⟩,⟨(R u113 Z2573 113),(R Z6723 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3296 127),(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4878,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,Z5833,Z1942,Z1942⟩,⟨(R u63 Z2808 63),(R Z6877 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3540,(R Z7630 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,⟨Z1286,(R (R Z5424 u42 42) u106 106),Z1286,Z1286⟩,⟨Z2262,Z6166,Z2262,Z2262⟩,⟨(R u127 Z3051 127),Z7030,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4034,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1548 u86 86),(R (R Z5601 u42 42) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2475 u40 40),Z6568,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3222,(R (R Z7238 u30 30) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4661 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R (R Z5754 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2655,(R (R (R Z6753 u30 30) u68 68) u82 82),Z2655,Z2655⟩,⟨Z3351,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z938 u20 20),(R Z4962 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1972 u104 104),(R (R Z5851 u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6902 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3591,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R u22 Z1083 22),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2104 u42 42),(R (R Z5962 u68 68) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2929 49),Z6936,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1355,(R (R Z5488 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2314,(R (R Z6252 u30 30) u83 83),Z2314,Z2314⟩,⟨(R u92 Z3113 92),Z7102,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5667,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2518 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z7270 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4747 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5786,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6813 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R (R Z7469 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7794 u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z5022 u42 42) u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,(R Z6040 u83 83),Z2210,Z2210⟩,⟨Z2978,(R Z6988 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3864,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5539,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2351,Z6336,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z7165,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4518,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1736 u42 42),Z5713,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4852 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1919,Z5812,Z1919,Z1919⟩,⟨Z2782,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2782,Z2782⟩,⟨Z3496,(R Z7587 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R (R Z7829 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1254,(R Z5045 u76 76),Z1254,Z1254⟩,⟨Z2240,(R Z6102 u82 82),Z2240,Z2240⟩,⟨(R Z3014 u106 106),Z7014,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z3993,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,(R (R Z5568 u42 42) u106 106),Z1492,Z1492⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6522 u30 30) u116 116),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3209,(R Z7193 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z576,Z4575,Z576,Z576⟩,⟨Z1788,(R (R Z5734 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2595 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3316,(R (R Z7352 u30 30) u83 83),Z3316,Z3316⟩⟩,⟨⟨Z811,(R (R Z4885 u42 42) u106 106),Z811,Z811⟩,⟨(R Z1950 u40 40),(R (R Z5839 u42 42) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2820 63),(R (R Z6882 u68 68) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3555,(R Z7692 u30 30),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3767,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1297,Z5434,Z1297,Z1297⟩,⟨Z2273,(R (R Z6190 u30 30) u82 82),Z2273,Z2273⟩,⟨(R u127 Z3062 127),Z7036,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4107 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1552 u78 78) u86 86),Z5611,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R Z2479 u40 40),Z6600,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3226,(R (R Z7244 u30 30) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4670 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R Z2670 u20 20),(R (R Z6759 u68 68) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3359,(R Z7393 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z1023,(R Z4970 u76 76),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z5863,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2870,(R Z6908 u82 82),Z2870,Z2870⟩,⟨Z3613,(R (R Z7724 u30 30) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7757,(R u65 Z19 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5009 u76 76),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2121,(R Z5980 u68 68),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R Z6943 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨(R Z1366 u28 28),(R (R Z5492 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2327,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z7123 u30 30),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5687 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4814,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5792,Z1886,Z1886⟩,⟨Z2755,(R (R Z6829 u30 30) u68 68),Z2755,Z2755⟩,⟨Z3458,(R (R Z7473 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R (R Z7801 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5027 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2218,(R Z6058 u30 30),Z2218,Z2218⟩,⟨(R Z2989 u42 42),(R (R Z6994 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3874,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1465,Z5546,Z1465,Z1465⟩,⟨Z2362,Z6410,Z2362,Z2362⟩,⟨Z3175,(R Z7171 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),Z4534,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1754,(R (R Z5718 u42 42) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2545 49),(R Z6706 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4860,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1924,(R (R Z5817 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2793,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2793,Z2793⟩,⟨Z3506,(R (R Z7613 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R Z7843 u116 116),(R u1 Z101 1)⟩,⟨Z1267,(R Z5053 u76 76),Z1267,Z1267⟩,⟨Z2248,(R Z6128 u30 30),Z2248,Z2248⟩,⟨Z3018,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,Z5573,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,(R (R Z7199 u82 82) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4594 u42 42) u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u49 Z2607 49),(R Z6735 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4892,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1958,(R (R Z5843 u42 42) u106 106),Z1958,Z1958⟩,⟨(R u127 Z2834 127),Z6886,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,(R (R (R Z7698 u30 30) u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1315 92),Z5455,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2289 u106 106),(R Z6204 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3073,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z406,(R (R Z4342 u42 42) u106 106),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5633 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u104 104),Z6606,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3232 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u14 Z678 14),Z4706,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1826,(R (R Z5769 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2700,(R (R (R Z6768 u30 30) u68 68) u83 83),Z2700,Z2700⟩,⟨Z3395,(R (R (R Z7437 u30 30) u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z1038,(R Z4976 u76 76),Z1038,Z1038⟩,⟨(R Z2001 u40 40),Z5868,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6915 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3617,(R Z7729 u30 30),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7767 u116 116),(R u65 Z24 65)⟩,⟨Z1141,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3847,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1393 u83 83),(R (R Z5514 u42 42) u106 106),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2338,(R Z6280 u83 83),Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z7127 u30 30),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4486 u42 42) u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5699,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R Z7283 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4819 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,(R (R Z5799 u42 42) u106 106),Z1896,Z1896⟩,⟨(R u22 Z2766 22),(R (R Z6837 u30 30) u68 68),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3464,Z7485,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5034 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2225,(R (R Z6073 u40 40) u104 104),Z2225,Z2225⟩,⟨Z2995,Z6999,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1478,(R (R Z5552 u42 42) u106 106),Z1478,Z1478⟩,⟨(R Z2369 u42 42),Z6442,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3188,(R (R Z7179 u82 82) u83 83),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z531 15),Z4546,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨(R u49 Z2549 49),(R Z6718 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4866,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,(R (R Z5821 u42 42) u106 106),Z1932,Z1932⟩,⟨(R Z2803 u86 86),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3530,(R (R Z7617 u40 40) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7849 u116 116),(R u65 Z129 65)⟩,⟨Z1280,Z5420,Z1280,Z1280⟩,⟨Z2252,(R (R Z6143 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u63 Z3037 63),Z7025,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4014,Z349,Z349⟩,⟨Z1530,Z5583,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6552,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4646,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1801,Z5748,Z1801,Z1801⟩,⟨(R u113 Z2632 113),(R Z6746 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z888 u20 20),(R Z4952 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1968,(R (R Z5847 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u127 Z2846 127),Z6896,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3575,(R (R (R Z7705 u30 30) u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨(R Z2293 u76 76),(R Z6211 u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3095 u28 28),(R Z7055 u83 83),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4393 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5637 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2505 u104 104),Z6622,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3237 63),(R Z7256 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u14 Z695 14) u30 30),Z4726,(R (R u14 Z695 14) u30 30),(R (R u14 Z695 14) u30 30)⟩,⟨Z1833,(R (R Z5773 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2719 49),(R (R Z6782 u30 30) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3413,(R Z7442 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z1065,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1065,Z1065⟩,⟨(R Z2024 u104 104),Z5872,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2900 88),(R (R Z6921 u30 30) u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3632,Z7736,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R (R Z7748 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R Z5002 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R (R Z5927 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6931 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R (R Z5481 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2303,(R Z6232 u82 82),Z2303,Z2303⟩,⟨(R u92 Z3107 92),(R Z7079 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5660,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2515 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4743 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5781,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6791 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3434,Z7459,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z7781 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z5019 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z6022 u68 68),Z2191,Z2191⟩,⟨Z2965,(R Z6982 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3860,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5535 u42 42) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2347,(R (R Z6322 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4506,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1733 u42 42),Z5709,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2537 113),Z6656,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z7288 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4842 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z5809,Z1905,Z1905⟩,⟨(R u22 Z2773 22),(R Z6843 u68 68),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3491,(R Z7584 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3726,(R (R Z7826 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z1236,(R (R (R Z5040 u42 42) u76 76) u106 106),Z1236,Z1236⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨Z3009,Z7007,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z317 15),Z3886,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1483,Z5565,Z1483,Z1483⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R (R Z6508 u30 30) u40 40) u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z7187 u82 82) u83 83),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4564 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,Z5730,Z1783,Z1783⟩,⟨(R u113 Z2575 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),(R (R Z7348 u30 30) u83 83),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4881,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,Z5835,Z1943,Z1943⟩,⟨(R u63 Z2811 63),(R (R Z6878 u68 68) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,(R Z7631 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1287,Z5425,Z1287,Z1287⟩,⟨(R Z2263 u42 42),Z6168,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3056 127),Z7032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4038,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1549 u78 78),Z5604,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2476 u40 40),(R (R Z6574 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3223,(R (R Z7239 u30 30) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4662 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1814,Z5756,Z1814,Z1814⟩,⟨Z2658,(R (R Z6754 u68 68) u82 82),Z2658,Z2658⟩,⟨Z3352,(R Z7388 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R Z939 u20 20),(R Z4963 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z5852 u42 42) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,(R Z6904 u82 82),Z2855,Z2855⟩,⟨Z3593,(R (R (R Z7716 u30 30) u40 40) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R (R Z7752 u40 40) u104 104),(R u1 Z11 1)⟩,⟨(R u22 Z1086 22),(R Z5006 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2105 u42 42),(R (R Z5968 u68 68) u83 83),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2930 49),Z6937,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,(R (R Z5489 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2318,(R Z6256 u83 83),Z2318,Z2318⟩,⟨(R u92 Z3116 92),(R Z7104 u116 116),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z449 65),Z4450,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1645 92),Z5668,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2524 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z5787,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3454,(R (R Z7470 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R (R Z7798 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1171,(R Z5024 u76 76),Z1171,Z1171⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R Z2986 u42 42),(R (R Z6989 u30 30) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5542,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u14 Z2352 14),(R Z6338 u116 116),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u127 Z3164 127),Z7166,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4520,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1737 u42 42),Z5714,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2542 49),Z6688,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z7292 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,Z5813,Z1920,Z1920⟩,⟨Z2787,(R Z6851 u68 68),Z2787,Z2787⟩,⟨Z3498,(R (R Z7590 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u1 Z91 1)⟩,⟨Z1259,(R Z5047 u76 76),Z1259,Z1259⟩,⟨Z2241,(R Z6104 u82 82),Z2241,Z2241⟩,⟨(R Z3015 u106 106),(R (R Z7016 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3994,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1493,(R (R Z5569 u42 42) u106 106),Z1493,Z1493⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6526 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3210,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z580,Z4578,Z580,Z580⟩,⟨Z1789,(R (R Z5735 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2596 49),(R Z6729 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4886 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1955,(R (R Z5840 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u63 Z2821 63),(R Z6883 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3559,(R (R Z7694 u30 30) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3769,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1298,(R (R Z5436 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2274,(R (R Z6192 u30 30) u82 82),Z2274,Z2274⟩,⟨(R u127 Z3063 127),(R (R Z7037 u82 82) u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4118 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1553,(R (R Z5618 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2492,(R (R Z6602 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3227,(R (R (R Z7245 u30 30) u82 82) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z660 79),Z4679,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R (R Z5761 u42 42) u106 106),Z1820,Z1820⟩,⟨(R Z2671 u20 20),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3392,(R (R Z7395 u83 83) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u22 Z1025 22),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3614,(R Z7725 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7760 u116 116),(R u65 Z20 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5010 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2122,(R (R Z5988 u30 30) u68 68),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6944,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3832,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u92 Z1370 92),(R (R Z5493 u42 42) u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2328,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3126 63),(R Z7124 u30 30),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5688 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4816,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R (R Z5796 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2756,(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),Z2756,Z2756⟩,⟨Z3460,Z7479,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,Z7813,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5028 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2219,(R Z6060 u30 30),Z2219,Z2219⟩,⟨(R Z2990 u42 42),Z6995,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3875,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1469 u30 30),Z5547,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u14 Z2363 14),Z6416,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3177,(R (R Z7173 u82 82) u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z517 15),Z4538,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1757,Z5720,Z1757,Z1757⟩,⟨(R u49 Z2546 49),(R Z6713 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z7302 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R (R Z4861 u42 42) u106 106),(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1929,(R (R Z5818 u42 42) u106 106),Z1929,Z1929⟩,⟨Z2796,(R (R (R Z6865 u40 40) u68 68) u104 104),Z2796,Z2796⟩,⟨Z3525,(R (R Z7614 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3746,Z7844,(R u1 Z102 1)⟩,⟨Z1268,(R Z5054 u76 76),Z1268,Z1268⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨(R u63 Z3024 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1497,Z5574,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R Z7200 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z591 u28 28),Z4634,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1798,Z5743,Z1798,Z1798⟩,⟨(R u49 Z2608 49),(R Z6738 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3321,(R Z7368 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4899,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1959,(R (R Z5844 u42 42) u106 106),Z1959,Z1959⟩,⟨(R u127 Z2837 127),(R Z6890 u30 30),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3569,(R Z7700 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1317 92),(R (R Z5457 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3082,(R Z7048 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4343 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5634 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u104 104),Z6608,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3233 63),(R Z7252 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u14 Z689 14),Z4710,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1827,(R (R Z5770 u42 42) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2701 49),(R (R Z6769 u68 68) u83 83),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3397,(R Z7439 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z1049,(R Z4978 u76 76),Z1049,Z1049⟩,⟨(R Z2002 u40 40),Z5869,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6916 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3618,(R (R Z7730 u30 30) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R Z7777 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1142,(R Z5015 u76 76),Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3848,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u92 Z1421 92),Z5522,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2342,(R Z6288 u83 83),Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u14 Z470 14),Z4490,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4820,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5800 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2767,(R Z6839 u68 68),Z2767,Z2767⟩,⟨Z3465,(R Z7486 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R (R Z7821 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R (R Z6074 u40 40) u104 104),Z2229,Z2229⟩,⟨Z2998,Z7000,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1479,Z5555,Z1479,Z1479⟩,⟨Z2376,Z6448,Z2376,Z2376⟩,⟨Z3189,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z550 79),Z4550,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1762 u106 106),Z5724,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2550 49),(R (R Z6720 u30 30) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R Z7330 u83 83),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4867,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,(R (R Z5822 u42 42) u106 106),Z1933,Z1933⟩,⟨(R Z2804 u86 86),(R Z6874 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3531,(R Z7624 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3759,(R Z7850 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1282,Z5421,Z1282,Z1282⟩,⟨Z2259,(R (R Z6144 u40 40) u104 104),Z2259,Z2259⟩,⟨(R u127 Z3045 127),Z7027,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,⟨Z1533,(R (R Z5591 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R Z7222 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R (R Z4653 u42 42) u106 106),(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6747 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z934,(R Z4955 u76 76),Z934,Z934⟩,⟨Z1969,(R (R Z5848 u42 42) u106 106),Z1969,Z1969⟩,⟨(R u127 Z2847 127),(R Z6898 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3577,(R (R (R Z7712 u30 30) u40 40) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3800,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1324,(R (R Z5466 u42 42) u106 106),Z1324,Z1324⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6220 u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R (R (R Z7061 u40 40) u83 83) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z424 1),Z4398,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5647,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6628,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4730,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z6783 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3417,(R (R Z7446 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z1069,(R Z4991 u76 76),Z1069,Z1069⟩,⟨(R Z2025 u104 104),(R Z5890 u83 83),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6922 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3633,Z7739,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R (R Z7749 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z1075,(R Z5003 u76 76),Z1075,Z1075⟩,⟨Z2095,Z5931,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6933,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1339 u82 82),Z5483,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2304,(R Z6236 u83 83),Z2304,Z2304⟩,⟨Z3109,(R Z7096 u30 30),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5661,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2516 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),(R Z7267 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5784,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),(R Z6808 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,(R (R Z7461 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7788 u116 116),(R u65 Z34 65)⟩,⟨(R u88 Z1158 88),(R Z5020 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2197,(R Z6026 u68 68),Z2197,Z2197⟩,⟨Z2966,(R (R (R Z6985 u30 30) u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5536,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2348,(R (R Z6323 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4510,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1734 u42 42),(R (R Z5710 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2538 113),Z6658,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4849,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,Z5810,Z1906,Z1906⟩,⟨Z2774,(R (R Z6845 u68 68) u116 116),Z2774,Z2774⟩,⟨Z3493,(R (R Z7585 u30 30) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R (R Z7827 u40 40) u104 104) u116 116),Z88⟩,⟨Z1247,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1247,Z1247⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨(R Z3012 u106 106),(R (R Z7009 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z3895,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1490,(R (R Z5566 u42 42) u106 106),Z1490,Z1490⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6516 u30 30),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3203 u30 30),(R (R Z7191 u30 30) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z562 u76 76),Z4570,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1786,(R (R Z5732 u42 42) u106 106),Z1786,Z1786⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6726 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3299 127),(R (R Z7349 u30 30) u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4883 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,Z5837,Z1944,Z1944⟩,⟨(R u63 Z2814 63),(R Z6879 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z7688 u30 30),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3764,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨(R Z2264 u42 42),(R (R Z6172 u82 82) u83 83),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7034 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4046,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5606,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2477,(R (R Z6575 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3224,(R (R (R (R Z7241 u30 30) u40 40) u82 82) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4663 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1815,Z5757,Z1815,Z1815⟩,⟨Z2664,(R (R Z6755 u68 68) u82 82),Z2664,Z2664⟩,⟨Z3355,(R Z7390 u83 83),Z3355,Z3355⟩⟩,⟨⟨(R Z940 u20 20),(R Z4968 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u104 104),Z5855,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,(R (R Z6906 u30 30) u82 82),Z2859,Z2859⟩,⟨Z3594,(R (R (R Z7717 u30 30) u40 40) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R (R Z7753 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u22 Z1095 22),(R Z5007 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2107 u42 42),(R Z5970 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1361,(R (R Z5490 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2319,(R Z6260 u83 83),Z2319,Z2319⟩,⟨(R Z3118 u116 116),(R Z7118 u30 30),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5673 u42 42) u106 106),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2525 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4799,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨Z2750,(R Z6816 u68 68),Z2750,Z2750⟩,⟨Z3455,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,(R (R Z7799 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1181 u83 83),(R Z5025 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2214,Z6043,Z2214,Z2214⟩,⟨Z2987,(R Z6991 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z296 u86 86),Z3868,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1447,Z5543,Z1447,Z1447⟩,⟨(R u14 Z2357 14),Z6342,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u127 Z3165 127),(R Z7167 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4522,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R u49 Z2543 49),Z6694,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R (R Z7296 u30 30) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,Z4857,Z758,Z758⟩,⟨Z1922,Z5814,Z1922,Z1922⟩,⟨Z2790,(R Z6854 u68 68),Z2790,Z2790⟩,⟨Z3500,(R Z7594 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1260,(R Z5051 u76 76),Z1260,Z1260⟩,⟨Z2242,(R Z6108 u83 83),Z2242,Z2242⟩,⟨(R Z3016 u106 106),(R (R Z7017 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3995,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1494,(R (R Z5570 u42 42) u106 106),Z1494,Z1494⟩,⟨Z2401,(R Z6532 u30 30),Z2401,Z2401⟩,⟨Z3211,(R Z7196 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z586 u28 28),Z4586,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1791,(R (R Z5736 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2597 49),(R Z6730 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R Z7357 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4887 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,(R (R Z5841 u42 42) u106 106),Z1956,Z1956⟩,⟨(R u63 Z2826 63),(R Z6884 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3560,(R Z7695 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z194,Z3771,Z194,Z194⟩,⟨Z1308,(R (R Z5447 u42 42) u106 106),Z1308,Z1308⟩,⟨Z2276,(R Z6194 u82 82),Z2276,Z2276⟩,⟨Z3068,(R (R Z7042 u30 30) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),(R Z4119 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5619,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2493,(R (R Z6603 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3228,(R (R Z7246 u30 30) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R Z669 u78 78),Z4694,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1821,Z5764,Z1821,Z1821⟩,⟨(R Z2672 u20 20),(R (R Z6762 u68 68) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3393,(R Z7397 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u22 Z1027 22),(R Z4973 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1990,Z5865,Z1990,Z1990⟩,⟨(R Z2881 u24 24),(R Z6912 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3615,(R Z7726 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7764,(R u65 Z21 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5012 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2125,(R Z5998 u68 68),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6945,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3842,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u92 Z1371 92),Z5504,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2329,(R Z6272 u83 83),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z7125 u30 30) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u14 Z460 14),Z4478,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5689 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6645 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4817,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R (R Z5797 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u22 Z2757 22),(R (R Z6834 u30 30) u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3462,Z7481,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R Z7815 u116 116),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2223,Z6062,Z2223,Z2223⟩,⟨(R Z2991 u42 42),Z6997,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨(R Z1470 u30 30),Z5548,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u14 Z2364 14),(R (R Z6422 u40 40) u104 104),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3182,(R (R Z7175 u82 82) u83 83),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z518 15),Z4542,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1759 u106 106),Z5721,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2547 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R Z7305 u83 83),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4863,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1930,(R (R Z5819 u42 42) u106 106),Z1930,Z1930⟩,⟨(R Z2801 u86 86),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3527,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R Z7846 u116 116),(R u1 Z104 1)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨Z2250,Z6138,Z2250,Z2250⟩,⟨(R u63 Z3025 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4007,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1499,Z5576,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R Z7201 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z618,Z4635,Z618,Z618⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R u49 Z2609 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4901,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1960,(R (R Z5845 u42 42) u106 106),Z1960,Z1960⟩,⟨(R u127 Z2840 127),Z6891,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3572,(R (R Z7702 u30 30) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1318 92),Z5460,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3085,(R (R Z7050 u82 82) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z411 1),Z4374,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5635 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2503,Z6614,Z2503,Z2503⟩,⟨(R u63 Z3234 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u14 Z692 14) u30 30),Z4714,(R (R u14 Z692 14) u30 30),(R (R u14 Z692 14) u30 30)⟩,⟨Z1828,(R (R Z5771 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R Z7440 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z1063,(R Z4980 u76 76),Z1063,Z1063⟩,⟨Z2015,Z5870,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6917 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3619,(R Z7732 u30 30),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7778 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z1148,(R Z5016 u76 76),Z1148,Z1148⟩,⟨(R Z2134 u106 106),(R (R (R Z6004 u40 40) u68 68) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z6966,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3849,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5525 u42 42) u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2343,(R Z6292 u83 83),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u14 Z471 14),Z4494,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z7285 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4822,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R (R Z5801 u42 42) u106 106),Z1899,Z1899⟩,⟨(R u22 Z2768 22),(R Z6840 u68 68),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3467,(R Z7578 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R (R Z7823 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,(R (R Z6075 u40 40) u104 104),Z2230,Z2230⟩,⟨Z3002,(R (R Z7002 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,Z5556,Z1480,Z1480⟩,⟨Z2377,(R Z6496 u30 30),Z2377,Z2377⟩,⟨Z3194,(R (R Z7183 u82 82) u83 83),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4558,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1763 u106 106),(R (R Z5725 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2551 49),(R Z6721 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R (R Z7343 u30 30) u83 83),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4869 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,Z5828,Z1934,Z1934⟩,⟨(R Z2805 u86 86),(R (R Z6875 u68 68) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3536,Z7625,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3760,(R Z7852 u116 116),Z146⟩,⟨Z1283,Z5422,Z1283,Z1283⟩,⟨Z2260,Z6154,Z2260,Z2260⟩,⟨(R u127 Z3049 127),(R Z7028 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,(R (R Z4022 u42 42) u106 106),Z354,Z354⟩,⟨Z1539,Z5594,Z1539,Z1539⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6564,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R (R Z7224 u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4654 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6749 u68 68) u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3327,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z935,(R Z4957 u76 76),Z935,Z935⟩,⟨Z1970,(R (R Z5849 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u127 Z2849 127),Z6899,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,(R (R (R Z7713 u30 30) u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1326 92),Z5472,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2295,(R (R Z6222 u82 82) u116 116),Z2295,Z2295⟩,⟨(R Z3097 u28 28),(R Z7066 u83 83),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z426 1),Z4402,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7260 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u14 Z697 14) u30 30),(R Z4737 u76 76),(R (R u14 Z697 14) u30 30),(R (R u14 Z697 14) u30 30)⟩,⟨Z1838,Z5777,Z1838,Z1838⟩,⟨(R u113 Z2731 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3418,Z7451,Z3418,Z3418⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4993 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),Z5895,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2912,Z2912⟩,⟨Z3635,(R (R Z7741 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R (R Z7750 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u22 Z1082 22),(R Z5004 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2102,Z5934,Z2102,Z2102⟩,⟨(R u49 Z2927 49),(R Z6935 u30 30),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5484,Z1341,Z1341⟩,⟨Z2313,(R Z6244 u83 83),Z2313,Z2313⟩,⟨(R u92 Z3110 92),(R (R Z7100 u40 40) u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5663,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2517 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3250 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4745 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5785,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R (R Z7468 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7789,Z35⟩,⟨(R u88 Z1159 88),(R Z5021 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z2972,(R Z6987 u30 30),Z2972,Z2972⟩⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5538,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2350,(R (R Z6324 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3162 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4514,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u113 Z2540 113),Z6666,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4850,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,Z5811,Z1918,Z1918⟩,⟨Z2781,(R Z6846 u68 68),Z2781,Z2781⟩,⟨Z3495,(R Z7586 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,(R (R Z7828 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1248,(R Z5043 u76 76),Z1248,Z1248⟩,⟨Z2238,Z6098,Z2238,Z2238⟩,⟨Z3013,Z7012,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),(R Z3974 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1491,(R (R Z5567 u42 42) u106 106),Z1491,Z1491⟩,⟨(R Z2398 u78 78),(R Z6520 u30 30),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3208,(R Z7192 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z567,Z4574,Z567,Z567⟩,⟨Z1787,(R (R Z5733 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2594,(R Z6727 u68 68),Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R (R Z7351 u30 30) u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4884 u42 42) u106 106),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1948 u40 40),(R (R Z5838 u42 42) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6881 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,(R (R (R Z7690 u30 30) u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1296,Z5430,Z1296,Z1296⟩,⟨(R Z2265 u42 42),(R Z6184 u82 82),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7035 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4078 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5610 u42 42) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2478 u40 40),(R (R Z6576 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3225,(R (R Z7243 u30 30) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4667 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5758,Z1817,Z1817⟩,⟨(R Z2669 u20 20),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3357,(R Z7391 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R Z941 u20 20),(R Z4969 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z5858,Z1975,Z1975⟩,⟨Z2860,(R Z6907 u82 82),Z2860,Z2860⟩,⟨Z3595,(R Z7723 u30 30),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7756 u116 116),(R u1 Z18 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5008 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R Z2108 u42 42),(R Z5972 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6941,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R Z1364 u28 28),(R (R Z5491 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,(R Z6264 u83 83),Z2326,Z2326⟩,⟨Z3124,(R (R (R Z7121 u30 30) u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4466,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5676,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2526 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4806 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,(R (R Z5789 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2753,(R Z6817 u68 68),Z2753,Z2753⟩,⟨Z3456,(R (R Z7472 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5026 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨(R Z2988 u42 42),Z6993,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3873,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1464,(R (R Z5544 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u14 Z2358 14),(R Z6408 u30 30),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u127 Z3166 127),(R Z7170 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R (R Z4526 u42 42) u106 106),Z512,Z512⟩,⟨Z1751,Z5716,Z1751,Z1751⟩,⟨(R u49 Z2544 49),Z6696,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),(R Z7297 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4859,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1923,Z5816,Z1923,Z1923⟩,⟨Z2791,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2791,Z2791⟩,⟨Z3505,Z7595,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R (R Z7832 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1262,(R Z5052 u76 76),Z1262,Z1262⟩,⟨Z2247,Z6120,Z2247,Z2247⟩,⟨(R Z3017 u106 106),(R (R Z7018 u40 40) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,(R (R Z5571 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6540,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,(R Z7197 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R Z588 u28 28),Z4590,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1796,(R (R Z5737 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2598 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R Z7360 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4888 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,(R (R Z5842 u42 42) u106 106),Z1957,Z1957⟩,⟨Z2829,(R Z6885 u83 83),Z2829,Z2829⟩,⟨Z3561,(R Z7696 u30 30),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5454,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R Z6196 u82 82),Z2285,Z2285⟩,⟨Z3071,(R Z7043 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4341 u42 42) u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5621,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2499,(R (R Z6604 u40 40) u104 104),Z2499,Z2499⟩,⟨Z3229,(R (R Z7247 u30 30) u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u14 Z676 14),Z4698,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1822,(R (R Z5768 u42 42) u106 106),Z1822,Z1822⟩,⟨(R Z2673 u20 20),(R (R Z6763 u68 68) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3394,(R Z7434 u30 30),Z3394,Z3394⟩⟩,⟨⟨Z1037,(R Z4975 u76 76),Z1037,Z1037⟩,⟨(R Z1998 u40 40),Z5867,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6914 u82 82) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3616,(R Z7728 u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R Z7766 u116 116),(R u65 Z22 65)⟩,⟨Z1129,(R Z5013 u76 76),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R (R (R Z6001 u40 40) u68 68) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6960 u30 30),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3843,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u92 Z1377 92),Z5508,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2330,(R Z6276 u83 83),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z7126 u30 30),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z462,Z4482,Z462,Z462⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5690 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R (R Z7280 u82 82) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4818,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R (R Z5798 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u22 Z2762 22),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3463,(R Z7483 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R Z7819 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 Z1217 88),(R Z5033 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2224,Z6064,Z2224,Z2224⟩,⟨Z2992,(R Z6998 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1471 u30 30),Z5550,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u14 Z2368 14),(R (R Z6423 u40 40) u104 104),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3183,(R (R (R Z7177 u30 30) u82 82) u83 83),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z519 15),Z4543,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1760 u106 106),Z5722,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2548 49),(R Z6716 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R (R Z7321 u30 30) u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4864,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R (R Z5820 u42 42) u106 106),Z1931,Z1931⟩,⟨(R Z2802 u86 86),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3528,(R (R Z7616 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7848,(R u65 Z127 65)⟩,⟨Z1274,(R Z5056 u76 76),Z1274,Z1274⟩,⟨Z2251,(R (R Z6142 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3031 63),(R Z7024 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4010,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1527,Z5581,Z1527,Z1527⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,(R (R Z7216 u30 30) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 (R u14 Z620 14) 15),Z4638,(R u15 (R u14 Z620 14) 15),(R u15 (R u14 Z620 14) 15)⟩,⟨Z1800,Z5747,Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z882 22),Z4903,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1967,(R (R Z5846 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u127 Z2841 127),(R (R Z6894 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3574,(R Z7703 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3797,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1320,Z5462,Z1320,Z1320⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3094 u28 28),(R Z7051 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u1 Z414 1),Z4378,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5636 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),Z6616,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),(R Z7255 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u14 Z694 14) u30 30),Z4715,(R (R u14 Z694 14) u30 30),(R (R u14 Z694 14) u30 30)⟩,⟨Z1832,(R (R Z5772 u42 42) u106 106),Z1832,Z1832⟩,⟨(R u49 Z2707 49),(R (R Z6777 u68 68) u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,(R (R Z7441 u30 30) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z1064,(R Z4981 u76 76),Z1064,Z1064⟩,⟨Z2016,Z5871,Z2016,Z2016⟩,⟨(R u88 Z2889 88),(R Z6919 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3620,(R (R Z7734 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R Z5017 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R Z6012 u68 68),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6968 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3854,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1424 92),Z5532,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2344,(R Z6306 u30 30),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4498,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5703,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z7286 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4831 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,Z5803,Z1900,Z1900⟩,⟨(R u22 Z2769 22),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3488,(R (R (R Z7581 u30 30) u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2231,(R (R Z6076 u40 40) u104 104),Z2231,Z2231⟩,⟨Z3004,Z7004,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z314 15),Z3883,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1481,Z5558,Z1481,Z1481⟩,⟨Z2382,(R (R (R Z6506 u30 30) u40 40) u104 104),Z2382,Z2382⟩,⟨(R Z3199 u30 30),(R (R (R Z7185 u82 82) u83 83) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4561 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z6722 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),(R (R Z7345 u30 30) u83 83),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4876 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z5829,Z1941,Z1941⟩,⟨Z2806,(R Z6876 u68 68),Z2806,Z2806⟩,⟨Z3538,Z7626,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z150,Z3761,Z150,Z150⟩,⟨Z1285,Z5423,Z1285,Z1285⟩,⟨Z2261,Z6162,Z2261,Z2261⟩,⟨(R u127 Z3050 127),Z7029,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,Z4030,Z364,Z364⟩,⟨(R (R Z1547 u78 78) u86 86),Z5598,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2454,Z6566,Z2454,Z2454⟩,⟨Z3221,(R Z7225 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4658 u42 42) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1812,Z5752,Z1812,Z1812⟩,⟨Z2652,(R (R Z6751 u68 68) u82 82),Z2652,Z2652⟩,⟨Z3328,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z937,(R (R (R Z4959 u42 42) u76 76) u106 106),Z937,Z937⟩,⟨(R Z1971 u104 104),(R (R Z5850 u42 42) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6901 u82 82) u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3589,(R (R (R Z7714 u30 30) u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1327 92),(R (R Z5474 u42 42) u106 106),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2300,(R Z6228 u82 82),Z2300,Z2300⟩,⟨Z3100,(R Z7071 u30 30),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),Z4406,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5656 u42 42) u106 106),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2511 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4740 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1839 u40 40),Z5779,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6788 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3420,(R (R Z7454 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z4995 u42 42) u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),Z5903,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6927 u83 83),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3637,Z7744,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35546 ok35546)
