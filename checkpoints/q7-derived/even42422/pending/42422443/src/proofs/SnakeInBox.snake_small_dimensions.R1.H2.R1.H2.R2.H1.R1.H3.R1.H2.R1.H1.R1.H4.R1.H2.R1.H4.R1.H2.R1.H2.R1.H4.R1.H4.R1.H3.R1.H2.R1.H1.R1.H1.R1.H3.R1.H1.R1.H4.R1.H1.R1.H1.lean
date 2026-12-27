import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 846753699786424332) (lf 57349)) (node (lf 100617059377319) (lf 119859854393396) (lf 8707745999584586399782) (lf 100617059377319)) (node (lf 12027736546106338197510) (lf 136350717116456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 105015977410596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885902347) (lf 3408207) (lf 9002920912068589207564) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 981897979403911246) (lf 13288276038) (lf 11068532865973856059404)) (node (lf 133605092925651) (lf 123156980039726) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200706664) (lf 990896933328093234) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 8707754996888236507156) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 837748703850086416) (lf 7305793459875714990136) (lf 65424633159703)) (node (lf 51133398278219) (lf 8265105220901695832128) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 120952655151192) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 123151745310748) (lf 909830483788398628) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 15033171996) (lf 990900775847395398) (lf 33539064504349)) (node (lf 1925349) (lf 107758515421192) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 1044928579017981960) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204359) (lf 3457327) (lf 6936741460621285212172) (lf 1204359)) (node (lf 57727112241189) (lf 1116999922186387510) (lf 11409227818) (lf 57727112241189)) (node (lf 50033081278475) (lf 819749693805723692) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 129755190755364) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 3391835) (lf 846758097832935444) (lf 15944059559941)) (node (lf 131403384971431) (lf 117660831416406) (lf 16375513176) (lf 131403384971431)) (node (lf 46734814781461) (lf 102262903357492) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 105015977639996) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156114) (lf 756694357259911184) (lf 11140382756) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 8265105194513416765456) (lf 8707908139066776682552) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 14228095060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 747674506507681800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319055) (lf 13087604776) (lf 990900775847247908) (lf 1319055)) (node (lf 106115557187757) (lf 119855089664028) (lf 1062970465587003480) (lf 106115557187757)) (node (lf 7852597349) (lf 129749620613128) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 882803388063301640) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 6936777489418304241676) (lf 4630618117)) (node (lf 1400875) (lf 107214866972730) (lf 11946098738) (lf 1400875)) (node (lf 6241689613) (lf 837764097012875308) (lf 6241689613) (lf 6241689613)) (node (lf 68726792429613) (lf 11946156082) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154255887) (lf 3342691) (lf 107762072190996) (lf 3154255887)) (node (lf 102816619585683) (lf 9663905808) (lf 8117414167024857743410) (lf 102816619585683)) (node (lf 117112149942421) (lf 117656066375732) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528305913909) (lf 1098986074036666436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 963859940119330832) (lf 990885382684229668) (lf 12282159251)) (node (lf 16711622839) (lf 94561490010140) (lf 9002956967253887303740) (lf 16711622839)) (node (lf 68725718556701) (lf 8043744299713359953998) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 846758097832804360) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346513) (lf 981879287706239020) (lf 1044956066809085988) (lf 4362346513)) (node (lf 11806208975238779568160) (lf 9150359772062875484200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1044912086343737356) (lf 1892455) (lf 1892455)) (node (lf 3408135) (lf 909834881834975240) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 7453367388276404027404) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 14362632278) (lf 108864268189756) (lf 8633913991695816810658)) (node (lf 15101190289) (lf 927836089560449068) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 14765514844) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3539315) (lf 8560090972305744085012) (lf 18143082815497)) (node (lf 64324987412501) (lf 7600833256674315042832) (lf 945853784188928050) (lf 64324987412501)) (node (lf 135804116066455) (lf 131953878499386) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 990902975072010314) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 95668450738204) (lf 882803388063301668) (lf 6107144219)) (node (lf 138001394393243) (lf 131948911951900) (lf 9002920942854914785348) (lf 138001394393243)) (node (lf 12987084341976450695256) (lf 105012755791880) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 5905874952) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 1008913530592428078) (lf 127554489745446) (lf 1466531)) (node (lf 680003) (lf 100066832859176) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 1062977062656868360) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3309863) (lf 945832893064970252) (lf 548869)) (node (lf 127004935774343) (lf 10939760692) (lf 9002920926362240368678) (lf 127004935774343)) (node (lf 118211393151111) (lf 8265096200508301541416) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150666052579048063144) (lf 108864469516324) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3162451) (lf 9002956940865608237068) (lf 11476770955)) (node (lf 130304812884109) (lf 1117005970372755534) (lf 134153707094086) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 9150593962542034059310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 860290895269298232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 3383707) (lf 8707773011286746021908) (lf 14161191059)) (node (lf 101717107957927) (lf 116557896908816) (lf 8707746009480191049784) (lf 101717107957927)) (node (lf 138003542139091) (lf 1008911877969543232) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122649) (lf 129749620613208) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 270363) (lf 136350381572124) (lf 1062952873400696868) (lf 270363)) (node (lf 68723570860061) (lf 963883575726948380) (lf 9003056051943247773766) (lf 68723570860061)) (node (lf 1925351) (lf 111057050353672) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 12348489736) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3227955) (lf 101164465455116) (lf 1335435)) (node (lf 31338833158153) (lf 13087752250) (lf 134151828045866) (lf 31338833158153)) (node (lf 129206509461643) (lf 927836086473228332) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 909818390569893926) (lf 16846250187) (lf 16846250187))) (node (node (lf 3020136461) (lf 3375457) (lf 81369766330388) (lf 3020136461)) (node (lf 1071961176664260774) (lf 1117012567442522202) (lf 129757942218856) (lf 1071961176664260774)) (node (lf 51133264076821) (lf 105561438289972) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 1098983325056270396) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 107212047810576) (lf 909818389160312868) (lf 14295408787)) (node (lf 66524816023607) (lf 981863891926204432) (lf 7748515319844572790844) (lf 66524816023607)) (node (lf 53332555816989) (lf 14362312790) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 909804095508938760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269903) (lf 1008913530189774888) (lf 945866977925742628) (lf 1269903)) (node (lf 105565801365676) (lf 6420241649148895789096) (lf 1099008059235991640) (lf 105565801365676)) (node (lf 7315693637) (lf 765688908842614796) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1044932977064558600) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 7231952416195958210572) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 927847087293972544) (lf 134152364916786) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 8855301941074556616748) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 12617244732) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 3309929) (lf 9932832788) (lf 9731956875)) (node (lf 1089973376620322978) (lf 79173158928400) (lf 882803389405626418) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 131949717749812) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582258228) (lf 108858027212870) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 12616957988) (lf 14429905047)) (node (lf 16711622825) (lf 1008900880973791260) (lf 8707854098070271393852) (lf 16711622825)) (node (lf 15034196186) (lf 1117005965608026190) (lf 15034196186) (lf 15034196186)) (node (lf 70926889558125) (lf 1044916484389896200) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1581217) (lf 1080971124496269356) (lf 1099005860212703268) (lf 1581217)) (node (lf 11806492703664705568800) (lf 95668786282536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1062972117002059788) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1098986069003108360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 891803995751956615) (lf 3342661) (lf 8560172032700990390284) (lf 891803995751956615)) (node (lf 1417261) (lf 15033720928) (lf 120958896275516) (lf 1417261)) (node (lf 15034073232) (lf 9150593961442522431532) (lf 15034073232) (lf 15034073232)) (node (lf 16175194287) (lf 15570108511) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784712) (lf 3342709) (lf 8707691946493453205524) (lf 1224996691971784712)) (node (lf 31339638464533) (lf 783705503489703952) (lf 990889780731117618) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1008908579434659898) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 1062960569982378058) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 107214597963804) (lf 97862440861732) (lf 12550627475)) (node (lf 138001260044443) (lf 12482723868) (lf 9002956971651933814852) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 81370235961352) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 134148203511816) (lf 2105595) (lf 2105595))) (node (node (lf 88255274378863047984037892) (lf 107214597963828) (lf 8707664934791293583398) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 102265856147496) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1004423673115541524) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 81373255860236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 1062926485121433612) (lf 286739)) (node (lf 6715398561535624495238) (lf 12215148598) (lf 9003001991155533185062) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621449384) (lf 115461539381284) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476885643) (lf 3293523) (lf 1098955282677694476) (lf 11476885643)) (node (lf 1062952877763674252) (lf 981901280086278228) (lf 129755928952906) (lf 1062952877763674252)) (node (lf 1744981) (lf 12214255668) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 101161445818424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 3539327) (lf 9002956945263654748180) (lf 14161240211)) (node (lf 100617327796375) (lf 131951059927056) (lf 7748542339243313807416) (lf 100617327796375)) (node (lf 138003542139035) (lf 123159127523406) (lf 138003542139035) (lf 138003542139035)) (node (lf 66527500640313) (lf 1062970465587028060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221199) (lf 774711505823563816) (lf 945863679390810148) (lf 221199)) (node (lf 35738221912093) (lf 113258019799068) (lf 1062960569982320714) (lf 35738221912093)) (node (lf 1990891) (lf 6376062984) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 14093533192) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 111060070252556) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 963877535123947578) (lf 8560235099588448108586) (lf 10920940896786378440740)) (node (lf 1053962173196812426) (lf 1080958476085526572) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 11409285162) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 3490145) (lf 91269397528596) (lf 79174300680324)) (node (lf 1466419) (lf 1117015865977405536) (lf 7231952437086679138354) (lf 1466419)) (node (lf 64327672045637) (lf 14630469684) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 878304191582781456) (lf 1098969576328445988) (lf 3691175955)) (node (lf 66524279119913) (lf 819747494782369820) (lf 7453376421863937851452) (lf 66524279119913)) (node (lf 6510321749) (lf 14630748250) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410180968632) (lf 1062926485121237000) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564823) (lf 107213659013160) (lf 1098989367538040868) (lf 1564823)) (node (lf 516155) (lf 7084324435803647606824) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 882782499154460684) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 1062950674377408520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8560117989505461846028) (lf 1105927)) (node (lf 129204361732267) (lf 1080969474624847936) (lf 111063023042616) (lf 129204361732267)) (node (lf 13893198023) (lf 116559775957036) (lf 13893198023) (lf 13893198023)) (node (lf 131957302050988) (lf 13289119814) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11745222795) (lf 3285391) (lf 134150351650836) (lf 11745222795)) (node (lf 33538930286643) (lf 7084306408210998558736) (lf 8117459203021131530290) (lf 33538930286643)) (node (lf 1098999269653364884) (lf 117659958689846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 1044943978019749958) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10738647188) (lf 1116982327450206224) (lf 14093533220) (lf 10738647188)) (node (lf 94905178124558541550665770) (lf 1116988373152940060) (lf 7453376426261984362564) (lf 94905178124558541550665770)) (node (lf 778331) (lf 8855419057754612645974) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419772) (lf 93461307228168) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15101075617) (lf 95668450787374) (lf 97867675353126) (lf 15101075617)) (node (lf 1153027620231151800) (lf 11274715176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 111056580591624) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 8117459182130410602508) (lf 1188959098322862084)) (node (lf 33538124898317) (lf 16643981347) (lf 108864805060676) (lf 33538124898317)) (node (lf 1728595) (lf 963865983540690990) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 15839518828) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170764) (lf 3449251) (lf 7305793440084505690132) (lf 87970662170764)) (node (lf 64325524299813) (lf 927820693310439440) (lf 9003001997752602951730) (lf 64325524299813)) (node (lf 66526963769431) (lf 119859653066816) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 115455096979538) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 1335324) (lf 1098976173398310948) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 954868679756480540) (lf 1098986069003272260) (lf 9224227824150619963546)) (node (lf 843877) (lf 14965571592) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 1044926379994693640) (lf 2105535) (lf 2105535))) (node (node (lf 30239724216359) (lf 426019) (lf 8707691956389057855526) (lf 30239724216359)) (node (lf 125358554259650) (lf 8265006128515753967656) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960349040680) (lf 1098983322371915796) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 666609716570521612) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 6789149493632830849036) (lf 1204357)) (node (lf 8486322024707295297670) (lf 981884785264377910) (lf 103365502009386) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 1008898683830009896) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 120959097602084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3277145) (lf 9003074034455920082956) (lf 1155085)) (node (lf 11142112669538808283150) (lf 981902379597906006) (lf 134154512400466) (lf 11142112669538808283150)) (node (lf 48933972369429) (lf 864793387331960884) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 1098983324787834936) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 105564055560256) (lf 8707908119275567382548) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 8043708236831480463376) (lf 990893079266000952) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 119860995244116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 1099005865245966440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778255) (lf 837761900606865448) (lf 1062957271447273508) (lf 778255)) (node (lf 68723570810925) (lf 1008923970718318620) (lf 990907372917162066) (lf 68723570810925)) (node (lf 1990819) (lf 127550328659976) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 15838576648) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 127552744914956) (lf 2483101701)) (node (lf 15570641062) (lf 1080966176089964602) (lf 107764085456946) (lf 15570641062)) (node (lf 7315628107) (lf 8264961094718503436332) (lf 7315628107) (lf 7315628107)) (node (lf 68726792478765) (lf 105014769680426) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94567664820356) (lf 3195235) (lf 8707628896098669903892) (lf 94567664820356)) (node (lf 63225878470707) (lf 136350381604984) (lf 828760193877082162) (lf 63225878470707)) (node (lf 121510330785989) (lf 1015860) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306159701) (lf 1004423676336767044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 927831143100301328) (lf 846770192460890148) (lf 1237139)) (node (lf 12953526455) (lf 954855485616750620) (lf 8117477222917199183932) (lf 12953526455)) (node (lf 6510321693) (lf 136355548954736) (lf 6510321693) (lf 6510321693)) (node (lf 8255135803) (lf 765693303332175880) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627507527822) (lf 837764099630121004) (lf 120952453791780) (lf 8191210140627507527822)) (node (lf 1564859) (lf 7895981175048344272936) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 1004413776973873164) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 990895278289027080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 7748479264659274694668) (lf 4764803079)) (node (lf 129205167055019) (lf 13826023502) (lf 127555697705016) (lf 129205167055019)) (node (lf 13893165199) (lf 131952938975276) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 14966931530) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3482023) (lf 7453286327881157722132) (lf 13892968591)) (node (lf 33538661834773) (lf 9150341744470226436112) (lf 909824987169898546) (lf 33538661834773)) (node (lf 48934106587207) (lf 9150539923744552026166) (lf 48934106587207) (lf 48934106587207)) (node (lf 136355885498580) (lf 1098987173548294214) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12349341844) (lf 92369915805724) (lf 15838576676) (lf 12349341844)) (node (lf 103916399648923) (lf 113254932578332) (lf 7748542345840383574084) (lf 103916399648923)) (node (lf 1827035) (lf 1008923972597448790) (lf 1827035) (lf 1827035)) (node (lf 114852675792886373586534460) (lf 103358119837704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 13087653934) (lf 108862791794726) (lf 352291)) (node (lf 1597507) (lf 981877083783725096) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 1044950569250865160) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188972292932182020) (lf 3293515) (lf 7748542315054057996300) (lf 1188972292932182020)) (node (lf 59927477723173) (lf 1335420) (lf 127556503011396) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 8264979110216524578862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 882810542271004722) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3219847) (lf 9002893894868871446548) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 1008885487811067920) (lf 846777890921480248) (lf 93091568025198314593337364)) (node (lf 1549304248486510676) (lf 12885917760) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 1044950569250971730) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 117660831105052) (lf 1044936275599491108) (lf 51131384569877)) (node (lf 35738222026797) (lf 13825064988) (lf 8707908145663846449220) (lf 35738222026797)) (node (lf 942187) (lf 105015306240008) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 801734195516096520) (lf 2023663) (lf 2023663))) (node (node (lf 56628003266567) (lf 113262784528436) (lf 8560136018197622521894) (lf 56628003266567)) (node (lf 1630279) (lf 117659019165736) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1564708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 765688905285795852) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 882782497342259212) (lf 90117)) (node (lf 96218610196615) (lf 123156241842228) (lf 8707755006783841157158) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 11275305000) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 103360468844580) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033517067) (lf 3457359) (lf 8117513225325939146764) (lf 5033517067)) (node (lf 103915460059277) (lf 1008919577168183374) (lf 120959567364166) (lf 103915460059277)) (node (lf 120410819158163) (lf 131953073193006) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 1044940128856637490) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 3506557) (lf 9002902902068126203924) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 105562780467216) (lf 7453367412465659838520) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 8265123235300205346880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 122610311200856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 123158389325852) (lf 103359999082532) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 16107044892) (lf 1098987168514900038) (lf 68723570860085)) (node (lf 1990885) (lf 108864469516296) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 1062942977795899400) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335431) (lf 3506479) (lf 8707628891700623392780) (lf 1335431)) (node (lf 31338833174537) (lf 100066497888310) (lf 120957688315946) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 837764092583641132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 129749620613156) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3490139) (lf 882786895388770324) (lf 24740957921293)) (node (lf 131403384971407) (lf 1008926174237950042) (lf 127558113624156) (lf 131403384971407)) (node (lf 64327135158293) (lf 12885426228) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 990896933999181884) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 774708755769425936) (lf 801731996492808228) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 8855401004873196158992) (lf 9003074058645175894072) (lf 31339772813353)) (node (lf 1810525) (lf 119861129461846) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 9395339272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1564833) (lf 963877533915988008) (lf 1044943972181000228) (lf 1564833)) (node (lf 105565801365676) (lf 1117015860944044060) (lf 1098999263142838360) (lf 105565801365676)) (node (lf 7047258181) (lf 134153237331976) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 909824986230177800) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 8117369110137863028748) (lf 2483200005)) (node (lf 32438747504683) (lf 12886237248) (lf 120958225186866) (lf 32438747504683)) (node (lf 7315431437) (lf 105564659515436) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 12819300408) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301739535) (lf 3178857) (lf 108861583835156) (lf 5301739535)) (node (lf 133603213631667) (lf 954842291477118992) (lf 8560136024794692288562) (lf 133603213631667)) (node (lf 134704470319253) (lf 1008926169741606964) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329300533) (lf 945864786217418822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642899) (lf 963877532305375248) (lf 1062942977795899428) (lf 14429642899)) (node (lf 12953526441) (lf 11543085084) (lf 1044938474623008828) (lf 12953526441)) (node (lf 8389369885) (lf 9150548944137946316878) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 891794094777597960) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830161) (lf 1008900885470511148) (lf 1062970465587003428) (lf 6509830161)) (node (lf 11806492703664705601592) (lf 774711503206318120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 1044912086343999500) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 107758045659144) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 7748515293456293724172) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 14362894422) (lf 111063291478076) (lf 8633859947400709554314)) (node (lf 16174932113) (lf 954857687324721196) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 14764728412) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 8707664924895688933396) (lf 10035172900632860393480)) (node (lf 33538930286629) (lf 7822194185559232315408) (lf 8117513246216660074546) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 136351925076026) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 1004423676739420234) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959644179) (lf 10939170844) (lf 891810587452260388) (lf 3959644179)) (node (lf 102816351084699) (lf 8321925148) (lf 945863679793578052) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 76972189384712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909407) (lf 120952453365768) (lf 909407) (lf 909407))) (node (node (lf 29140078370853) (lf 1116988376039227438) (lf 129753513033766) (lf 29140078370853)) (node (lf 1614019) (lf 8264961092519480180776) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 81370236518420) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1099005860212703240) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 76971719819276) (lf 90119)) (node (lf 100617059360903) (lf 13087244340) (lf 8560235097389424853030) (lf 100617059360903)) (node (lf 1035945575865442498) (lf 8855392010868080934952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080992019110461608) (lf 108858027065380) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3195219) (lf 990868890010189836) (lf 13624254603)) (node (lf 103365704237196) (lf 113260637421646) (lf 13556711498) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 1008901982364893230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177961) (lf 882806688410271800) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 3408255) (lf 9002920916466635718676) (lf 12013723795)) (node (lf 135802102669491) (lf 117657408552976) (lf 9002893914660080746552) (lf 135802102669491)) (node (lf 121510733439131) (lf 116562057658446) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 134153237332056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270359) (lf 136352529055772) (lf 1098981670956531748) (lf 270359)) (node (lf 35738221977645) (lf 981897974504865820) (lf 8707809069770579001418) (lf 35738221977645)) (node (lf 1990887) (lf 115461539381256) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 12616957960) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3277107) (lf 103363488743436) (lf 1597579)) (node (lf 57728185999397) (lf 927843788759089210) (lf 8117369126630537445418) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 954857684640104492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 990883183862710310) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 3408225) (lf 1044916484390027284) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 119857707188314) (lf 134155988795496) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 13825065012) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 891820491177246788) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 819744752043212816) (lf 91265370996772) (lf 14295408773)) (node (lf 66524279136297) (lf 1008885489690476560) (lf 8117450201319434911804) (lf 66524279136297)) (node (lf 8389369947) (lf 123159932829786) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315284664) (lf 76971719622664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564827) (lf 1080956280485314600) (lf 111056580591652) (lf 1564827)) (node (lf 12685099180) (lf 774711498374479912) (lf 9003056064037875679324) (lf 12685099180)) (node (lf 7315693605) (lf 12818939916) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1062947375842476040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 7305739392490930634764) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 954868685058244672) (lf 103366441533496) (lf 90068884532267569981440010)) (node (lf 61028197556295) (lf 9150449846254446313516) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957302051044) (lf 13154902084) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956871) (lf 3342697) (lf 120956211920916) (lf 9731956871)) (node (lf 1089971177395601554) (lf 6346436645261274316816) (lf 9002893911361545863218) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 105565330604086) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 990900776048754758) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 1008913528579162128) (lf 13153894436) (lf 12416376981)) (node (lf 1116998273120780456) (lf 94566321848348) (lf 9003002003250161090620) (lf 1116998273120780456)) (node (lf 14832845012) (lf 8043744303011894837332) (lf 14832845012) (lf 14832845012)) (node (lf 68727329366109) (lf 1062930883167813640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1843361) (lf 1116987276527599660) (lf 1099008059235991588) (lf 1843361)) (node (lf 106115557171361) (lf 7822203205952626606120) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927751) (lf 1098983321835044876) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 1044943972181000200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 8707745985290935238668) (lf 22541129293831)) (node (lf 33538124898341) (lf 15033983072) (lf 127555966140476) (lf 33538124898341)) (node (lf 16107815056) (lf 1008900882853265452) (lf 16107815056) (lf 16107815056)) (node (lf 16040943823) (lf 15571083368) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971768328) (lf 3252619) (lf 9002839851673342902292) (lf 1224996691971768328)) (node (lf 64325255864357) (lf 837748699420852240) (lf 1044932977064869938) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 113262583201856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1062972121162809418) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 102265520603164) (lf 990889780730806308) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1116994970222805020) (lf 990899676335767620) (lf 7010609527555859234970)) (node (lf 17248821469) (lf 122605478772744) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 11140382728) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414891845003001860) (lf 102265520603188) (lf 9002812839971183280166) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8264979106917989695528) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1044940126843371540) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 1098955282677268492) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 13087719478) (lf 8707908129171172032550) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 9150548923247225389096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 115455096930340) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3342675) (lf 8707854071681992327180) (lf 13624369291)) (node (lf 1062952877763674252) (lf 1008922877850550356) (lf 134153975529546) (lf 1062952877763674252)) (node (lf 51133264076883) (lf 954863182198259764) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 990893079467360312) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 89619861889040) (lf 1044916484390453268) (lf 14161436819)) (node (lf 135801968418983) (lf 136349106503696) (lf 8707773031077955321912) (lf 135801968418983)) (node (lf 120410684874907) (lf 136353267253326) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 1099000919389798492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778267) (lf 783718705078321192) (lf 107758045659172) (lf 778267)) (node (lf 68723839311917) (lf 1008922871206674460) (lf 1098989367538155594) (lf 68723839311917)) (node (lf 1925315) (lf 120959097602056) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 720904) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3424565) (lf 115458116829196) (lf 1089541)) (node (lf 128105521160359) (lf 981891933633462330) (lf 9003074050948594499626) (lf 128105521160359)) (node (lf 6241738821) (lf 94566321913900) (lf 6241738821) (lf 6241738821)) (node (lf 68727060930667) (lf 860285396771553322) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774698310208405636) (lf 3514795) (lf 8707610881700160389140) (lf 774698310208405636)) (node (lf 32439284441139) (lf 123156242071648) (lf 7305739413381651562546) (lf 32439284441139)) (node (lf 51132995510293) (lf 15033172020) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 945863680263340100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 864780748316999696) (lf 11408850980) (lf 5838659603)) (node (lf 66524816023593) (lf 837761893560287260) (lf 891816086218522684) (lf 66524816023593)) (node (lf 68725987057749) (lf 131956428636256) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 1098955282677071880) (lf 2056315) (lf 2056315))) (node (node (lf 1826967) (lf 783720904101576748) (lf 1044950569250865188) (lf 1826967)) (node (lf 516151) (lf 94569274638376) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1004410478438940684) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 1098979471933243400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 8707691942095406694412) (lf 1006706695)) (node (lf 102815948431499) (lf 1116998271643877440) (lf 115461069619256) (lf 102815948431499)) (node (lf 16040714443) (lf 117659287601196) (lf 16040714443) (lf 16040714443)) (node (lf 130307833233580) (lf 13288333382) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892706443) (lf 3375473) (lf 6936777493816350752788) (lf 13892706443)) (node (lf 31339638579237) (lf 92368640737296) (lf 8560181060790966075442) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 131953610063926) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 1044943972181205062) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101165808402580) (lf 1116999919636250640) (lf 720932) (lf 101165808402580)) (node (lf 94905178124558541550665754) (lf 102258474123292) (lf 8117459212916736180292) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9150566962934502342742) (lf 778327) (lf 778327)) (node (lf 114852675792889672658288700) (lf 294920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1335331) (lf 819750800632234030) (lf 101166210285606) (lf 1335331)) (node (lf 9445602264933595545760) (lf 927833887449972776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 801722101760671764) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1044946171204288520) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 8560181039900245147660) (lf 9740061023700435124228)) (node (lf 59927477723179) (lf 16644333688) (lf 111063828348996) (lf 59927477723179)) (node (lf 50033618231379) (lf 1008901980485484590) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 16376127604) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3506553) (lf 7748515297854340235284) (lf 1204243)) (node (lf 64325524299797) (lf 954842291477315600) (lf 9003056040948131495986) (lf 64325524299797)) (node (lf 66526963769429) (lf 123158187999296) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 990907373118521426) (lf 16712130743) (lf 16712130743))) (node (node (lf 981886983751221386) (lf 1597468) (lf 846777889042399268) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 1008911876090232860) (lf 8560280149878373056580) (lf 9224227823600260169882)) (node (lf 942181) (lf 105014769303560) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1062940778772611080) (lf 2056439) (lf 2056439))) (node (node (lf 56628003282983) (lf 1335348) (lf 7231970444888118886438) (lf 56628003282983)) (node (lf 116561454579844) (lf 864783495753891880) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196222757368004648) (lf 105014769303588) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 8559955859918876213260) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8560036924712169029644) (lf 1335429)) (node (lf 1384489) (lf 981891933365026870) (lf 107763548586026) (lf 1384489)) (node (lf 5302214667) (lf 9150666016837537234984) (lf 5302214667) (lf 5302214667)) (node (lf 7181262891) (lf 120952655151140) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3293529) (lf 9932406804) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 1008923977362178134) (lf 14764703832) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 12482723892) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 882810542942093372) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 131952334995523) (lf 9003056024455457079316) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 9150512881256066826256) (lf 1098979471933505592) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 123159530176596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 1099008064269221996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572614215221262) (lf 864783498371137576) (lf 1098986069003108388) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 1080981565829988380) (lf 1098993765584666706) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 127556167467016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 16375513096) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 129751768203276) (lf 4630585349)) (node (lf 127555698237606) (lf 1080971125435793466) (lf 108863597101106) (lf 127555698237606)) (node (lf 6241738765) (lf 9150404810258172526636) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 1044940128319766570) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3228003) (lf 97866467393556) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 136352529088632) (lf 9002839868166017318962) (lf 92484965266054652776169490)) (node (lf 134705007206611) (lf 1008919572671742004) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329415221) (lf 1044942878508122180) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237127) (lf 927848735286345744) (lf 882798990016725028) (lf 1237127)) (node (lf 136902151184567) (lf 1008898681950502940) (lf 8707773033276978577468) (lf 136902151184567)) (node (lf 68725987057693) (lf 16107143280) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 9932275720) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830097) (lf 864785697394393132) (lf 127550328864804) (lf 2214830097)) (node (lf 1564855) (lf 8043555127638289121320) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 945832893937762316) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 1044938474622779400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8707709956493916209164) (lf 4765048839)) (node (lf 129204361715851) (lf 14227767331) (lf 129754720993336) (lf 129204361715851)) (node (lf 16040714383) (lf 136350985551916) (lf 16040714383) (lf 16040714383)) (node (lf 7584210991) (lf 14093639762) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7748434233061047418900) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 774698304234946576) (lf 8117477217419641045042) (lf 64325524299827)) (node (lf 65426915254355) (lf 1008906380411404342) (lf 65426915254355) (lf 65426915254355)) (node (lf 1117027414004498644) (lf 945866978798223434) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 107213658325020) (lf 16375513124) (lf 1269787)) (node (lf 138001394393267) (lf 117653515960348) (lf 909834882774548548) (lf 138001394393267)) (node (lf 1827031) (lf 1117012562677792858) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 107756703219720) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 963865988708352046) (lf 115459861659686) (lf 417827)) (node (lf 565315) (lf 1008898681950601256) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 909808494965243924) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 120952453791752) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3342667) (lf 909804096448970764) (lf 1138699)) (node (lf 59926403915789) (lf 1015875) (lf 129755526299716) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 105564793733166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657386792662171752) (lf 882803389875388466) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570207763) (lf 3375485) (lf 7453376399873705295892) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 1080943082922737680) (lf 8117414170323392626744) (lf 93091568025198314593222676)) (node (lf 1549304248956297302) (lf 8265096213702441074752) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 1062964973599031378) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 119857706909724) (lf 1062950674377408548) (lf 51131384569869)) (node (lf 35738222026781) (lf 14227767324) (lf 9003074065242245660740) (lf 35738222026781)) (node (lf 942115) (lf 105015708942344) (lf 942115) (lf 942115)) (node (lf 2023647) (lf 882798990016725000) (lf 2023647) (lf 2023647))) (node (node (lf 88858040197222780681601030) (lf 116561319460916) (lf 8707709970787567370278) (lf 88858040197222780681601030)) (node (lf 56630687883271) (lf 119858042454056) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789404841) (lf 778276) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 9395535884) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 891789696731217932) (lf 155653)) (node (lf 127005338443943) (lf 123158389325876) (lf 9002902911963730853926) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 8265069178910537269288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 107764957872164) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3490127) (lf 8560235083095773691916) (lf 9597722763)) (node (lf 130304812884139) (lf 1008919579315667022) (lf 127556637229126) (lf 130304812884139)) (node (lf 120410953375891) (lf 136351119769646) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 1062947375842844722) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 3539325) (lf 7748542319452104507412) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 7748515317645549535288) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 8855446067257749012544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393817) (lf 127556167467096) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663780156267462668) (lf 131952334995484) (lf 990895278289027108) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 16643981340) (lf 9003002008747719229510) (lf 33539064438813)) (node (lf 1876163) (lf 108858027065352) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 1098971775351734280) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3522863) (lf 9002776796880513089548) (lf 1597575)) (node (lf 57728185999399) (lf 107214598537270) (lf 127554758180906) (lf 57728185999399)) (node (lf 129207314800843) (lf 864785690750517292) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 134153237332004) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3539291) (lf 891794094777729044) (lf 1946296333)) (node (lf 131403384938639) (lf 1008926176385433690) (lf 129757136912476) (lf 131403384938639)) (node (lf 51133264076869) (lf 954868679756480564) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662547) (lf 1044940129527726140) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 878296495001272336) (lf 828753594659684388) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 963849493416689680) (lf 7305793462074738245692) (lf 66524279136309)) (node (lf 6510321755) (lf 123159664394326) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185273) (lf 828739301008310280) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826977) (lf 981877088682983464) (lf 1062958370958917668) (lf 1826977)) (node (lf 105565801365676) (lf 123153624596508) (lf 1062977062656868440) (lf 105565801365676)) (node (lf 7047258149) (lf 105012755988492) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 945853783786012680) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8560090967907697573900) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 12885450816) (lf 127555295051826) (lf 90068884532267570048622626)) (node (lf 7315628045) (lf 7822284272944942678060) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 12348809272) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154239495) (lf 3211625) (lf 111060607123476) (lf 3154239495)) (node (lf 133602945163411) (lf 1008885487810871312) (lf 8707709977384637136946) (lf 133602945163411)) (node (lf 134705007206597) (lf 119855089664052) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 945864779774967878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 981874338628845584) (lf 11945787428) (lf 12282159239)) (node (lf 136902151184553) (lf 954857684640038940) (lf 1098981670956761148) (lf 136902151184553)) (node (lf 123709890978005) (lf 963883578277150798) (lf 123709890978005) (lf 123709890978005)) (node (lf 1130536563082215610) (lf 909808493555515400) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6510092321) (lf 1008913530458210348) (lf 1098999263142838308) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 783718697629237288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 1062954524816015372) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 990899676335603720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 882782498684698636) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 14631067738) (lf 115461338054716) (lf 8633913990596238000266)) (node (lf 16175079569) (lf 8265123224305089069100) (lf 16175079569) (lf 16175079569)) (node (lf 16175194343) (lf 14967079004) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 9002812830075578630164) (lf 1224988445433233416)) (node (lf 33538930286613) (lf 8264916043329066860560) (lf 8560235103986494619698) (lf 33538930286613)) (node (lf 999917328870719638) (lf 12483264570) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 1044946171204460618) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644171) (lf 13086654492) (lf 909824986230177828) (lf 3959644171)) (node (lf 138001260109995) (lf 12214255644) (lf 8117513256112264724548) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 81368088477704) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909375) (lf 127550328438792) (lf 909375) (lf 909375))) (node (node (lf 88253503491431971867082756) (lf 1116999921649516590) (lf 134151559610406) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 819747499480105000) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 990896931314827284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 1099008059235991560) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 990868890009763852) (lf 155655)) (node (lf 127005875364007) (lf 878304194132918326) (lf 990883183661350950) (lf 127005875364007)) (node (lf 963883583311200390) (lf 9150539916047970631720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117020816129425576) (lf 111063492804644) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3227987) (lf 1044912086343942156) (lf 11476787339)) (node (lf 129754989961386) (lf 113262784905294) (lf 120959835799626) (lf 129754989961386)) (node (lf 8929206032956583854226) (lf 1116988373421981742) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17248952557) (lf 909828286174543928) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 3473791) (lf 945837291514511380) (lf 14161207443)) (node (lf 101717107859607) (lf 119856431841296) (lf 7453376419664914595896) (lf 101717107859607)) (node (lf 138003542139083) (lf 117661569302606) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 1044956066809110620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270351) (lf 10939760668) (lf 891820483057057828) (lf 270351)) (node (lf 35738221977629) (lf 1008919572671741980) (lf 9002956974950468698186) (lf 35738221977629)) (node (lf 1892547) (lf 115455096930312) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 13153894408) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3309875) (lf 107761535320076) (lf 1335443)) (node (lf 57727112224777) (lf 927848738104918074) (lf 8707709972986590625834) (lf 57727112224777)) (node (lf 981897982089117834) (lf 981879282806980652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1004423674323501094) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 3440993) (lf 1062930883167944724) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 119859854671962) (lf 134156257230956) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 14227767348) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 891820484734795844) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 878301992559493136) (lf 1044926379994693668) (lf 116558232961156)) (node (lf 35737953542185) (lf 774711497837576220) (lf 8707746011679214305340) (lf 35737953542185)) (node (lf 6241869853) (lf 131956025983066) (lf 6241869853) (lf 6241869853)) (node (lf 1121531563521933496) (lf 990868890009567240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1826971) (lf 1116999921246863400) (lf 990902974870536228) (lf 1826971)) (node (lf 12886450348) (lf 6715389554328785485864) (lf 9003074085033454960744) (lf 12886450348)) (node (lf 7852564549) (lf 9396019212) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1098976173398310920) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 7453313345080875483148) (lf 13221666949)) (node (lf 102816082665643) (lf 981890282822516800) (lf 107764488110136) (lf 102816082665643)) (node (lf 12322920488879339945998) (lf 864785694777147436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152620) (lf 13154115652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 3178861) (lf 127553281785876) (lf 11745239183)) (node (lf 1089973376418857106) (lf 756683905725431824) (lf 7748524321546269409330) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 8265006136212335362102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676543674628493180980) (lf 1004423676470984774) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416458901) (lf 1080953530431176720) (lf 13288128548) (lf 12416458901)) (node (lf 1531963) (lf 95661001654300) (lf 9003056046445689634876) (lf 1531963)) (node (lf 15034196180) (lf 1008922873085821012) (lf 15034196180) (lf 15034196180)) (node (lf 68727329366077) (lf 1098959680723648520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12953329809) (lf 94568939749420) (lf 6936741474914936373286) (lf 12953329809)) (node (lf 141300197728441) (lf 837761893560385576) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 105013292859412) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 1062958370958917640) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293829) (lf 3211591) (lf 9002893890470824935436) (lf 22541129293829)) (node (lf 24741897609229) (lf 16107462768) (lf 129754989428796) (lf 24741897609229)) (node (lf 131956429406352) (lf 837765192095268910) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 15839256684) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3375481) (lf 8707709960891962720276) (lf 9731956877)) (node (lf 64325255864341) (lf 864770297587728400) (lf 1098976173398622258) (lf 64325255864341)) (node (lf 53332287348821) (lf 116561118134336) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 1098989372571549770) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 107214866432028) (lf 1044932977064558628) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 102262903357468) (lf 1044942872669519940) (lf 9224227824150620029098)) (node (lf 15101304993) (lf 12818087944) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 828753594659684360) (lf 2105583) (lf 2105583))) (node (node (lf 88255274414894044026257412) (lf 107214866432052) (lf 6936804525309719674918) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 105564391079976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 6272640659568023879692) (lf 1106053)) (node (lf 8486285992611741450374) (lf 954870335600754742) (lf 9003074048749571244070) (lf 8486285992611741450374)) (node (lf 1663051) (lf 8855446054063609479208) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 12818513956) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3178841) (lf 9003001976861882023948) (lf 13624500363)) (node (lf 129754989961356) (lf 1117009268907638868) (lf 14093582418) (lf 129754989961356)) (node (lf 48933972369477) (lf 963870381587218484) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 1044940129259290680) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 94568939282476) (lf 1062930883168370708) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9664692240) (lf 945857082723811384) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 13825441870) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 1062977068226936936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 778263) (lf 92369915904040) (lf 990899676335603748) (lf 778263)) (node (lf 68723839311901) (lf 116556554731548) (lf 8707854105766852788298) (lf 68723839311901)) (node (lf 1925283) (lf 120952655151112) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 14764703752) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3359031) (lf 9395961868) (lf 872488965)) (node (lf 12349415590) (lf 1008908582051905594) (lf 101167015591986) (lf 12349415590)) (node (lf 7315480645) (lf 7084369473998944649260) (lf 7315480645) (lf 7315480645)) (node (lf 7584194667) (lf 860290894329774122) (lf 7584194667) (lf 7584194667))) (node (node (lf 94567664820362) (lf 3539297) (lf 93468420816916) (lf 94567664820362)) (node (lf 30240126951443) (lf 123158389555296) (lf 7453313365971596410930) (lf 30240126951443)) (node (lf 64327672045589) (lf 16107044916) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 107758515585092) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 10939924496) (lf 801734195516096548) (lf 5838659591)) (node (lf 11511308765289750364200) (lf 864783491727163420) (lf 8117459208518689669180) (lf 11511308765289750364200)) (node (lf 53332555767837) (lf 136354475212896) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 81366276538376) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564815) (lf 94568939159596) (lf 1062964968028782628) (lf 1564815)) (node (lf 516143) (lf 7600833269868454576168) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 909832137485139980) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 882808885621522440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 9002839847275296391180) (lf 1543577607)) (node (lf 129205167038635) (lf 105564056027200) (lf 12348751928) (lf 129205167038635)) (node (lf 13893197967) (lf 119858310889516) (lf 13893197967) (lf 13893197967)) (node (lf 131957302001836) (lf 13557555274) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11745222791) (lf 3408241) (lf 7231925398996240449556) (lf 11745222791)) (node (lf 64325255864371) (lf 7822176171160722800656) (lf 9002902918560800620594) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 136351656640566) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1117027414004498644) (lf 1062958376529264710) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12349259924) (lf 89619862355984) (lf 14764703780) (lf 12349259924)) (node (lf 94905178124558541550600218) (lf 105557411659804) (lf 8707755023276515573828) (lf 94905178124558541550600218)) (node (lf 778319) (lf 981902374833176662) (lf 778319) (lf 778319)) (node (lf 114852675792889672121417788) (lf 97859890610184) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 837765199141748782) (lf 103365233573926) (lf 303139)) (node (lf 1153027620231151776) (lf 954855485616848936) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 801722103908155412) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 1062960569982205960) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188972292462395396) (lf 3162443) (lf 8707754992490189996044) (lf 1188972292462395396)) (node (lf 59926403964941) (lf 16644595832) (lf 13154058308) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 95665833541678) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 16375513183) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3539321) (lf 882786896731209748) (lf 1543675923)) (node (lf 64324987297813) (lf 963849490866274320) (lf 9003074055346641010738) (lf 64324987297813)) (node (lf 12691900407449987498068) (lf 131954281152576) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880279) (lf 1004423677276291154) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 113260637044764) (lf 909828284765110308) (lf 33537050976269)) (node (lf 1548349) (lf 1116998268757737500) (lf 8707854102468317904964) (lf 1548349)) (node (lf 876647) (lf 1564680) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 1098969576328445960) (lf 2056431) (lf 2056431))) (node (node (lf 56627600613383) (lf 548916) (lf 7453331373773036159014) (lf 56627600613383)) (node (lf 125357547602052) (lf 113260972589096) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044840) (lf 93464864047140) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 9002677717688710758412) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 9002758782482003574796) (lf 1597573)) (node (lf 31338833174565) (lf 1008913531129298998) (lf 108863060230186) (lf 31338833174565)) (node (lf 7181393995) (lf 1116985074887098408) (lf 7181393995) (lf 7181393995)) (node (lf 16040960235) (lf 127556167467044) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957195) (lf 3342681) (lf 801722100888141844) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 1080981571400237142) (lf 15570108504) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 963872580610506804) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 891817742196850748) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 89619861569552) (lf 9003074038853966594068) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 927820696397660176) (lf 8560280143281303289912) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 131955623329876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 666609712007053320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 11275624488) (lf 909835981346619428) (lf 1319067)) (node (lf 68723570745373) (lf 117656066375708) (lf 9003002015344788996178) (lf 68723570745373)) (node (lf 1876069) (lf 127550328922120) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 828760191729549320) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 134149814779916) (lf 1409392645)) (node (lf 127555698237606) (lf 1116999922454822970) (lf 111062620389426) (lf 127555698237606)) (node (lf 7315480589) (lf 7084387488397454164012) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930605) (lf 1098983323848310826) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973579) (lf 3260771) (lf 101165002326036) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 756683904920027152) (lf 7453331380370105925682) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 113258019799092) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 1062957271447494724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1499287) (lf 954852740864573456) (lf 909820588183601188) (lf 1499287)) (node (lf 12416639145) (lf 1116985074618007580) (lf 9002920938456868274236) (lf 12416639145)) (node (lf 8389369941) (lf 16644014200) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 801722100888010760) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346525) (lf 927836092177694764) (lf 129749620555812) (lf 4362346525)) (node (lf 1564847) (lf 8264916056523206393896) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 76972190007308) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1062952873400696840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79187223900077411688054791) (lf 3522881) (lf 9002857861673805905932) (lf 79187223900077411688054791)) (node (lf 129205167022219) (lf 14228414548) (lf 134152767569976) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 11543740460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 1564760) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3539313) (lf 801722103438393364) (lf 1187857)) (node (lf 29140480991253) (lf 7084324422609508073488) (lf 8560199075189475590194) (lf 29140480991253)) (node (lf 48934106488855) (lf 105565599039546) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615636) (lf 111057050468426) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1946378259) (lf 94568939094044) (lf 828760191729549348) (lf 1946378259)) (node (lf 103916399583387) (lf 119852807651356) (lf 8117477227315245695044) (lf 103916399583387)) (node (lf 1827023) (lf 1080987064193646688) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 108856349065224) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 963877534318641198) (lf 11140792358) (lf 1368227)) (node (lf 581699) (lf 1080956277062271016) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1004413777510744084) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 129749620555784) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3457357) (lf 8117477196528920117260) (lf 2885787659)) (node (lf 59927477723149) (lf 1597564) (lf 134153572876356) (lf 59927477723149)) (node (lf 102158438020456222074355730) (lf 113261375242286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 891817741525762098) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570256915) (lf 3391869) (lf 891794095985967124) (lf 5570256915)) (node (lf 1499191) (lf 79173159125008) (lf 8560136028093227171896) (lf 1499191)) (node (lf 1549304248956297300) (lf 954868682440998976) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 119859854393372) (lf 1098979471933243428) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 14362001436) (lf 8707773038774536716358) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 105015977410568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 891806189405683720) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 117660831105076) (lf 9002857875967457067046) (lf 88859811084653856798556166)) (node (lf 12027736550504854511682) (lf 123156577386536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915945) (lf 105015306240036) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 801717702841630732) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 909804095509135372) (lf 286725)) (node (lf 100616656707719) (lf 131952334995508) (lf 8707773021182350671910) (lf 100616656707719)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 107758515421220) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403029131) (lf 3539279) (lf 8707809035685718540300) (lf 10403029131)) (node (lf 130303739125901) (lf 1080977171206242382) (lf 129755660517446) (lf 130303739125901)) (node (lf 8929206034056162730178) (lf 11677958190) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194345) (lf 1098983324385181746) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 3359103) (lf 909808494495481876) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 113259361976336) (lf 882806687940509752) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 9150593972437638709312) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 127550328922200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736230924) (lf 131954482479132) (lf 1044938474622779428) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 1015836) (lf 8707908146763358076998) (lf 68723570860077)) (node (lf 1876131) (lf 111063492804616) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 11945787400) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3162419) (lf 97865930522636) (lf 1204363)) (node (lf 57727112241161) (lf 864793393975787578) (lf 129753781469226) (lf 57727112241161)) (node (lf 120410416439435) (lf 11543150636) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 12819152934) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 3318163) (lf 909808493555646484) (lf 3020038157)) (node (lf 855780147877691534) (lf 1080983768276009050) (lf 134155183489116) (lf 855780147877691534)) (node (lf 64327672078421) (lf 1008911876090232884) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662515) (lf 1062954528037240892) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 89619861766160) (lf 846767993437601828) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 9150566924451595370512) (lf 7453367414664683094076) (lf 35737953558569)) (node (lf 68725987057755) (lf 136353804124246) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 882782497342062600) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269911) (lf 1008898686447255592) (lf 1098987168514752548) (lf 1269911)) (node (lf 12886450362) (lf 136347764326428) (lf 1099005860212703320) (lf 12886450362)) (node (lf 7852630117) (lf 76972189581324) (lf 7852630117) (lf 7852630117)) (node (lf 1157561459784024256) (lf 990889780730806280) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 9002812825677532119052) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 13087801408) (lf 129754318340146) (lf 90068884478223274941366282)) (node (lf 1495254456089477132) (lf 8265006130714777223212) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 132507057873069) (lf 12819333180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3260777) (lf 115458653700116) (lf 5301985295)) (node (lf 837769598262853778) (lf 1116971880478375952) (lf 9002857882564526833714) (lf 837769598262853778)) (node (lf 121510330671253) (lf 123153624596532) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 108864469663814) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 981891930814890000) (lf 12348489764) (lf 14429642887)) (node (lf 16711688377) (lf 981879282806915100) (lf 8560280145480326545468) (lf 16711688377)) (node (lf 123160135155924) (lf 9150593980134220103758) (lf 123160135155924) (lf 123160135155924)) (node (lf 68727732084845) (lf 81369766199304) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 1080958479508570156) (lf 1062977062656868388) (lf 1319057)) (node (lf 11806492703664705601568) (lf 7084333443002902364200) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1062926485121916940) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1062957271447273480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8117450174931155845132) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 14631329882) (lf 12617187388) (lf 8633913991695749628042)) (node (lf 16107962574) (lf 981879285088993324) (lf 16107962574) (lf 16107962574)) (node (lf 16175194319) (lf 15570821224) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 6936804515414115024916) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 774698309066784784) (lf 9002956961756329164850) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 9150566947541339553850) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 1062960575552520266) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 100066497314844) (lf 945853783786012708) (lf 6107389979)) (node (lf 138001260109979) (lf 864793387331960860) (lf 8707809066472044118084) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 105013292728328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 129749620129800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88255274414894044227608610) (lf 95668451377198) (lf 6936777503711955402790) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 7084387486198430908456) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 990873288258060308) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 666609713080860684) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 1044912086343516172) (lf 155659)) (node (lf 127005875298439) (lf 864791194952532022) (lf 8707854085975643488294) (lf 127005875298439)) (node (lf 1035941177349128326) (lf 954855488301465640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465768) (lf 111057050353700) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624270987) (lf 3277139) (lf 1062926485121859596) (lf 13624270987)) (node (lf 129753983303820) (lf 963886881576763476) (lf 127556905664586) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 837769590141796404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952553) (lf 105015709204536) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013756563) (lf 3506559) (lf 8117513229723985657876) (lf 12013756563)) (node (lf 135802102669479) (lf 123154966773776) (lf 9002902921859335503928) (lf 135802102669479)) (node (lf 121510733373595) (lf 119860592590926) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528305946681) (lf 1062970471157170268) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221207) (lf 13087244316) (lf 909834881834975268) (lf 221207)) (node (lf 68723839311925) (lf 1117005965339246620) (lf 990902974870650954) (lf 68723839311925)) (node (lf 1892515) (lf 12818513928) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 13556596744) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3326259) (lf 108861046964236) (lf 1597587)) (node (lf 57728185999369) (lf 954870335869190202) (lf 8560181056392919564330) (lf 57728185999369)) (node (lf 1053955576127045770) (lf 1008900880973856812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 12819185706) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774698310208405636) (lf 3473761) (lf 1098959680723779604) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 6936804531906789441586) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 14362001460) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 909834883244310596) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 837759150552727568) (lf 1062940778772611108) (lf 1237015)) (node (lf 66524816023605) (lf 92362466721820) (lf 9002893916859104002108) (lf 66524816023605)) (node (lf 68725718605853) (lf 136354072559706) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 1044912086343319560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237135) (lf 92369916493864) (lf 1062960569982205988) (lf 1237135)) (node (lf 532543) (lf 6862963506918730334248) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 14966423564) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1044936275599491080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072780933) (lf 3277117) (lf 7748461250260765179916) (lf 107762072780933)) (node (lf 96218878664843) (lf 1008911876090257472) (lf 108863999754296) (lf 96218878664843)) (node (lf 12322920488879339913230) (lf 113261241024556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080994218402152620) (lf 14966882372) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892722831) (lf 3244397) (lf 129752305074196) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 6715371526736136437776) (lf 891810588660383794) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 116560447045686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187076642734132) (lf 1044943972181000255) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 101165808402580) (lf 1080971122617221136) (lf 13556596772) (lf 101165808402580)) (node (lf 33539064487979) (lf 11677319196) (lf 9003074060844199149628) (lf 33539064487979)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 91262015537160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813457) (lf 107213927448620) (lf 8707628905994274553894) (lf 15100813457)) (node (lf 869299194305118368) (lf 864783491727261736) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798631) (lf 12819005460) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 945866977925742600) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 7453376395475658784780) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 16107724912) (lf 134153036005436) (lf 59926403964965)) (node (lf 16107962512) (lf 11677368366) (lf 16107962512) (lf 16107962512)) (node (lf 16040911055) (lf 15838576735) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3424633) (lf 9002857866071852417044) (lf 10805715085)) (node (lf 33538661720085) (lf 9664102416) (lf 8560280139982768406578) (lf 33538661720085)) (node (lf 66526426882133) (lf 117660629778496) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1099000918181838922) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 105564055535644) (lf 1062947375842476068) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 12885426204) (lf 1062957271447437380) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 6375637000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 846767993437601800) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 105564055535668) (lf 8560118003799113007142) (lf 1368103)) (node (lf 125908377182341) (lf 7822284270745919422504) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 7748299120674179547148) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 91268860657676) (lf 1138821)) (node (lf 8486322021408760414342) (lf 963877534855512118) (lf 101166478721066) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 9150593959243499175976) (lf 6107553867) (lf 6107553867)) (node (lf 7315742795) (lf 6376063012) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 9003056020057410568204) (lf 7453250302387237781643)) (node (lf 1433647) (lf 116561319788628) (lf 129756465823826) (lf 1433647)) (node (lf 64327403610195) (lf 1008906378532012084) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255348851) (lf 1044936275599810616) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 102265520676922) (lf 1098959680724205588) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7896134284241535614992) (lf 9002956965054864048184) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 117661971955796) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 1062977062656868447) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 516111) (lf 819747502097350696) (lf 1044942872669356068) (lf 516111)) (node (lf 33538661785629) (lf 981902372551442460) (lf 9003074068540780544074) (lf 33538661785629)) (node (lf 1990851) (lf 122610311200776) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 15570108424) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 120955675049996) (lf 1409359877)) (node (lf 127555698237606) (lf 1008913531397734458) (lf 103366038880306) (lf 127555698237606)) (node (lf 5033730061) (lf 100067101294636) (lf 5033730061) (lf 5033730061)) (node (lf 8389501035) (lf 882798991828877354) (lf 8389501035) (lf 8389501035))) (node (node (lf 94567463469188) (lf 3162467) (lf 6567806583544469602324) (lf 94567463469188)) (node (lf 32439284424723) (lf 131952335093872) (lf 7748461271151486107698) (lf 32439284424723)) (node (lf 64327135043605) (lf 16643981364) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 990899676537126980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 13087408144) (lf 828755793682972708) (lf 5838921751)) (node (lf 106115288719529) (lf 11274616860) (lf 7748542341442337062972) (lf 106115288719529)) (node (lf 8389402717) (lf 15033401440) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 747678904554258440) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826959) (lf 819749701120606252) (lf 1098993765584617508) (lf 1826959)) (node (lf 1581247) (lf 7822194198753371848744) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 909804096918732812) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 103359999082504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 7305757406889440149516) (lf 2617319431)) (node (lf 102816082649227) (lf 13825761358) (lf 120958627840056) (lf 102816082649227)) (node (lf 16040714439) (lf 123156845821996) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 13556768842) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3457393) (lf 7305712375291212873748) (lf 13892706439)) (node (lf 33538661834789) (lf 8855193839290336739344) (lf 7748542335944778924082) (lf 33538661834789)) (node (lf 1761367) (lf 12214829110) (lf 1761367) (lf 1761367)) (node (lf 136355885498596) (lf 1062958370959122502) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12349341846) (lf 107212048400400) (lf 15570108452) (lf 12349341846)) (node (lf 103916399648939) (lf 426012) (lf 9002902928456405270596) (lf 103916399648939)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 101158828146696) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 864786796906020910) (lf 107763280150566) (lf 319523)) (node (lf 1153027620231119008) (lf 963862685005807656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 882786897200971796) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 1098989367538040840) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1188972292932182022) (lf 3244363) (lf 9002902897670079692812) (lf 1188972292932182022)) (node (lf 33538124849165) (lf 1015843) (lf 120959433146436) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 8264961095818015064110) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 860290894866645042) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 3187075) (lf 8117450179329202356244) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 981863889644191760) (lf 7231970454783723536440) (lf 93091568025198314593337380)) (node (lf 1549291054346977364) (lf 136352327729216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 1044950575089516626) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 116561319460892) (lf 990893079265738788) (lf 51129237020685)) (node (lf 35738222026805) (lf 105561438289948) (lf 9003002007648207601732) (lf 35738222026805)) (node (lf 942183) (lf 778248) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 11408850952) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 1597492) (lf 8117414160427787976742) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 116559507521576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860028456) (lf 516132) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522847) (lf 747674506507878412) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 93467883945996) (lf 1138823)) (node (lf 22542605918217) (lf 1116992774085738550) (lf 111062083518506) (lf 22542605918217)) (node (lf 6107521035) (lf 95669054717996) (lf 6107521035) (lf 6107521035)) (node (lf 16846266603) (lf 127550328922148) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946263563) (lf 3359067) (lf 828743699055018004) (lf 1946263563)) (node (lf 96218744414351) (lf 1117010368419266646) (lf 15838576728) (lf 96218744414351)) (node (lf 64327135158341) (lf 1008908577555300404) (lf 64327135158341) (lf 64327135158341)) (node (lf 111830139851395719213236274) (lf 945860937725395004) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981046450943836164) (lf 107212047613968) (lf 765703198936973348) (lf 10182981046450943836164)) (node (lf 1515577) (lf 8043744265628499492880) (lf 9003002001051137835064) (lf 1515577)) (node (lf 9224371956933029609626) (lf 136353669906516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 76968229961736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319063) (lf 11274838056) (lf 108857557303332) (lf 1319063)) (node (lf 95509714830349899919687724) (lf 1117012562409111580) (lf 1044956066809086040) (lf 95509714830349899919687724)) (node (lf 7315726437) (lf 129755190755336) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 846774590507466760) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 6789203536828359393292) (lf 2483134469)) (node (lf 15570763945) (lf 102265521143866) (lf 115460666966066) (lf 15570763945)) (node (lf 7315628101) (lf 102266124582956) (lf 7315628101) (lf 7315628101)) (node (lf 7584194605) (lf 12819251250) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973575) (lf 3309923) (lf 103364025614356) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 79168327090192) (lf 846774592386596914) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 1008923970718318644) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 1062972120760156228) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1761431) (lf 954870333050617872) (lf 93464394285092) (lf 1761431)) (node (lf 136901614297257) (lf 92367298560028) (lf 8560235109484052758588) (lf 136901614297257)) (node (lf 6241820701) (lf 954876379022393422) (lf 6241820701) (lf 6241820701)) (node (lf 16846250203) (lf 828743699054886920) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830173) (lf 927848737165393964) (lf 134148203937828) (lf 6509830173)) (node (lf 1581121) (lf 8855211866882985787432) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611204) (lf 990868890211549196) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3383707) (lf 1098981670956531720) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 7305793435686459179020) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 14228676692) (lf 107764756545596) (lf 6862972516324592599178)) (node (lf 16175079631) (lf 7896134299634698403884) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 778328) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3424627) (lf 8117369114535909539860) (lf 9346855575561)) (node (lf 64324987412517) (lf 94567664025616) (lf 9002920932959310135346) (lf 64324987412517)) (node (lf 135804116164807) (lf 864793391358541882) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885383892) (lf 122609103208522) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 3959660571) (lf 107213926793244) (lf 846774590507466788) (lf 3959660571)) (node (lf 138001394393259) (lf 123151745187868) (lf 8707773037675025088580) (lf 138001394393259)) (node (lf 1843297) (lf 1117024657305698416) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 111055640756232) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 981880387217866798) (lf 120957419880486) (lf 1400995)) (node (lf 614467) (lf 92367298658344) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1098999263142838280) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3359055) (lf 8707773006888699510796) (lf 5033271307)) (node (lf 11068316684945203691532) (lf 963883583041880142) (lf 115462009143366) (lf 11068316684945203691532)) (node (lf 120410953392339) (lf 116559910174766) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200723048) (lf 105015306551346) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570453523) (lf 3416479) (lf 8560181044298291658772) (lf 5570453523)) (node (lf 31339772796967) (lf 9150422809263519252496) (lf 9002857885863061717048) (lf 31339772796967)) (node (lf 1794139) (lf 8043744292016778559552) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1098993770618060882) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127537679366701088780) (lf 123156241842204) (lf 882808885621522468) (lf 85837127537679366701088780)) (node (lf 33539064504365) (lf 14630469660) (lf 9002920943954426413126) (lf 33539064504365)) (node (lf 1892581) (lf 107764957872136) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 93464394285064) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 119857706909748) (lf 882796792335859750) (lf 88859811120682653817520134)) (node (lf 12027664488512300269574) (lf 131952670539816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 105015708942372) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 828739301008506892) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51042d785ab26f551068cc85a7233505668a5821f23ad05560aa819f02b10c161d98304a87f1f1c4315415875e5052a1ec3e500c20364209543b86124f0a162c03102820b1418c5439811610b2a1bc853103b242440e5435a136087c858417f8a9e159c0bf9433915650c647f87e4a85f072405cc13f02ad02d605a8017017108560ee8214a85b022c21753c383ba4f0aa15c3b70f3e0cec1eb54298c5210bc21580290e76166aa13c3b707ad50962da87230c11508e0c880e6a8430584282541f8cb619faa0ec65b03e20a72a0dc08b086150662a781c5282a159ca0bc85b116322cc4585415838a0f22a09c049033200c2a08c13d03920ce40ab540f8e72059c1a9540d87721d043318782a81715641dc87430f050fd602683f4a8131ac408982caa80f0334a02c1cd01e1500e2d281eaa803174402d8402a7ff071c0ab53fd843e4fee0f493f980e64fde3fd87c791f21f1a398c1d50ff2218446181eb07da1b042f9472d8e621dac39653f5845a07a29f9c00910c14fc63a584b50d994fa60ea803f04f607b29f2c1d505e209ac0f647dd8392054a3dac8650f6a1f7408f53df86ba06e2467c8eb119d4f6e17893d98e9a1b329e9c6fd02920c629e8c0fb02454f3e015801707e94f1e357874305994c0e25180fb024944fe2d782f503d944f637e814909cd402e1f0869901f611ea7f3c125119b1ffc43ec8d10fb921e63ff87b50fba048a43ac7190e3e1e0a438c04b07e921b60d0819f055a1de418d486b8cd20ab2409c717106a24244764811811202ba3d7c3e70f5d203e2ec8233061a018c10b480b829a20160a581b88f5f18b404a842e8333041408181b8800700cc00193db07c60fd401c85bb22b101b641388f711c5001e1f185bb07e9000e00180c100da030c06e80bb007200dc003909b27b24f6c01c819927a11eae1f1845107ea16042174199806602c4044808b033209a42cf8805229a171c9f4886b10da1eac3d788c3102217cc9f8870b227d20165bc8b4f08ae1efe1de82aa8f7b1574339845c8f73078498147b1a4ee10e493947078f7a202a381c809088f229c4384007818201b4061803b007200d401b80331fce400c1f180071fee111c9e99012888f4f3c9fc857f0b3e00e401a803b200600cc9fa87ab1186402c38593f30c7617da003d3cf0b92001c40287ab11864f7a0fec7670cfe241c48488d2832f23dc43a40098f5621aa003c007000217240fe40038182030c06e8191031a00ec01c8035006e00cc004800700064fdc0cb80b9016209a4044808b2266453c30d8247102e1ee443c84230a5a05fc22387e911b221f20cbd3db07c64fdc06e8039006e00cc058808b032e066485785bd07e906661f180330bd246c421c8199238917a61f193d2832f00e49fb803301ba02c4044808b0bd200dc0cb909a8bd3186430b913c832f4fdc01980dd0162022c04480b904d24f6c1f180c10072001c00181970f56203c123913d087245040ccc4c707e5065e0cc874d27ee00cc06e80b1004e4f642cf806d1186238c9f293f7006603740588089017209a49ec80c10072001c001870b032e091c89f4197a7b200cc06e93f7017209a438580b1011601b40c8818d007200d401b88130f6222ec0cb89070f7e1f8c0bf8439235506669fb803301ba02c40448027017209a49ec80c100da06440c68039006a00dc0be87e30f7e241c899861927e206642e2c8f7101d06660198007000606640cb88bb0f62204c12391328333238c461859f0be6170c2e293c727c9065e46688c30b3e1c0c0cb86450be2170c9e341978e061c1c2cf8199032e002400386790bd21d9c34b857ca7cb4f94248812ca7f300e401a803b20060f8c01983f4a7ef00d401c8ffaa7eb00e401a803b20060f8c01b8fe7006621ac9f4900500ce103c1f98451098e401c21c900ca7e70f8c9f5849107e54fc600380030c32091a9f7c43924ed4fb609f81b8a7d7230c47193e4911f1ed444753e9801200049f3c5c7080123163d788c4a7cb17cc2bb86c6a7c74a3c21c92a290571ed441553e18f5e21b29efc03b007200d4019900307c60fd42ce85bd0be6404c385900aa7bb21dc475888ca7b300cc9ec93d527b700ec01c914aa7b300ec01c93d90b6e452a9ecc03922ad4f3e01d8039006a00cc9e793d52005201e47c8806a7af16dc9eac3e307e94f4e2de84cb07ed0a9e1de82a6a7a300cc05c53cfa00616dc80753cd91ee20129e5c8eb10254f262e485f2a78f06640cb87490e8e1d9a3e8c8af0cab23643e846518caa16043284141828a050401853c5827604e401843d5876e0f529e1c067042d0f1e1d783c68dbf041c16546d98dbe160c36c53c1a03e09ec91353139ff6456413a9132a61309ec81e5303820e1a9c16552afa55e4c4c2219302a55f10f421b9308a2ef4c7c178917683d307540f4515d83ba162c161821885a30b448ae92aea083410480082df20b945769e0918b05a64b1a168d15d05ce0b441719170a77b4ef417382e322b54f0616a82eb22bd4efe8a482df246d4abe957915da77e0b6c178915ca77f45f416b92baa77b451c178925ca55f45cc95782df25fd4eee3b8876f2773017c03181b8a76f012c1fb53b5809204b2887c495094a443a9d9d3b3276a00d401c8fe6a76b4ecc79a803f1e394ece01b803d00863c7a9d8c27304f244ca9d7c1c50789) (ReplayFast.packedGroup 6 0x76c15f485f875e4eba1e2c3af07890f0e1d783c287830ebc1e0447987c211e21ffc3dd07fd10061ee8400880b0f74202447587c211d223ec3e108f911de1f084768a0b1544282444d8aaa11323e1c85f0f85217642f885c909b217c426483f90be20fa412c85f10491f5642f87d4833722cc0cd47eb91661faa442c8b31109214645988a28fa722cc3e9401390a2004a401c85110051f2e42887ca905f214441747b7914e1eda44dc8a71135224645388908f7723643dd48d791b2235a441c8d91105208646c8820917323c445c483391e220ca080c8ff0201237e47f88fc914323fc450484591fe211240dc8ff103522ee48488ba8f8324243e0489f9212227a43fc90910fd210e4848842906b242441a48d191a2239244cc8d11131213e468884e90ef23ac43b489791f2225a420c8f910811fd647b87f48f5323dc3d4488991ee22223b3c90d0ecd23064888766917f242c3b348bd921e1d9a45dc9070ecd1a7e470869e9173237c34f457d917a15f245bc8bb0af91fde45c857c8feb22dc2be47f3918215f23f7c8bf0af9066e3fa819a8faf1fcc0cd47c38fee066a3e0c7ef033504063eb810080bb1f0402e47bb8f860172009c7bb00251ede3db80128f671ecc00947ad8f5a004a3d4c7a900251f960df854f0ace22ac47f87e502be060447e87370ea622a4484884305c20d4aa78c04d098e0fda1a9c3b106a50d561d883548a071544281444f8aaa113a23dc3e108f515962a785648ac3153c2b045638a9e158a887c4ad221d53661f194d8a99b0714a6643d783a20f5aa52c55729494ede1f193b6a8f7156ca3d54a783be529aa50c3e9294150ee2f1943aa8ab070ca2a54158f325052a3ac61b28e950e61f39438a8370f9ca0d53e98b564fa29e3c1e1278d503e1d8940ea85b0f9ca16540187ba50021fac3e307e921c61f1887090d70ef443542a9877a0aa2157c3bd055d11762ae845c84bf077c12f426383be098a130c1df04c114662ac851887e70f8c1f943f787c60fda1f8c3e307e110b61f3842c88570f9c21546df83c21b7a18bc3bb062d0c6e1dd831a863b0eec18e448787d2121a1b9c3b906e50db61dc836c86d70ee41b5421783ba085a109c1dd042508660ee821884cb077c13242c783c20b1a165c1e10595123e1f4848e89130fa4244421183ba0842208c3e5082113ae2ad84ea89d3156c27444e78ab6139a18ac3bb06290c661dd8318859f078416742c983c20b22166c1e10599099e0ef826688270f94209440f87ca103a205c3e5081510361f2840c885f0f9c217443187ce10c2246c3e90919138e2ad84e289cb156c27243d1876e0f421e9c3b707a50f3e1db83ce8adf155c2b745218ab2148228ec5590a39146e2ac851a8a3f156428f54d387ca534aa67c341299d521e0ef9486a27b156c89e540983c250229e9c3bb27a553be02593d6901f077440745e9809a17a2a76c5b50dad0aae10882170bba0aaaa75c10902591fc63f8819aa9d301141f65469a8d20fb23efc8a70fbe048aa73c13f02a120e64788838a9cb01b415e54e38cd21a42a70c6cb07da219c47354df81f252c2a6ec1c907a9536ea3788e6a9b316ec1fb54d78396055aa6ac783054a06e2a69c0670bc6104aa68c0d501a200c21f6c3db07d9533e1dd86f3027a0c62a66c54f0f321592a65d0cb24d205d481b510da21a125c25784ab21e5443688684a3093e43d2886d10d096e4d8a245c3e9091553261de80cd10d5531e0de837b02be0602a62c5b30c19530e0df88b503021fb642f87eca9530714a5454c1838e053a2b4c54f0ad1304627984ef182152fe2ec860ca6db4db488984b3273d52f633286630b3552ee1dd813d062952e645688ef91e223baa5bc54f037e14d42b254b58bb21822840c43508864202a59d0f926e212649b454b187b60114091946907d9122e358848aa95f0fa41f184d2a95b49f486884a1253152ae0e581528917044c24554a98a9e1e642b29417078d529e1f3862d0b350dbe1dc836ea94b072c2b754a38c3201f42be8247118220664288818a9430424246549f8bc217743c142bd83b60af2a4ec27d1ff5526e1f48109091552661f4848aa92f171c02c94958be6524e03a949191921f2645387c8a91f04f418d548d83ba1764109548b81820a72a44c57d03fe1c1c460437187720dc2a43c62d012a0992a42c7870d7e1d4a156c3bd0559520e2d185f2a1270aa483fc6710cda166a27cc4d909f141ae0ec807d04910f5e3d283d6a0c341848359067086a424a835d06120fe10cc83554818b460fb283fc43920c341fc83e843f20c151fe3b987690e5d51f63c48752a8f704fc273547987721a8c3538372a6eb10ec21b9374a8ef06740d38150a8eb0764041824890cf229c4335473833a069c0ab547181f6010c17a84a310f244faa37c8a70fbd51b60f0813b0216085c2c582caa8d716e436b546990d21f8642887e0a8cf16242c58744a8cb16042c18744a787178c9e15463823a0602a30c4f30ac9517e1db87a503a20f4aa2ec7a503a20f52a2dc65b076a030414d48d591fa23fc46a54598cb618f433e54578f1a0f12a2ac54f0f2a159aa29c1cd07a951462d5861903b201f49f48247289f17143fc544d8d3612bc07c8123057a512e41387d8a8931c743928782a88f12bc09154458106091aa21c54518c5209e47b8826a883)) (q (ReplayFast.packedGroup 6 0x1c529aed06112164d742219394821b044408681b8a7234e44847843726dd591629b85390a4a2e82b21c47f09c5590629b85390a622e52b1fc015003e02da188d15d062158f610082aeac7709b46fc5639a29240ac1369218ac0304dcb005637ac260b42b1ac355108a2152ad3c0890c46098aaa2c7392a89516e0e0945b0f2e207442983c8a8b3150c31d8789037e5684a2c953e8c2306ec3c480a52b4d183e307857f0c21508e0dd87d30fd6508ab18c0a52c6158ce0619631837658bead087d18fa2039ab16c0d504160ab2b15c129025600c23ebc7d701cd58a623f84e6ac4f015c0ff56038ce6580ab12c7a50add588e3158264ac4306fcad0561f8e6a1d52b0ed5f50301586e16f8f9aac3318ecaa556178ee64f1c18c4883910622bab0ac2b306a5582e09b960aac27041c1635611829213a2b07c5652c1b53f43a9560b8aa60ec437582b3060a582641f88c0aa7f1e2ca9f5607a9a20ab2b02c3e907ce146ab01c0d9055958063758304abff055c0aa812b278957f63c481bb0c7a028ca4e55fb8e6e1cd467355f9866e509c3b5876d2bd557deaa48182abeb1fac425554b82be1cdcaa58182a8b322bc3b09458abe7012440847e58a761f92af8c24f0f7d57be428884aabdb23143fb55e984020aa415387792bd157ae10082ad2bd306bc18d55e788fe44f2af2c1f10646474aacdc3a12b35542606c950882bb04640ae55b9877256e2af1c5df08215786a188182abbf4f140ab55dd8b02164436d55db914222aaaecc3c72baf060caeac7eb10b5574e06180e6ab3b55e41f6559bab3a09341ea819d0342566aae8c7a328a5573e120959982be5662ae6c13f09d156661c4959886230c4416547d78caa1f5aae5c8a1110157263c683932b1d571e81b902d086640c2ae2c4172b8721fc22655c1886e49eaadfc6f50f0556f620b95bb8cc21132adcc73d06de56de3558782ab6b1e8c1ea429b8cc20a6aad9c5f32b6323143fd55af90b622c42b455adab5a110421d9272ab5b49dc21b928cab5718ac13355a98e820dc2ad3c63b0182196ca4e5537872a54daad2c7a329b9559e0dd95a10712559aad1c0c101cd568629d959f8f16159aacec24d0ed21db41b881a92aad507e45788d70caa22a440e80c10cb6507c47f822701d1566eaab877506e1566639b8354ab2f188c13053ed8ab64fb2acac78d2b270f1c3aa959191be2152ac7c1c1014e556aac6c24306a9562e44288bcab131e94aa75587838a53daac2c47f28f5560e02583f2aaa71e5caa9558183de08e2abfc2a7055a19b4132557d83a215baabdc1912ab554f62ad953caaf3200c4345577903a1f32abac739082e1412ab9c0c7089d549629d9524aae31e8caa7556f8e861482aa7c1c92a9d05760ae8180aa4b06fc05194552a4a22bc0c8865501cd55b6324859aaad702b40558030aad3148428f847f0a99559e0af853b037e22aca1880a5030555960e380f0aac704f418c551d8cb25472ab0c5830595557e060955aaabb0124058555b878e54a407355598cb6554aaabc24d0f7d5556a048372aaa754b4aa8d5170cf954c631d87890a86058439a84170eaa54c4282554f8686509aaa6c89f0fc5552e3aa95498fda2412aa3c7e901cd55160b38504aa870684aa0c1af02a154fea7f8566a847508c0c1553d8dfa1e0aa9dc5d9042954e62dd83f0aa6f1e341e355358bc61042a99c1610a5e1cd4282553190a2240aa92c1bf2a4954be0b887430a3d1a061aa82410f7d19ee340875d0cf554b60de952b8f2e0f1aa94c7d310b5549e06687beaa4b5154a198182aa470334a8554f78f3253daa90c13d0695547e09e8152aa3b030c226551b91ae19faa8cc1832866159aa8bc85d11b954560e7856eaa274954255924caa230334078550f8ace543645888daaa1719a43df55098ce61efaa83c661053952b688694acaa0b16dc1f8548f81d2523c33f47e98caa1fa2a81c88f10c9540639a850291ab23543aa54ff8eaa53f646f88aaa9f7089c8ab43d7876e0f5aa7cc5230add53de1e39445a88a216aa7ac8670fdd53ce40c87f2a9c3496c9268443205153563db87eea96716cc30454a3814a18ec3c481bb293b039c33e948f8faa2372a45c5ad29c1520639a88e4a8e3452c2d6915aa8db3c8c7cc82751eed518681c92a904ea4892a2cc8d70cf9515e33482a8a8a3044c35882cca89b0054010812ca88f237c3ac54459162159aa14c7530b4e1d52398c5ad0e6150861de94d4a8330124057540383b2528a162c3bb05894ff62dc864a8557077415553f18776523a849c3bd21254fae0ed944c82ff06fc0bf53e780724ff29f2c5a127d54f6e88694b2a75f00dca2353758f22518289fc78928b124462d393f0921f16bc9ed490d875e5062485c43d26e9242601d9480920f09e4a4e48ff876a522a47ec13d28d923e61d7945691ef0754a3848f184f65142475c61b288923962a8942090db068c43648e187ba4f9a46cc043227d22ce2d793e4914f0754a0148a387ce50a215dc1db057507960ea81e487930ebc1e4429b876a0a6a122c1d9048909260ec824884970764125424783b2091a211c3df0845159e2a7856687fb0f741fe440387ba100a183c3b3060d07fe0eb81fe83f7075c0fd429d876a0a7214cc3b505310c0e1d9830286a30ec41a841eb83aa07aa0f3c1d503cd07b60ea81ec857f) (q (ReplayFast.packedGroup 6 0x358430c8d729ac310d46c38dcb0d261a741dd83bd1ac2086c1088213003e16246c584310a0e10fc6c94d619dda011c1dd83bd1ae6362c13781e91002219c1f6843f088612446c98ea71ac1372e21a804707b639440ed83b90fee1fcc9f088032bda086c0f4826904de372ca438d72abdb5bc41dd83bd0422084c028801f0b12360c6c38f1b885e11244704e51ade2171c6c14dcb8eee0ee43c083bb077a09a46e585890c5e086400f825e9b970ee41de826904de09847174db59ada36960ed96f107720eec1de8db5043608b410882131c0a38247128e2100a2007c2c4858b0b820f6c1338df30c3210d4706842f089223849f08da50fed36d6b788dcb1b6a3866b788e509b6b36d47028e21086a38342e383dd03b63bb46f986191bca1fbc3498da58d3a38441dd83bd087e110c70c8da509763a9e283808b091a10c401085890431379601d80591bc936d602c80391b6a5c241dc83b7114e07a416b826907463a6a71ac03900b257b26dac03900b20f746da95ed121136d601c805907720edc2488db51d4e3c2c45381e905ae09a413783a31c693c2e02c97089d4f00e402c970907720edc45381e905ae09a41d18ea69b8b00e402c96f49b6b171c1ee81db07720eec1de8db51dda3b9c21b8dc52d8a0224134826703d2184c2c485910ff2086400487f50042100c34e84d729323bea776c3b9077a38f6316809504cd36d622184351c7a022404a8db49c7b0ee41de82670c5a39526e5c3b9077a3b0476c8e251e36011c7858e3d088610d46e58eed01165b3aaf6c8691e2b1f2c03a4f0b80b25c8a73fd6f908f138ee01c82df114d38e62e383dd2bd929c671396f12e2a16742db85bd0b760ef41dd857f0426086c10c83b90b02007c133858300420b3c71d8051002a0fcc5388f051d8e0ee41de82671c72385401c8f0b03b2171c1ee8f151cfe0b7c45387f92bdb00243fa88e10c361864224842f1dcd3c5634d8e7e9c77368c6cf8d831b3635b46b98d790c320f742e381d504de1a6c16f87f50ff2079a538c3b9077a099c10d96f114e2368c6cf8d831b3635b46b98d790c320f742e3870b03aa1a6caf685f294e35bc43be81b109d212441dc83bd04ce086cb8e8a711c761c2c7394e3b9c3a3c5471d80392e4709bcb90d70903d137963e4807494e31dc43be8727077206c40d183bb1a4e29c46718cd509b2379477b84c102a137961ee83b9077a099c2e385f3118600244708449085e37947438f1b1c7a0ae4b8fc6190fe937962e385f3118e2344b8f8e111c1a38846fe84c1097210e4b808de4ae3f00e4a4b571d9da2382473e8ed900721a6c16f870b0d965acc45357198362068c1dd83bd2e325232b8dc589085d5c661198156ae2f162c16757158362068cb89c3f502a15c4607c82e12e02536ea6d93aeae1f0ee41dd96d2ae0316841709700ae1b100c2bb8478ae17223c43755b38b4a56cc4535709a7ee01d2b83d3f703d15c162d0870b292d5c0e2aa80c70335233607c82dd11995c0634d96dcadff1fe440087a928de027c09256fd8ff25bee00488e0adf3224440056f78f525bd63e28074ade71edc40056f187760ef474cc5e300ce0862747ce8f1d323c2c3868f049d331c443878f189d1f3a3c74a870b1d315bbe02182e911995bb61dd83bd085610b42c4801f04315bae310941aadd316dc1fa56e7803e02c2b72c28d016d5b8e2db94f0adc3171c1fe56df8a0e506ab6ec70b095e1b2ab6dc5bd098a4edab6cc3b90776044c35882ceadaf188432556d58b6e4eda412c82511815b161dc83bd2d89565e1dc83bd2b2d5b4e35382c8ada30dec65056cf8c5a099ab66c6a52d9716d436d56c98d4a1b72b63cb5516a60df45b156c58112097a466c123119a229ab61c5c700b2100ab60c0432d715afe3b8877d0e5d520e2e39482ad7b175c20856bb8d3a03fc23c56b990f207aab5bc1ed2d6b1b2cb59c8d10ffd5ac6b52834aad5f045cb5356ad8d361b2ab55c1b10346055ab54c6a529415a9e0d881a302a15a963b8877d0e4d5a8e32d867cad430e3c47c569f87621cdc45d569dad3a328c1be8c9aad3b0e0c1c78cdcad370df409b86eb05660c8418288f9106a214ab4cc7972ab70704aad569796ae32e41c48c9aaaf355e40f4569583be077415456938f36181434855b78d5e56dab48c6e705660c94181568f8e6e1d52af8c03129a257c2b46c04303c95a2e05281bb03055a262de8870ad0f1efc1568251040a166ab42c1cb027e15bc3b584e8ad07188c32555bb818e56eab06c76b0ef21a42ad0c5270e6a1e2c0df95a107365832b40c1c9079d59fe01c82290b5e0bacb3ec0752cf74fdc0f5567982e21d0c28e560f8f16583ab3bc79d0e5559d606480cb006154a6a9483c8ace7057c39b8352ace31bec18e566f8386574ab36c6eb026e0c1ab2ec3452cb959ae29d8182acd3150caa5566790061fcab32c53b181d598e1149156acc316c41f6565fa9fa1d62b2ec79f284d552e1c4954aacb73e2492c822d228d58661c49618a82702240ef9412acb3022405b5653ac96594cb2a87112caf40e413d9156acab40a413d9146aca74aa4388925aaca35944990870f2759594638587112645593e054903a968f2d1c633852916952d1e293853b168d59362938d3cac97454c94f827b206959260a484eaac8f1cd4a9f5309a2b64c2495653958dca) (ReplayFast.packedGroup 6 0x3ec2c091bf087a46c4218842f1dda13fc22491a709b20164987c8e1240b5c2c23b5119a61e4b54902907386120b2a04ec09d00e53c3e2c1857f0066006400a90731e1e4e9c07d80330d324e948dd908d03aa09ec17a911911b211ec3ff84ff11a224442a5939ea2330bd487fce9b112541ce88c911b21563fcc83984d7082243fc26c9112a0e741cc68b53878c3207a4a27906aa0e71a64238913d270e4fa43fc888908f203fc839538785be41ce16590e09e1f11c4787841109ae44f49ec938720e64eb29ecd073212d4e1e07d907323924e1c43cc87927d14e1e16e82cb25e541ce07d869908f2224c3f0812305c20bd4165916c9e1f3c3c83991a3270e4e2478cc27b11ed3c3e26c84711a2e3c1609f84e49dff126424b911a9df7024c04a83709def1bf4b244eed8b0215fc228840f1dcf007c217482b808e07b240ac03f00723c9a1a7c043069e03e412488150b8a20ac3fc82bf0ae607b276cc049025a3a8e01380b69d033a8c16b8e809dab201c3fd4ed18a0e5282763c28907530ee41db83a89d8706f4aec4ec181f221e23f3c8ef0fcd3aee07f869d08f53aae2dc86dc9d4f0df46124ea58b725b22750c85d11e93a7e3c983c89d3b18c41464e9b8fc2048a6f8c7df11cd359e6fc82b11ace16c42d78ec09acf359c6f88daa9d2b007c0594df187720eec1638ddf8032009c0584d679c963a0c74780471ace377c25b82f529e9377eb8780dd2db21ae477f8da309423a526b3cd672db2377cb878df1093e037435c8e9580ae38126f5c5b31bd53a3e35c821f1ae93a1e251869927b13a0e1dc83bb2c2539f61dc83bd1b6939e631d949c9cef1ae40f782349ca31c343654e3984f607a271ac0731c6752442f84e278b8e17c270ec6a529311ae671397190d713866023803b1ad93856a1f83ec9c230bac0f54e0580760fb4a1f80729bfb0a54145862304cd37ae34586069bcb111c3f74dcd8c3653cca3a4dcb813e1ea2538c5890ca51ae653886b91b9616942d18e049b973aec2d88e1c8d7329c435c8e269b4b16243254d9b8b721b546c7c5910c9535fe310942c9ac316e436a46b98d7236943b8877d1ac235fc6c7872f1c0a06c40d18de502a1363e6d28cb70b72381470e95ed1bfa363c6e68de51bfe1c4470a4d8f81f252c424884a10db61a947084d7f9c3a3894b528cb70e1638526b0c6b91b4a5bc43b8877d1ac235fc7688ed90e4e5bc465b870b1d8d35fe1dd83bd076e35fc6c78f192d4a372c10d8211069601446cd967f1d29372e02381eb1002219c1f684ab1e09371625b94de9b1f1dc43be8dc50e4e011c1dd83b7196e0d2c10d81eb10021f24b698da30e16363a6e2c7710efa1ca47478cb69ac35abc6b04d73808608a4b3e4d618d723694b788e331ac235cc6e28deb03621df42748f05195e13646f98ef69b8b0164023822d2cf935ce02383db0b723694b788ed1045a07ac40088671212124470c85b907760ef436e823f0b16084a6b0d6f11b36360c35a8e331b8a0ee41dd83bd1ac2086c6e582110426007c2c482671ae60d3c64d4d61808e35840f54e33ade23aac6bfcebb1afe08b401c8e0d80b259f2704c5910dad36961dc83b72bda36947028e7905ae0e9c74d4da59b4a37e26f2c5b91bc937ce3528109098652626f2ce152de238246b68059007638742e38e191c1a218426180091c2213642014da59b4a371416b8dcb1bca16e46f98e2187720edc1d34e199c1a12441f64e0d87760ef436e86d90b160d241094df3808e5bc474e8ea11afa38d41f68491092a1b743528e9e9bcb0ee41db83a71d51372e1dc83b71b960e9c7524dcb845a35d26e2d5ed2de23a1c7538e831b8a08b46bc4dc59b8a011c6b081e89b8b0ee41db82692b2e38cc13583a51ced358640087fb10ce23141f6948309221c0436c473187760edcb5846b99ac21ae4af687311b8a387416f8e829b8b57b435a96f107760edc6d28e091c4237f434d82d51bfe35b46e5821b2d613696af682df1c7d1cc670282df1cf11ae67258d610e62386473386b91c42367c02385c70d36076c1ed8059045a371471a80090fea0fb420084b1093e112420c8f0f1df63b9c28396ec8d73399c2e3869b03b60f6c1dc83bb077a1ae46b680591b96086c1088213003e16241338df30c3210d43f78e0d088e36942174dcb8b8e076c1ed84351c1a3bb46f986191bca1fba35cc69b07720eec1de86b9043608b410882131b96007c2c4861904ce35ca398cd611c72387474180472db21cc477b821b2d9d38e61ed96f11c72382473e8ed503aa011cb6c87311d86086c34c849f03d61fe440087ff10ce234448486cd1ca218de31b87f49c7338fcb6c8731043638e47108efb008e5b3e24f94f5ab3a07aa71cc73104365b642e383db07720eec1de86b91c221a6424f8e39043216242c582cf004e041c1338dcd1be601140ec861929ea0fb271cc3db07720eec1de8051003e00841678d6d0b22242413388611be6076471c473187720eec1de821104260084b8b46b9808e07542e383db03d61cc440087fb10ce23141f694830be21ae431a87f49ac33584b6756d380b201d2b67ce3f2bdb0ee41dd83bd290f0b24163858b00420862753c3b907763a9a760c3b907763b04b698e789d4f39f4b698ed89ac335847334db58112099a6d2c449080135866d28db51afe367c21a8d871dda)))) (q (q (ReplayFast.packedGroup 6 0x18842174e3b824a0fc243ec6c7100f18ec2f745eb8b12085220ec62d08611066ad881e8824b012c02685bd0b760fbc2db809d002e00640198125094612649504125824a3bfc8894125824a3d3424b8f46824b160c2c0859d024a17ac20e8419215e442c116827b085e07a422487f900123a1c2289102883316042ce8419100e125c8834807885e08b413d81e90ff200242248e87092e114487e441da23a42b4884841d085e1fe422480091d0e114488045eb887a447424b9114883b08b443e8e3b21c5106624b90a8824b3fd424b8ff0813b00cc00c8017002a3c3c04e81251fd2160c2c0859d0afe0f842f5911d215a1a640ea822d083a440402c84190f8a1fe403980a703d110662e380090fea3a1c20c8449085e442220ec22d0d32104426b8e7f21c621f420e87f92212222440384309cff08b434c80ff1cfe38ea20ec22d03aa1a641f0887d0ff21ffc44488d108ea10743fa85c921663c7417582cb061243a278ec6cb0e16445243ec1e904ee09b487690b90c6b0d5c16645eb8b0616042ce857f0bd618d4857887d214a3bb421e90a690fb1a6421e90a7086210bc27f84491d0e21bc447847509b242a231ac22d04f607a43fc80090c6a10f4885842f08a2112474391028c6b08b413d81e90ff623143fc81d507c21a6443e843d0c6a11c487d841115e744f4165487d8d3208b413d81e90ff222240048431085e13fc224847b08ea003426b841111c2430a2f5c5810b3a17ac3fc887d045a38e243ed09d087a429c218842f08a213fc22490a51d76171c02c888b27c210022f5c5810afe0f8444485eb215e427434c81db01fe3aec23c84ff09ae10c420890a7214a01fc02c87a88bd722242c085eb21ca3aec21e84ff0862442a2f5c27b0b3a08b40f487fb118a07542c083e10d3217ac16f887d21ae18d62e387f50c6a17c243eceed087a43622f5c69904f608b40f487ff11a21b2c38585eb21b9201e27f84748bd7222475d843d09fe10c488341258b0616041f08f4b1e6a3d3478e8699024a4fa43fc87ff0b8a2224468890f1e8217ac79e8ebb09fe10c421e8f448bd70b341a683571f0a3ce2092c1d50b06167416f82f105d63cf47a08f3f05960b34184834d06ae3cdc79c85c90c3253cc7c2409d8b0616042ce857f0066006400b801501f6027434c81250bd63d9c78f8df11eb2201c44988891032238c43e82e11eaa0b341a683571f0a3d4243ec6992dba3d82403c47b09fe10c4383c43d1ebd17ae34c80fb07c21c1c79885eb08f613fc2188f290a02152c79645eb85ea0754449888f1112200c47188a711b21b3436585eb0c7215f2383c2f503aa1c1c44987e110064c0c05488d88e0f1c1c34c80fb08f2135c2088fcd09b23f72383c2f50d3203ec9f487f90ffe2224468847b2dba244427f854b1fb5049634c80fb0b0616042ce857f024a1c1c40382f5045a07ac3fc8801111251bc23d93af260613fc0bb84310a964e8421e938e900f1a6407d85810b3a15fc1f0880715e6076c170887d28de22449d793031eea016404f87b695e71604579888b27c210f48b2842f08a211248b18e878b8e01642004af388f613fc218843d22c921f647386992dba4f443ec888915e5201e34c80fb22de0b8440388e71e65201e07d946f275e46f2383c59d0afe201c383821b045e089c43e917b119a44ba43ec69901f6160c2c0859d0afe37c4ab0887d0599296e448881690fb089c1178a5b10f937c61798e8702ea239ca37930290fb37c440b889108f211ec26b84ff082210c443e4df19fae0c24b2d4a5b80b210f452d8431085e13fc224847b2e16238252dd175061244a2383c57f0b3a201c34c80fb0b0616041f08df105e60bb416582cd0e0e21cc44988cb08f211ec26b84ff082210c443e85c700b210042f88a5b082e1fcc31a91ae90fb469421e919c8e0f0d3417e88190e0e21f47eb830922f645cc7c28357226d3f5e1a6912f1f0a449c1ab911e9f0b186413a906a9eeb11e426b8411233d37c607d8df10b3a201c34c80fb0b023cceb6e90ff15e71a6407d847b09fe10c48de843d2355201e07d82f5045a5ae2092c12507c21a644038cac919b0c2410b487d8b92589a403c2f505e60bb416582cd202240047ff82fd06120d5c7fb8ff903ae172411380570c325222092c12505c20bd47fe4125824a08b47fd41258d3203ec09187d90fb621f444487c70ffe11e445384d708225b4c802409d8b0616740198019013a404c799822d024a233482347ad8b8e17ca092c0fb202608b4b77905521325ae411682ef05960b3482e82fd06120d5c80e90250b92015c13781ff1daa07a204ec0fb0b061674019801907c202748e58fe503aa08b4b779323024a4bd457982ef05960b349a782fd06120d5c90a92330b92015c03e81ff100e1eb2579d6b9239504961168033119902762c185810b3a00cc00c8017013a3da47ba80fb1ed24fa4400946f024a05dc7ef843d014a3f5c579854d08c210ba7bac27b05ba0bbc7d68fbf23620b347ba834d06ae08849c38f84a3630ba416583091f65446690283fc813b005c8d8827b087a00cc116859d03d220043e487f90b0615fc44480fb045a5bbc0ea8033003200541f0847118a2027402b80592232103c208845108ae116426b913d241211e410c869d2aae0b3c96f5119845a00cc00c88cd2231027604e87a8a363) (q (ReplayFast.packedGroup 6 0x3b3215fc0ff057d3b3672784371cb13ae687188629d3710f472c4e2d8b4a4fd26f4c5a503d1377631182649b2f13247554d43838a1e641e4941729991dee6ee8d431bd210ec7358eef0ef6365c3858ede8ef71dbc3bd87269b2f155c2ac8d2f2c9a34d2226c8850899354e1ef8ebb01fe40126a1cde91dc6440475c8e6b1e2616843b7877b1d363bd43938f030e1642e42ad855d1a86136476694d31c5a365c02b82272929350e2ad85590aba354c20b8d42a20300d46cb50e9809a536285cc55b0aba17242e38e2d29a63b326f4cddd0bd237a475c843b1bd342e47714ddd9bba10ec6f44ebb8a023aea871c8c50bdd3ae621b8eb8a173110475850a78d4e41ae08382cc905716c441550478012222423c84770aee105c1fe502580b617442005005911e1eca7f8d4b90e2d06ce0d981a50bd20542538c57f14e13f362ab85590992151a7dec5bb29e13a6e2608e9a9f3f0d341d34f838d4e0b327bec1171e853de62ab85590a913d7e1ab83a28537031c14d4f399e72159a7aec4f71ea3225c4314f4b836e06942dd8f4590e203c27a1c1b3034a05427a0c7970cb2070479a83c89e7f1e54a2a8f39aa1a19fa79bc79707853cd6a8d88589e6707143cc87350a4e0e3cb508f2dab221d4a78ed70700f13bfe00a857f27a93a6e2ad8559021212226f8c2f503d535c62ac855d1ad718842154d658a8602940dd8789072a55ecaec48f78e8605c41b848f18ae20fb245bc289016920be3c687352b251fcead695c68dd307241a394268dc7077411b465f80ce54d2309c54f0a661af49ba857da9721c52125c79b0e5d07e619e831a83eb03e434d82e10246512c15f405d80ba3d4a09ac30922ba0b2a04fc5a12db901767cd8e3b013e3cb402e82f5092200cc43c405d9f363cb447b81350066027c7cd85af1c7612447968eff05ea0174092801704d207d42d788010ca620bc7998fbc83eb12443ef41358066027c7cd8e3b1e5a0174092801711ee09a413d826d0b5e124477f82f50d321f7c400882d026a194c15f882f069a099209acf9f1f563c3c7bc40fd8bb2233204fc04d013d0176026805d013f03ec79d405d9c763e6c07e85910c261a64248804d0066006400a83e100ba3cd47a281d50b5e01fc09a87f9013e407417882eb059a0b2c7a08f3f069a0d5c1848f391e6e09b483581e91b9a205c0fa87b6826b162430983e111121fd43d4847909ae0fec7a1409fa7d207b47a5826d0c463ce202ece3b1f36162434c849100660174170809f21fe04d204fcf9b1c7601741708491006621e47cd88f704da3e643118f7680bb092c0fc85af05ea017404f85890c261a64248812500660f8444988e90fe611e436587010afa171c1fd96ff11b207ac136821b0c1a3f843118f808afb00542c484d708223f343118f1d1ef9092e01981f909220bd474d41f980ba027c07e85890c261a642488125009a00cc00c83e11ece3d7c7aa862300fe3d4409a889311221f8440c80130afa1fbc0fc8f5705da048a0fcc5910c260b34165834d0612092c0fc8f4e8afb16847b28d6d1ae23f9c0aa41358922005423c8ff11ec1027e0ea81d91ece188c7a8405d81fa01740ea870680bb169c309869907c2017404f87f480bb017401985a71be2164400c87f9018a3d447aa86351eb1031613d88d8813f00cc07e85890d32124400a83e1111211e426b8411013e1ea41fd8f5d05ea21e204fc07f1ebe0bd404f8f7480bb00cc2d38df10c261a6424883e103b209d4062805d0fe9031613a807d03b200cc2d385910c261a642488019002a1fe446c80c51ea9017603e81d90b8a41ac02e824681fb16443098699092201340198019002a1884316857d01fa3cd47b38f5101f6169c13a81d900fa031645b900480bb0f8444487a908f611e409a80c503f20feca07884500b903f62be82b1002a0064019804d024a12446b5862d0c42184c34c83e103aa16bc374882f01f603f43fc87ff1ad235947a58f390b8a1fd4468827b121e23c483586cd0d96197c39b87870dc622fc79ec84506a515f6026857d0dd203fc07d8f3c8dd312442d78015003200cc02681251ad61a64310862d105e1ffc46886cb0d9a1e1c0ea861307c21fe43fa88890b1211ec23c855109ae1cd42088f830dd23df426c8f7e8dd31ba40ea807d11e21ea41da865f026a03140fc83fb0f761d9a7c1cf831f9a01f41fd87a8905f4fa40f6826d1f0515f600a80190066013409284911ad618b431085890c261a641f08f351ece3d447aa80fb0b4e09d40ec807d116e091c14b8f611fe211e4449888f105e004c2be82bd03f20bf410c8f4e9fe3135c26c8ff0916f162430983e1102e4f2c44887b7116e11e426b83fb1fe135ae6b5901da03a0b7c1708f34a03b3cf417a8f549ad718b431085910b121a641f082cd05960d341dc8d6b1e6a3d9c7a880fb05da076403e8f851eae205c18488910f6e3d3c23c805b09ae3fc62088f5c9ad718b431486250c42162430981d505ea16bc1758d6b1e963ce479f827b1f0a0c242e293cb1e6e1fe445b81e90b92086c7f88f48a00b41ac1a682cc9fe351243064fe78d16192c2c4861f0c3a51246f54fd78bae103a77fc2771dfd3dd67f393e89e8710447a14f47912220b2799c35704c93cb60268f3a82eb0bcc0ba93029e3b09b447b4f0f8c460a143294eff85de05d47f381ec9cff) (ReplayFast.packedGroup 6 0x12f4096574d867a0862ba5c349049515863c5856086fb0df439b86bd0ea522b635f87911159511629b838f288a23e242fc1c5071a217a2b0c5370ac15bbe36086bf181d22b62b088ad115623bc46f87150ebe52122b1d6ef0ac55ca6274972909c55d260468262ae8f34f469086c119715d16a9b95cbab965582ba1c73502c25d063a9973faa920602b9ec6c5196d4476362911c97ab1afc35e8bd4ae771afc5e85739836e098c04680f098571afc35e8c2aae331db43bc9718ae6f0e5c3c386bf0c86150c0c295490eb15cd60528b42ae67052418e5731887a3f72b2fc39b2e11530e3c886bf286714ecb10839b2cbd4386a618566846f080411b4565a8661592855d0e1215659b48e456efa86646720c3c1872ddd59b617082f522d958261d986eb2c1259b2b97cf6505be3ea2b96c19d0a395caea188184ae53050c2465727834e0c72b3dc015081d217e29c885ea2071e6442fd44510bd42ae87090aaa14b440c852557faafe06e2b2bd67b00dd511e02c96571c4d4abea988cb0a0a7043c0dc504da88e2152824d2af20a6412421a904cae4b3f847e9843d1e5d3c7601c8f1cae470e34a0b566bacd607a2b8fc0391c5a01649fc431b82920c6ab35d66b0ff1204e409966ca5d70d1cb265113a2260b74975571d837a0e5447c57198da61c9ab8bc8a110a9587e086848ca03b0584afb961e9e9b0ce410b4187a03a3d3416e8fac830b06140c48186ae2b010c0f44edf8a9e3b7cad3570f88fe59e2b84c53b2c4250cc0c347e58f161f92b83c4bd276950f6a69943d054d5c0e20780d5054d5b260318216a34f16d4b6450a5a34e42941709162ae03151490a56ffa8a20c728d7d199202210dc8d756f982e20dcab7ac6431a755896b1291af233210cc8e156f180ce0852b58c0632d6159ce0689672addf40747b456ed878a3a8438b457d8d7e15f42b4557f835255fc15356eb82e20eaab6ec3590599582e39b960aadb30acc9f356cf8eda1de43974e958f0e1afc38a4c4b901e06e261dc0151d2930d661a8c3b0642312ab64c72b0c1d448e1709122ad730d0c1a3860e90130054b5444479012111ca0056b1861a085ab57c63b18b9598e0e29662ad53021c05b568780b23812abfc35d012255fab3fc35d04c930d6192832f186959f631d8c32ace70224153566b8b8a23aaa66c1af01e1505ea66941710bd598e3cc95af10bd595ea488072ac9b0734a1356498e1a4ea2b23c10d091d589e3b687790e4d3fc67f8856883f308040fc5625ac4a465421c918eac4b10d421f91aca97352e42b44c4d819a0a9a61ecc3d18830e3c1bb8c40987b30f41c18c4ca72f4e5c8c7843d20054e5e2218435200d354e03f8d52a6f706740d480f0a1334dec9cb84372131584608582caabe3011425b869b291537161708dc4abdb2fcc1ce8b34857b03e415e4d5383b6354a7bac03f1ee921e601f8878869f0b641a74dcd87be3732aecd6952be1571e83f9686a80709d4a0142c58b2e0b12728c5a11ca139c62d38e708c271e1c30955bd8a4e591a6b9c2e91ae50c460318310ab5b595c95455a7837e59aaaacc7972ab1557e0e0955e8fcb0e0c3f253eb85c24faaac9c4ab29054eb62e993aca673043c99c47d183861f428d8c5292361438e2d290e29c7300fc71c557b8b4653a2885c2e1221503160ea80c482eb00f40ba5575876a5c0aab0c0c72b7954de0b39574aa6b0704ad15525873a5492a7bc1c329ed50761da941caa3712ec752550d8f46509a9c3c145270d38b601c8e2c83f304f40fc4815808e2052a7ac3892ce553ce0de9536a9cb072c05c490987b62422475c1d911d523660ea88d890bf1e6442f54df850e569aa6cc4c32d515276a4e94d9147e0dec4c654d986fa0e544b5549d944e2954a4ac38912dd522625683eca90716b41f654558a0e10c2a25d57f04bd503e0cc812ca7eb1bf4b0853e98ba617543c1461389e6184a9f3c6e70609220e04480850f7d113e2b38883089d4f66013801901de02c29e8c06508194eb630e85b30b354e9e2ed840ea74301840dc5387840e0c6a88dc22f2cc5440e88d82df05ba440a88dd0d705ea4b52870d11b25e60bd4870511b85be0b7488d5375a93e4ee410b5339835a06ac993d5b705994c8e2ae80cf03713df62788f7ca6074c0c21f843526714c0e9958439264d4bd615982f8a46719ac2cd47d181821f44a2a490d8f32243290ac1d12c494826049850f0861481604482648dd31e7c374468182b606a434051b182c246728cfc1bf030146760df81829efb1e449ca42bd8d360af26b8c4d92d7506ce2f38f7d0366179c6b8517581f20b74a584c07980e13c4604515d8d4a123a89bc6a720e544a635386d6a22b00041f6510b81f21a6ca729700a213075446c944f11d5441e083812ca20316f49db50e3845a07aa3e3c7c70fb542e6021812290230a1c408500580725c227e6cf4b01693d0e2c885830ca53c4e02394f4836f022413141b39e8606cc7e68e64836706dc6d781b30ab25bac72c41b383663c0e2198e4e9deb1f2c4394eef86120b22771c5bb10e135c63bf876f0aae157434884668ef707642cf971e8c670b2c1b941b78ef635c40db45ef8c6617ba76fc7ed118139c63a586c6836f02643b7877f0d2206dc2ab81a50aba39c2766c02702593a6e02b93e69ce303c4236477b9d3639c43bd8f431f7a))) (q (ReplayFast.packedGroup 6 0x447ab9cd73921a212c48605739896a12cc93e550f8bba084a33ec7952a1e19f2a8bcbed18020ca45f05213aa2e5fb2892d1251f1147c6621890d18ad45ee5f6890d17f93c862d280592cad089679782251e413f860e380f1019a5ce27b9d17b1fc208947b9517b845e088c9094fb19f6245ecc188f669f633ec4c18821d1ee53ec67d8821f23e160c61148223225d60be989826f278160b6c1692a8a27309d413e9138b05b3e641169158b05753349ff46758bb6115c33a5777838e5ddac14cbed1766609e1c88b36b04b545ca95582397e22f8c1948c16afd307140df8b34aa2f545cbf45821893212a49ce501584ee09ac80a54d580b65352c0fd3c52981567641585b1008e5672c0ec5ad23913dae1148f6a9f5f071c0a84f71807201c49fb81ec9edb16bc9564f4fa3de3db47b28f4f044a3d5a7b6cf6d045608747b84f6d9eda3eba8f7d125045e088c114912ca24b47bc892822722f147be116821f23dd471e2d485a3238d4de62d285ab0b624de2c0dc5dd0429606695684b7219d3db61108f6ca8e351c42d785b124f9605e34d86cca4434884137929eb02b4a8425b90c8a9f749f493a84af218147e68f08f9723f23d4a8f0d1e129f644828f0c22d043e4782c09cf9704563d4a751c0191d4547e611682211ed53eee34c86cc9edf47e47dd8f5904423dba8fcd1f9230e089c89351f9843e08b48fc4f779f323d4c1378f76b0233e4c8ee980f843e454ac06c5d3301716cc305580989de3492c03d22524d609ac8ab58059f26454c116929ca45b0dec916580398022ff42788bf8b0032fdc5fe97ff8a6a2cdab2bc0392cad480e02c805724055ff602c805723b15f4635897d0aff716ac0f557f98b525102bfad3b12fe95fde8ab922504de4aa290ed14d04de48729d8d3b1244e09ac8ac57f5a43249b413791489e6b1e5c79a952ca45b057c761505ba0b648b41369188afe7006c01480b6afe31de42ed97592f695fbe0b08529233d5fb63cb83c8afd740d493a843725155fa63cb867cab5f56bca0a57e7a4aa4a7438692a0afcb545ca95573f8226134a6adc73702be5cfc3aa4ce799ce56641aa87391ab55f8eb148548a2df05ac8b757c78ef25f1a826c38f209a5dcabf0c5b922515d6e41992f4a9731204bad457d8f2215f27bec79109e252e47be4097834e06bc04b93c49e7b3cf49f3560f8f021dfc31382672f6e02340dc484d87621b9c19282b3118220fc4269519a7ce4e4e0c78352a6bf045c0aa535d83865462848c6bd09e614ccb075061a12210f49c9490ba0c24d74485844508824d7aa7ed4fd29091136226885aaa33029429c9518a09b150c82657df83be0a2a45fc2b3117e2114a7a41ff80b607faae7c8432b9d3cf679e8836afbb18ecb4757db87020e0c5bb53958fc2232a684c7931a113a867509394afb3187432557d786e241aabeac5392d151d3e46f874ea88b07143cc944490bf1e6442f4ff18f221b942788ff0afa704f4a6b57d182261232be7c3a705195f3609e97b8889f1e2c22757cbadce103abe4c40900d15526aa48182af8f115cae656ed837a0e34b7657c582121332be1c01b005202c2be0c38316d15b9e00a96e6857f1a6c15f4d098f0e3422b6ec7810efe1de418e81b92dba414e3c0877f0216414abdbc0912f6d43d6023804321e95ef63c983c4a2df5ef429050ada15a0b848b757bf8d4e0b2ab76c7932dd95ef628f84830a995eee0658068af73018cbc65113a22646ea964d37105be4b22bdbc62704cd5456a8a8466af6b176c20554cd833e53320a2c0cb028a01a2bcfc57f2f3d5ece3cb979c86ef0ddc1c6838f16d95e1e3539786af63077c14757af8f2a5df2bd6ca7514d613c453157ab865e3352bd4c7930f2e34e2bd3ccef19ee13bc67657a586de099abd1c4f119dd5e860df9708af3f160433a4ce782c2057c6734c958dca3252bcec1bd071a5dccaea817caf1b1e043ba877f0eda5e32bcdc373074d5e66312842eaf2f033c2335781948e25cc1c689f6aaff021c04281b885471e043bf82a1054655fa9efc7810efe5e04ba493deaf2b005400b80daaf27043c1ac82c680c30184207579182124ed2bc7c091037159ee3b687792b9a15bc2ed967aaf1b527c10c565f837e597abc5c2cd06395e26312942caf0f57e42695785875a0dc2bc1c70d27455dbe0ef81e1149a5be451355a78e6a14bc0b0976e8acb14ec2b295a6af03189c13057379a7602a4b9b577f875a0dbabbec53902fd5dee442885aaef3174c30557578cca199c3bc8481027e5d5c27494bd0046103abbbd5412ac95dd609e833d27fd5d3e0e586650cce1db43bc95cd0ade59eeb3d974eaee706f41c683c4aee3077411a5723865e5c8abb7c1812a935524a424c4198822d041bd8c22aedb0c6418b814504295d9e3ba877905865d9c18e57418a825d02bb5c13b27fd5da60af838128c55d9e0d38372aecb189c0db561da9ea0e240af961ca7f300e49fc8e2ca4671874327466f8cde48cabaec76d0ef25d72bb1c01d005602dabb0c1d12cb95d7e6298c5b09de31427fac11d014a3fd2baec3490da21caabadd7570b355d6627384e3028e103ababc3e907ca138aafcc1e107d21ac42cd486d866e57e4100886c938b270c4e2859aaeab04f41a093feaea70b848b4575183be07746264481890251eaba7c7790816103ca3d94e70042) (q (ReplayFast.packedGroup 6 0x78c9cb90ac95ef428c170916095cf03440488c4a958f16242c0860c91cb2394a2e8167075523961db87a30aae19a41eb945d02ce2bc490a8465016a117c291868b24520dd457b886b055202ec3d7835f2892316c5738c3315b62d046148c2b0a8a30b439a841702c22b1c4724ae78a461b0435f944316962b9c6308c673102029420b85b729e261e48034af7a8ba0edc2ab83d703a2203c57b835d053e06e257bc5d9046619a47a687be95e32bc41ab835b05521efc9f4823301aa2332578d5b7264e3bbc164802705520c2c132862b0f05059e3d1954f02cd2baeadb82c882cf19a41eb81d115d6566c90a8557076e059c2db83f127aa151400b801902e6312c90a85b729e20744aa04aeb8b020944a1041678f4619a41eb81d108be59ac90a98690aae0edc0b3880f0bb22bac2a58af11e9a06e2578c5d9101e142c28884e50f06512418794bf0b061bfa575c3d7101e566c90a81d10aae0edc2a28aeb049e0a7c0dc8173020a04342694aeb8bb20edc3df942101aa51941aac217061e1e0a0b3c66908be61eca2e959b242a148c345846524520dd443582a901760904c3b984d0bfe5d1c2a2835502ce33146508afd197a2d8c0b09537158f5534b45416782ce2b1c57b8af115d654dcaf7959882cf2d745a98b590e6a059a563d5f519350d561aa86bf2bf62b1cc408b8f173e059c5b54ac7964e2c6c57f8ac72a6e57bc673435596da62045948b01163a1ce40b0835496db2db45d08b910e72059e0b38355aa6e57bc1aa588183760294c4082f52a8e0612c40d397202157d60af95992bea5a2ac26c3d7309a0d1c9149747ae8e5cf465686bf1a3d61363d1959b07ae48542ab83b70a8a0d1cc26860cad6f16bcb5b587fb0fe2a5c55d86c1141561feb9e8a950d7e27ea625cc4b10d561f600f80d1042e21aab9ec6bd2e7961ee3d79865085d61e617a82df217561de14180b4b0eb150c2958b5cb0e70584b455871a54a4a3421e9036b0db1ab4354878289d71bd43c186ad09d561a61eb86690aae1e8c1db986b30d21c8ca765869876e1e8c2ab866930d60f5ca7185b928d61b7438d92150f06151430f98710e89619606887beaec312e4a9c4f4d81aa3d32b35cfd70bae0184033886aaafb176410b542185521efc02f82330bb2619c19d8216a4531e8c91494e308be50842c085b70b6a49f4956957d30ca15142158435252550863d1954f0f4648a4a71945d07ae19a42ab83b7068e619c3069215055216242c593e930ca15141af8744a45351741eb8669052e155c3d183b70d16117c232986905521efc02f81a9035e034473f986d24525084c3586d72ec2085c2c4966b30e3566c329586b8d461a843c1542183a2155c19d830f0dae1a8ca10566b8aae0edc2c5949f0dba5c04a335229b0da4aac94992292cd649f4c35828930df10dc81e566ba2b6169477183f51f3640f49d9822d04da59aac36c5b90c9261b2c34c46508be517414287af30d216e4c36c5bb252649f4c35c437016a40f2c34cf0f28b9619e11994beb0cb51741eb86690f46538c232950530ce49f4c32903d016a5b9c6ef828304d24ed48ad82a921a23fe4ace82dd046617644669248b0cf1c8c36c5865aa0a4ab4221927caafb1e8cabe4ea183821e4c75083c8b0c706ec1ce80a30305541e0639506b0c316cc30355af838a56bac2fc6ef0dda166ac2ed5d10506548a98ac37528b94c1e98a931b093e4c1ac2dc1cf0f4a509a182c34127e10ad615a8304884f109c22e5859805210c2c2bc6f109d101e61ca8ec280ef01e40008076b0ab16242c8848d0042103ac29c6c10d7a32e2c28d2a1254e129493e584f8cb2049abdac40b2f6a61162ef8782b083610430756efadde6112c26d46727d1612e95082db2481612632f82ad0ce65ed2c23c79d0add611665b8c0d0d8a30728aec4d522ba133ac21c1c1078d562e39b958b274d20962aa83b50cc2209414e5529aa52039ac20c2350bb2181ac0ac58b0c0d53ee39b958a9ff33fe4c0a94fab07f60e4c1ecc27188660ee1c78c5cb07360dc6518393197160de1c5839919f160d62c58060ae735ce493b92a7096e432a753c57f0b121932611cc231d4e30cac19c1bb073a028c80e4f3d809a0fca0c5c629085506260c581891e794e4e42b88531072210c9c98304b0633e5421c8f8eb01b1dd43b48690adff05249fa913d20025bfac04c7690ee61c9aaa8c13d063939ae14d95bb110a208a0d9c1b31cd5049e3cb955107850486093800502415bceb7981e49e731e540df8f38aff305dc0bd90beade316ec3254be7966a2fcc1c48be6ab2712dcace55739a6e33cc1ca8b80a91349e481c8437251d4f6e01b94888623042c18851c78b62471a9e0c6312ff134263c88d08a74f1984ab951118076564a871c03921c538e62d58e3889031bd4240431b8dfa0c6a800c5e32de11f7e07d87de9fcf16cc7f34d27a002444469a84ed1a4d3356a8b8cd506560ccc6654cd599aa0c9c67b445788ae4e9a9c7c6833019422e9b5908b086e4e3a989d7e70e1e1c44955505b84e6416a89cd313305e4f04136903aa22340042799808a043174c2db860aa003346c68f84f11a2d3fe6a7d84ab095a4342139c273200109f6312842a84e709f413982791ff14006888900104de4082888c27b227144369ed910d095a1254888511f8b66193a7fbcff704e2) (ReplayFast.packedGroup 6 0x62fc97084a330d24bb2c5fd2d9315e4ba2c5dd8b9087a11142578499317662f4c57986925bd62f6c3492f0b17761a49734f0b9c5a08b478558b98b060fc2c5bc4491d0d3c762cf803d04f638b411688011e3a51bc3e480a500ea003408f58b5887a111409258b3a7c20ff2403c8070d9d62c635298af8a0e1232092c3f107e616047d38fa3002e0494a2a8fa4b15b08b4021870b013e15dcad950d385be0bc417a90d2a58f62b416e82ef258d62b687782d721c90c163798304b15714d448658a986865a02ae7c5432a96629c31887e32b9e0a32c53c15f0712060a80ec52f203961e63cf9878b10b1604c42571f845a5c7abedc4c50db15b1eb6383772fb62d9ac52c5b30d16192ac51c50729b162863918234ab7f162c2c1860c836706ccc35455b8ab656fac4fc2d1196d39e63c48e78aaa718fcaa9589d8b06192ac4dc4c5031b16f41fb40eb87560f52072c0e5031a03aac4cc4a9094e4342c4bd897096a12a48df5897a38a12bc8dc56998f1a05842978ec2ac6b030cb4c55db8ace576c28253ef886a4fbaa96c37b2a5a057cb1a589387425172c0ec7a307a15fe6170915aa9673a9ca5957dd8f125f72bc7c7a32c99587e2d18e04aa3315fc2c586dca9ab0e0c0b153e781b261b4b0f539584be0234bc75393843a087c7c44f6b9ed6474a965c6f30e5d121e2848486a1f316242c882cd2ed9408e31084308bfb17f4301859aa02316542c386529d2b404413590229a0b163c2c386069a0722e4bd84d0195ee4b2c16e90f899f7168cc0e4a4f892a12ac84446098b1216043044a458b1a161430449818b1e161c30448b98b2a161c325484d8b261614325483f8afe104241dc5890b02181a418d3f520020c6a3eec3bd0f4219a43c142f9865e0e3c35f82f88fb752f4348406f807201ba3ddc5c90be11a7e228842e86cf04f41dd8783063a0d9c99c4679864e07c48e94179aff23fa40bc902a8c2b1a2c32841d783ae53521a9c4d92d850d4602480b6860742748b89167032b03ec25181938d3211ea0c7c5bb2dad0626234816708d505ae02580b0822b05ac08a41658b4a08b471695b10f59058e19282b30dce1cdc3c386bf272654640c4883111da23ec47c92f505ee3a5438987530ea2010c0ea84a90b3e148c0ca884729ea0d4c1a88191031e064c0b181650c3209bc9f3884d107620fc2e18303045a088408f87d90fb6225c29b84f70c2a1fd43d4869f09b21eea30ac981242a2912181c04303d22004a37811e832b1afc39b878705660c94a8c88fb0ea218c43a985230dce23b4389859f0bce20c497a8e9509520bdc02181172726062447c82fd0e0220e418193e72c0208842e4812f032a04c442686570cf218549ca9893312a22e41a187dc917307540218cfb1a0a293c68098970ed651ecb1484711a0622e429787f50fb2047ac4bc6310d2162560e58150b127624c90a834b29554e56254853b023e4e542f85893982a2fc4c48c7a30d21062619282b30311546641a88432a315d6e15994f5023a5d6c423588f81821f5ac46c6f109c51b4e36986d10b35622e1de86710f0562262eb840ab10f0294afb585982de6162c42c5910db957deafb8752b10707341e75881ab220f1ab46c79d0db13b06b4680431d8161ee0b8874306dd61e61a383d0b0d316f41f8585982d600c2ab6d54d2ad96136c2684ab094e125c75b85071d65613675a849f09623bc42838f00abdf57bc75a5833b0b2166ab9dc1a90a4155be0b8956e8e771cec39f859aae1701341fb56e1ae160ffa914c5ad245159ae0498430ac47175437a859aabf7012c04580b0abdf129c75b5043a086440aab6cde7095e3c02aa6c4a7096a378aaa0c80321c554de2aa85510106186c211544f898e441a708c22b1c2118d608386349ea33d441f650e385ea438a7a8cf5109e90c1e41f8306a88718641225421895612c47804ed1897a3b42914c49f24514ee6a8183eca4530fb4a8191038aa2154c34c8474a1ab125c75a50ad89ee016444a800907fd428e2a9854f093213dc6739043911222527a6c89910dd363e2aa85532dc1339e2a8855301f611da662c6f128f532f602c83fe81031714040824902c61ea2650c50b091a122437a95cc98cf00e405b80b104d203749fd4c2d8ff230b2630c8730012200c616c8c31c5a18fc7134c2b8a760e54a7b4c298f3a5292322c74d0b4e19125d0c1c522052e7e2dc8d8f28d52e461dd86f30f052db6323956c9697188c329441d812a1072594c463019a21ac580c06716012c9e2ff85f90b352c769dc821882cf1e8caa7816695ef2bdc17a82df21a92c6e053973495cf403416f904282cf19a43d1816729c60f5ca2e922903a2155c1db8ae72b360a1415487bf035203541a3833926ea085ca3397012e8d2c062f1840e95e3513c0f64ae787ae0ce43d1816729c619a453883d728ba48a40e88557076e61f457391f916020d1c1eb4ae7842e5ac406a81b90f7e0d746ee48e58df213a20b3c66907ae0edc2ab945d02ce07443458465016a239489c8ae715fe51243d1954f15e12bfe1af962295e30edc2ab81d107ae19a4a2e868b242a11940b380b511ca44e4573845f0f462bc49149695158e09941ae835f18964fa406a860d0b0a16dcba3854515fe2c06600973b18052bfe89c87af2c96148cb158aff196e32e45ab8aef19621c24321983295ff))))) (q (q (q (ReplayFast.packedGroup 6 0x52ea96cd13913214b5e59b87e517d14b3e5998b3f29aa2cc2966cbe929aa300a870c1bf0a52438291fc53b037e54fa57bc62b06be099a3fbcaf70fed445e30e861f0f0536962bf8da4a1b316c486c50dd870656f2854d11721520b7c86e522b8ed6509a8e3d07f0b36188c3df519bb12e42a28b2d6032f324592704c5811c11466657f83cd0f05096e12d866d2a4d465e43f93a6a2cb1ebc1544d018286340289ac3a7052944661d380b105294396352848ca1bf4de48e391990b3e465a86cc0472af20fb285cd649274942deb0187ae982713cc2768c12a11f4c1424b930a9f4b423c24a90869eeb177c37884129e3b033c064842e959f2b441948ace9e330a54044828c9e2703d485c47df89321f7a71dc5b11e25374e06682ac9b9738ec1f94d018de2139a630c1bf0a52159a616c5d9120f04f4b6448e1a8d2048243ec90722b209dc81d48798dfa5cca403d24905ba43423fbcd0123351eae12a86c78e820dca2f7c0570bdd1a7e19e8e988c6f071c23645ef844601d22f5cb1b15bd15ee25d98b087f710c409985ea87df18a4286843083271144580418b8bfe617a099c41d2a1210b2092c08f08aa10b2080cef52da503862c585830c0d037e286818a80fb085ca46805f0f7d004e2219239088a01f400980df1e79004e00990ba81bf0fd426385b725dd01f61f78013087a111403e812501be167c86f84c50972439486e801121b501f62cf8445087a004c0c983ef01be427403e822d21b631841a990dc81bf167c2f48f3d098e130497892e900224b8a03ec3ef00b200d42cf8013088a437c6ea8dd307ba11c4283841d213a42dc0ea827b045a01f430c971f185a31843d480e101be0204b61813302021fc213ac44909fe10aa008c4d90b8e0f7438584970d3209d4008800d080621bc00493e111a2230c3fb85ef0d8d0fbe009843d088a064c04e90d7022a4b420c9d2db21b204562638f3c813b3bb422893d5002a005cb8d840e802710f408a8017002602749ea85b725a63bb496e409d888a10f404e8115002e004c1f78491007a045c9ea85bd03263bb424888e1259e458c852870b0d3209ecb5b4193807a4b640c9916487df4f5488c84b9259a3bb496b401387de004a13ac6990b8e169c26c870b08f2222c44488c511c621f2009c09d04ea12e4248916722d2004c7aa43ef8af6027413a84b907ba045400b849103aa0bd406287f90ffe1fec44488d1118a0fbc34f80fb0d32372c31b83fb08f11a7e9eb92e487df169c1ee85c70c6e0fbc97046378b4e1a6431b8fba8af7027413a84b9098a124497692e700263eb213ac115002e111413a92f10b7a4f5213ac44504ea3e9a1f7c70b100d09d62228115087a4b6c04a922b04ea027424883ee822b0274248843d088a04542c4869f0af612e425f92db25e218b491582750f564b441f7c05922d6169c1f747ab9eea1eaa2bdd23f0d3e15ec43c8059013a124422292e922d213146e592ec90f315ec9678115088a10f404e857b10f23c647d248798b02162447093d5002a103c22892d88af71a7c08a85810b120274248843d088a21e49ea801500262384207845125b6131496f401381f60f8401e805909b23c742bd8577080621cc3f087cb0026047c04d807091c34b4426292d490f31a7c07d8115013a124401e843d0d3221e47d288e09e3b03ec01e805909b211e478e889291c345948b1862d226a076403e88e09f4b16042c493d522ca3dd600a8f1b88a2103a470c3e100b21364009889308f11a7e04e8445022a16047d384b9098a3e9402e93d4822b027422281150d3e3e9c25c8fa48d3f045404e869f097248fa34fc445087a045404e849125b64b8c21784bf317211442d392d100b245ac13d83ef85ea03147b88801014a51bc0904115813a124421e844501f6045496d8431085e13fc22484511f4e4b44974830380b213641814115813a1244262811527aa01741f7843d11c23c6496f869f25a923868b2869f22c50fbe07d843d00b223846e5916507de45a2470c05925be4bb41f7c431085e136427f844906075b8423b4115813a12441f1843d088a161c2de85b707de0454018805106064b7c97998b9086210bc77692e709fe112496a92ed01f61364987430387c602741f78587022a00c402885b7087a11141818f75018a1fe400488e109724b6c9778f1b223123862db92d725ca10bc776844911c24b3288cd2db1dda4b427bad8ad22cd0c0e1f1809d07de161c08a803100a216dc2de8491022e10f42388dcb22ca10c42178eed09fe11241814dcb81f60f8401e81d505ea03147ba8dcb0ff1045604e85b70b7a16742bf8491007a10f422298bb022a4b6496b916525ba064e96f869904f61c2c17a96b6822b00840798117086210bc27f81150892050c208830303264b9c97692f325aa171c26c9118860745b48b4916322ce0c0c2e384d93166222a0c9c2f5018a1fe43ff87fb11122344462819325ca4b84966870b0b8e201ac5dc4b9090610c496d409d813a00641f9487985ea21e2c5cd2df28aa4bc2c56d16b28aa459204ed8bb315a0272c5ac5bd0db93c763f087cb023e0294038409db16a045c31880992a0a0fc4c3483f3013a459c78e92e4b15b62b4c5d98b9316a10f4c5791652a0a3c7496e58adb16a11148b592e9317a0bd406287ff11a262b4a8292eeb17762e421e84453176) (ReplayFast.packedGroup 6 0x86c93a803b250201641f492950b6224a492a82351ae643244968ef714c6140495082eb093e38ea280c3e725160fa494a8597005e27dc1699241059a0d3448f850108e64a6c2648a5e925b00942c68a13043203ac1908e0c92533e4c49283e725160fa494a85970b0a27dc496892924820b74864833d14260acc48f85012536132436e49298b2e00bc494492d93ee165c01792a105be4904494c33d0595249601285850b1a26848a9980f045a08a48ee929d24aa52fc466872324824a8416f89f690db16c40f4484ba4ea10d494547c3a7e60fb23e0c7730ed21caa340c13d0682535a0ffc5d103fd136e318982e879f1494ba2416389b6140a075c0eb148e165c01781632b360b3406680250b1a0ae41e78217189a0ab43b694530506501a1e7c0cd2a9e62a4ab2876d0506549a0d2c9770d02263a0b1d763280d03ae52381a501d60f3c0b1465da1a64b1a1ecc61703ad0f3e1ec82fd004a16341e7821712b61ba452291f8879f0d0c4b28523131e0f5c4c183e90392509cb2e83cf0ed6262c1ba8325115a13c4a3d897887b30bf41ec957112b50f66012858d0436085c435896502ce260c0d095b506ea543418f81af0a461ba44c583d9115a263a1ecc3e507d213c4272897887671e3c1d9416381d6058c52343b3818619642f6948e83370c3c10b41638b2e00bc1f283e912d225940e48ef710da0ce4a86897912b6058cacd82cd0571058e4c3898f0b0a164c1f283e912be19340f1863d234a46d426c91bc81d7291c0d289252b3603acb70816301862a3451686e9033627e4a6a8a8882c72494acd80eb0a46058c0cdc1bb0a46165c01786e9059a066c15c8a21144a27a450687870d7e1cdc1c498868573072419c813d24560c620cdc02f07ce0fa40ad816102be28cc5068521067204f4b0b4163adc2066cacd80250b1a0f9c1f482fd0766058c0ad816102be28cc5208a2d0a421ba439987690eea27b451e954f29ba0e6c3c386e7290a0c9435f8217120223ec15488ef11760a1438986590bce538c51d419b87ca0fa42a985551e0a29fa0b1d59b03761f0c45a86e9033604bc09b82b912621ba4496838907b2058cb108a0487b3588455842b987ca0fa42728a308337165c2c286d707661f040cd87e3107a212c15c8a4113da0e6ca318181145e045ca5742b98572282c55d83252db10ae648283b32dc20a5c1ec87370712629cacc94f505660ae44fc8cb70f0e1b9cb47942911821974a0147c38766566c0dd87c3025e04dc49886e9125227f451894d5153d24c6b248aa0925b1ba409b812f28ba0dd449489fd1462058c54f492987ca0fa4272492581d6249405296e1137e030c4e781bb0b2e16142c9858d2c6627140b389c90cb239e2492c0eb0056007405780a30b0a164c1f183e7206240b432984352075247e1f383e9145255bc53348bd8fd246c2075c0eb1296059cb70893b125a247c4ab801d124a51741ba894f0b2e00bc2c285930c7a22f4326893f125204b436e811d223924b6075894b28ba0dd41eb831f02ce253cb70893b2b36247c498892912ae22f449f86c52eb60ce449648bd8a8a54c44a340eb923e03ac4ab959b12621f9449440eb917a253c3d1802b0b26254c132950b034203aa4a9c9531156247cb10895692a7247c492908307d20f9cab7894702c2148ca18907c917b22f43748952a1070e5c49448bd8f2a148c48f81bf2dc224ec2b388b10cb215541f283e9210624c41d89095117a1b9c372892d1dee250a84ac73712ad420e48f959b124a0fa41f3956f128e05843ca8523037e159c45594311252148c1cb907d815246720d2ca47034a41f4a32907d0f4653744ab86e912a641f40b3894b0b2e00bc2c283e707d20dd4841956f128e25dc48f892905961b5c0df86bf2b4e471416e92f0a1070dd4496893102c624a283ed6e1242a11b2838c6d709992b9e1f183e707d25ce494992a72532140454841a5948e00ac00e80b103491a063408ab492db1da428c43d58ed20f52340c5291559158e573909486ab490c95382df22a90696abc90dd0c6216142c98653109a566c3348167034a0dd414285632a16263c0d4960512d906963d186692b360ef42cb80250b261634ada981d033a06840d2960510d61d141aa456383765b843408a41145a28dcade85631466056cb024681adc21a045428a8d20cf1cdc91f468182be02940dd83e70ac62ad42a197330e6e41f43f1841710862a9434096048ac702940dd83e307ca0f9c1f4853926ba41f4841906720e2158c3c8878b082e136424a8abb155a2a8454b86f12c854376abc9571109925b64c1896512da25f40e190dc92ef25dc297853b154925de4c1852712f914ce29985410a762a4a299c9770a66260ab99c0a5314d5c6e015801d01615bae08e86c52e815a3e1c4968eadc319cc1f283e701b21172b68c5970b0a1b729ccd39926d6127c9d1564987ca0fa4782557987c60f9c485553facde55dc14d47bd81b21ef21e8c33b07a150ae19d86f30632067ca1554698afe162c2fc87daa72f0d04a8f467d8c7619f28d7d397235d519e1ca96c686ef5b1c1bb96d0a8cb07243d18339284d4e9628a9464a13b427417892c6a13b4e9485782db21394e9616c82f322e14de6bf1854ca61f0a141d6530b8b72471a971c1cd28554b862288e7ea5bf61b424652ddadd60d84a3352db8672)) (q (ReplayFast.packedGroup 6 0x2c44828a6f14fa18ec4b4841708c22962482c9052c92298c533854514ea13bc52f4905ac92298c012802b003a24142a280b108c22964533884d14de105c4948968920b297c4b980250056007405886e9148e06f423080990a4629645378797120a247cb0c8a7c920b5924531802f003a04b41f383e908e6105c48284ad2209253e9269251086a496a4a1d08f0956125498b4937899205523f6c5ed03f90f161a48154804b1fb41e284d7004a5eb415894cf1426152427f891f056627da1d7c375072a253a075c3af076a03ac4f04901852a0a3c1d08266914b1e5c33f45938cb2196c54296e113c10f961f183e507d2164c4808905087a25dc831459387ca0fa44a18969086e421c26c9074878b0f14452859314de24a631d8a7c8b2724a43f683c5114a0fa42c9884d1286297c21b8fa48b271fb41e288a50b0a164c325896892531fb41e288a50a8a213449b846114ce29f4537892914b125de26c905e920b0f8c1f283e707d22412480c443086a24024a1c3e307ca0fa49b384d926a922962328936878b25cc1e28a5914fa5b8422f89d90c2229ba1e2c7ed0a46250c27f854512e606ec0528901123e297c53e83890e6e5ccc1e288a50fd61ad421a89030ead250e3f68973014a240420b8a669253105c31d896892030f941f383e920de136483c47edac921fb44bb8a8e914b0f8c1f483c520c624a424c8fea8fdb262c3f68a9f2f5a2a843c383750a4615144bc8a990e6a0584452894303760294afb86bf13f922965508465153a54c42308a7e8fdb262c55083750a46268c54d854512f22a64480816114fe105ca989481153a229423287ed2d16250a4d1c02513161ba452381c515420dd415889fd139e2a644d182d505c25a8442d89790fd65fba4d1ca9915423ccca678321142d262e550898b12f200941588a9f0b2e16141f183e713fa1b5c1cd86bf20824cbc4c7c4372679262e4bc80250a4661e45238aa1056227f44c594cf142d262e3c6839507ce0fa4159832114625c74ab7885b10aa2a643f588df0e6a24b41708752930f4d0424a932e92fb2ad42768a96804b00944b9496987ca0f9c1f4938b09b24df2012c02514fa0e6c4fb4025804a59245314901adc2118422f89dd1286184454e4837a99a055a1e2c3e307d2293c831849720d9009601283c5120220da482d35909b24d42480c43707c60f941f4932909b24c9241bc3e507d2415c26c9058906b0e34505458d89fe15221e2c3e507ce0fa499884d9266d0be620b9480804b59244c38a5f0b2e161441a8701004a1b5ca57402592e627dc01784c9106a165c012858d05f20efc075941104320b2c1e28343120227e48b891eb106e268a480c59713ee00bc16580250b1a0efc0758219106a1afc55089c923a226c441bc21f1f0d0f162cb802f05960f8c1f383c50e1e27a21e2c597005e0b2c95d89f9064a285a17cc11706ea148c523832f0f2606f41e2885710b620cc3f582f9125a273c556483586ea148c1f383e9138a0c7c41b8117120a291c41a83411316240442d87eb298e24b451e956f15512406b8e8aba906b24145238117063e0dd4291883512f206f4480943110aa0f02480c3e707d2531c4968a312ade2a6241aca4706ea148c1f383e9106a58044b481bd0782216c3f594c7125a2834ab78a1a906b291c1ba8523107a20d43f58853120224b44c7878d078524b60de8161030124162cb80250b1a0efc1a18339068e03ac4d682170dbe28844f281f123a120de4e2831f0b2e1614a5786d7125a533c41b83471203291c4e78a99155a286cb00883510a65c744be4837938a52bc35a85970b0a1b5c49694cf063e0dd41a38a471452240455088372c01240629189ed1202241441c885d2c025c744bc4a298a4628944f6890510ba5c744b448378a4620dc41a88df10a627b44c781bd078127b639a878d0ea5273e1f383e92ade0e9a496d4af0b2e161436b802f125927164fb8597005e0f9c1f489c505960b34ab789cf153e1bcc4f69397039615224f6c4c92cee15224e7c3e5145224a44e78a2d13da28cc21b904b05d23fb2519c3e507ce43ec174930c93db0f8c1f2930105d243c24e7c3e307ce0fa426c89cf13da0f8c1f383e905d23fbc8798437220928a61f183e707d228a451984d9271a422421b936894670f8c1f283e726fe41dc21b935694530f8c1f283e7145228b4175930d209610dc9804a2d87ca4532514c3e307ce0fa426c89cf05d627b68c891a9086e40224e7c3e307ce0fa4988904f086e4c124e2c9f707ca0fa44f689c5139213244fc82eb139d27e61f283e925ce136496a49ed93ee2a7ca678a1707c60f9c3748a47064227a6958903f086e4ad24e2c3e507d227144e482e9139f4acc26c92b693930f941f4916709b2458a4e2c3e507d2436c26c90d6937f1c3c82449a181463b0a4c3c49112ef00bc1f1801d07d225dc096910c92ef1244b684965a442454a4afc1ad0f0524a62648928862f1bcc18b495b8b5a169c9b7447d8aa6154423e495783aa16ac30b966703d9254e3cf9452929f61e45234377a8ce0dda280d3910a024d6c21e9064928f1ba45234925a11624949ad843b20c924fe61486d692771ba41d34931a5720b7c98d492d86820b2a494c02f003a04b2280c4350a012496219844120f515963c585648a03110c83d449fa2a63e4c1f183e5124a) (q (ReplayFast.packedGroup 6 0x7c40f081dd137227544da82b323cd277e2c38595034a57444f0864d1396277a4f1c5870b2a0694ae889e10c9a278a4f3c1e103ba077c1b6836b0ee65c9a4f1c1df2fe9277e0ef97f5136d0696c5481a493b71afc937484d82be5baa0d2c84d0349264e318809905250696a2e89db0302161c2ca81df034a1934bfa8991139a248c4e3878b0386507cb10895c834b1e8c0d283d3132106960d28992939707840ee92da834b27540c081e1005207740ef801b06da0dac0578773034e069418e89cb135e07c451149cb8302277c1ce81f112cd0f4e0c0859903c2161c0ee89cd039261e41e989cb0dae26d419c86bf136e07c48f591fd05ae44c24efc991073a25624edcab313b6280c1cd897e93b7264c42689c293af087c7c5499384d200a400d80af132527564ea89b513d60e1c50449d593aa0e0c1cc89b893ab27341bf8a3e93a704fcc2b49d183ba47e24d9d58f1321258632691388caf14ecac3423b8cae25d44c6896f0c76070411d4657814a06ec32b8659018658d473c8a548caf2a2c6b28a48889b0dd44b0844d014a06ec32b8a8b15025a645244961927225544a295311239195e32c80c32c6a039c52695c50f9911364ba897b12de1964061841703821134a95418183be07740c082a72d2a02ec32b94572ea25f0c45c8d032272271c4ae8923294627320c0c96103025fca4b0c961030226cc0ef91389327077cb1c4961a02206064c989d703be25840de818113ce1e341ca828b11f202644ef89032b9e275247cc1df051a0a2c3188099203906064f38961132627441d381811206277a281d34b230a0b7c96041819326275c0de88f910aa237c42d88510fd6215c41c89f9072a07740b0852f0e6a27dca4281810a06278c1708471060a33144e9960113b527e64c989d703ba0cbc19089e3060a274a4fbc52f13d923e64c989d7071e07840ee88f9063e0c84a5d89d293d314e4ac3499383c207744c992db13a5264e374899293cb26047a7499393c6264c4ea89d129aa279a4f0c1df2ba222e414643d586d606741ea836c932707840ef89e106d60db40ce876907a6279c4f2896113a20e6c2cc858703ba61e41a186d7132647f48c5821f1f7d27964e886bf068e278a4f0c3a11366077cbf990112271240e0b889028eb30d1c36c47578eb21d6c3ab49dd8ce65e624ecc36f06d618ac0db49cf811655724e4c6850d1a61aa4e2cc11180d26c669b8b810a5e34aa4d6c5c90b4a08842f949a98b62168c8ab47b5808a1ed24d1d0c93132432a4c5c9ab0c7626ba3dac7b507d9260e659890d194525f679e815092f31e3479683c292ef5574a734973a3f226724b4d3bf24dd252e00e873d0e822c9a4a3d7b1075924b616f96b6925312ac24b9364923f129c252849326d105e60bc94ca920b06fc0de81bb1609240e0f081df0e860dca45fc1bd037624ca426d7c32fbd211e2a6851a908340c49398443252120d62d9864a8e9f1e6ca7146eb8f364baa2cbc7992b5d164e1418afe8b0b14d4bb44533a7fa0a3a267c0a30486407a24fd3931ed50fa642087fa87cf1b041978ea087cb4a949f7928c87c742648409361087a41b21d7d30326764cb4219934883fb196c0fe41a5a02a3fda0b1c1af08b903ae3338690805f485c8a3826f24b5007600e849e804b1d3c455401dac9200941f183e9075e0f946148983003a133426786b5022e281455a839b01d62abc01781a5154a058c3f5890313da251a0b1c1610f3624b40c08a4703760d1cb26894a805f0ebc01283e5185203ac557801d156a260c502839b07d20f8c2678117099a1ad42cb802f07ce55bc28c8a37059a533c50e82b329ea211c41992f5063e0c8ca3f8605135103ae1d7802507ca30a455a8a0501d6260c48285530b2e00bc1f383e90b261e240b1956f0a3228dc1668733299e287437588be82c70ebc01283e51852007455a87890b26260c502839b07d20f8c26686b501d624142a981a5154a058439a947d120623ec42881631175007600e802f075e00941f28c2915262ad4299884c87cb00942cb802f0b0a007449486db025a61fca3b960515cd0ebe48280250b2e16141f183e909da13c41d7907115290ebe4b983e506ea0ebcc3c8835148d0f9601283e307d20f9448f84cd099e1ad408b8a7d127f14a40df878b2e85247e48284ed14bd0f960df891f07ca1e644a3491f920a13b42af802507c60f9c1f484cd152255bc28c8a2f12fa1f041a38341148e27ecb4d8a1487cb1ad401285970b0a0f8c1f486dd099e045c1f2891f0a7629f21f2c1bf120a2ab450097092866026431883e4923f045c35a83e707d255bcb028519214e056c39994cf233e1f8c3f5884312061d4c5058a412c2a2892482c02507c60f9c1f48979120a2a3c26684cf0d6a045c4fe891f153606fc49f8aa10a761e2c1cd9743153255bc51890a72c3a533c1598a16927f2414547892987d200941f184cd0b2e161436b491f87d200941f184cd0b2e161449f490592f200942cb858507ce0fa42488905153648540e5856f148e611c3c28769037a2a7c28c8aa10daa2a641ca85410d7a6084ba14905892225e4017801d0a6a2136096802507c60fa488790f709324d9211dc659304900ae1a4860504750096b2480252f5a00ac4a38523077e5e04ac3402b94d60096012802b08ca5c6a015d64914c621340158025003a) (ReplayFast.packedGroup 6 0x1cdc4264aa182c25404b8b971c953f05840df95da953b16d426186a50e461b6a54dc4c32d992a662d782eb04563944b5981e6800300040068122952f3794200447b81f611ea548c58f0b0e1832547c58f0bb2175c03480308fcf17fc4a5873b02e506b60ad81170bce02643028465151e0c7c19e81ad2ae22a5c3f3878b15211f9e6538b731a0e333435f85430736342437381850fce1c4a54bd57119f12a46bbe8b6e92b7465c3f141ad951e08cc0248087020a53bc343868f0d16119423186050bf618040d380dd12b62a5c024819d035206ac0d6821b022e0264a078a910902166c4b88a6914f2597c4f94a978816285cbdd8030952301240d581ad033a06a4a078491077e5aa41348105010e069c2ca803100d2102c5488a9705062a5412a895f02e6137c28c84c906ee2a6454d917f230210d48c44a9ba1b23ed4a208e9a953347ec8f9843523e92a5e146862f15270d841d34a91877e50e43d781712f9d256e1df804904665aa413494ef1522256c1468a9311462a5ca164a9395262a649b78fc30b563a6a54cc5b11d363f4421a8fdc95272a4c8c94a978c5e50e40b883a692b701240d581ad033a06a4a0796a904d2041404381a703be0a0c51b87af152a01a44af840b09be29ac12a81730a3213241bb93451f6e460c4ad8e9a952b1cec1b48172952746f421a91aa95230124b548269035a06ac0d4819d0436503c8ff912b09224362547c1a727fd2a363b7876d03de1ae40dc93bb027a289444182188e531de43b68728951312f4a4d4a8583aa5bca540c5450ade067cb14467d8a6e19f2223c44703fd29fe2ec81dd0b6a1c7c43a986b0c56166a080c03b02025b0a2fbc0770f96232c2fac5f70ae217d253ec03700e9176e2ed9844803b00748e34a75803a4c2a539c01d28d129be00e9606831700740c545fd803a17f2369c01d0da51cee00e873a94d70074b1147db803a1f6a533c01d30b1298e00e985e94c300745934a5f803a2db252cc01d2bbd293e00e981e812f007404b466f803a19ba523c01d2759291600e95d894830074b3a4a3d803a571a51dc01d2c5528de00e94129467007483f4a31803a55aa517c01d2bfd28b600e94bc945300748494141803a0502512c01d278900c600e80308b3700742cd4757872a5c74ac8875684fb1ebc099827d30c9288e3568509091d288600e88750c561b4a50ed7f92289259e0ee896723f1286e021892d8d3624b250cc1e103ba0bd489142b7856e1ea250bca7314d213c4530495f8356257a4fdc58313f515960df85648b0b06fc2c24929894e24a217cc52b05f1229632d88a486ef0efc1bb4a1586ea4272509c3952d3106ce35c81b2856b1694708413182620ad2151c2a313cd27de0e589f6858b1664162486d808e21b21e8c79f07a1121e3568486941b3a3c6fc4a0b8b6233ea502c1c12fd91f762ab87dc8b2702242c94a01803a0a5c0c094d093fb0e246ad49fb8b165e1a4fcc31f262527debe3967a93cf189c9ef49e3865e5bb24f0c22d27f1277e2a9960886fb1e341be49db83b23732162c6f70589275e1168f2093ab1814ba549bbaa1250f24c9c49f2242451c1118f5292cf16642c387230dad23e60e087cd0caa207442c88ff0eba0f2230dd01f04d63fea041c08304d2077c80897f487a7186c29d83d28c3725ec293897e87a714bc551434f8f163b7a191c7330e6a1cdcbb741a58f1a610ca79891c8107069419189cd01060e544ae408381060c8c1e983490b32161c4da86d7069e49ba1e9d77101050c8e0d2808303ba08d42cc8587064628244c6838d069e49bc1a486d6869f07849df43238f1a0c7cbef809906460d3c0de88f907a627fc48195cf13d50f4e0ef828d03c24efc3c6863120990d3e191834912c616642c386d713b62622191c38f072a258a0d2c083034a26ec191834f06920f4a1a7c1df051a0d3c1e9c1a513de29542cc858714a61b5c4ed434f8b0e165437186050c950c8e0d28a5512de0e6c4f74083834a020c1918a55144e52540d2834f13350c8e04181a503ba0c8ca4e8326869f0774193d1d513ae4522191c083135e26444cc97df01321e344ac81bd2b9d020e04189af13ce288c4c6818103e2069452a81dd23aa0e345044083834a0c8c041896f071e258a041c181034a077c191832713ce0f4c0f88903072a0e6c4dd8a4d0a5e264c145890303ba020c8ef85870b2a192c2a484652f85020e481834d03c2161c0ee81df225e47a48e7920f12ce481c30d808328ea0d3c2e290b30ff253c44159200932706941ca89bb03be3a724b3c01d0b32161c2ca858f30650f4e507839512cd0c9e4cd839512b10c8e0d28181064e0c8c0f889d513210c9e0f081df06da1ccc4f38903141e26dc50c8967037a14bc4c9432383ba449c0f091e703be47341b6873313ce240c1a681a5064e27541e9832305be47b48fe834b0e463dba4eac903133626944ac878d037a23e24c9d699132656521e9c963003a07740ef81e106da1ccc48181a50b32161c2ca858f07a647ec2a191f713aa29343258549306647d420b845f149127560de959487a707740d2834d120607840ef836d0e6647348f391271d3a0c9e4dd899113822574193852f037a5a644bc882f007e0b7c2d78af11f0906960f081df034a2784c5489e3132227541b6876907a527560d289e113c606044ef98a91322)))) (q (q (ReplayFast.packedGroup 6 0xc7c0418375068624cc79b885911ae0a6c0c041d3848604bcbb881dd13ca2482097c243014206040f094cf125600ac0e981f1025e0d24490429b8bce22920e9c02b03c2074a121c0a12f86090c05380a51a062572121c1e104773fec81382df2079074e17f924905d64512015c1e103ba00aa097c1e1015f49748a382df246902862cc85870142074c36b40a181421ba40f081dd047627445488723015e0c5c0978a0e815f27440578723152108ee490899b0d6a020c1ba89af0f1a610c42a88df03ae18c43a887350e6e2694481899883af060404183752abe026406097b11365074e0ee98a1047106960e180e682bb14bc550412f83020774af240af83ba127c1969146814316642c386d6805b3d4cb0d8f868057474489082df23c900a60c0802b0052028401681c301821e54443887f0faa22a446980e70ace1114b51402d814200ac0168a8b2a3a00a40c08795015e236cb518439087a1f42057c1811516070c06087d301ce1e54458856708765472050c955005b00ac014802d03022474b1088af11ae44fc49181a5124e1f94497402d805600a40c0865b038619f2014c02b005a19dc01497c31a0500a633b8587005216540ef801b015e25844ae402d830200ac32d802d014224e44a4892f018e25543c4812f0302074449389cb12560acca6a94f512a22124b2e8821283a2482097c15f0302031c2aa808306ea07840ee88bf12660f1c42d88532aea2074b4f812f053a1b84180831d125502860c0802b014205743088a8a82bb06ec08c8ab32b121ba44d7867703ba260455c91e10765046e86890bb05be426a08cc611030103a64c089d0814300ac0418375047500b60158083120600b405089cd014225540dd81811206028cad187cd10fe2a2cab08aaa814300ac4818181014218443c4808306ea06044a289230e6a14bc31e88d5227d02860158903010600b61d0844c805700ac074811b03ae29a413481810182020c1ba81c304860f4c01683a113d628ac51f86610a76588422788a91156207443f94312b760574b1995070136028448b818103a6016c3db881728ea0a6a016c1c30a9e0604060808306ea0ed448c8a49144e19844818a4d14aa00b40b085292c421e2c19181192b790f4e041837513d1090e041837512d6240c1d0898d12de0f4cac341d7823603a4015818103ae270c51a897f0146240c0dd95a315462acc3e7816107a650c4c3141d78052006c057811b01d2020c1ba81df0386075c4ae896b120625ec4c684db2b79075e0e1818103ae090c05195a30caa22bcb108a3f12062aaa121c9b9120627020ebc1c30a9e0604060808306ea0ed40b0852903ae26f448a8661139a26d4b10878b2b7a1cd408cc44f2b4222a454f90e10c2e22ec361811883af070c04183750302028c45e95a2823703a4015808306ea06041da891d1272244c4a4892f037e15540638661120625140b08529034a248c4aa89272c421e2cade8735089e56844548a9f21c2190431c88bb02331aec50c8421023604642e681d6834b240c4a2852902c2020c1ba83a11266255449387991742568417690e081d300ac074891d07b22522074c243034a00a400d84dd0e720efc2b1808306ea18c407487cf2862237c267898d0e6e1e2c29b8754899f020c1ba815f2fa903a60e18181018203a407385cf014a133a2e7c1dd0b9d1ce61a683a70105173e34591e089bb00ac4bf85cf1565133e4b7957112b10f6649387e512a9090e1ec802b01060dd40c0891d1272252449181bf02be090c735829b082a208c40f88b1110a55d442293a72b1a1d6c39987390ace15a44a285230a6a137428c893d08fe25021ecc02b03020f6454189c312fe090c0dd80a3053655dcad143d98052006c05781a507b206040ef8975099e26f21ecc083069a0e8c0c083d912ba1d4c41195072ae226440f889cb136d1d4e3e980a52cdd0f660c08243014e54fa015c02b034b2a1c55b894d130a06941ec8a390b9f02940dd81810182039c3e794310a86629a1ecc1bb0106060448183a1154e271c0b0852f0146618c3f495a2834b281c55b894d130a06ec0c086610aaa246c0418375076a0e9c52889030f1a0694553955f10b6214c42a87350a5e026c05087eb10a2221440e88df11761d4c3aa815d285254cc9d395070b9e1a541ec456381625ec2282c0f9150900ae01589f2805b0604330855512c606ec504808306ea0ed41d683a713de09a41a689030f1a53cc4ff885b10a6215439a852f105e2144442881d1176237c3a985a72a664e9c14d85cd0d2a276a015c02d0b0e166436b81dd00565f0c041859503ba26748fc8967314a0f5c4a3402d83c25f0c016893514f225c42a180a50ac500b628297c3005a24d452e8a7912e21b147fa402d8ada006c2c393d50b3200b4269854529ce123a282c7a10aae00b400d812d039615bc2918545180e06040118029052e036c52b808306ea060453295612e8a2204a1888a111be1414c39898c8a0b105c041837503c2077c39a82f90a0a52144b5815b13120ee41b988050f81301e0c0891d127225544a28b73ab960be25b6ca2502a12c9e2da86dc960b32bc65984ed19592bc603293a095cf0294a114abb8146556a55ac0950c5a098a3aec0e70eba570c3e64ab18cb218fcc124aaf861e1bfa556d18b05c2457a554c3912b0d2a960e19090909b) (q (ReplayFast.packedGroup 6 0x43d42d288a70ff623147139383172a43f2625c1af0342055a61ad5270eda5932610c7410b35304e0e488a09823594485c4c07821a52625cac4b7096a4daa37dc5db081d19c637d86f70b3519b614b81810ce219b43699626972318a43c14b7196ae32e465a92af19552c7638d87210f052bc6a048f0495d7188c2cd4ab98f060dcc43a86fe956f0d740dc4aad99960c9467b4aab80ae354a553c3bd144a25ba270c06509c12a8e04680da950b2a14551934d0e1e4d0a551c70d0e224d123c0c7710f021a42550c03b0b46511a54fc0a9014e2b02545c0a316dd2a1eb679692950b4bfc97e870b25f1276604489d904bd066e2f0819a87270e4c1c88b868f6b1ed41c98391172929960778a648f6b33f41ce8b708eab12b49ed87b510d200343aa4a83aa1211b253fd8272bd929e62af84f494cb012449a96a90d61295e97f82f521cd295608389c294a716ec3294975a2221c2c4ba88628167012c0594a5186123a62526c0570b9238d2524c2ed231528fe41182189473092c39685b914c528de2dc8652946b041c0184a1d82c21cd4afb4807900e2872515c6591e69289e17482ed22b50b06160825d0061288661a8c21184a0ca465b4a1f94ce147250cd5cd1309283e39d85189413222475d4a0782e606e2501c28f06ba0a5228fc7770a3d201e17a880693ff487494349f3a2aa488c13792a493df16bc0218df093d7595492d49e59e9a13d24e4c87310de200c44789c8939b226427a49cb8de25d623bfc77f196d272623c800503d51f4636987d0938f0ca4668432b8dce0caa4e1c875059527069f883050baa18323f3c0210046007c2fc87e68a2b14544af49bd86d209924dcc73b0a3d26de3068ac711020ee413349b58e761f524d9c3b912961e0a4d2d15321920b749204999876e1e8c440498d85de0bc48684989a1520bd416e92ec930b316c62984f118ad25ee39586ed059525d646285f489c31384af14813897e61a2195c1f10656204a4b8c3bb027a06e20b7c02702de4f1c290496f838e03340dc465d8cba2ab48504425884a1cfcb9d845c92d70d5ca28450b89be142428587830842115a4b3ca01055d258e22894d28d63018c02f81b88227044c358907292c308b471d495d8b424f224aac5b122e90b862d694e8857b0b8415e495189924ed24a6c1e322ad251e33483b7039a5e3c06694c9128e06e447096b1129329c4c484947aa465e3cae886690f460edc1ae80911232377413294e30e3a2b1a4a2c091037124f649e96af18b1250617a9592927b18fcb7a4939a2b64aac1168f9a926b03bc424493389863a921b7c17106e20dbc3d795f92add1a8636a89330d421a8c343868f0f0524cec0a86d4925f1314a82442188422bc2495c42114fd176e21085da924f10844e4492388422882490c42115d5247621091169237108496f49198842466248bc42127292456210988a86cf10841b344eb884213aa489c421264d23862108c4a91ab1084abf48d3884261b245fc42130d522f621097b49177108458e48a988422e42450c421281d221e2109374910310849f4487f88423f9a43ac4212b6d21262108a36821b10840864845884256e2411c421293d207e21094489017108443a4805884250323f6c42110151fa62108804833310840cc478388421e0a0dcc42103711f6e88d98128c7b18f460647d5884261b4b2347d194c61caa3e3c42115e2103a008c5a100211ede2c585830c151dfe65984f1195d1dbe2d68dc48eab1f2c53e4753802e10b236dc58b0db510862108f791cc91d4602396608e733bd42ae46e380725984a1f86ba8d87125486c46bb8072015c10f807481fb08cc07e467d804e0992320d43f14f918f66098c168c73095c3df4611852a0a3c2e7c255074d17362ec860a823f01d43e3811e8ac70114470455d89b250022acc03f2d6d155e2d782df302d14a62788d2889bb26c459b853b1805136e372878f0fd9127e2c885830c9d108621085570aba119a226c7c914f91086226855d0ab210842158e58889b15742ac8421085610e4219849f0d161134a778ebe893f10cc3bf876f0d22393c2ab855d1e9611a2015c02b198d10862108621093e3962267c0590231127e21d8daf0b2216242ca842114be3f34781444f990214dc64344218ede1084226844f093e3bac2198ebe893f10fc21c8eb0889f16042ca859129de1f6a226c44d1b9210ec775444d888a10e46dc44218b0215642ae9439085a4f3c2108ebf088a36ca210c43f088237221ecc605047d0f4e27994b6878f14dc48643b38ce615741de93e6845708ac1149724853714dc5d041d7a0024fd208cc4d901f613dc44a800911125c32074c0d301ae28ea015cb5f0a5e330a014c02b141200a4074811908be0604060802b140658c44b141198056281c08c802b12c503a601589268143028cb17402b83ba0a6c0158a9112e500ae074829b014200a40f083b30dd2117ca67802b078e0f4c4cd89a70f321a2c0eb43d3830207c450843c7830224840f8892a87670a6c191c1dd12e50c06222927a853703a414d80292ae2290c22f8a6910be25c214dc0e903c2077418f86e30c0a55c4a5d830105360cbc507430185fa0c9414d42ff9ffe415416f903e8537287c1908a5284871bc439541d3a00a38b2097c5af1d3503a6121812f03a603a449041d383ba08e4121894d03a6) (ReplayFast.packedGroup 6 0x582a5cacd1b1a420a6c6764a53833609a47a18fff28d6118c3d1964d06720edc53881c71d2a401433b84650d0a251c10991f91bba24743c18a531b7203b41d5963f06b6502c1b0840f0a9206e49f6814b300633445ca4ddd9e8651ac5389011038e1bfc80f8db92c7e3a8c6ee506da95a32b26dcc0dd2aca03240658e7f1b71407e09f906c9b7347e4a388c0118062f44a4486bf202a407c7cd43a59b720e92836c5bb2e2514c682d85311671416e29a966497b31e4c91647db8fb6596a5e9c0b930051b5645f86d4978b150c59d43cf979a2f4c5ed8bc5079e2f62275c4eb11ca166a37ac6f51d49412e8a5927d05be48e2820c3b903713dde0ac8f8c9d2b1a2c0cd4b3580922282209cb3d16620ca459a406580ca04fc2094a4d844e2932138d05b1d2a09c413b91428db715fc36d4f2d9e5a29627a5cbf107222cea2fbc3bb0b3619c443a976c8337066cbaa85f69e672fb42cb8bfc93cf32cca548ca28bef066c3cd8701200a09a433b80dd13ce3ccca7186912eca543c7bb97f723f217da799cf4b13ce09a40cd97f50d0e1e6c820871d1e6541067a582692fea5e3c1d64f4b8d0e279c134819b03be5b147a5881f0c56252c9024f4b84d25b147a34279a496451c13c925a9e8f03b40aa976b12693796b13869093cf279c89c4aff97a22fb41908be093cf2bfc0cd879b04d221f4a6694e30d22279c0e683ac95ff066c80282690bf221f457f8de49dff007c1084aff95fe61f47134de58d0e3d2c0cd4bf39b5639b413d8df897cb21e458093f493ff084c77f821093e72f945f98329183909be5f68bfd166e14e4486425f84c2097c2c093ce8337119423190050cee41dc0cd980d0f0209bca9189f30f46593419c8f772fee03b4077826901ba41048fc8f472c7e5aa437d8033009627fc86f944693e709bc7bb95232fea066c83b80ed01de401413489f312e204f4b54801507463794c0d97672db927cebfa82690696412c01791ef2a2d09be0cd960d20ee03b4077900504d219dc06e8b2913e609bc4b8906d307241ba836c35d074927ce8028269128e1e8cae889192c9909be1a5826f0fb6545a137d14724b63e2492792592cb616ac836419ba0ee4014347819b20fa593419c868f20ee066c137868704d2119475189c320fe39642a489f2a0ff41dc0cd97f504d20eaa83ec0ed01de09a483e89711d7e51da83ec34b14cb3354017419ba00a2b1c343868f01da03bc13496c5036e4814a648a6520fa082c4b8951f03360da44af507dac7e55f24f9d03f13e52ca604484631652596413180150b12103a837d14924d63e2c116906ea0f745249358e2f845a3e2a137ce2f1cda09bc6fc4a239446134a83cc5d50dfd41de802826910fa44e483b8627158e379283bd13904d23f82831d87d04c141665948e98a00b41648029062a0b3416411c900501ba19dc10d907120dd41d685f82f524dd41c62318b00a0df45249358f8b24c21694836c039288d41663459058a0cb5154a56505984d241b411994c9200a5fd455a905929de4192836c23f0d16416411f94ef08c64014bfa87af20cb417c831d5d13071417e9369263086a497a82cc269299a4dec6f890050c3621f4311956512de5d2282bce2f04d637e282ad14704d6485a30dd6390c3609dc1389132a04f09a4acb9026a09f492c8148277228d21f643e9149205609ec936504dac1a092a825d80d20821db46f2504183de1ae451f88091b6540feb2289b0a0632d5c29c8cb2a04f38bcb1d8daaa03f38cc03b501d8b46167c93d50158b8217242e3840f23b10afe86890bb057e431a804c04521354016ab88fff84d20eb27b6c5ab1ed93fde8a29151057e456a7facf871f360afc7c84013a04e004c9234fef91aa506218cc67106313fb60e4950c9fd719c4ab14fe78baa176448a859328ad3f360d7880f05593f0e3cd871d13660e927d2c0912cfd03460688a2e9f0b550c4354f7987ea05527b5c4df0f053d3676f82349e9737c440f982a9e8f4fb4c01896492330edc044976512313cdea5f96709e675fcc4d983aa9e5b01240aa4d5d8f221e1c6ae4f218b5a16c49e091ca8e7b0dcc39e8c209e0716d445f86d69deb022c22e4eeba14a1fdcb4381869dbf176445d4ec3917e234c2694ebf80925aa24dac9b50f053aee3bc876d0e553ac62eb88e49d4b0ee43c186f9900a1be2750c77d036213a2317c62f14d50afe15f8f472d7539ae39e837280db01b44884ab78ee639aa48bcab7122d3a7653187269d1f16e473cc91d0c99389e3158e269cd718bc3384e658216270a72cc7432df139462dc89270db938262dc8e090c99393e46a80b69c6b22fca3545958b2a161c3264a0b94161fda713c35f04c1384667c8ca30d7e33da706c6e9180137c60d181b501e13796c4883ac86230c441b949c58842104206dc02701b518f64e2863c9bbb04fca7388d514764ed26e6c6b1042137266d78dc591aa05ca6dcc77306b60c726d9c823117536be07780ed037135ce33887829ab71dcc1ad83189aa7017c10b4d2994760542683c669052e06041de879b14c61e0a67ec823042d2e565ca8bf699f7187c37cc73d0b35156e2ad86f90b3515f6192857c99a33b8ca3584d4931342a44c49753237d2e565ca898923352a962c882648c27070c552875f0c2533366518cf319e2149c4564c53ac8a505a5cad19b26da))) (q (ReplayFast.packedGroup 6 0x58a423f86e1099a148c0c187e38f2205fc5118b69170e53545b241838a9e060c5a88ba7171e2dac1da86610f16562a0c1c1bf03065e843f18d49232e32323f2cb851a7a1f946714a23996e1e440bf8b569267071c0978023158e0f64ab295110d1603243ea485f90be3ca421a8f3090bf110c21b8fd48fab0a3c13383a106950c8e048826685373e548ef821f22a904be19181c708c6008c1ec812f053602ac0568a250faa28ec094834b01960edc3d19453074261740dc828902e66034b0698912c5222f4a8780688fab0f6414d86d5815602b45128fae853704bc0e39565299a03240658d28825f071c1ec829b0f02217c14d8781038e008c0cd80dd26f654446e6812e8a635d1c950412f8abe153436c812e8537008c1ec829b0512147eae8834a85370f64324855f0a9a008c0e3819b01ba37c434295652a221a3406582110daa04be8fc853105363f6c90691b9025e4e8a14dcbf709e63002012c55f1a4d008e0e3831f07b21e6c37480250036161c011808306ea0a6c391871d27aa118c7eb89d30d0e1a2cbd880ed1c420e9c3c1890306c236e4b2287d50fd213545d094ad14950f3e51184d48537020c1ba81dd0dd20c7c8fc89af0536266a012c6e90f36071c1ec80250bfe17e438e84630d0e1a2c75283a7101203b405580ad144a2db414696130f5e147c51d8129079e0ef45538a950f050f3eb09871d0bf2157ca468069081641fcb149379141a37e4b2283ce8a3f157c2a688a1077a28346fc851f0a620f3e74083ce90130a541ec4025804a1e6c34886630f02583453981c70abe0f643938a530da61534404885f81da02ac05688a116d92026ab28f1d1215009618f80248acb2d5c651839519710db6b318cf90aca2dba012c3d90c8e192453186850c62118c374879b038e157c33b80dd1d3a1ad451080ed015602b414482871afe2db4a9187b9126633145bb84c9004a1ccc3c1836d141a3342012c85f23f24f0c404940b00492026b22890d16de33e465195a119e10096012880906ee41ba012cfff2d8e0ddc0df802519f1217e2af97e919a223dcb22802517be33e442f8b3e972b0ddc5f34b778abe3aac9da854d11421a8c8b796451cc128860e38df12aca533445f80c90196054451d86dc89db157c5ca84ed19dd25269a3918502ca4cd24a3c10d1235202629b853916ed159e57b828e8ac31e2ca7f8560804b1e2c012856687b32024bba83d891eb310c62d832f184d0f660cd88f52f1e251c51088f507b220260cd88091765251e0cd81c711ea11944a38d7b2f1e434a4a3c8f507b223d4bc78c3691eb066c18f846511ea0d0c4a3455b8ab61e0a4a3d05318ad23d647a8c470672251ca468948988f0c7c61b4c398f3629ca47ac809033623d4ab88bb291eb0c7c0cd8fe108ca30dc19e9053187231ac6178c69188e1b9c3c386bf21ae179c38988f510ba5dcc5a450d7847230da829cc5d188660f414d4c3788ca20240cd8c369fc30c7c404819b08ca0d2461bcbbd17562f0ca228bb0984730f46114807822e201a594d053058d23862f895b110d9202610d81c71012238410e8b290bb2436ca8f89bd1d7e4dea4dec907038e1ac44b7821491c3202461b81c704362ca40f786b921b60c3c563868f0d0e1e0c86b9523019a23847f080891379435e86b953aa1b7202410d957d21af005400f80cb016e5592594c809186e071c10d819b1522119486d80ed165258fc0d3808721ad436e0cd81c7186e1194404821b1522533407880c90196435e0a898111476422a594ca0d27da2614c0848098fb60c7c8fc8c3703362024a32830f21b6548c23280cd2aca2ca486b50dba3f220241879465063e30dc10d819b2002119486bca1921a5202661b821b1012251c1a54809a3f2086c0f786b9038e3734108880926f5434e62b8597188537fe0e3813d02a130de10d8c371bfe17e448393ff043630dc6ff85f9120e07bc35c81c706820544abe80cb0d623afcab24dff8fb630dc10d83411bfe42ce334950e9bff0d043cd86911bfe086c61b80cd2aca29c4b1f82169bff0d0418f86e908ca118c0cd8dfe986f42cc0cd94c9060a1ba461b50b9af7628ea859c19b08c6119437494c9060a0c7c6ffcdff188542a63b9855aa13b0d6c1644c37986e307c33c8c42a133024c21650958d620852849c35b1225424652996269293543c4a48212904b1b9c3c380c703e21cdc412508f875a492a402c80514c1422e6288c5709e6316a844c32d066632da6ffcc57183e30dc627941503e237fa843cc5d072a2d0a841c793078518be3b9862ea1031ae46be821f1c0141fe2fc840f103e1f9c3e34dffa86e541a6bdc0b91309087635c8d7b044608746b64d7b8d7235ec10f8dfea0fb13c44188bb8a0ef07bc10988238d72208a808d3d1202141c62c485910dfe2012808d0012ce2102a4abc3df12ad294e369986890f31c744d941d783ae21e20cdc19b0d16294a802c21f23a9294e8088a532ba2066c80294df30725324529867701ba41c4837500594a65744802867701ba548cc03983922923e2c83785a50072400452691d4a023066c1348a530c36188c7f04bc5978a300a28fc1ab0a3d3ffe8c28fb9045a4d1a74ad665167137761c28b54978b14dc5e2437986f20e445a94db988ca1522529cfff0dd6294a668cc0317922f845fa8bd117d22ff45fc878b0cc2) (q (ReplayFast.packedGroup 6 0x2f8c60c8bdb182e53545f540799a6e33cc5c0878d0a8601e20d6c345074d04be862843d1fd1008e097846500460c7c1ec8377013202ac05681c7068606b40418b6d022e13b669b8b812ae633ccb8e8543052357540c241ad825e0a441bb80231c42119453480ed03590dde09782910c0211941ec94cd08c61a2cbd8828f0f5e071cab281510192032c1fa836d94761534485429188ca008c1ec836d010657440e38291015602b45b68a2506ee1e046d7815b063e026408b84ec86ef04bc1b683492ba21194011831f0c6234dc6598d350d7e0dda148c12f038e118c1b6808306921194011831f07b25594a6680c90196054451d854d12fa1b8414887af12151b86a6681c70106054451d84652ba218c4ba38376875f4d0c8c18fb713ae4cca1b6c12f08ca008c18f83d9038e0d0c1b68781075e026405580ad01da08e40ee8b6d022e1fa40ad84ed89da32ca2b0c77f09db34dc5c08cf30f1a5e721d7c36d2c1a04bc0e38463069211941ec9565299a5ec406480cb02a228ec36c85312f6228ec11c8b012b9a349a1b6c12f038e118c1a4846507b2191c14495652a2237c49bd94cd047203240658f1d117605440ee8b011476239479e854d1a4e2492097c02307b20db41d795d1025e02ac056868b01da1a1cb72834b038e0f6409780ad010602ac5b684650bf21c742ff84ed077a09445538d0703322a521d7c36d08ca008c1d781dd1566269c4bf854305361524481893b15210ebe1b68375038e118c2f3846500460c7c1ec83af013202ac056828316da2894a918117291a3884a7780ed0d0e1a3c6d781991142158451886eb07425eec781817307f26224b14847f0dc2133429188790faa1f943f5883d11e6202460c4879991631dc6448c7329aa31e241ec7d50fca1fac41e88f31012336c67481f12d2120263c386bf0e251fae3f58885030a4e9c5c647e59746351c4ad81848fab0ed465d8cc7196e327c2aa8661274e1e1ca7d43af86da1a2c0e383d90d0e5594a88868f01920ebc2b0c34b10f20e9a1d7c6eb158e1f521b6c56106da574440483af2d121f94b13834a875f158440483d9015a02ac1b68083144a1e046d784632ba21194011828d0f5e22b4334950f2f6e47e40b88c1916762fc42a48395075d22b63f288098ac20db4ae883d908ca008c32386490d1a0d2c3188083063e3a7435a837686db0f6405680ab038e119401182830512548c231980d0f020db45b680ed144a066445087e514621db4a8797bb2fe222f426084c30b7e5d5a2b0c023038e1194a8885608fcb6244348879b069515860e38df126f637348fc8bfc8a531f9c6d744ed81061e6c4d98db50c561e0c5068bfc86ef34dc5c08cf30a861d5a1b6c1dd23f2269a0d6c1c707b202b40558a2516da06b40dc420999ee13cc67641838a221522012c9491f71008e012802306da060c1ec80ab015a03b40418a25038e054408b84630132574418f819b01ba082472e81b902b606b411c8b01126615840b896c706ee33e43c5977c84130f6401280230412071c231836d051a1ebc0c180ab015a020c51281510abe0c7c0cd80dd09da08cca7781ad101222b43be87770d72392c6fc93792ad216c4b228e9b1b2513b61ec80ed015a02ac0418a25038e054408b84632ba2157cb068781047206e4580815b2b9a1dfc29484ed0fc71f8c1c6839b19f11f8e5be84f1170914a62af877f01321f8c2af877f0fca14dc2944a4b8b2218ac510d0790f0524ce2af893284130f64012818306da5744011821b063e19dc06e82872a463b8c104868b04723a64510856111ee13ae1bb969d19f108261ec80ad0156020c51281c702a2045c14395231dc6192432380990abe1a2c07686850d1a08e40f78e990d7213ac6d788a11c6a1dfc0ad8a3b0412297c46984cd0a46152447b87e38fc61f92510c55f0a9259147ed936b27022a849cf402586da0f6414a818306da5744041855f063e0f6432386491be24deca6686850d1a071cab2896f02a2288406480cb1e3a28ec2a6964114a62114a9794a1149600942b091b927460bc42b24a53819237f41ec4a4ba15251ea499c5492c8a147e9cf91b927025c7c7ed436d8046147c1ec828906ea0c7c1b68343074e388427682330ac222b61ec81c708c602b405580ed1012539c0d693ec9013071c2af9889142e009451290b916d913b60e3846307b202b405580992c1a08e40ee8b01144a2db4ae68daf022e15840b89645174233e4bd197a116e90db61ec851f0506548c011828901320dd418f83450c0a5a4c3c082390cc61994bdc96271b5e077482c86d302b6615cb20836d174213b228fc3d90046147c345828f2f621a3c34394cd1be208cca6486010c0a0dd418f81c7068655940a880c901960e9c51d8af704aa156c0128561acc633e46518537115a33da28fc463299a060c01183d90a3e5ec4b0681c72aca054406480cb14761584ae68b010471158636c80250a61147ea66937b1be2060c1ba8023063e0f6431886470c921a14787868d2a4608e40ee8e9909d6071c1a1956502a236cc35880c9074e28ec3b98733281600946298cf90a6e15820c1c349004504be34588088047008c28f812f00462a440e383d906ea118c4998099015602b4a778283144a548ca4686870d1e03b41a58e211e060e846d7815b02a2045c6098199147605ccbdd83f93112) (ReplayFast.packedGroup 6 0x2aea1c1c38310990f9e27783e686c30d849d2401d8cf2007245ec67914e914c63628530908f18fcb3e437986f23102411c38b30750de61c583788fcb06c473247e38c3e20d23c8d69514dd118e2a184628f1f16444fd46eb8cf228f2370c67914511a0e357909c8cd71e3c6ae44258cd610921dec3bd12dd0f4e3c883d28cf35d4401445e58a0e12e42c08431004e160c246456183de208a040c1d9010114c61c4975a8a530e444d044658a723ce2088c1111941118e1c495f484db426c85a826d1fd1105e32480230052297c51685e487b359043758b9286db0bbc17890ea86cf452c93d827b20590c7684d90cf04f63fa218cd1e3250e157494b420fa182452c16e9238833749d4864915312824a820c1d27d22960bd4860416fa53e49d42219034828b49f491c914b143643020a0cc7f19da19e4667402388ca008a03cc2f105b645aa011c0230282533c2948023027a05140b783d9050e548c0a086470c920a240418671063a1a2c800807903ae519406e86770efe41bc3f19572828b01e40119465038e04f40b7809902820eec06e8677028a118cb06815127fe36bc5f2831d022e0c7c0ad877f160215840bf87e320dd05fe1ba83a702e222f44bf4145838e008c09e83d902de02b40a0852907760514146846301da36bc7a386870d1e2f940a8836d0f06622449a830f00d101e618c808302de008c1dd813d1b5e03b423181c707b202b40a0815117ca041451888a100f2191c324868d0d0a3b8c3388e3512be0d9c0c1820f136a133203cc16f00460eec09e8daf02b6519404c807901ba066c0b78319082e118c011813d0282583418e8b010a620f641468083077636bc0e38151020a28c4105811702b6519404c893302e2583cb6386910a721e140bf45319f6e4ccc9a1971f2305105e1ec8319010605bc01183bb027a36bc0e38151020a28c40a0846317ca51cc07680ad0a521a1cc44836d082e01a21b6c28d2b7e2b1c04183690e8a0db4b168a6686330f640b782832a460a241ba8023077604f46d7846328ca05040a2960d2ac60c7c1d38171063105161ec816f0506548c01183bb027a36bc2319465038e05042948a9102a251cc0eb810520220e9c5188361028a105e18786870d1e257a1b6cac706460a320b7c1410046533423181c72aca032c064816f02a22f9450b8416862b39641d3416f86da1a3434283d900460eec32394cd0282192418a831f08c655940648e7f01964dec4b79465038e05bc294819b01ba14c43b9831d03ba26f4580858b0d060544ae686e1147624cca4d88468d070c7c1ba8285074e396418c453187761e0c33881df2f36020a1b6d5650192032c9bd8023077653340e3846302de050429483d92f62583418e89bd160215fc2c586d706da0544ae684179476349a1b6d56501925ec406581c7299a054451d85308633252481f8c530fca344420b8d2a862b0c640ee831482df0504294802307b25334231868b152205bc2db828f0f5e071cab280cb01920db40a8416f9e6e18320a0c9b902de1a0c3cd802307761bcc1ec80ed01560784056814101de06e40878a310fce265c08789d68fcf1e6c34387e70f051f9669b878d0fc9275e3798f830e4d26e60b7868307b2008c97182950d120e9a4d3c28f0d12099a4bfce1119e22dbcad08cf88fcb279c6798d1119022e04add977b2ee51a0e011813d02de0eec1ec89a702de25fcb068463004604f40f0852907760f643418daf021e28c4166858b28e60c24a6481452dfe102a341c16f12fe58340e38023027a14a41dd83d90fca16242c8937b137a1a0cbc5497f82de14a401183d90d0e1a3c563813d077625fc4d3c6891b5e265e1ac8363051925fe09e83bb0fca4ce46d747e5838e0a3cab295110fc9249600f82148d130a3c1ab829482df008c1ec816f0156078405681410c92191c33883bb0d124fc4a6081071462083c346868512491a261ec802302de02ac0f080ad02821924323867106120d9e1dd868d0d0a0d9c6d74683820e05422fbc6830d1217642fb416f88c6008c1ec864903c2191c33883bb132e1a3434288750f06297c4bf89a727e208340b749a787b2008c32489970d1a0784323867107761a143c1897f10ea0c24a64816f82de0d94145499787b2008c0e3813d0c920784323867107761a3434288750f060d6c835815082df51443a2816f1bf925fe73f8d6b004e4f1a4add0612751252667b8ccd19f124ee94d903508764a2a290c521097226e2294d7750047008c294982a92172ab419097aa8a530f6401185292ee2071c05680ab14b120f646984e68fab1bac5d2853d172514a60118529038e0f643ea80ad015620f45488a589207043c0dc45298faa20f42fc85ff12160ef4a6489032afa5b242948d06924b1e0c07680ef07b202b40558ea50e762492485c90b0faa03bc1ec80ab004626747964925944a293c0cc8dc8921720f41ec87d501de008ca4680ab2f1e3cb40c08a110cf2290a481c3d904a2548a479ce6d088636aa45ed645174122b63cd872a907b20f404187d507b202ac011888581de3cb20b4c1691b5d20f63ea80232f1e03bc3ed883d19aa2f4c92a483d8faa008c1ec82892099202659b8c03072a2fb2319c995132e0c844cd416d804e05b431947eb8c8e28e23f2c0c904cd1f56a66802327fd1e06b06872e8dd714fc2a18d4c86ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8745a08bd6900b008c014879b299e1bcc39590a70d4e20125ebcf3922722eca5a0c155043a17dc01195f30d0e17fc1fa8bb3004600a45f98e810c5a2102532c02308d117de2fb94b30d1617da372d3ff027a04fc53245f78c1e1b94625821d0046542c2fb8f3922722ef45e08acb165a41f405290348bef008c2fb86e5043a3ce489c8b2d17822ec45d68acb065202948144a6594ca2ef45e08bb1175a2ee419484f124a9278e0ef8c4b02aa55949ff804901122892372c60f0d16055401195f30bee179c10e8b4117ae600cb258bc117622ee459686e513c62eaa5ebc5f7043a4f4c7ed8bb29683055401195f30bee08746178bb2959f2ad442045f78392509c3d1860e864b30045f0832517a109ee5678ad884b32f5c65b84f117b508763ed827b043a264c0ee85d9120e055c0d082590b664e3c305879b1682542c03e89490bed2d063118e8084b305544c985d928e609ec37482590f6e0d9c30585b50f822d0403e94cf075a5f5a5a0c27b0dd20eb40aa899304b251cc10e85d9137a57cc13d860b0b6a1ba45a0425982aa264c2ec890702ae06840ee827b0dd251cc3cd82592a16084ca6786f30e56429c4a5978484b309ec12c8fb98dd20eb212cc15513261764483815703423f8410e827b10fa1a1c3cd81dd12561f0439588a90316523412c9637184d3a063cd85f90316248c3954a198bae27121b3cebb0b6a5de213dc27b0fb50cc68448cf70662328a13dc21d02aa183c74089930bb252fc48394c50b6a16dc0ab81a103923f84343868f143209ec4c293d30dfa44f4418878328a20d94a85427b9d0227ac7ed93091f721c3c13d914505aa0d9a50cc60f0d0e05544c985d9120e055c0d08fe10392531474095bf158e51cc9e1957d00fa007c0108265185e28643b982cb2efd3f860118c3b2be6542ca9d4fdb90fa30dc1d1427b845209ec7cc4fb99e4608a47fd4c2f99aa27aa5a0c87d1a9a30cc6178b4115b630ac6124d4da77a330c6a6926e9f6f0eb443e4923924636ca740ce8124a93ebe06b953a9e8f16dca5a4abd8152029c55e42af8ce60aba15dc0f905753ce601180b4855f03641574f37ab52166a75ccb0f01462e02112ceb9044a08bc111901a80fb176403e4f31803e05cc3584367a6120d9c25589fb29161a6c8a282291f0d3ca601d80709e4b168c2d493209d7341447928227203127361b181728d9f219438589cc8d931b3c2b986c89d43078c3aa4e819f2608a48a94e658d6254ea6dcd53b004243e26d9c71f117e2c9a6c9c5bd1af713141f84d73a27a4f0c27184e50bc25b22472c83104224004109814711c9357616a914494af295c8b94d4d85d645226a4c10b0599330e9de924a98c7318c67c839b16dd2d1639088bf168932beb3c83a6994f33dc2f68cf498c70e3c1c68b8688e733e4679852719e105766588cb9194632bc5ab847302b93116128867084e74b248c9427184e609c25a2c745163928565af8cc3194e0574663465d942a19723dac7b518c631141ca8b449a8f45b4b5d91b28f4f1e9c48e4ab78ef22ada5d3cba72135240e86c91468217042c4814d2b80461942688c73b0f0533a65f092cd1801338e3ce92ca99b71bcc3934cd19766316c2f68c58971f0a3c5c782948ef71a6c3bd4ccf923a4ff2666c88918d132ee2c8842a994351542c898ae928f14544a34bd3a1862f4c944499582362652646d7bf0d4e043e087810b20820b22513ca27228e42f417a925c991732dc5e885ed196932264cb870b291131e62a4915c98ef2e442184a6f85de29ba503c3b707960e845034c69a29a45446b8914498a7275c4dd430198a640b4180927698a7314c21f84412075314e9528c47888640da620c7af108130de89c835710f929be16e9236908329bc4204c19a292436492f4beb9b4a201a304c6250c52207c3044be78ef21db48d3977897c7495492684ad21792e463128b90949f09a452748a3af32228a244c507091100f601e804500823fa2513ca2721360bac8684bd385ea45325d3c2f322b510664d685a508312aee55d9156974b62149fe4ba3ad060a2a5c9c8a919f92e3e12683a6971b41d48a44b77a29e48f416f929296eb041cb9f4b6b8d120b325b2c62b0c4e2c725a8c6891f052aee86682f5255525261dd86f31239201e39089488237201c08d4ab38a722e1a556ca6910692a9e48e864a95433a842ad4a95877635ca51ed24d228e28f4ace4a919ff6452c21b914e94df29bcae0903a9147228c3c14a6f886a29ba39fd799085e10b439f8b1c94eb567484d91452be2456a539d79907de1e0a537c43d20590836128820c93f7011c4fd4a698b1216043054a5f88ce1174529c41d30f638f2527cab52271290e24d939a879f0f3c40f414182822fda514d851145249d4258929a947b544c92e4a298956129c93b4a17b132268c25792a6942316cc3058589223d27e64fc97e724b21c2c92e403da05a00f486049fb80823fea4f3d62d1489276e93990c12296486c884927c841b08342cd49d78b2262724ddc4d509a6151424749b98d36276a4dad0010bc626ea4d9d0cd22ae0b7492249a1a08e1f624cbd27d30de4a4a4bfc5a31d720fb24b7c96f12fe465421d900292ff10cc21b900c92df401c8c784412359252638d891d0da524d69289029086e493248cc283123124ce3cd89b28583077c160484d8722) (ReplayFast.packedGroup 6 0x24cc2ff89370ade36e40d0820c82330b141eb8119028217fc4e08b2c823304641628141016e5414a7785ff052a0a3c1eb85f90f42008c01485cf0fa105760ae8cac823305042fc82c5004600a405b83d7023207bc35c868714561c6449589332f9d04663a282c508be05042af802312066224926925b29c210d49289439055a273c5f185070231240e22f86870bf217fc3d0802300521bc44e596770d4a29844db89fd12061cec2b781a3101526de37898572e5206c46884903881e27f400a801f0a0e02c48244745816e09a42488902855b10fc92b4141858a02dc0a085b70f42008c0148ac72b7e1834a5f8a2d0baa0fc443893d5055a005c147829515ee26da08ccf8924aa493c92990bd2ffa04620a0c141058a0f5ca398c4b039625c466a4141858a1d142bf9255147a050462581cb10d6241c0ab414187ae5394a398c4b2d56072c4b88e65028128f616283d7016e09a424894731896072c4b88ac31207264c41ec90324991d1616295bf158e1a1c1eb87a1004600a430694bf0e8a20f492a8c4b138221ac0a0c99318022fe42778140907b175c2ea8eb12e52138c550819f0a1215ba3a2c2c5297e56fc34387a1016e09a40aa96ab138204a478182cb14790ab63d09457122a0ab412681a10ade15143a2480592864c1a189ceb10b3629ac41e42c5816e055462596ab14fe1764162880504261a1ca85892314550b167f6833114fe17640aa8313289a085ca9d8669016e312caab82c50b0641ac2db85b504d228f2162d50b0cd2555c1278fed041a0b145a0c04922690c4e7f6833114fe2cec1899254967716dca5f4ac38bb2008cabe82132dce19a4aab913486270554094812b14fe176448396ab016e09a459d85830b6a2b0c4f388e50efe1a1c3478a3d19860c4c8358d5b0f0528f691a9147147a0b7c92e4b3ba97e29fa561c0b702aa04ac53f85d91fda312c011957d0426007c33495572231279e33489e6841b008c014820d2a1529fe5618155100a3fb453f8b2d93262bfa56ccad905d60b547aa4ad99f5a0b4c7b44ac395863fb4565c33124a92b0e53f8c4b10d63fb44184a7f93263fb4137425584aa166a111cf8d0446475a515c79b004600a43e0872b1152062c51582129097212c94f4a599cb21522515c25100f90cc61988bed17a20cbc600483199aa20c41989802942316dcb8549fd881661544e549e38b760fd2443c5e902a905ee0108f30816f02dc0bd87db176522162db8f78816f02dc0bd94731896072c0ab8971027655f44c98bb28c9b16ec6bd421d9e4601747c8417b816e087432683d70fb62fb4328802308be2b4c5fa817b1805193610e868b14210d9e2de8d7b2429087610e80b70f3a0d9ca3f96bf19c651cc0aa8c4b0396055c443813b07ae19347db4367843a02dc0aa8c292dc6312ca3980b7039625c40ab813b2afa5aaca728a1902aa08741eb864d227255944428367055a293c49fc45d08d5221622f8c408c9b264c42480b527620a9c0118bc917da2ffc59b865b2aa517de2648db28afb310489c40a98152029c561421d843a02dc1eb83ac8a7710cc94844f38c561d1226ecc032a622fea232c5612129087605b945f28e6312c0e58971043a3354827421d989651cc05b81cb12e2517c04185f719aa415492541c582160b2a0bdc0c32b9102de0aa8117043a02dc0bd86310afa13cc39686b5075a11945de8bb10f3207145e18b2d17ae0e5429d893f2eaa27f45dd87b930f62eba232c4650afa0eb426e817b016e13cc39685b902aa2214c42864c910b00a451c8621016a43a4372c54d0fe513760aa80b709e61cb4a3f857d043a51cc26184c914fe147426e926889e72214372821d178215f45d88bbd016e055459689e3176e13cc29a97231755278e2488bab071a0cbc54291730996436497b48858afa0eb2372c57d016e08741d68a7f0dca2a146a68cb68dcb05ecb558e09124e51aa232c02308c915f67f684658ca205ee0bd86e9075a05ec374857d2eaa51cc4f180b728fe055439687b906e608740418465177a2cb45d88baf06f627a22bec17b0dd20eb40bd86e9005208745eb8465afea17dc43e425d84ba28ea0bdc465075a05ea232c15502f60dd423280b71896087408b947303925044a178157027615f4ab289e301321b945de8b2d2f422f0a372c9652fee00bc3888885196d15f60e494270ed21b945de8bc1165a2eb42be8bb88dcb00a437289f90f721b641d58a3b06e60224b29457d89e22f0c37381bf0afa2eaa372cc17167a306c56c9525183905ee10e968102f65fd45eb821d0dc905eeb408083043a05544f185f702f523760268a58910b305c59e8c1b183a0e5ca2c45f782aa57cc044888489c3138422e44659fda0eb47f68f39004608740aa817b822e21f45de8acb165a2ec45e180a5072a5e8205bc0b71682194205bcb410bee179c625821d16761ba42329509016e559489c8bbd177e2b2c5d88ba90386196c4528f3f11b623743e9885d2a6a54ac0bd8b2c816f11945a085f72d56312c0aa9473009202d49ff81c706ce04fc50c8ef5016d11962fb86e916762d042f3821d145630145df8b2d08ca2ed2602c3ad2fe9119632c846497e3286422e4b3b82aa278caf985f70dd208746174a2b977a305459d8bf11e9628ac602492383be248a617cfb717af2ef45d88acb165a30ac5e14b418d16)) (q (ReplayFast.packedGroup 6 0x18de0e781ef0d7218da5e1c79d1d392f0692f926f183212ac9334637a6f618da5dfc1cf2a212a9e2b58aa6977b32e42a18b5697775424a93846a9773580c6e9846a8dcb542420e87bc828305040ef82870c4611bcab2808d2aca032caa18a3b2aca3c74372402bac8a00aa178c96905e2451416d915a976f2fb45ff8ad328b62f22293c5271a412ebeba3926e972b452c93c822d1f19035e06b82188f1749d486c91528dab0c24a4342d985b229bc8a24141863e050414486d504721e2a54fc9d71b4a2a7c5d24a83994632cc8188ba08dab05046d2828901062e5436a96e71506086419e8214972b07dc13481ef0d72119c596844900ce2e52596c08304d2052c5968daf020a28c21bdcc9b19460dec5ab4bada0022ce68a48f8b00722ce25cad14924d63e2c9308e2d00b25bf234fc69f04712ce68a4926b1f163c2c9304b2d9bbe4ed4aae814d0296124449488d495a343649a9971f1f89282e5058eea8dc3542458086e1306a0a9a545cffb21b240b219fc219067e08523abca8b1c8d066e6d28214828305041348ad10336086c1a486d92e8e456c93e8ff921b1066e568828b0282550cab2947704d2066c59c91f9074e2cb47fc94791d55066eaa194770c620c7c1a086d9074e066c8fc8ff90ead2b460a0828b28ee0c7c568833d06922e541d38e591cd640fca35811b13052e56bf0940909a52ce65418b3895a30a2c0a088b904d22b441a094772d4e2fac1d384d33012555259ccda504252b46aa19477063e0e9c0cd8acba3f209ba0cdc34b061239ac1b9946b0eea1efc0eb819b1587046c3bf46379b4a22ea0a0c8b91586050410d833d069208e436c86371d325d1c950927d1f364aac9448d2709ae04020a0c8b915860c7c56583410c6e2b448fc8140965b303c6048ad517de30ac59c4141974a0502568d44d04212b2e45c8ac3063e18dc36c8da5159647e40a0c54d14520502565d44d04291d5e6078703181a2fbc59c8bd50ead2b0e094812b155e11ba336c66d14021efa55ed155254608b47ca4aaf9482559231bd5090c6e54445414a9f900e51aa1c0d69707025f045c3438187360e046724a8b876e0ee42754a8599ea34ec1ca8b8294d729ac8c34929a10224a24feca6b0e1627f253fcd73155d29ae8c1870b23151e5680082112a1e017c22e478b84de07dc7b7466b8cd61e2c3ca8d5e948755441a54a3daa2a11aa516cb8509de2df2418d2091061196e6378cb515de140c65141278cb6049a515c38509cd263e4c7905c93fb08b47df49f3af2a06e2494ce4b21b2380248fcbff17da613c5fa45038382140a178c2d705e23eb411692f291cb008446647eb91a6526a2adcfff230a4364995423d847a156a2a0ccb90a822d5a11ec91f0fd612c411e47eb923e290c9b847039d2a3022293c5271a3119c6662913d069512763b5849c8ab74e644949377092a4e72281c65b242512763b987790ab511a636f82cb0272054203cc0790a050ed61da988e81cb029407244658e0607fa03cc079238a0b5c978439db0964d1495f82df23050e163b987790efa156a162c6212cd5043e08782ca847b12749b14225870a0e74672407d93fa239403e802300521fac16240eb81d611a2111ccb31a6a0cbc679420d80ae1724106407d80fa0b147f689fd047a008c014867111c901f6472807d04d227f4232407d91ca27f411e8fed00fa008c0148225224a088c4f986718c8e19243388cd491cb27f447249f388863dca45ac069147502860e180a0882713ccac38eb884f72af45d9407d93fa0b147a7807d0132008c0148fed047a3ce43238649050e515c45a867113e6104c13d982310bb072c3d0856e84f709ec0dd885d2c4122d679c826913fa3d3c232485d916a2174457865529e628aa03ec9fd02aa008c05a823d00fa1a143468fed1e9e0a24aae8089010a021c6ef96ab147a072c4b88a2c947b15342a484c911ee2e544898a85313d28b61348cd508c928ae5e395a315a126de39e83a6908b377c9da4329996e32941948c9284ab211412a89b693fb1a2c16249cb8c861b323e3c42103721f1c06980308ce319c49f849c199aa390a485c90b138125160468944938332dc6488329194526de4228f36922f5d2448b4937820e244a481c40b081a162477348e5847a02da2f5ca9f0bd523863c9955e906311540dc44f395162c0a1b2c36509e50e265a18389187d1d163cd8023005224cc48946f59722506a156c147055915960428ef488cb19dc92691d324b2451c4d485c911c10b1611a807c855b035cbe441f798c61592047c08f0371064e01180291c7a1bd4a53407d9fda064c03e960d04962b2a0c9c07d301a58340fb81ef0d7251cc2328fed18960554a3982ad00fa5834125980d03ee02dc418950b049e064c16242ad80fa6034b0681f703de1ae4a3982ad08cb1e840e587dd08c90ab67f68c4b00fa583412581f7016e1d143349557074e0ab20c9c023005235ccae680672786064c51d95632ad25f423a2c8e5058b1f6cc0142ad89d6492a0fbc07d2c1a092c7f693f119aa312c435807d2c1a4fc4892867717922f849268f8923a649640fb8f250076015c106d4930be1050659c8bef1812416c486411991aa02c203ec1410bf202dc08c81ef0d721a1c5158db30282008c01482c50f4204640f786b90d0e02dc2fc8a2b117e2984495807d0e32) (q (ReplayFast.packedGroup 6 0xa7a335c55f0cd52a5e26486d8951b409c5f94a838b1e30e251ac1e1146929b60ef8aea94cf00a40118a6c935700a401189aa83a7089c0e94a5787722ae2525c1dd151929260778dc889b7154c26d4a4587ba2a5a317c7790c5d148639d8520943b189c52547e783561f9a297c52f14390dbe3a1836e8d4316d43504a178eea424a1c9c393210d28061db8c1293ef0c7c608439781861f5a1bfcc6b18ca14bc5a442d185ca1b7c1684379872e0de41bf8b6687170e2c1bf839919bd27d61dd953c93e3029457148cd919a4792162c37919323774612408f858a023c811431b84020c6a1b6ca0105e728cc3df42e9a30a0bac9a542e585e60ba41728a4921410b9617382e5215d0bce52b836d22fa0bcc84f43858ed60e124d1d17725f50ba617482e305d643ba145c24f051525be98f93190e164c72085c10b058d247e0588087010a1fb245dd2bd267a0b7c8c047a795ce216a363c01d11761e9c48f828508de1e74b78800713ae252400c82cb074e51dc363495385ea3d4a47dc2a12a7512d650b89a3254212d494d47a791f60d2c09e83bb123e0a1445d801d0b7651dc0a881cb0c960e9c3d3830b0d8d247e00e8ee3123d1e569e187bd0f2923ee47d819b0471247e2dd8ba291f700742dd93d5002a0cf445d8da513ae0864aa186ea8a0b0f7402c8504919b42c417a91208f4f1e9c32548bb93c60072381c70325450a7e14f82108407080c522484381fe0c0a3acd15705be4912381cf9522aa059494146e1a4d61c2c93746c5a0e6162c46646ad8d5a138a357c76f22b5196e93c90d922ad18de1dc82c6854f093c153437b874e0ee41bd4169877205a22a0c3711d31140e3738c94891f08cc2e643d58ada15ac1bdc1b915261e0a0bdc4cd02f6123a1b8d50906e10356c2480d501b210321b8c6e1160215fcb81401d803a20d4556834910750b6e7e482df1f410ade8ad91e5043e3e6a159cb6f0a5a33c2152c2c70d5e0dc20e8d1491f1640145e0419b907620d20bdd7c509a9032e0658e4a819f392c50680cba1b237e204dc37b150501ae85b8e3c803b0074065945d03a20dd414483a100d6501c9bd8da50a06066c8fc8bff18062f4459b8be90a865f7447d884329ea0acc19c8be080d7007419c8269003a032ca2e8289050a0e84ac481d10f4a18c4035809b02f647e40e883b7019d05ee6018be917c25354706409ba8ba0e8404d83470eb25d1c49c409b95a62ffc6018b3717d22fdc3c481bb070501ae1db8cb913ea27c45778cb517a232445ab8c9b0f1247e40bd8b9513f626a415284912b3a0fb47a98ffb228a2184035809b056d0a965ab81bb197232b42a080a52a9507369678b3c82f7521c49082a51651033e90a85451b4a11aca84817b0431032e00e83b704d218c40e6837505120e841e588b9068e0ce41a1846f01ba501ca02937b019603240678dcd23f20f541bb8a9f1cfe550c51d854d2dde0b6c4b793ab24223f7c2d28e9a8ad3300c96b8bfc8a070edc19b840f917608e21eacb2f17b62f7c8338bcc85b75ffc38142a794020a9a145c2030061073e0df8568839b020c00e846f12a6514c6d287850eda0ce4c5481cf050e02ac0569527144a084c8fc81cc8417300c6008bd117fa530c59b41cd93ae07340a8809931520ce41db81170dbe36bc1ea815b06ee5df45988b3d16662cbca6a8b3e839f007423789d706720734234940728a61da4145940526f6188c04697a482bb1b848004141a2da461c16d91c8803b00740a088b917ad05060a0801d01062a7c4eb87712d4e365ca52401d803a0a241ba81410c620c7c0ae8bbf08c2073c0cd91f9123d073e19e86370471057600e8285051218c418f815d039e082c8fc850284170c7c318865b1b4a084c10a8309003e412c11d83a71cb2408c21b8b76839f057400e89d71b4a0a1414482690c620c7c10d833d04721a7c32d8219002a007c01082cb0236412c4fd83a7025a3964248902321b25fac8ad91571ea65c148a6415d803a0a145f5401d84d2057400e81f7175a3dbc9378c1917a21b14601401d93ae36940ae808315aa073c05680ab144a0a1c0a08c4d019a549c00e840f2e322edc105834a881f072c0a881cb0e6203b4450415d95aa073c143814104d20cf411c89d703ee057474c8b3882bb07dc0f786b9067a020c05680ab144a072c18f83bd019a549c1018b2d038a27dc5db8a670cba05720e7cad50282072c1348bbf01e2118406581cf1b4a066c20791f910122ce20e7c14101062b54a6681cb01e2032c0648bb708c239fc1a481f72e8e073a5dbc1cb1a512b560a08be317f22b545db450395a62fb45ff850317912b5611c91f9039618c418f8bfb02a2539c7fc813918a62f2c56a8bef0a06302a5fdc2390396052c3988c04976f2fe45f1831f17f60a2c8fc8241176d2fee5fc823881b7513445080db02592fe65f18141039609a4318831f17f6196c5fc8c090cba23f40a84c0983de1ae40a58c05809204625fdcbe30282072c318831f17f6196c0f786b9063e0a2c1208bb705e21b5418483631b992fee5f1826917f30cf474c81f716712f8e4c78bf917c60a2c12689d709d63bbc7c5926b229225a41168bd097c72f8c5fcc28717d754242354be3843609a4145824d09d62f025ebca9f17ab0ee41d34bc7a1b24b224c7d60308d5073e4c7932e8337073c07880cb0335) (ReplayFast.packedGroup 6 0x26ac4ac899b131655622c9c1c703be0a2c1a8c0ad0156008c1a48b6d03ba341411c428b83be03b40ef81c706a2021c14583a90fd10d460ef835105150b6e16d803927f50a2e0e38151027601a40ef85952d4e0dd41ee83ad068e0f343ac859319fa008c30791f90ef60a2a3acc1c702a204ecb5383750556071ca7380230c1e47e45df875930061dee230970109b91d66307896519a2444a2cac3430759147eb5e80d50d3d0e2632f988904710e1e28089bf07c508961c48225170e0e1c5b44389871231720efd82b0a3e0d1c1a19777025204ac011860f06860ce40e38023075e2abc8fc81df1a06165496c465d8a1e42622b4cab13005147ebbb8129025601a40118aaf03be020c1d6801d051d05ee2a4817a8a3335e46d1892d1ad9102e2b48bd087bb054409e878f08d10f3e39183ce854b071c01182a4873b1dcc3b48e8e86f30de4162406987ba0e740e3806902ae04ec09c8a310b0e21c21eec069016e0e7403494ef047d0e760e38069106d0bc6388978285d31c44a4b428b927a082a0e2cbdb17ba5ebc59741419f563d9c16f8fe4813700b403b8c67199a1f1203ccaa111f2197403b89e107ba171c3bd4069838a130426381290256052c0e3800700d2020c5578a4100f23a0c4e6828d1c9d01e60e2812b025201a40418aaf10e216042bf94ef14822cf426380070982052c24881c701361cc43f488d51c9e5b9451d807902822ef413482e88283019c145829b17a101e602888710b0253bc0e3839d00f2517461484610ade50b43b48519028101e603c82f117890a2e011806705165174205428b88ce40fcb0196790645026e095812901062abc04c8a410296045c18f81c7068608e40f786b90fd22354727815b2dca28ec134828b0646019cb3c809b177a0ba606e82e883c300ac28f409b80f20acc81f87850add01a60e2812b0982131c09481e113222ef40e2812b000e04a426384c103c227f40e3814b167a53bc4c888710afe16742c3809b0e62393c14188d5147603b43f4815b0132045c18f8023141201a43ac92150ade0e9c3c2967905651d661ba84672a1227fc4d8834106722b5449c87591a6a2e144f48cf69413008c03391f913624854205c4610ce2102a4d8c46717962b54c018347195e40fa04dc0ed013204ac0a58117063e12440e38343047207bc35c87e911aa056c51d805100ce026c2b783a70f0a59e4421cbbd05670accbce852596fe14ac5c3409b8046119c292802b2cf2026a292c44904362b5442184ff0a4a26c2421ca0917462d24633916d108646ca504c02d18ce45648ad9151002245324fec1c5025204ac557858707e907860a581c703c23a0c1ac8bad155e29046e287e89323071409580070982131c094814b167a071c06e899110e253bc2bf858713fa1cc47278269050628c4504921508c219c420582e89413008c06e8467179654241aa8a0913fe26d41a0851f8efe147a504d1f917a127f60e380dd2eea08e40f786b91c9e09a4141854105d30ba428f49b9937223e24c8caaf03be0774bd8913905360eb41a189908ef745ac8a091c3238a1dec3e24359877207841ac88bb94821fb20a0c02301ba01e44fe8141174600e403881f70f8a22ec99f8a09258527f65bb81f713fa2cfa4e6ce83175a1fa404889cc979735cc1564badacf241ac2c193d497475cbc7f14b49a3464e2416f92d2967f2e8c5c249b9954219742e3971f22d645048e289b923592ac6653890d169123e68e093ab05be4bba32ed2d123420b7c9c24597a5d24e8c16f91b8875f0edc9bd94071b990dae59f8597194d0a96bcb80f0838b0a940e3815102720714041813b14625332152d77729de5ddc0e381c50106012c5b6808902a204ec09c954328ee25c4a738b3d11f20f141a182a50cba0dac162804b004603749ea857f08220ebc3bf8b571946309c65a8461037a2ac465548f9804619440e28b3d038e51dcaa1897102a204e4bbb808300962db404482a50cba04ecb5397f511f22eaa152c2a508d12d9e3ef8800838b07141a181c702a204ec09c95432aca2d9c2c38a310759071659e81c72d4e550ca3b815112e204e45d6813b004603c47a294ef009615fc2c18587120e07145b68a3123f202241d6834702362efe64597f717552eb677194cc974734bc69e8d392a62344a26ecbf517fe137459b4b47834e0eb41d3837303be094c512437f968e0dfa5bbcc030a862cda5bacc550a5631725b3c8712ac92d26c018b3f9a6617b469a4b3d899616f44389776966706f45584b319d4a24da596cbcf2b0e2f6a594d2a5188e49da578cfc71f8210f47934aeb95d6186a4d4c9a92296169493c4aeb996e2bac571c70b15c52bae8ab8e3b24f12b8e93e8e3b22b52b869fa8af085af0b5c85d49539e76254c7cd4a6f96ea18da3acc70b0eb1270e85f8a6f229118de31b89c295ab4a8492082df22a5186e93a8e3b22a50aa6a858d530551031e06080c715c1074630d81d081af035c22e4a5994b20e9a173c2e7196d2a867b18fdf05be3e9a356c3850d5a2a82564c7790f7d21e665b887909e231c2562cac50a6e2b224d1c561043123e615591f885d30ba4953470391f254d2174d2a30e161c0a173caf909e22bd2171c9a305d20b9c17191c495731f240068074899f12642674a9f870a52e2172d63705c9285e3b48a1687170e2c61e429f80be)))) (q (q (ReplayFast.packedGroup 6 0x60a459b8bf516662ffa0bdcd1f1a3a32b42f6894c812302446768d1d16f6342c1c8984e82e32cdc5fa8bff17da60a45998bb282b706dc4ec8591021d0506c1b817e825360fcba3893d269d042e790944080d31fdc0c380692149033e87f900a81375e7cbbc40978a2e10c2048cc510c7e3472027c04f012d01e60488363154a3522037c0d50dc901a602c8272805b01bc01180792eaa183c037941100de04f40e3815703ee033c1348069092200b493591491c5e3062016c10b08c2077c037813d077636bc0348023019e007486f809b03ee04a40568079038e235424880dd074e0d640b8909916e213744e88b9514760144139802d1f323e3c26493ee8217026c09481df019e02b4134807900de01a424881c7021625c40a089d11481042e0348023019e007486f809b063e045c0ef806f2eaa01e409e81c70776235404c849101ba056c0d5846723f260140ee8a3b00a2042c5ca82731f2e3e6421f8568821710249fa40cf80de04f41dd81df038e026c0958e4e813737fc0374079aeea01be0ef817b015601e404180ad144a09a403481c700463cb45b6801d025228ec0f0806f0c1e29a4067828d0e3a39f408597bb0136099c524962901a9026e1b4824d0135042e39187250e3a523412682a11e62207c28a8511099901be0f0817b00f2020c0e381df015a02ac5b6812914760144520802300d23cb400e8a2504d20374105806f03ee0edc1a3945d037207c408591f92786008ca29945d0eda0e04aab8a5e80df437c24889290372042c12d8b3700de13242ad85431805096e8fc93c31671082e0ef817b015601e404181c7004601a4796801d051907860e381df00f2020c0bd80ab1e5a0d0c1a4821b015a2db451d8051025229040118069003a2894134849101ba0a3406581b90216078441d80e1151e166c2ce85b503ee01be03790d904e63d620f0c069038e077c04180ab1e5a0d0c10d80ad16da28ec028849103ee03740f0406f9f6a45fc16d806e83e32ffc601863b0415078692f8f8b2c3e49aa085c363021505ee03c817b310660fc0e3817b2d56312c0aa81df2ed62124a3980b700f2020c796821b025601a401181cd046a176476f8a4b2a12096c51e911f09925fd45e041cd847e02da0e2c1f1192d06ae5f68bd117fa2cdc3cc979c82ff0e34621417b83be01e403481c702f604fc0bf94e682f7077c03c8069038e05ec0a5817f8256393c506817e82f701e40e38151027201a401183dd02f6517463c865130f624f4112926c82ff58fc0418491029604ac51d8e4f01121ae47258df901961b8c82b8d7c82f701e40348491038e008c1ee8d2b03ee24f48769189258a2554996407982f6045c03c837503be02640348491038e06ac055828905063cb40ee9771132625640bf86e930b60e841bb97a1135d05febb881dd132618cc0bf406f83ce4fdc03741ab82f601e40ef81c7075a0edcbb58c4b02ae51cc05b88492a9e30d411a876906220eaa0bfc02f107905ee0aa8079804601a403c8173803a194203cc1df0b26052c03c83b71b5e164c145807907420f341a383430252045c0ef828301560264011815b02e65c040bd860f08ce54248fc90770a2e1e520bdc1c506ee0734335977c80f3164c145826900f2033e0a581df00d212440678dae8283032c4ce88ba80f3164cbc981df051606a403c834b0e0204a40a58283015a02ac134837500d212440e3802301ba05fc0bd8a690e3a1c943918a8f0c1616742c38a3b00a205042af8461185215141d3837b285a12f41a6979f2fe20a5c5b881ab03c23d4c139cf29007638520f0d191231a464c26c81e08357412c3a8886110d221942e287cb11323ca427e8fdd28863dfa0bdc1ab03520d2c8fc866d2786084ca8789d30b161bbc1d38a9306f605c458e879d02f505fe0ad80790b26045c18f81df0132008c5f68bd1166e5ecc5ff414186961c8c0118a692f2606ac2338a592a121334a4683612f76026e33a881e80f3164c0a5828b063e0d2403c8233013604a40a581df015a02ac1348069038e008c06e8d0514762904bdd87e9151e1ae47258df90c0e16c47768e9b1b3e10d46c3409b80f2077c05580ad025206a454780231a0a181c51d859d0b0616d4bdd8eed074e077c055802300f2341451d80512f260a0c10d826900d2124406e834d02e2026c230838909ae05fc25e814103c238147a9414181ba05040f388010f9201bc7fa41e1a322463c89d916128ea296cb5d414185b621b43fc880111121f240378141086a3f3cb5d8fa282ff01a424880dd02fe09ccb12417f81ba58940f387f9100217143e4806f1f2a05fc21f84331fa905fe7bd94751f81026e23382ad02f501e610d811703be0a0c05680ab04d202640348491038e08e40ee81ef14761ae402886b100ce056cbc983a7069a05c403c8461085a026c264856f0f0a210c06e915521b22b449b9409b80d2437c08b81df013212440e380dd15d605fc25e809b03c109ce86c82da83c309cc5e38e051ec105fe2b7878501ba0acc4dc4079874e05c40ad821b022e077c04c806901ba296481f807909863c140f0817f09d901e6266847100f2288c50a45938516164c1d083470686071c0ef96a7015a02ac01180ed02162db42c385991302274436b89948b27071c0ef828b015a02ac011859316da163c2c3860b004606040ee837523f2) (q (ReplayFast.packedGroup 6 0xd962d981cd04ab008c2dd868d0d0a16e42d9858306ca09541c091f917662b4c0538d6706ee1b7c5378ff917ed0dde8fc8bd11766300c1cc8cdb28ca04f4185837b18021e0c1d286e084ab09541bb8bd084ab0e1c1bb8aef014e02d412a4387984e0dde05a83768703160c2bf88e520e50deec0292a118061afc60043658b761a3434285b90b660d241b243778bd608ea1b2c21b2ae20cf41d6983f175e12445758a6f06c90dbe01180291f850dae345911e86d329942334365875a25a21b1d139186e19f416343618c3209221acd7e51149094e1478f1904a60e9a1a8c02315a50ca60aa81cb11b90c862eb8f1a85cb44f42738ac91d3109e601680b0838f04342bd41b18a8a11fc540856f0ee65cb20add57102b62f540d886051a4e1e840e5856f02b655c4343845f11a621d41d3854b2ade1ebc72c41b18c0a349c3d0815b03620cf4ab88023005218042fd859b20e20e9a0d8c6051a4e1e840e58023005218042fd81c70b36055c30281a7035e06c409e81ab143a542a0e3c6051a4e1e8434381c72d56234a0e3c1c70c0a349ca8287a10d0e1a2cab8845f0c02008cb5585910d265e9c014821b117e21d47f5827905ca242c4a142e5821633642be975f051e1ebc82491af07c60c84b5a81e684f35e9c13c8cad065e27acbaf828f0f5e0e1a13cc4ef138e250a0e3c155036b008c422415b8c0a349c34581cb0f42008c01486010bf6056c2cd81b504f20b94044955d2d4e054c09e8a1c836b180401180290bf6056c2cd86051a4e1a2c3d0833d04f20b940448a1d2aba5a9a0adc6051a4e1a1c34581cb0f4218042fd80230b2206d419e827905ca39f4044955d02a251dcaa18fcd038e056a172c28d2fea5d7a0dac0230052181469387a10bf61a2c30083510b2254140e5856f0d0e117cab8821b036909e614a887d2ebd06d62a5836f0e7613ac54a82e5196e0d640da832904f2250c97b90d922e50ca665b870f130e0ca21accea90e1e3a221a8c6050db10d0e01f81e8867300e4b9043119626028c5c2430f9d8626ea16dcbe9166e2b4c2318c02856717ac12a42a5a48a3e1c116914485471b9477f84308517426c8668273845a3cea12dc30f042509567fd8f23045a40e2105d81924f501ce03994910f59077e3c1830f147d07462a1852b16fd071e0418a1d04aa36d20dbcff922a6432495082f50c3506d646984871441061e41f93d482ff16ec00e417b9c4e0a8c3c141719f023d947e98f4922123f8a0a0d03f30e104a643a83650f05044626f85df0d521bfa078c3bb076e1cc4b5289c081db32e431d8cb4819b1d7c38940698b7e3a72016c0692d4e03340168ed91be10336066826900d239740d8802d038e008c06e81572d4e3a0c5088e4b003a03b4088810b0c1e1c0409484ab01e104a67258e190d72082c28c411182ae1c8c36d942481e31ae46d18e9b1c4903b672581c70362055cb538e8304d2397435c81b50efa00b406e821b2aca4ed4a2681091bf251ec43685b10ff23a6c4448d791b1612546b8851f1b0503360348df1038e06c40ab82690d7200b406e81b72b06437c6fc8e9b1ae9026eac086b8812324f4936406980d2071c6258155005a2cd4c154069805a01a4ac181c7051501a601181290122183cbaa81c70f6e11a404d872314d25ae401680dd00d25134abe80cd166a03c2066c0cd01da5d241d6983f03a101a6a73954328ee286460394ad195a314468b806917ee26243fb90a503c613642d691b681935a140888f04815b176c20840ab99da243468d4091813604a401681c7004603240768091068e2cd436c8ff918a205ec5fb4091819203b404d8129038e02b42308ea301560c7c01681c70046539c0b88091300a2e547fc8495095a387486340ad8192026c0e380ad0296061a056c12901360324076831f005a071c01194e702a251dc09d813d028202b48fc9805137a0aac6e688fd05422c142c4811b08ce481458e874300dd05060568d273009032604d8129038e008ca66937b2646032419c83af23f219442be8bb28193026c09481c7299a4dec99183bd004605c48fc8dcd2eaa071ca66937b26460ef401180c902fe47e44de8ea70af903265a18c59189e309c6218c1f19a205043308f34815b60048bd40ab82963afc0dc409b825200b40e38023013603b405580ad166a2db42c781dd0b0e182c4b9409b8046007409481c72a225ddc0a581df0c1e5ae438e82a508c230a404d881f052a0f54064856683bf096cbbb81c72a22008c00e8129051e0a540ef833907420ebc8fc840a83bf00b4a26831f03be5d541088aca83bf00b418f8023069609cc0ef406980d232b20efcd2703be4a72139d13d12d6075a094c02d04e6560c0e3802d04e603b459a81510276539c1a497750436008c06e82b30a3e04a4753849f173e61842348c07295a282c6564129838e00b413980ed166a0acc0118129038e00b413980ed166a0acc2ca409181223142159c1c706a10ab607096ca84e700b40e38273051753344be404f8296013a139c28b04e60d24bba802d038e008c9bd94cd077a04a47539861081d04a61a483430db204a2145c343075a09ce152825b8046007414784611881082e02b827283e3217c578409788ba024c04b895e83c32cdc5c285ed1705077e1b58f32836f00b40119539003906ae7a6823e830f0124727417f97da) (ReplayFast.packedGroup 6 0x192412a41c5807617ba049ce21012506fe065884883131de4185417f8ef20dda069c0d3084d05ee3bb8a1682db00b4408413785121022099c64902fd044610b858b03ba15fc179821081d309a47ed40db805a25da064c67906d9025e1ba82d8812717dc54b406588ca4092030c545294900f603094652ae2025cc4890b3007a47e40e480c902a25834c0687a329c61ba4ad28fed004600a4032891910e2012c2c18a2502da04ca032c06128ca55c404b9891216600f48fc80c90126198c37495a501b62f44134964b06c6046c1b39802807b025c03098910cca0724064866702a2019409d94652ae242cc3d194e30dd25694074826923f200f4bb28ace807b09a4c488667004619dc05a803d28da5184bfe8075203a405471940e9a3f2036e5d983a102650326a329571012e0184ad28fed0392052cc4890b30f46538c1db802301920e84b078c05051d0326b0694e3004605ec7f791390919024e04b806131225d3c035c66706d101860358061076e072409f88d5004625da030d4652b4a1e8cab88fed0dd2018404983a100d60a0c0c48099196e179c1ba831f019232dc01180db01d21d8c3b28111193a2bd45ad9567197d044665b811115f2325c5af8c73026e06ec06087d702be327a088cff1037e070c55f40e9996e140c088855301d106263348fe70551044664e8b5b197e0ec439b815f069d03a665b878701d22f346478c9f18da13c419540e9996e1e1c28183b10e6e5a7c3b388ed10421c5c12c82e710f213c40e288fe81b7008c5b18cc715fa33040dd8ff080d7024cad283a1012e1e8c343806b012656941d086e900c232dcab8946502ce032622f8bd1197232446558c9b104a31ba049c023016a1a1c7f695a5012e1ba4ab895bf01922b1c3d1946503920edc89c8fa501260d7c3c19079027e4fb448b80d902ce0da2064c061184d024e13082651f9a2512030c6e9076e1e8c3438f032ae201842db860d1332024cad294650d06046a049d6e900c30edc7f6829f0296025c37495710392008c60280610bae1834776884080c30edc14f8fed0296018419194650f461a1c52a86e91e06024c09580db08be032206dc3d90a9a0d52049c023076e072414f8fed029630143d186870dd23c0c04b957100522b1c06d809306d248542a2842b1081024e0e483b701d211740dc883101261334289843081b7018419183b71fda51943d18687053e29540a586e91e0655c409680c90212117c27282b280c33fb4a32829f02961ba4ab881c9075615fc06d849102960edc3d186871e06072408880611fae005450041118922117c22c81b90a9a08f4088894681b70a7c1918491076e3fb4a3287a30d0e052c3748f030192117c248854d1451032634387a303920edc011818906d248541cc80db0f065e5483c80c903710eae5638491076e1e8c3438f03004600a4306831313321fac11e8399876e008c2a6854b02ce117c28889f301b50c8e37495712b7d0acea26854d07b255f414d863d0b2d0a7e37483b70f461a1cad2946503920a7c49086832f260d5c44094e714ad0a7e37483b70f461a1c781811a84b7013426094ea812f1a2c04b86852ae21ba43d195a528ca0edc0118e3517a2300460181330d7e0e8405a827b207904ce6748bd0812f1e8ca32957123f242ccad293c31fda07241db81330422084c6e6825b20ee007c010805f0276162496e8a070a22025c90a8368826756940118133016a0aca099c023050a54240c4406b86d253741d59465076e55c43748fed03921a441478ac7026601acb01832304ce02349f68bf082672b1cadf8369101e1764a468399053e1e549e189450266144c53f80968a6f5c2c0aa452b845a16942f945279a1234d43cc8cf6891b47e411c8bb2821b5b7c2838591024a12349ec810c85d308bc174451f903e02da28cc5a5070d145e16992488a2b11446bf44ed878a20ea273c4e70a8614dc5c044e7956634da233c0b52055035e5388f430ca629b431085412a12035a155d50b0556119c10c44e3887e14ea270c14b0196053408c43bb956e558a1d4c0cb0092247a078c02d0169032e01680f10eae3b1c06541a382125c1a078c02d0ee2068c078856f06f300b4263884481e311bc35c81ef06f208e41bc809b01e10de6345802329de032e72589cf1caa10d4736409b8d72026c1bc83a91bf2399c7218d7501961c044d694910d750ea61bc809b07760edc18f96bf19a90de61bc87232d550de604d96ab01970eec3dc86b903de1df41db8a4281371ae40f782350136138410d83b70e460ea436c83790195138610d826901961df473b8e5d01361c8c54e82ad28f6056a065c4910996032a26ecae10915127e016846a87170e2c25984ad25350e2e86484a521950b161c582c4893b1314c5a44878f7225ea23fcfb305be3e7212dc7730ed6158412d430b8ed60c2c31b446dae8e265a234c49d09c5095e013801704ae259a233c5fb047d0b8625b82e086f70dec30744638b5e00e4175822903d510761438650881f1694205c22d00b20ce2204cd2b116d0f7601689ce87ab141c20e43bd895a158a1dcc14d02963fba1d7c69f047d0e965c6898d174d0e66358957c872300b423643898f261c4a1c3c057043e0ce21bdd4bf00f9040e0818dae86f30ee41bc8e4686ef06bc270417982f22d0a1b2c3650ca102ae05585271a35))) (q (ReplayFast.packedGroup 6 0x55c4334802d02aa312ca859557049e557489a42a7804e0a9a1abc1cb145d080e101879080df01bc1b443558f4201820bcc87d02f10d4601186490c8e1e6c34580291d39084e228890281af026c0ee8a9506561e0a00fc10706120e0436f86c5058e162c00f805f042639fc4ee955701ad004600890cc869f026c418884080230044868432b94c60c8e01e834a8617026c2d9871f0e3239e2183c09b0b6a1a2c9fe97d91b4a187c405986085e71c2c20c42e7805a17aa15aca470e5102a605489f11685046604d804b0231074e2d585a5255101ae035846e819716bc040c2f50101026eb53809b1ce637e40658a8d056a399c6d58e831c7e074c16f869b1cba1c2c2ac84a7022a398215acd7503a61ae415a84cb1ce616bc1c342b59422074e0e9802d056a02d458d8daa856b35d401682b50d72392c01d81d30b46293433b80b50ca223ca0e9c2690d720ad46ba805703a637e215ace67056a392c4798dab086e3954172c62131490ad606596a685671a9c24e411f806e047a14fc05714fa1c2ca48826a84ef35cc4da42738d1e1a1c781426d86a22b5a135c22712b907f62f68c02819f03ec06741db837a3a7a039c05900e505c6832973882870c346e640cd8eb6033209bc13702864334345909b1e7600e46e7892f21a25414bb0819b0922431c38086992d6e21fc5134143828619348684143a1921c2c0a184912a71050e84d8f3b045a38b43fd88c50bea19dc4d690b10a5615dc0b290c30ffe23442d28143153242f432889d714a200b4363959b1ddd04de84d85bb02e23fa4025813702da42fc13590b482e3026413b826d1e1e42fa008d0c90022430425586b50bce426c2df80470ea221a440182b5217a04cc1b241438d6a42ec08d96ac802316ec86785bd21a2426c139801121961d2c25a90c90e16161c2c0844508723fa4862804b2b06022ca0d942d1dda13442418449218600c402896fb27c900462dd90cf0022372cac190c71fd2179421e90c4802316f486884b9218e43242dd90cf0286004486141438b7a167486884b9218e1a6424890c90e1605c43658a27074a046c1f0909b03aa16ec8678583013a431430b8143216217243fa88c31359050e580865f20e63bbc22c814306ae0b920b8d09b0b76433c47488031c723fa479d82c91c5905a6016846e825b0134a2740f784c20312038c5e509720fdc00b80191941003e31880712b5a4a3c21a843d00e241a49f1812d0b56185c00781151fe5003e846800f1b26425a007cdc11b860bd446c84af04c21fe44009085032e51bc44d84b91e263cbc9d78001001e03dc07c904509165f4426b84ff084613dc7b881c3072d040e081895080e34a3c21a807124f1020602189ef2d822ae44004071a7c601c4b6d92aa80e34a740ed84af025a0bd402193e3251e10f414f82b30592236440087ff28de1f2446880810aae05a406e8171000201c2040c4af0c2e1d3404081fd143605c2167c55f09f907f63a38749095e0bd446c880128de3c4c3fc882700861c3c38286b703fa255a040c2f5095e2364400946f00021f24021807101ba02020fecfcb1b3a36640b885cb0ba2230418382bc82d34a3c21e812d27c64a740ed829f059205a20b8cfd91f5212e426e416991b21ff446787ff11a212bc2d5837900965b6c30b80810e9a243c32285770d2e1a5417a88d90ffe234425786c90e121c3c42788010f9251bc3fc800900860004058808902d20b3c6ce8d9903fa05c20b4ced31d9e05a491742cf867201c4201840108963d0426d83b1073d020625782f511b22004a378f130f921fe402183df016a49ac14192851f2e39a49128059024201c4884808103760ed2164c26901e10ace09682b309b24a1214fd29d03b612bc09682f50086012c9f185ab03aa4a3c1ef88712b0615fc25c82c90cbe1044028801f059e0a7c07d8261083e1ecc46c88d10c863eea167cfd92416087c05880dd2cad0b269f19583097221c42c181db253a012c096928f09ae44f41598fd9005a0bd416487f910021714a3793af01e603e497280b1016a0b3c0448269069a51d491842c991b209a405a42b3895e0bd42d580fb0d32098423c88d91112190c47182b283b74f8c1bc90cc82d307f4884412da51e10e48e0812d251e10d493c412d9eca4a3c21e900f009605a426380cb020604b20b4d28f219a10f480796db05ce160c8e491bb095e076c8d19583097246cc07d81692cda4ebc3ec82f31112135c6a34169ab0612e4179913d05960b24b0881691bbd0bce025818705db00b4b7342d99a022bca0edc43d201e5b6c17391c90b3a0fe416c91b30972076c34d84dd22d9076e8dd91c9095e055418f805907f200dc30b83df05da1c2426e966d22da076c07c93eb275e1f64a3780090fea1ea447385d10b96106c36683ff0e8e277a176d1bb09ba12bcb36916d0d9603e4a6d42d9a3764724257803701f61a6416c90ab05da45e48dd84d9208e11e43e2888b2da64f8410d855d070244b2173c43d10e2403a16cc0fb006e13644d081228567125c7dd4105820a00b46ef90e51c3a142406d81a10ada11bc1b486671ed6117206dc13f11aa036a082c56b0a99040e08281031bbd0a7e17a85a70d32128c0ca88931112200c47189cb11b10986400804305ea1f7a12cc2f500862d9c46c42558d1628e211ece8314a9085e06583b88393) (q (ReplayFast.packedGroup 6 0x12262aa85510aa6153c2448d4f1a82117c6a8863b1aa9122604e8f0486cb21cc4378803111e440c22281371de6031408a8de084b335645cc863b014a355c0118b2082eb10f403f41099cea12441b28109284255b479e8eb68213124403f8e7504b2110c2ba8115021210f47578ed102ea122435495cc8aeb110c25384af1bae01c421e8dda894f3ad4038843d1db90966253844304b1129e24881151b96129c2578ef08a2b10f42218eae89635b0c76244a79b9637821b2ce75094e12c4248954d1e7a3ad203fc01f1e12007c03f8da0832f154c2a7870b13ca363a03fc01f06ca3af40cb807f1dae108e2aa85530a9e42b20cbc01f1cea12bc2538def022a3c4203fc01f06ca3af404e8ee91b42007c1b28ebd00fe007c73a85550aa2154c2a785150b3a16dc78b8e230e1608b427a88951132065c46384230aea17ca28ac01f0a2a3bf421d8f1109720fc22bcc4c12e15145600f90a307ea37ba1b2c01f00823c2473a84ab0aa6153c7ae9482824315542a9836510de14540908ed28a2b154c2a7870b1b1e13d48218ec486cb154c2a7888f1132440c27a870b1df10b7e2a9854f09ed05d6228984d19763b4209bce0f1c3601c4709412187fe01646ce40b39c6e54dc757401f82ea007a02ec6852465007e02e82df003e02cc73a8db71d5e010476e84ab0242154c2a7813682eb02cc02e8dad086e3932090c6151dc9017600f805d0ca21a2c734405d93c6374473a80b305be54e42dd801f00ba05d41b281211c1e10ec70d43659b1210ec6ca412185ea1244871880128de0d94770817702410d962a887f90ffe23440cb855500fe108c21d8579013e3c020bacdb71b4e358c87187f9032e54dc5a58da880bb39d405982df2a721244003976100ba369c6de8dbb06ca358a02ec5bb1cea154402e841d032a05d444995411c1d10762d08e1306d708b404041758aa20654449888d0fc2200c43b817521c654dc7018f0f1be90d9613090e285bf188400f836b1cea0d943278e691cbe008c346870b00523a7416f405d80ba363216fc5550a9e344c22f8d3484b34354759416da7e6363a09bc6cf2905007e0598e7504d215546d68dfb003e398c21d84411cae3934310809d0b760fd46bb8e531ba223643fc80091d0e6294734401f84d204dc7268dad086e395c00f880110ce397c2558750803f188409b8e4d0b5e0d0c41588d904360bac16f8dd11c8a3904c52801f23f104de2dd83f52ec204dc72f82591cb502ce73a80b302da0a247188dfb1c9235dc01c88b30ff200240cb95371cae14542f78e5284871e74121416d8ca202cc73a80230d1638c473480b51dc60a246fd8e4d1c92011c45987f90012065ca9b8e570a2a363c72940b39cea10740168287011202cc345816d1c9a35dc6fd8e690092374425b82f512c117be2aa855319791796a3d95cd03961e7420f8c288bbb211c61886431991176e18f80b68ba30704a9445cb9952332463a945b15f91726a9098948b5b0e7c56345998f421a4203ad20300e91036205840c8a5f06ec297448589063a72018c031090a287a2cbc7892cd1109e20d84268b2b44848a88ffb229e45145558f528b270b74760458f952a18da06dc3090d05026e04d80da820b026c08241038136040a086c09b0219050e04d814284e7026c139458781363012155c09b055511a604d8468815b026c05641c78136071a187c09b061d077e04d81de80f3026c03c456981362cd2094c09b025106ae04d81aa8acf026c84a456381362cc21e7c09b079d023e04d808e8ab7026c5534559813620c22abc09b0e8914ee04d89368627026c189452b81361bd228fc09b0f8d144604d8b448a17026c6d945098136248a281c09b18ed13fe04d8608873b026c1ce44f181362d9226ec09b1145136e04d8b90899b026c66744cb813629ca251c09b0e7d127604d8b92891b026c40344838136394223cc09b1d85119604d89c488b3026c781444b813638d2218c09b0df5109e04d8cfc8843026c58e441f8136142a20dc09b0d61106604d86a08817026c2104409813624aa201c09b124d100604d892087ef026c48e43e98136246a1f0c09b12250f7e04d88d287b3026c45f43b9813622821dbc09b27d90ec604d88808757026c43a439f8136207a1ccc09b10150e5e04d87ec8333026c0cc438181361e0a0dcc09b03710de604d82a112550cd6016955c8147028c62c4305a136430c8668f3b03a6102a161c09b128a099a051c0a317050b0600b8ecc856b533c1a082b50582429c0aa42c19f7261e415a82c5299e51441a087011a9a492c933926f229249942d784970d321b2c474880308c63e2a15ac30506821cb4a6782c3068200b401482b50bfa02da15ac305056a3ee4c3c983f299e0d0437982fd0e021d0475d836728e6086c9c382c11a9a49b4925914900660cd41f497fa860b533c1618fb9060a0d040168029072e0e042ec83990b36189c1bc439981361764610880a85830b04ad443978b6a0e061a081cc856b533c1618305068200b401483810bba0ad430e85b90b350e061a0838128fe22a43cd86508703533c1618fb9060a0d0401680290bb216cc2cd8a6d06f351ccad4437791ee308a1b6d26d2056110c92f43678136147a1b1c7730df10a9e00b82a6840b191c32486690cf20934aab9457035208142cd8ea50d561cf21afc23f0d16) (ReplayFast.packedGroup 6 0x1324261896d00c111860a4801f08c211f6264816c88d31b6437885e488c3117c0a480ff1b5a007c21b8443174a3ba2218c4431dd105b607f8dad086e110477041639d22129474941498292129c0a4801f0b721884217816d098610c4011802902c628ac234819f08a215bc1b441638aa6153c69280231b5a15542a9845f02c510c623e801e885f16e4346864a82db007c31085b90906192a0a4c01f085e10c422f846108fa007c2178453086215ac1ec98a309920524593816c8863154c2a78d25085e114400f98a31e0910be00f98a3085e3c14181442f86d2197406f856d0ad6102e205843082db36b407f80411dfa3a147848f1702ea1254a81816c860715542a98d0c8293007c3dc8149003e628c2aa8553060644f46864303803e628c2a885530a9e11542288ef71a463494287856d12e1052600f87b9214e15442a981492cf210bc24b8d228293007c3dc90a706060522253c0ff1b5a110c2208f108607007c2a885530992130c181442f8aaa15442a9913d1a8105260a48017220d052635387b929361bf40a4842f08a213a2217c369085e5a3426d449788a23bda230cdad088603fa1f9c5b50d1e0e641d8860c82c72e240528b1681ff36b42aa85530a9e03fc6928d0d08c22c2c0528b7c81ff0fcc07f8dd71b5a007c2aa854f02c63adc0bb8b791702117c21d84451d5e3af423ec5b92dad058e1f980ff1bae36b4219856d0ad63ad4238802d0aaa1544014847d014a2de45bf816316f511f601485550aa22c345848b0702c712640b1841f1d6511c62aa85510a8a2dfc6878461014a2c32219cdad0a9e2e04052802d161d058e00f84991d661a9428385151d7a16e46b0866f02c6615a07fc3f301fd1076234988d2bb903fe07f8dac880f12a421140ff803e16f42a885531b260fc49ea88130922006400d8407083a35a46f38de11bc603fc6ea86a71f060b2c181d679227a348a07fc5550aa203fc1818dd9013a10ec6ed441d82ee3c048518ef2880f007c6c985bd0aaa15442a9854f16f22e045be8b7f0b76101c04e8a0e87e739341b2c5e9003d065e6c785ef1b3905d634e80ff08f905b62d183ec826f168c9dc8ce68243168c067cf5d07d903160b6957a80ff187c1cc401f80fe36b4062804b003e12441f9401f818a012c1f98e5f018a033c25c81370242007c73a819702ea0d946f38def1bb210e404e8dda86cb39d41b2889d1006031400f90e3083a02747078e230872386a20ece7506ca227440190e3032e382a0bace75018a033c25c8137032e361406280cf0972007c04e8d951b1210e46d04137818a53bc00f8f171e0e3c3421c8ee5013a3b4c2118d9c819f048406294ef1cea154409b81751bda3be401b80cf05ea387a0bac1211cea05d46f18ef12206224c40190e31c2d05d60908e7506ca22544449103083a378209bcd8d1cea440c44488e31cea1a6409080c529de36746c88d69013e0bd46b74121805a0314a77804b1cea04dc0ba81211e0e387c24b91031126200c23184e11d2d048606294ef026e05d473a8699003e15542d0843302423c2470b8ec903aa01642e38a450c2e273c76e412188e2125c0904433818a007c73a809d022a3cf424891031116225c1b28edd1e0210e478443658aa6153c1b241759cea1a64062801f1b3a36446d084970e16440c44488e3022a39c46ca4137818a05d40048137018a53bc00f85531b1a3bf477c96c31d8a027408a8edb08723bca0bac0c529de39d42a9854f112a05d47788ef90e1613ea0bac0c5026f1304bc840c59cea031409b95ef026e0314a108e74826f00b4062801f02ea129c09b84b1087e273c2198ee8896303140ba84a7005a04dc00f8f11086a273c7704137818a05d42588e750aea04dc00f84f51e0115d600f8de7087e37ba0bac02d018a01fc00f8e751b623af475b84391d5e15d43fc89cf016a375c13481748aeb01fc6d88e75003e3af40628eb708723abc01689cf016a375c2ba826911d2381c40188d88aeb39d4004801f1d7a031475b84391d5e1d2c25885551bae15d4756845109aa34fa2bac5550aa60164202857712220bd470344b19b0203142588d9489eb10fc78444b1803e10fc6d044a780fe007c6e3843f1b7d02ce0458089016503160628e4c82eb236470341099bde10d46ed40c5821239d40628d910076129c6f1817524520b8477888610a0e0024a1c85ef08a23b22253cd91007639d491481a31de1122601d80451ad1096622883210cba0da42b6840a818b39d46bb84ab018905d600f8f09086a3b72084c07f021236c209bc4b7018b154c2a780c4821301fc6de807f1cea154c2a784ab1ac603167ae911080ff01fc22182591c9a05d4084807f1cea122412d80c5088a379a062ce7500fe04240ba8e4d04b212242538471096204dc06287f90012027476585550aa632f46ca44b1888a01fa253c4451dc1122623885530a9e148c08a8071097204dc6ed9505018a3b94400889b094e0d9638584f484b339340ba810900fe39d412c8edb2206224c40184451dc204546ed80c51c1d09667268175021201fc73a809d06ca122425885751e0a154c2a782588aeb02742dd85748963154ca828dcb1df212c46c645bbac861dac0d84575803e01fc04c85550aa615d43d78d450c860a3c62f45758aa6117c2308575164a18ec59145758aa602945ce863b1735))))) (q (q (q (ReplayFast.packedGroup 6 0x9720a4c6050c02619c092868b0bf6056ca72908b052a0a3c1af8137289a086209bd13d12d64f4a092c0232dce008caae86050c02619c042808905561a1c044808b0c021a2c0118029156e1814c3385fb07761a3c2b141218ac20852086c0c10ba1042614b8181146504160a580b68203491c8ac82dd219d001600283b481ff00143f840ef86920cf409f90790dfe178411c40cf808e40248a54047808e010c86040979386025c16b909a818b43048628435219d02ce08d8309144d02860168ae4810f24142098aa919f22c0cb1080a111560644af040839a6e2c3c5c08cf318ae1e3403fc84d032214a2022d6410fa900c6771807f0d1601142dc879b004600c438d83f70ca6120c1438289092200f41a080832dce0444042955d2a85020e13491f910123062018c023005200c432382548063011434586850b72008c61d86530c3e00c203fc023005201fc323834904a901fe022868b0d0a08fc51b861f084101160118351016900c63cd823f093a01f200fc5b507b2166a002ce5f016601fc70f801f018a1c8c00285d70b6a01fc0188083095a01142a9854f1ade37ac306808709ee086c0288f15113903169af803080ff00c404184ad00fd02ce0188083095a01142a9854f0241021e00280831c460c8421a8e0e800b0014729408382923932018c0c5003e00c404196891bad020e01880c5003e020c043808b011200b40a683650166381c6c08e8b1d5e38dc43d80390452206440180b504d251d40f2834d05a6429c73d4087866a0312041c031005a0314aae80c5003e0214045808712e20edc3dc8df301065b6c0598eb302ea39ea041c02d0aaa15442a9854f0a362e5c6a08b1f1a9e117c90a8d5119fe35946aa403180623744062801f09865e42018c0311bc212240414031819e011c01880c5003e020c77c802d139e0c1c76d84351df901fe2a9854f00fd020e2a9854f092a020a067c5530a9e384c24a8d6f0076020e27b85510aa6225444c888910ca03fc23a40318aa6153c0188d8d092a35bc03fcf5d0ea100c62d185530a9e00ec06780c5003e125425281031de500162a98005006204dc03f8d8d1df204041168e1280ff01fc0778105026e122401881970012218404185a307da05b41f58de2810700c404140ef826e122401881970012218400f849109760fb42d180839e0e37b46ce84071e1901fe00f86a50986526c1fc89d30db1017645c807e8063007c07786a5018a00c4345805d0512020c03fcda5148e16d4c30807f0b3501762da805d1d4e0e741cc9860806300c473740ef800a396a018c125006212440778eb508463602077c5a9087e1244002801f01de12241f68861001217bc6c684bb1b2903be00f84c909863bca018c137000a10d4018843f02e500c621a85a90c62001406285ef0012218421f80311de23b6c9ed808b066a3782018c1630bb207742f7800910c2007c2da80c50d4a054c2cd93db006204340d181088063007c35281dd018a3b846f3808b0c520124a4d94d92aba00c428980ef0835058e01d85ef001221841f688730f96031400f81b102a64f6c0e2810d02c507162f7800910c24f6c43987cb003e04247148a9d038a3a320d8c5ef0012218400280c5003e3bc477993db020637820b1cde71c562a740e2816282e703146c68d95021a3622082c0c5003e04340824153818a3c040868edc826f3934092c01f0b7a001406293b7092212fc0d88ef0800b031400f9689024a001475a4125800a031400f81370922124c24c81250bd2040c75b41378aa6153c09b888b112e13da0a4c0c52d12007a09bc5550aa2154c23b8475001a15dc202886f11320b7a092c0c5003e44046eb40058aaa15442a98125092a04dc23b8475000a054a09bc5550aa6222c44793e110ca0ff41ff857122290496062801f024a128424d8de302063c02092c12510c200240e341258aa2154c172847708ea001407fc57307d9031607f814902e604dc06281251bc6128467382e591164f840e3c5ef1b2104960628173026e36b407f80410aaa15442a98495024a11dc23a8153801a15cc3e183fe824b03fc0b98137018a12546d680410aaa154c445888f27c2219447883fc818b05cc09b801f02a60314219856d024a052407f8de11de212b40d8c4231b1905ce0a980c5086615b42b584510cba037c2054137803e054c06284330ada04940a48dad01fe01046ec8ec902e63b1425681371da504962838125038d05ce07f81491bb212b400f85b5086603146d6855102e611c468c4173886603140a9801f0aa615142838a5d083a345a062cdad01fe052406284411bcd03160b98153086603fc00f855505ca129c310842f06063c340628ecb08a2240c6b581b11a150c0e07f84411b590b960a982e5094d05ce07f817306060fae2598f00860705cc0a48de282e7052407f816d895a12946f3415382da03fc6d6843701fe36b421884330606110c2a285551a1610cc00f85b9029215b407f83eb08be05cc2ad817f02a5110e21980ff1b5a007c2a8855308d210dc2218ee90b7211f46a584831b361bc42ad447d9b5a11c421944699b5a03fc21b8303829203fc1818dda88c3120c5d24303895a3b720a4c149060611842a6816c88c3052423e801e82eb4f740ba43039b5a15542a8802d08c20c0c58c80a517150c0e00f8149092e11842348302892f) (ReplayFast.packedGroup 6 0x5769fa913d083e5f440eb83b317c9056e1ca8656801b5b04400800d089901764eb805c82a70a9c8b2414980260fca0a3c79b0d220aa431186d31d3905063cd85ff0bf20d9c15483630c56020209bc543052253ca048c3ad307e024401185eb08cd02463288090825f0a8c3ca41118bd21caa07fd5e101fd043605285d081ef1ec493d40efafd63ef449d40e98b420daa056c227053d027e385804305ea27bcad987ff0aee234404f40ab802608e2044c11123f1019e033803100262a1c1a480678062019c3cd86912d9e00c43cd80670d22199cbc486632c1a2a0c3a7802300525b9c1d4833f23f21c9c3699583166e2fdc5e8811d0189019e033879b004600a42fc85ff29de1a1c04480ab073e1c7439d852b015a0da422e81a1035e615c2c38ddf079d02b601894ef01561c8c0858023005217e42ff8687073e1cec4a5871d0112124403387010abe117c6ef83a9079e155c26a84d730ae148c7e680cf01d205cc05640e993123d443fb40ad96b22d345ae974516a502ae044868729de17fc2fc8f3900621e6c01180290fa202ac1b483d72dce01f4a9d849d04a2252cbe740ab804600a404485ff0bf21e6c3e885910d0e53bc03380e900f9022634394ef0bfe17e479c8031004600a405580ad00fa0e7c4a5873b01ee5f3c044955d01dd03de2a5921481df3e14ad540ad804602acb7386812af902ae34385ff0bf2019c3cd802300520da42b280ab015a02e437680e9031502ae033868706d2142ca7785650bfe17e43cd8023005201f418f839f0e3a1cec05c854708ba06840d785872e7202aa074c0ad09b618a422a94a70de61efc83b40ad88ba1ef47d740ab807a02aa04dc6f320ed025e3c985d080e30e2c86084a924e901ae01e8a4280cf008c035879b00e202b400986870752019a038d4ef0bd21c9cb73809680d700c4541802300d6117cbe5406b80622a0c04d879b004600a403580eb2d2617fca7780670e460e7c26a873b0a91019e3cd807d00e2019c3b9849c8137026c0118dde81371e6c0118029013602b42fc85ff0d0e5af404b83810e760fa4a3d40ad813600c43cd84570d21026e01196e6812f1dcc37880ac8103418c13240718bfe004c3cd807d0e5610240ae402b99020434587401f874e1a241d640138c021a2c2fd80230052025c00983f50602210434381470d1e007c0a48ed11e09007e345860100260fd404b884101d2026cb018a4f08aa008c01485fb0602051c04081370c0a056c4c2812b051e025451288b48027025c04081370c021a2c2fd8155063e08ccab8954310d61a1c3478013060221042918a4f23e20a3c0c994a708f2056a009c68f02aa026c343954328ee55c404b8081026e1804302868b0bf6008c01493d72a0a005400f852108ba5af409f801326f20502009c15527ae0054aa186870136008c01485fb0d16181430081370102025cab8868f2a0a007c22e96bd153e135ca3b8521067a006431b80170466086c31784df0026173c14a401380261244a25834d005661c4262811b057e3fdc07c8f6d2d8100ae9d9802b06fe165416e831c803f0cf49eb80190c6e005ca3b809d0172007c2c8862d01de1bfc147873d09ca0e8c0388178803f0e1400f8ac281730e0439d8502813702041b44097812e06d40aa8097036a008c6ef813702b618143008871067a1b647fc8cad023650240c4947a812f180404c8081026e18142fd8023005255c405a8ddf02c60cf41d49477012e1dfc65b8481153e0b2c3d5903116ae328c5ec8c9a812f008c300887102c655c42fd8ddf016a00a419e83a928ee025c3c782ca812f025c14189b68103020434380b90136008c3d08ddf0c0221c43028459061e0ea40a9409b810221742b6809a817304dc040885d0ada026c0ad40818d16117c04088410f5e0a3c01180290bf621740a3856d0d0e15f43d081370c0a086c07b815b1e0a02e40b694e681ef12442f58a8a81031a2c22f885d0abe04dc300821b27ae0fd4a8284c50972005400b84910a8a3f5c216821d01024a1c86784cf252d020609780f7099e454494c85ab010103de8a69289205e03dc93f41378d1604dc94f929b087e111493a94ef206904de09b81750a8a060409b868b253e05bc22f9035087a4f5c3a9928a830304dc300868b10e2212c22f943882eb1814345821b00465414425816f139e10640db41378c02181434585fb0436008c09b88710d0e212c34789cf036e0f64a5389650f16124420c41378c021a2c10d929f206a454c0b7843d088a38e41fa950525164a6c3fc90c9092201c42628889252a04dc950417398de32e46558b731961051e109832108a20054010814706d219742b6851e82db0f7c54e84bd1da20f8c628985318b5058e0aa81538c0221c4074807c8293164435641378d32163423d4125958a14e42a18b2a81d303a450881250c0a1804c33868b007a04dc147913911ea538209bc03d01d20494302860130ce1a2c0a4964b13d621f40ad8137121505260a9803d0c0a1804c3380e911ea052492a4153807a03a450881250c0a1804c33868b29c2242c3458125052a03a450886050c02619c09b815b02dd03a609286050c02619c34580e907ea5382074c0e9024a18143458023005200f448588f5040e094c51d40e9824a181430098670d16008c014826913d621f489c803d01d2242c1d18feb040e)) (q (ReplayFast.packedGroup 6 0x2e622980b882eb27ec40a8f5b006a400a075c79b08be03aa0b9cd371a8633e20b7c6690cca199c492979882db12440c684b482cf31240118adc82c71e34c4089ec828310fc7cc413f85ba3cea070c0e129d902ce05988cc82731ebc3168558810316d404040e9895e03a2093c0451612346ca7b8cec8223009c12b82cc81ab1b64b9e90d080c700fca9d402f824e018c40785d9120e04fc10d802f01aa3e248a3925524ba00e42d781eb1002219c44d9111249a16dcb5e8a110af20204927849124a61c0427c40d5901e0552017c5b50282203c2ec8907034e067c09e81ab0026086c09c813f035e020438f871906f2035418581550222387401741418282203c2ec8907034e067c09e81ab035e16d437585910026059c150808101aa058c0aa41678282203c2ec8907034e067c09e81ab035e16d437586a300260e643034141901e176448381a7033e04f40d5814102ce0f140d786e902723aec10195571681059e0a0880f0bb2241c0d3819f027a06ac0d786030dd61644009883482831764483801330c2203c0aa85d9101e050404085b729c1050640785d9120e069c0cf813d0356018c0d781bf2a12004c24f4127901e05040578127101e30b40d3819f027a06ac00981af0bb216d430386eb02aa0de406a859102c715a42994127901e30b40d3819f027a06ac09f8013043617640b185b50c0e05541bc830b0bd237cc017c02f024d058e0a0880f015d05064078c2d034e067c09e81ab027206bc2ec81dd05960b1c2c1814101025d7431c8a2e828304f409c82cb0b0630b4009880f0bb2050430383c50dd204f409c82cb0b0606bc0cf8c8d28125c2c40287b5211d050609e8139058e069c0cf81ab002606bcaab813d02720b2c2c181af033e323475d8606824f451c92a924d0d86494a084c47f1ead03562da83790da204243df406b8382030c3ae955a80b722140a085b727aa005c1fa94ef0bce058c04098670b12162c2e9806b17721b5c016816706ea035448089a700b6046c55f8b55169a2d840e0835880b701ac0b185b729de050404085890b16183c2e9986717721b5c01693d5002e059c06a828f0482269c4808375063e0fc424883f50236172c02d80a515f62bb4574863b024d0356a7785b707ea0fc49ea801902c602042c585d30baa01ac0a085890c1e619c5dc86d7005a059c00b826301aa44e4248805b023605b206ac0d5079a0eb20b6d73515b5059e03581630b6e53bc0a080810b161b5c016846f07ea0a54a2e983f24da0e942ee406b82c609cc0a085b707ea53bc035829510fa05b2035c5b702c6020434783b127aa00640bd80130b6e02042ea986700d5058e0a085b727aa006c00c83f529de1c8c38e872502c6059c5418013004a1a1c752836704be44e40b6817b0236309a0b3c3490b6e123c0b1872302824f5400b83f529de40845348bb904c644e40b3816d874a309a0b3d6b90759058e13487250e461c040a085b707e212449ea80330036005c1fa94ef052a0a3c0b183b1073e1a1c31390210b36086c1a281ad003e1a4c1a6811b02ce426c8a281f522b5059eb5b90d10b2649220b1c77515ee00942478bb8828f3d4c7cd892d1f0d05062db868b07ea2ab427696f0825311bc23596770f3a542437989a280b716dc04085d90bae405c81781290bd23fa4a82821b097e40d48198f2300b61ce453e4129843640f47fd8f230252032c7f44129802604a42488a11205a0ab40a041298026038410d81470b6e17a42bc8081206a40f481985d90bae04a480b902f0476136436f82fd088d051e00980e1205a051c2d985b5043640b45458e3b227221f431a823a828f086c04090350bae40bc2ec901713f616c41f68e3b10c200249e6855d03fe40cc17e8a9b281208ea0a0d03d095640d2094c5af0b6e15e40409035206617642eb8699202e40bc26c89c90ab903561c0835b07c10346068852d0a4903460e88d3081630bac28b40818c1a004c303406f809602d40588ee31e31018632f8234807f004c05b81550d1619a4011803d1896542caab824f2aba44d405b40258cd2008c014879b004a004c34585f90bfe019c040803f0fa20184454862b051e02da01fc0250bf2004c334839f007e059c19d82a90c5601ba01fc0250bf217fc01180290cd20e7c39d871d12661c8c04084910d16019c3cd870101a20dbc162887d205649bc8a480d5007e24b4120923728ae0eac77740d590fa40ac9379149243200fc4968129246d03460128023005219a438e89330d16019c89a406f804a17e42ff8023005219a41cf873b1f9a1e6c189806e8103009434580670bf2004c33480230052034438e839f12660354154862b010200f489a40d58682034601285ff0f3619a403086f3115222b435186dc80c300942ff85f9002619a40118029055214243e08d0704a20502012c79b0cd2538c0b180250cd2008c014879b29c6018439683d9117a06840684061804a19a43cd94e3004600a40e4848d19b60d240a340258f36538c0308a710f36529401e94e30afe19a4380826906d2580c06c95090bc6555c78784eb09ce0092030c79b29c6008c014858904aa0d2401e857f1d3a1bbc48a8669146e546c264867101aa018428895432aad0186030850d0f7a0da20b1c1630b12188c4a482a906921e6ca718163310a1cb20b1c02300521e6c12a81c90909) (q (ReplayFast.packedGroup 6 0x51408d8a74800f001c027801d031e04cc02081cb005a3694bec83f527aa407caa18015082224fa027c0070ca1012684d822d219901060038168806b00e41064033857a0a92018c02300520da400385990cc6199484887a129c6072c01e94a5022a0544be680ab0b91009e046809508b9001e0488007006a00f418f802d0d16009c020866708be1a3413791f900620d2c2258309006500c633386490c8e00b401483410062298c0129001025e034ca058dfc808300d4a3b868b012219243238007007a00b40148369039617240a894e71786298c0128137081a100c20b40278d1a001c04883750c92191c01a803d005a00a4020866708be0e9c013874306b6152481f9243157a455486582dd165901063428091050a00b445b80070c92191c01a803d00520da41d380270e8610ac2e481cb005a00a45e18c2902a219340274027952a0cac1c04021b07e139c04191f1010e24345b740078d1a0d2400386850895001e342801306920cf410d8035007a19dc18f802d03ee00cc20094090c6e1f9400c80f3004e008400394ad008208146ef804906b6077c0554049805a00a4937902b1f1649ac85f925f2e8e25d42d0844129622edc0a4817280830eb49378f8b217e032c8a4403383ee046c65b8ca315de2d5c5de80330f4e5ef201ac03d005a05340a585870d1a1a14048826903ee012419e8349047a112c33b868b13c6086c06b808f006a499c02080ee811f52249358041811e4c3c18a40358436278c33b80411f1a497c93e80352e0a4c3c9388541015501060208441028e265c93792a7011e04e418a414792ea12ac385814681af40b481c8f23206a25d481e4049805a00f40fb811701ae2fb459b8ad30092300a06bc31f007a1a2c34680910342278c0a6802d0296161c0ba81f70c8e1a140e48677005247e483d9805172a035c1d38773281633ec047854b0b82522424884c9191225fa0d0d4a509ce2af41374091807a02420cfd47308c901c61c5807124ed00362d5800d2ff503de1f284e301ed067637686b2832f57ac62295e8824f008c014871d1265037e3458023016a016c180819710820db40ce945d08be151416280df024d067601180b50d16016c1808841033a2ad41b6854911ee08920cbc023016a1a2c0cb805b060206742a680b50a965174420836d156a0dda0cec03d1e721a2c14b983f1f1649b48a4902b033a0bf40cf832723aa38e402b8ed503f5067e79c868b004a004c59d836c833b004c012834a832f09a479c887c83271c8c139414f829e1cb4600418d8a862b9a07fc15f01fd02be0dd80a5015d0626a7997172a65022610d80888303150cb8e83952bad05ee0c580b682f31c44600414faca227dc92a41499c221afcb318d34816302c4498409381262ad20a1c13b029d04de0d3814280f306a40ce80788257150c3d3412985fe02c40bd9012824f3bec216412187425a02057c63b0b2d024e1418a5281030a5ca9d40638d0e0522024c0a5026d00ce0de81c1157d006e024801b051e0134019814b029a064c180401b84d200cc031801b009a00740958049002e1a2c040845f1cfe11b2040c54d008a28a455e8069a2aa436493b401b80c600cc026801b06a2007200dc063009a012400d828f0102094404980690f3e2e3a049c081004a0124147824d00660a5400a8b8f035a0cec016957d131d02060198049052a0a3c00b801515ee02040cb839f04ce2404501802d029605341cb845b03190206024828f048200cc14a801501020e8419d8345005a08448fc82da8103013403185bf009200cc14a8375003600543088bc3005a04ac0a5814d024e06341a78a2880c704ac36c8033029a052c095804d0092005c00a806309060072031c6e9005a0a5414784f1171e2bdc16184211406063422d81b88067018c016818b00660f5c2374033809200cc5c78093005a018c11f82350bb2062c00a82190572533c04080af194632e45778cb51aca2d5a049c063046a01240198019002e1a241638b6b04020622031c04900660a3c00a80630fb6264ca9d88fb2afa024c0bc803f0c1d024e03187db002a264c0248033171e54ea031c0490066013403194e1064a50441984063802a0064024804d0066018c090829529c2024c0bc801f299d0486147876d0eea1ca45a894e101260c5c150812081271ba457f4063809200cc147804d002a018c47d807d17cd018e0248033052a013400c801500ba1edc5b5806301260c02031c0af17a10176031807c80670134019812903021a2cc0586ef033e0174b3b419f825200cc34585b30b9a264c5ff85e717fa2cdc318867b11b622c4b108c02825300cc01685b30316610411a87e32d06017400a81288067005c0198049009a09a40cf87db047e2f44026804903421fcc54882eb132e132423041a1809a26a4019801b0032005c97086211cfe408c224845303423d4c8a6915705d2454a0d0c9a905d60b4c0f487f9001206847cd8f870b7210bc9e3858e834306849388e8724f1068686c849103424aac21783d91d5506867438519251210bc0d98eaa833f1f6c7c4914724b237a43fc893500124b8473f98b7249d065e313862b073d064e09c8840831b0a3c0c683a6815f02bc0588d5d22b506365c7835d154606e20c5c013047d06262c889a6830316cc1bd417b85aa3ff20bcc79f07a250ac454835b0a75) (ReplayFast.packedGroup 6 0xd604183930052035cbfa802300fe020c1df814d01ba215440d80d7002649ac06a809904820a0413f859f01460904011807f01060efc0a680dd10a6207442d87d3002649ac04c821b0cee070407080c101c600d414c40e1813201fc04183bf029a0384061845f1902113c48640e1810601fc6428793077e05342e840dda1060f040e08b1281af035404c807f0106008c56f8c5b11c2307a06ac083077e60fc0418023005203541388adf038201fc1df814d18b63a7c429881d183e0304009821b0cee49ac8a485a520560d0c3fd88c50be21eec2e1829c81ab020c1df983f156a40ac06a843d24c50356014926c8107008cab88b03025a035cab88ced01aa117c6758ca319f2008c581853d16de07dc052808301b1035eab8802901aa1e840a58c7b08be33ac67c835519e22dcc5b740d5aae233cc06a807f1c22004c014960d01ae1b6410492a081af053467980231606070c7088cf71efa33bc6518cf901ba07dc67b80d70e6a561467840dd8a465c3c23940d5aae233e40118b0319ba0354679956716dd035ea7e959e81ab55c467c807f19ba04e4275814d03960cf4087924a81472b7c3218b1481071f3c08e972a80ff2754009807980525832032c0650dd201945c1802d162233d469d8173025653ca032cb8300ca34e465a80791a3a2e0c08e807f01065cdc62c407f9a6632d40168b1100f2347469c8b8307a622aca18853500fe04742c28ce11a760e6c0c28121014501fe5c1831f01aa34cc03f8cf500f262ac68e407f805a2c4403f80d51a660dd418f80791a3a34ec1a386131a71035606a80d7068e33d206bc07f01aa2e0c1ba831f037a0f0442d802d18522c442918ae681ab01e468e8d39196a1b0469d86d901ae2e0c08e802d01aa2c4410b80a32079035e5c1808300cb019467a407f970632d403f839b1a7501fe003802d162201fc04c8295014501fe03c8d1d196a047485f802d075240aa03cc16900fe01e4070407f80f234b45c18c290a4634ec06e8cf5005a035c03f40dd837a284c0c48395087a20ba03cc0790a8a30a4b80816119e901e603c80dd08dd05ce1ba9879150905860328b8282a316c475083bc828b2ff45f68bc51012561a0a0c029209903d602a80f50f5104de25c96d48223179c18f871104963002086c5bd225101960328d33021a27a2032c065021b0e3465a4065af5200b458880a52abe320c09b8bff0abe0efc5338065005a2c4405297a9037a04340c88110821b00b40868b10826f00b458897a91a720ccc09b8191021904de0168b11014a06f4088c1811a75036605295d28107038406c808281c334ec6968b831a7200b45888cb50f0e0e6c35f80a50a5d036601680d7814a2c42041c08302be624c6704083805a2c440dd97011a3a020c641959b07ae338469d831f196a0e0c298878719a60cec69c4083805a2c4406097011a3a4c540dd8cb5023a551c0be407f87ae058439a8543005a2c440dd8347196a34e41cd954880f300b4588404f863e1e4c1c783c310ae23bc35e89790ebe1c5427783890bce1ccc24887010db20efc2f6807f009e09a40f183ad14d5013e10d8793071e0f0c42b88ef0d7a25e43af871510aa237c41987350e020efc02782fb05ee0474158813716862dfc51680d703ad013e35e8793071e0f0c42b88ef12f21d7c1c4821b0e2a214c40e87610e661c04110822d11fe013c03c407f805a2c4458587a12e9e27d203cc1e1145a2d3c37e87dc80cb242c100831f03f252ec3bc86f70222088c0e58357010601e4c1f806511e901e64858201063e52ec18d848b03f21de437b8111029a05040708197055a16dc513906c80cb0c7c485831b0396020c0a28201297607e43bc802d04360534134807f00f20194b1e80bb02a20cbc06c8d1282a32c0c67a8b6f19d61964afe8cf880cb09a4485831f297600b40a682fd1ebe4754930806501b213cc23340d9865e2c4c69c83112c6901e606c82af00f225c203fc02d029a2bbc6518cad16ae5ea429f807e829b0cc418f818a8297004ca714149863e5f4c4854147805221020a2c65f0822177c9f8412d837607045b740b79352196c2f888c91196219c40183ed1bd2452a014c029000e04b405b40298d1a1a14345800703161f6c323802300520954600844b13f1030e06080c318f904b63458007047d043ea8683a68033051c0969543003205140a3805b068200b40148149021e32342c88583178605a20a4c02d0032072c237401982920064c4d805b0f3605140038de482931e6c0a3805b028a0d0431b86670061051e0168029028a051c0a581490f36001c02d869082971c8426285bd07b26214a8c859a829304540b4811b028a0d241a3805b301205241a0811503961e74a3b842723f105260168bff159a2f3c5978d6517bd051e02d8d932c4d05160a296e302a9051639684c50b7a14da0a1c01b02a9050611b890a8273328c66594d519ed04de5b78b8516d20df45c341339f2a05047c6412f80760fb2079c70d180103be01695fa81c3006c51a40df93f2300206bc24d1cb1011e02381ec81a7001c14a80de819745a416a91be812b00b4014406380461a2c03180290d460a3c3158a6104e50246391819301c1023e865843f2181023601683a8810f00b46ef4083a89a050a027c1bb0782216c3e980e480831e9c1e0401d8eb61d8433f401584d2)))) (q (q (ReplayFast.packedGroup 6 0x26c04382ed006647e402380b922961dbc3629144808f455c8fc808501120bf418491452216454a019c0f1000e008c8ac808d2136026c899804f04d20bb401980690116453c03894ef008d01c609b8435229501a6078802305da09a4027809b2266023484d8033000e456405c914b008e012402ec435229d0126b6f83ef0c4a16b2023d14b07b61ad47a980472242001c8ac85a70c32076413491510d32012440b87ef03e623ac8a7815309a631fa024d14b1ea6219c09740338bce001c8ac86190a460c7c0f7953b01fa55f41188297228a0bf440682bd10a220b44148891279623ac1238245229e551403d83fb032a141c8a84023809e023407882690136021c176805d004602e403880331e7650d4034804880e324e415b8069826e01a2019c08504d223643fc8827006604dc034981104c2476c10f8f9080d316dc025953b01fa55f444189e701921dd40ce8f46806747e404482fd061200ca011c2ed010e03c4134808d009e01740114047a86a3ddc25b82b680473fe40118f8d12a65672011cff900d2001c7b6822d0046011c400946f019e023c5ca8f77024603f407c923880d33cec04790c080bb0244b6d980523f22e5489b82a500ba12b4145405d811e04fcace404f811a03c4134809b010e0bb4003805d009e03bc05c808500d201c40489101097e47e40e9808904ee44dc17e830d060a02f4152804307960b740f687f9104e3e7c15d4071800e0204116821f016601c486740b380b6003a040d8311f3101c69569227305a4a448f18081221101a6003915922aa10e48a7404f800e01a40279159087e452a027c00700e22e547bb85e7012203f4011804e80e301c40038133011f08b4ace8023012247e489b89b28047008c55d80fd023501a6038927722aa3e5455e829b0dc60244abe80b32b39017604680f104d201740388b7700d101765bb808d009605b405c807b01e209a404d8087000e432c8aa9223254a16ac2c9971524861fe42e28361069a3e0ca2884d12b05013e099804f255a49ec867894122b1013e02e804f011d017693e843f254d013e02792770ede490a027cb77087e05645ca92392afa0bf402e402d805a013a05cc02d02d5025604a80b8818300b407540a9805a02a205fc02d04f502f60168118817700b413640b7812a0ca205ac02d018d02be0168124815702542fe40a3812a1cea04dc02d30ed024e04a8a628107025451d407f805a2bba037c02d162901b60168ad280c7199cc48405d8d3601b415e404f97fe2f7c5668b2f015e2f32009c0290f0200940148a8300b6004c03e856700ba523437987e6808b00a42cc4035803e0192015c79b0052092ca3f94e30135008e15b895305ea50d2010c02d0042008c22f803d160633ac01e812d16de0294ae987cf28621f3444f803d19462dbc67c81f70a860be40c28cf1023a0d5467640238046007c01e80350661008e01e802119e62dbc0118655115e00d4293802a806b1bcc1a080348047008c1b4402b99ee073c63082092f46579c678402380422dbc0168cf31606199c05281a5017606440608c7b0046149c9ae983f2aae13aa011c067068240a2010c063063e007c0168341008a117c0108ad315822c1c5898aef03b6216c4288b150a860be40278b0d06aa2c22010c04503961e84a7c8045077e018c0fb831f03820f0442d802d08be0d043e980230f26008403f86bf0106215446f885711de072c3d0801f0052521406685e710ba0574a71802b00de02945bd408383821e84a5283550a46058c0c68b7e80ff06345ab404580c60d0418f8045005a2c3c5c08d351966076c1c6885b031a34da031c01f077e01fc38083310f2601140168063010501fe03f8045012600d615a80670f3600d2049c13d012501fe022802d0de604f4041807f0127535c69a4083827a535c587407f8f26007c1df86f306620114031c06308be2e0405285d10322055408b979d1965018e09e94d706d101161df855f003e051401687990042056c022832d16ad01160168799078e008201ac72f00c622b2010c021162900ae0e0803501b200ac686403596fa0f9c5ab402b87ce32aa011cb8501b2344a010c01f180600841968cb8804307041e4885b0fa6008469b84e71219008622f8d1501b22e1a001c003017a02fcb7b401f80fe020c1df814d0052008c00f814b0f4207dc01080dd171e216c04c84e72b0e2c3ca118b80803f00d40228083077e0dd40148093051e00ac22f87af003e02ac1d3401f805200d40228093051e0dd4015845f0f5e008c03f8083077e053406e885b003e028a055c5232a5e0342051c02910820dd401198712fb6045408d8aef15ce2d5a015c07f01060efc0a680230a4e139cac3802b161e02945c0409381060efc1d640458046011405a406f8186039a022c099004601fc04183bf029a00d41ba80dd10b61f4c009804502d601bc0e080e701860ebc333856480df5a2404c807f01060efc0a6801300462c4c560879313f227a4015845f0061011601196e704d2004c10d86770156062c02283a9019e02dc2e0974c808b008cb738ddf09224ed4014801300fe020c1df814d0156062c19e978d043216642c59519008a260c839811a806b01fc04183bf029a086c0148023006a09a414a8f19051a028c925806f1832417c19e83a91bbe18b404997bf02e1028e04183bf03ed) (q (ReplayFast.packedGroup 6 0x15422f802d16ee45ec0108afe805b1f6c012c0110cce0094005879b009d0096005805b0022117c333802d004e00a4093839f0bf217fc0128e3d01460a3c2a48b75165100463d78011004e00a4147817a802300f401487af004e0a3c00883ad01a5004601e801f00521ebc013828f005a105433b80110f360ad402790b323f202ec5da80bf17622eac411806a802300f400f80290f5e009c147831f005a19dc008866902de47e405d8ba9017e2ec460080b5012d00460138045075a60fc0088b1b205500b60168027005244e2016c26905ce09a400f85db04d22ad40139029004a002a013c03500ce00a4013802d24b600bc13c808b24a210d492681550872131c92b402f828605ea016c03d0299009e0aa82c10669006e3838f1e8033496c814843d24a1003e00792a8802f3f44b988f2a8027006400b87a10396004a00cc017007a1e840e594a502ae5f4c08a813b029200ba00bc1cb1896009c1dc80170036073200bc1cb1896009c1dc801703324ed40198c2900321e7400a802d0b16160c3768049108100b60e58c4b004e0ee40198c290a9653943ce805f02ae127c54484250156006c082402783965394019879d00be5f4c0258c2900321c040ab813b002a51cc24f855f0922132404196770e5a3aec3e086ed02fe009c2b28373085202ac24e8175009a010c4c9802c8087011c02184fd00ca227431d87cb1f6201d2026ccb902522e1c052806e8067072c0ab813b002a5f4ca39849f29ca014c02d83f5022a096c2f4804d030e02dca528583242a1da43b696110a3a2d1c013856500660a4c168827130ea30ca029c0152fa60f5c48594e107ba253a017c07d005e007c029821080bf067c2eb85df0e5d0176385826a80ab00a403140538052538a027c0290d21012e08384868093025426e404395b2042201ac0670015004633b80a10022059a00ac015008600a40cd8043000e00d412180292cee1bbcc058061046a16cc04986210dda29b4379879d1d761f045dd89a300be117424f4047a4aa02c40654043806a001c396823f0fb6037a01ac029173e00a400a85b9174a1e7426696d703961e7401480070ade127c264817f295500ce1718cb712de0bc49d5870f273d008e339978c802b00a40b44011815e2e82005c677004200d41914005810e026c0788269011a001400580b929de21c403d82390b0641cca77823903de5a2443880110b3a086c04c831f0236010c2a08371066e31bc651870300fd002e0788269000e011c024800b22b24aa47cc840f250d002e002833d008e03c4002801f00460054005823904360234134809b05da08642bf85890b161b7436b80ed092206b41078e5921b210d4a0d914e8047001400f80470472023404382ed0046002c0194015800a03c4023821b011a046c00a4049800a011c11c809b067a1502023c00501e2001c048810b0466023410d8269009202440234049a136452c8ad8f5322420b8402b8640808f3fe486c804e802b09a47fc81b70cb62b8c00a40438086455c7a9914522b65c448a9404383ce012402188010f92012c02396d32509012e02189a5248214149404047808620043e4804b01d25b4c944923b2db605b42c9400b852e026ca8480f1000a08e4023808d043609a4029800b2136451421a914f04fa50b472c85810b2206b436b86ae8017026c0788269011a001410d805305da436421a849107223fe4b46800b243e1b6404584a2801726a406781e90ff2171486c8491087e001c30c8247001601ec02a90cb060a03142658f750db1015686c84ad06723e4a029c9a9019e452c90d8f8d03d218643fc85c5048e002c19c4047811a03c4002821b04d2026c043802320e6044c89b8591295a50b44ed90d900b900ce09a86d48047086c0788269010e001c93d915921b2082c89b8238801b00f4b5c4005811a03c41348087004600cc006800500a6001c0e980cf03d22004433804700aa44dc59b830517a204743a8820e80a7008c0788033001a0234002809b00a609a402ac00703a6013c02a8f3b216214648664055a1b212b47c9838723b9013e7c6838723ad011e0db8ff90cb61d447c690c101d249f2002c033001a008c0278523011a03c404d80990172012cc4d807b008e014cb398269000a3cec86890b12192433401c82f2800b001c0e981d504d20dd418f80432e2a01243fc806d166e267c5e481bb008203d40028bed02be0e845f4405386e24002024cf9b1f2e027c7c94047801a013c025989b0066008c04680f104d22f444a98abb081e2f4a006c05b004603c41348033000e02447b6808d019e07a44008867009e011c7fc87511f1a024413480071eda033c0f4880110ce3fe43a88183001a49ea023c091000e433c860843521b24314a56808b009100ce011808d05da426c019809122b6016c8a58047224203f43b79144808f452c7a980570122456c32082e0806703c47a9808d213600dc04d91330046013c04c91570066012cc4d915322b602b4b88970522424514a1d914c80673d4c8a58033095a454a019d14b000e45648ab859f0c3237dc291826906ea24248a988690f9621842e2875514fa01dc005805300aa06ec07f82488047013c046809b010e0bb4003802322b23d4c84d803322b60244b6d89a923f2454c8a586c527b612b44308889086a453c2bd827718d100ce04680232136) (ReplayFast.packedGroup 4 0x68ac805b305a4aa48678f99006e229c400946f0f92003c956929f14fa00042548d932549003e8ac8f99219e016c95480e9253d002694f927b22b216c400490cf27b621a4401800f02a20b24b27400fa2b216c401d81e9128260b411492ad0122496a004c009255a003c1ee810301ed003e00492ad24f645644208301001e1d44432889909922a5c38082cf0a990026005927b22b24444255886110d2219443180091112200c44c88c508c6496c046903b10820c0400b92970d3200449548259250e0c6402c84d904660ffc23a84ff04e9005e1ea84bd051e02a2008c00b0e1601741a991e3250e258c22884d714f20e42007c4ab092a4ab4c5192968017005c0078029002200c4060800a802300a401380111081005e01380290022016c420401380260552007c011001e009c0148018801f004400b800f045e008400785e70282007c00b800f045e30043888011001e179c00b822f110e006a007c0110052009402d800e804b009c0a340218bce01f4013801f0052140401581788037009c00f802912b61cb40794017802200a401381f100b601e40138011005207c402d80170456009c014801b1ecd005e0138011005207c402d9725003e04440138029002d00460088025003e00fc0168021291900b60128011110a01f2008c011003e))) (q (ReplayFast.packedGroup 3 0x2e1c03780a5000a537200bc0092b1234da008c00907ae34da004c55f0011001600290388017002c032400f801624f2004c00b02d100067cc800f305a000400485e90022023411f814e8023000400485e9255a003c8ac81d3007260b4954903b002e4a9421d9291013a4a7c943870b0021005e0008115001100460b280a700e5003e02d8008800300040048f98800305548678f99006e456402d92a903a660b400082f505de0404956926d0d4e04342de86dd10261c04248929705b2525c07d9287001e047c028805723c60c2406d94d300461082007d159219e000417a92ad05de49b408082b3254a05540bb80052075) (q (ReplayFast.packedGroup 2 0x342f68cd70dce32e409880a501ca000c2e84007800e00040028cf900de002c18f8a0510b2235c5c38f41114a007468a8c872a12003c120824d2a5a3392008c00519f201bc18f80091a6e2e1c0dd8c290a4607dc020400d80160d0419e81fd1a7900160058017180600441a38d3d0bda00340048d370f4a) (ReplayFast.packedGroup 1 0x150016000431d80030012004c69b40038016001467c8797170e29ec0378a77063e281442b885b10721f4c0088d3d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36690 : (runProg 6 (evenMask 217) (s36690,get4 s36690 0) p36690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h76 h78 h82 h88 h90 h100 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z6906 u82 82),(R u1 Z3 1)⟩,⟨Z948,(R Z4404 u90 90),Z7360,Z948⟩,⟨(R Z1788 u36 36),(R (R Z5275 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,(R Z6190 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z211 1),Z3682,Z7015,(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),Z4630,(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z1100 u24 24)⟩,⟨Z2112,(R (R Z5469 u36 36) u100 100),Z2112,Z2112⟩,⟨(R (R Z2885 u24 24) u40 40),Z6434,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z429,Z3876,Z7143,Z429⟩,⟨Z1361,(R Z4848 u126 126),Z7643,Z1361⟩,⟨Z2300,Z5739,Z2300,Z2300⟩,⟨Z3071,(R Z6675 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z694,(R Z4175 u78 78),(R Z7240 u82 82),Z694⟩,⟨Z1506,(R (R (R Z5153 u36 36) u78 78) u100 100),(R Z7787 u108 108),Z1506⟩,⟨(R u113 Z2526 113),(R Z5991 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6790 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z6935,(R u65 Z25 65)⟩,⟨Z974,Z4464,(R (R (R Z7406 u24 24) u88 88) u108 108),Z974⟩,⟨Z1886,(R Z5327 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2732 113),(R Z6226 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z258,Z3735,(R Z7042 u82 82),Z258⟩,⟨Z1168,(R Z4692 u126 126),(R (R (R Z7560 u24 24) u88 88) u108 108),Z1168⟩,⟨Z2145,(R (R Z5531 u90 90) u126 126),Z2145,Z2145⟩,⟨(R u113 Z2940 113),(R Z6514 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3982,(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z482 u12 12)⟩,⟨Z1395,Z4890,Z7685,Z1395⟩,⟨Z2347,(R (R (R Z5773 u36 36) u100 100) u126 126),Z2347,Z2347⟩,⟨Z3110,(R Z6715 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4216 u36 36) u100 100),(R Z7261 u82 82),(R u79 Z744 79)⟩,⟨Z1528,(R (R Z5186 u78 78) u126 126),(R Z7844 u108 108),Z1528⟩,⟨(R u49 Z2543 49),(R Z6023 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z6808 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,Z6960,(R u1 Z42 1)⟩,⟨Z1023,(R Z4512 u126 126),(R (R (R Z7496 u24 24) u88 88) u108 108),Z1023⟩,⟨(R u38 Z1942 38),(R Z5362 u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2771,(R (R Z6351 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R (R Z7085 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1273,(R (R (R Z4758 u36 36) u78 78) u100 100),Z7584,Z1273⟩,⟨Z2171,(R (R Z5576 u90 90) u126 126),Z2171,Z2171⟩,⟨Z2981,Z6566,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),Z4026,(R Z7198 u82 82),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R (R Z5074 u78 78) u90 90),Z7722,(R u76 Z1430 76)⟩,⟨Z2367,Z5823,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z6737 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4294,(R Z7287 u82 82),(R u15 Z766 15)⟩,⟨(R Z1627 u24 24),Z5206,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z6089,Z2594,Z2594⟩,⟨Z3342,(R Z6840 u68 68),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z6993,(R u65 Z127 65)⟩,⟨Z1071,(R (R Z4566 u36 36) u100 100),(R (R Z7513 u24 24) u88 88),Z1071⟩,⟨(R u104 Z2065 104),(R Z5396 u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),(R (R Z6386 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3841,Z7104,Z364⟩,⟨Z1298,Z4791,(R Z7618 u108 108),Z1298⟩,⟨Z2235,(R (R Z5669 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3018,Z6615,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R Z4130 u78 78),(R Z7217 u82 82),(R u15 Z622 15)⟩,⟨Z1483,(R (R Z5112 u78 78) u90 90),Z7747,Z1483⟩,⟨(R Z2475 u40 40),(R Z5954 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4356,(R (R Z7317 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5237 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R Z6881 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z6911 u82 82),(R u1 Z7 1)⟩,⟨Z953,(R (R Z4418 u90 90) u126 126),Z7376,Z953⟩,⟨Z1809,Z5294,Z1809,Z1809⟩,⟨Z2695,(R Z6198 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z7026,(R u65 Z226 65)⟩,⟨Z1122,Z4644,(R (R Z7538 u24 24) u88 88),Z1122⟩,⟨Z2131,Z5504,Z2131,Z2131⟩,⟨Z2896,Z6450,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7150,(R u65 Z441 65)⟩,⟨Z1369,(R (R Z4861 u36 36) u100 100),Z7650,Z1369⟩,⟨Z2327,(R Z5749 u126 126),Z2327,Z2327⟩,⟨Z3083,(R Z6683 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z726 15),(R Z4182 u78 78),(R Z7246 u82 82),(R u15 Z726 15)⟩,⟨Z1510,(R Z5166 u78 78),Z7795,Z1510⟩,⟨(R u113 Z2530 113),(R Z5999 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R (R Z6947 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4476 u36 36) u100 100),(R (R Z7410 u24 24) u88 88),Z984⟩,⟨Z1913,(R Z5332 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z6263,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3758,(R (R Z7048 u82 82) u108 108),(R u38 Z267 38)⟩,⟨(R Z1177 u88 88),Z4704,(R (R Z7564 u24 24) u88 88),(R Z1177 u88 88)⟩,⟨Z2149,(R (R Z5541 u90 90) u126 126),Z2149,Z2149⟩,⟨(R u113 Z2952 113),Z6530,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z3996 u90 90),(R Z7180 u82 82),(R u76 Z489 76)⟩,⟨Z1401,(R Z4897 u126 126),Z7691,Z1401⟩,⟨Z2352,(R (R (R Z5778 u36 36) u100 100) u126 126),Z2352,Z2352⟩,⟨Z3119,(R Z6723 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z748 79),Z4240,(R Z7266 u82 82),(R u79 Z748 79)⟩,⟨(R (R Z1550 u78 78) u126 126),Z5193,(R Z7848 u108 108),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u49 Z2547 49),Z6043,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6815 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z6972,(R u65 Z66 65)⟩,⟨Z1048,Z4522,(R (R Z7500 u24 24) u88 88),Z1048⟩,⟨Z1977,Z5370,Z1977,Z1977⟩,⟨Z2792,(R (R Z6359 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R (R Z4767 u78 78) u126 126),(R Z7592 u108 108),(R Z1283 u90 90)⟩,⟨Z2181,(R (R Z5585 u90 90) u126 126),Z2181,Z2181⟩,⟨Z2988,(R Z6583 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z557 79),Z4034,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R Z5084 u78 78),Z7728,(R u76 Z1440 76)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5837 u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3188,(R Z6745 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4304,(R Z7291 u82 82),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1631 u24 24),(R (R Z5212 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6096,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z6847 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3641,Z6998,(R Z139 u68 68)⟩,⟨Z1076,(R (R Z4574 u36 36) u100 100),(R (R Z7518 u24 24) u88 88),Z1076⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5413,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6391 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3849,Z7116,(R (R Z378 u24 24) u40 40)⟩,⟨Z1302,(R Z4799 u90 90),(R Z7623 u108 108),Z1302⟩,⟨(R Z2240 u108 108),(R Z5704 u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3035 63),Z6623,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4140 u78 78),(R (R Z7222 u82 82) u108 108),(R u79 Z656 79)⟩,⟨Z1493,(R (R (R Z5128 u36 36) u78 78) u100 100),Z7758,Z1493⟩,⟨(R Z2479 u40 40),(R Z5959 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z887,(R Z4372 u90 90),Z7330,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5248 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6156,Z2652,Z2652⟩,⟨Z3455,(R (R Z6887 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R Z6915 u82 82),(R u1 Z15 1)⟩,⟨Z964,(R (R Z4430 u36 36) u100 100),Z7394,Z964⟩,⟨(R Z1815 u100 100),Z5299,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2699 u100 100),(R Z6210 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,(R Z7030 u108 108),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),Z4656,(R (R Z7544 u24 24) u88 88),(R Z1126 u88 88)⟩,⟨Z2136,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2136,Z2136⟩,⟨(R Z2907 u88 88),(R Z6475 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7162,(R u65 Z450 65)⟩,⟨Z1381,(R (R Z4865 u36 36) u100 100),Z7661,Z1381⟩,⟨Z2331,(R (R Z5764 u36 36) u100 100),Z2331,Z2331⟩,⟨Z3091,Z6695,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z732 15),Z4190,(R Z7251 u82 82),(R u15 Z732 15)⟩,⟨Z1514,(R (R Z5171 u78 78) u126 126),(R Z7810 u108 108),Z1514⟩,⟨(R u113 Z2534 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R (R Z6951 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z992 u24 24),Z4492,Z7476,(R Z992 u24 24)⟩,⟨(R Z1922 u102 102),(R Z5337 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,(R (R Z6295 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3762,(R (R Z7054 u24 24) u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1235,Z4716,Z7568,Z1235⟩,⟨Z2153,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4004,(R Z7187 u82 82),(R u15 Z524 15)⟩,⟨Z1409,(R Z5060 u78 78),Z7697,Z1409⟩,⟨(R u38 Z2359 38),(R (R (R Z5782 u36 36) u100 100) u126 126),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3123 u108 108),(R Z6729 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4252 u126 126),(R Z7271 u82 82),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5197,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6063,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3322,(R Z6827 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6979,Z88⟩,⟨Z1053,Z4542,(R (R Z7504 u24 24) u88 88),Z1053⟩,⟨(R u104 Z2004 104),(R (R Z5375 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z6366 u24 24) u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R (R Z7094 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1289,Z4773,Z7601,Z1289⟩,⟨(R Z2185 u108 108),(R (R Z5611 u36 36) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z6590,Z2994,Z2994⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4042,(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1469,(R Z5100 u78 78),Z7733,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3199,(R (R Z6749 u68 68) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z794 79),(R Z4314 u90 90),(R (R Z7307 u24 24) u88 88),(R u79 Z794 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z6858 u68 68) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3649,Z7005,(R (R Z163 u12 12) u36 36)⟩,⟨Z1084,(R (R Z4581 u36 36) u100 100),(R (R Z7522 u24 24) u88 88),Z1084⟩,⟨Z2083,(R Z5425 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R (R Z6396 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3861,Z7128,(R (R Z400 u68 68) u88 88)⟩,⟨Z1306,(R Z4818 u90 90),Z7629,Z1306⟩,⟨Z2248,(R (R Z5712 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3050 127),(R Z6655 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4150 u36 36) u78 78) u100 100),(R Z7226 u82 82),(R u79 Z660 79)⟩,⟨Z1497,(R Z5141 u78 78),(R Z7762 u108 108),Z1497⟩,⟨(R u49 Z2509 49),(R (R Z5964 u68 68) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R Z6776 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z922,(R (R (R Z4381 u36 36) u90 90) u100 100),Z7341,Z922⟩,⟨(R (R Z1759 u100 100) u102 102),Z5264,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2670 u36 36),Z6166,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,(R Z6896 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z6920,(R u65 Z21 65)⟩,⟨Z969,Z4450,(R (R Z7400 u24 24) u88 88),Z969⟩,⟨(R u38 Z1874 38),(R Z5309 u126 126),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2707 49),(R Z6218 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3729,Z7036,Z247⟩,⟨(R Z1150 u24 24),Z4676,(R (R Z7556 u24 24) u88 88),(R Z1150 u24 24)⟩,⟨Z2140,(R Z5521 u90 90),Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z6490,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z465,Z3931,Z7170,Z465⟩,⟨Z1390,Z4878,(R Z7678 u108 108),Z1390⟩,⟨Z2342,(R (R Z5769 u36 36) u100 100),Z2342,Z2342⟩,⟨Z3099,Z6706,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z739 15),Z4206,(R Z7255 u82 82),(R u15 Z739 15)⟩,⟨Z1518,(R Z5179 u78 78),(R Z7833 u108 108),Z1518⟩,⟨(R u113 Z2538 113),(R Z6017 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R Z6956 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4502,(R (R Z7491 u24 24) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1932 38),Z5348,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2762,(R Z6330 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3767,Z7080,(R (R Z299 u78 78) u102 102)⟩,⟨Z1248,(R Z4730 u126 126),(R Z7573 u108 108),Z1248⟩,⟨Z2167,(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126),Z2167,Z2167⟩,⟨Z2968,Z6556,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4018,(R Z7191 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),(R Z5066 u78 78),Z7708,(R u76 Z1426 76)⟩,⟨(R u38 Z2363 38),(R (R Z5786 u36 36) u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3140 63),(R Z6733 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4266,(R (R Z7283 u82 82) u108 108),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5202,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z6072,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z6835 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z6986,(R u1 Z92 1)⟩,⟨Z1064,(R (R Z4560 u36 36) u100 100),(R (R Z7509 u24 24) u88 88),Z1064⟩,⟨(R u104 Z2010 104),(R (R Z5379 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),(R (R Z6372 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,Z7099,(R u79 Z346 79)⟩,⟨Z1294,Z4782,(R Z7607 u108 108),Z1294⟩,⟨Z2191,Z5636,Z2191,Z2191⟩,⟨(R (R Z3014 u90 90) u126 126),Z6598,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4122 u78 78),(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1479,(R (R Z5107 u78 78) u90 90),Z7742,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5859 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3203,(R (R Z6753 u68 68) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4332 u36 36) u100 100),(R (R Z7311 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,(R Z5230 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z6871 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3668,Z7010,(R (R Z167 u12 12) u36 36)⟩,⟨Z1094,(R (R (R Z4586 u36 36) u100 100) u126 126),(R (R Z7528 u24 24) u88 88),Z1094⟩,⟨Z2107,Z5450,Z2107,Z2107⟩,⟨Z2860,Z6410,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7136,(R u1 Z414 1)⟩,⟨Z1311,(R Z4822 u90 90),(R Z7638 u108 108),Z1311⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z5716 u36 36) u100 100) u126 126),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3061 127),Z6663,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R Z4168 u78 78),(R Z7235 u82 82),Z690⟩,⟨Z1502,(R (R (R Z5149 u36 36) u78 78) u100 100),Z7766,Z1502⟩,⟨(R u49 Z2518 49),(R Z5978 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z6780 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z936,(R Z4392 u90 90),Z7350,Z936⟩,⟨Z1765,(R (R Z5271 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2678,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2678,Z2678⟩,⟨Z3488,(R Z6902 u82 82),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z6907 u82 82),(R u1 Z4 1)⟩,⟨Z949,(R Z4406 u90 90),Z7368,Z949⟩,⟨(R Z1789 u36 36),(R (R (R Z5276 u36 36) u100 100) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,(R Z6191 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7023,(R u1 Z213 1)⟩,⟨Z1110,Z4634,(R (R Z7535 u24 24) u88 88),Z1110⟩,⟨Z2116,(R (R Z5470 u36 36) u100 100),Z2116,Z2116⟩,⟨Z2886,Z6438,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7144,(R u65 Z434 65)⟩,⟨Z1363,(R (R Z4849 u36 36) u100 100),Z7644,Z1363⟩,⟨Z2318,Z5743,Z2318,Z2318⟩,⟨Z3073,(R Z6676 u108 108),Z3073,Z3073⟩⟩,⟨⟨Z695,(R Z4176 u78 78),(R (R Z7243 u82 82) u108 108),Z695⟩,⟨Z1507,(R (R (R Z5154 u36 36) u78 78) u100 100),(R Z7790 u108 108),Z1507⟩,⟨(R u113 Z2527 113),(R Z5994 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z6791 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,Z6944,(R u65 Z26 65)⟩,⟨Z978,(R Z4466 u126 126),(R (R Z7407 u24 24) u88 88),Z978⟩,⟨Z1897,(R Z5328 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z6227 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3739,(R Z7043 u82 82),Z261⟩,⟨Z1171,Z4694,(R (R Z7561 u24 24) u88 88),Z1171⟩,⟨Z2146,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2943 113),Z6518,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3986,(R Z7175 u82 82),(R Z483 u12 12)⟩,⟨Z1396,Z4891,Z7687,Z1396⟩,⟨Z2348,(R (R Z5774 u36 36) u100 100),Z2348,Z2348⟩,⟨Z3112,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z745 79),Z4232,(R Z7262 u82 82),(R u79 Z745 79)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5188 u78 78),(R Z7845 u108 108),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u49 Z2544 49),(R Z6026 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z6810 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z6967,(R u1 Z43 1)⟩,⟨Z1025,(R (R Z4514 u36 36) u100 100),(R (R Z7497 u24 24) u88 88),Z1025⟩,⟨(R u38 Z1943 38),(R (R Z5363 u36 36) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),(R (R Z6354 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R (R Z7086 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1274,(R Z4761 u78 78),Z7585,Z1274⟩,⟨Z2172,(R Z5577 u90 90),Z2172,Z2172⟩,⟨Z2983,Z6578,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z551 79),Z4028,(R Z7200 u82 82),(R u79 Z551 79)⟩,⟨(R u76 Z1437 76),(R (R (R Z5078 u36 36) u78 78) u100 100),(R Z7724 u108 108),(R u76 Z1437 76)⟩,⟨(R u38 Z2368 38),Z5826,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3166 127),(R Z6739 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4298,(R Z7288 u82 82),(R u15 Z767 15)⟩,⟨(R Z1628 u24 24),(R Z5207 u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z6091,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,(R (R Z6843 u68 68) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z6995,(R u65 Z128 65)⟩,⟨Z1072,(R (R Z4568 u36 36) u100 100),(R (R Z7514 u24 24) u88 88),Z1072⟩,⟨(R u104 Z2066 104),(R Z5402 u126 126),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),(R (R Z6387 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3842,Z7105,(R Z374 u24 24)⟩,⟨Z1299,Z4792,Z7619,Z1299⟩,⟨(R Z2236 u108 108),(R (R Z5670 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3023 63),Z6616,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4134 u78 78) u90 90),(R Z7218 u82 82),(R u15 Z630 15)⟩,⟨Z1490,(R (R (R Z5114 u78 78) u90 90) u126 126),(R Z7754 u108 108),Z1490⟩,⟨(R Z2476 u40 40),(R Z5955 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3244 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z875,Z4362,(R (R Z7318 u24 24) u88 88),Z875⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5243,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6151 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z6882 u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R Z6912 u82 82) u108 108),(R u1 Z8 1)⟩,⟨Z960,(R (R Z4420 u90 90) u126 126),Z7385,Z960⟩,⟨(R Z1812 u100 100),Z5295,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2696 u100 100),(R Z6199 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R Z7027 u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4646 u126 126),(R (R (R Z7541 u24 24) u88 88) u108 108),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2133,(R Z5505 u126 126),Z2133,Z2133⟩,⟨(R u104 Z2897 104),Z6455,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7151,(R u65 Z446 65)⟩,⟨Z1371,(R (R Z4862 u36 36) u100 100),Z7651,Z1371⟩,⟨Z2328,(R (R Z5761 u36 36) u100 100),Z2328,Z2328⟩,⟨Z3085,(R Z6686 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z727 15),(R Z4184 u78 78),(R Z7247 u82 82),(R u15 Z727 15)⟩,⟨Z1511,(R Z5167 u78 78),Z7806,Z1511⟩,⟨(R u113 Z2531 113),(R Z6006 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R (R Z6948 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z985,Z4482,Z7419,Z985⟩,⟨(R Z1918 u102 102),(R Z5333 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6279,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z276,Z3759,(R Z7050 u82 82),Z276⟩,⟨(R Z1179 u88 88),(R Z4706 u126 126),(R (R Z7565 u24 24) u88 88),(R Z1179 u88 88)⟩,⟨Z2150,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2953 113),Z6534,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3998,(R (R Z7183 u82 82) u108 108),(R u76 Z500 76)⟩,⟨Z1403,(R Z4900 u126 126),Z7693,Z1403⟩,⟨(R u38 Z2356 38),(R (R Z5779 u36 36) u100 100),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3120 u108 108),(R (R Z6726 u68 68) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4242,(R (R Z7267 u82 82) u108 108),(R u79 Z749 79)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5194 u90 90),Z7850,(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2548 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z6816 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z6973,(R u65 Z68 65)⟩,⟨Z1049,Z4526,(R (R Z7501 u24 24) u88 88),Z1049⟩,⟨Z1989,Z5371,Z1989,Z1989⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6362 u24 24) u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,(R (R Z7091 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z4768,Z7596,(R Z1285 u90 90)⟩,⟨Z2182,(R (R Z5598 u36 36) u100 100),Z2182,Z2182⟩,⟨Z2989,Z6587,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),Z4036,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u76 Z594 76)⟩,⟨(R Z1442 u90 90),(R (R Z5087 u78 78) u126 126),Z7729,(R Z1442 u90 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5838,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3194,(R Z6746 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4306,(R Z7292 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1644,Z5215,Z1644,Z1644⟩,⟨(R u49 Z2606 49),Z6098,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3359,(R Z6853 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z147,Z3642,Z6999,Z147⟩,⟨Z1081,(R (R Z4576 u36 36) u100 100),(R (R Z7519 u24 24) u88 88),Z1081⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5414 u126 126),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z6392 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3854,Z7117,(R (R Z379 u24 24) u40 40)⟩,⟨Z1303,(R Z4814 u90 90),(R Z7624 u108 108),Z1303⟩,⟨Z2241,(R (R Z5709 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6624,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4142 u78 78),(R Z7223 u82 82),(R u79 Z657 79)⟩,⟨Z1494,(R Z5136 u78 78),(R Z7759 u108 108),Z1494⟩,⟨(R u104 Z2494 104),(R Z5960 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3249 127),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z888,(R Z4374 u90 90),Z7331,Z888⟩,⟨Z1712,Z5254,Z1712,Z1712⟩,⟨Z2656,Z6158,Z2656,Z2656⟩,⟨Z3456,Z6891,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z6916 u82 82),(R u1 Z18 1)⟩,⟨Z965,(R (R Z4432 u36 36) u100 100),Z7395,Z965⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨Z2700,(R Z6211 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7032,(R u65 Z238 65)⟩,⟨(R Z1127 u82 82),Z4660,(R (R Z7545 u24 24) u88 88),(R Z1127 u82 82)⟩,⟨Z2137,(R Z5514 u90 90),Z2137,Z2137⟩,⟨Z2912,Z6479,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z3895,(R Z7164 u108 108),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z4866 u36 36) u100 100),Z7665,Z1382⟩,⟨Z2339,(R (R Z5766 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3093,Z6700,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z734 15),Z4194,(R (R Z7252 u82 82) u108 108),(R u15 Z734 15)⟩,⟨Z1515,(R Z5174 u78 78),(R Z7811 u108 108),Z1515⟩,⟨(R u113 Z2535 113),(R Z6014 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R (R Z6953 u24 24) u88 88),Z35⟩,⟨Z1005,Z4496,Z7488,Z1005⟩,⟨(R u38 Z1929 38),(R (R Z5339 u90 90) u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2755,Z6298,Z2755,Z2755⟩⟩,⟨⟨(R Z296 u102 102),Z3763,Z7066,(R Z296 u102 102)⟩,⟨Z1236,(R Z4718 u126 126),Z7569,Z1236⟩,⟨Z2154,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2154,Z2154⟩,⟨Z2961,Z6547,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),Z4006,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u15 Z525 15)⟩,⟨Z1412,(R Z5061 u78 78),(R Z7700 u108 108),Z1412⟩,⟨Z2360,(R (R Z5783 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3124,(R Z6730 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z753 79),Z4254,(R Z7280 u82 82),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5198 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6064,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,(R Z6828 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z6980,(R u1 Z89 1)⟩,⟨Z1057,Z4546,(R (R Z7506 u24 24) u88 88),Z1057⟩,⟨(R u104 Z2006 104),(R (R Z5376 u36 36) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6367 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,Z7096,(R u79 Z341 79)⟩,⟨Z1290,(R (R Z4774 u36 36) u100 100),Z7602,Z1290⟩,⟨(R Z2186 u108 108),(R (R Z5614 u36 36) u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6591,Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4044,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1470,(R (R Z5103 u78 78) u90 90),Z7737,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3200,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z811,Z4318,(R (R Z7308 u24 24) u88 88),Z811⟩,⟨Z1655,(R Z5227 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2621 113),Z6117,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z6860 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,Z7006,(R Z164 u36 36)⟩,⟨Z1085,(R (R Z4582 u36 36) u100 100),(R (R Z7523 u24 24) u88 88),Z1085⟩,⟨Z2084,(R Z5427 u90 90),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3863,Z7131,Z406⟩,⟨Z1307,(R Z4819 u90 90),Z7631,Z1307⟩,⟨Z2254,(R (R Z5713 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u127 Z3051 127),Z6659,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R (R Z4152 u36 36) u78 78) u100 100),(R Z7227 u82 82),(R Z669 u78 78)⟩,⟨Z1499,(R Z5144 u78 78),Z7763,Z1499⟩,⟨(R u49 Z2511 49),(R Z5970 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z6777 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z924,(R (R (R Z4382 u36 36) u90 90) u100 100),Z7343,Z924⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5267 u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2671 u36 36),(R Z6174 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,Z6898,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z6929,(R u65 Z22 65)⟩,⟨Z970,Z4452,(R (R Z7401 u24 24) u88 88),Z970⟩,⟨(R u38 Z1875 38),Z5310,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2719 49),(R Z6219 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3730,(R (R (R Z7039 u24 24) u82 82) u88 88),Z249⟩,⟨(R Z1153 u24 24),Z4680,(R (R (R Z7557 u24 24) u88 88) u108 108),(R Z1153 u24 24)⟩,⟨Z2141,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6494,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z476,Z3963,Z7171,Z476⟩,⟨Z1392,Z4881,(R Z7681 u108 108),Z1392⟩,⟨Z2343,(R (R Z5770 u36 36) u100 100),Z2343,Z2343⟩,⟨Z3101,Z6710,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z741 15),Z4210,(R Z7256 u82 82),(R u15 Z741 15)⟩,⟨Z1519,(R Z5180 u78 78),(R Z7836 u108 108),Z1519⟩,⟨(R u113 Z2540 113),(R Z6018 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,(R (R Z6957 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4504,(R (R Z7492 u24 24) u88 88),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u38 Z1933 38),Z5350,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),Z6338,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z300,Z3769,(R (R Z7082 u24 24) u88 88),Z300⟩,⟨Z1256,(R Z4732 u126 126),Z7577,Z1256⟩,⟨Z2168,(R Z5562 u90 90),Z2168,Z2168⟩,⟨Z2972,Z6558,Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4020,(R Z7192 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,(R Z5069 u78 78),Z7710,Z1427⟩,⟨Z2364,(R (R (R Z5787 u36 36) u100 100) u126 126),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4270,(R (R Z7284 u82 82) u108 108),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5203,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6079,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z6836 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z6990,(R u1 Z104 1)⟩,⟨Z1065,(R (R Z4561 u36 36) u100 100),(R (R Z7510 u24 24) u88 88),Z1065⟩,⟨(R u104 Z2013 104),(R (R Z5380 u36 36) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2815 63),(R (R Z6379 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3831,Z7101,Z349⟩,⟨Z1295,(R Z4785 u90 90),Z7608,Z1295⟩,⟨Z2192,(R Z5649 u126 126),Z2192,Z2192⟩,⟨(R Z3015 u90 90),Z6607,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z618,(R Z4124 u78 78),(R (R (R Z7214 u24 24) u82 82) u88 88),Z618⟩,⟨Z1480,(R (R Z5109 u78 78) u90 90),(R Z7743 u108 108),Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5868 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4346,(R (R Z7314 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5231 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6139,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R (R Z6874 u68 68) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3670,(R Z7011 u108 108),Z194⟩,⟨Z1095,(R (R (R Z4587 u36 36) u100 100) u126 126),(R (R Z7529 u24 24) u88 88),Z1095⟩,⟨Z2108,(R (R Z5454 u36 36) u100 100),Z2108,Z2108⟩,⟨(R (R Z2882 u24 24) u40 40),Z6411,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7137,(R u1 Z415 1)⟩,⟨Z1314,(R Z4823 u90 90),Z7639,Z1314⟩,⟨(R (R Z2267 u12 12) u36 36),Z5734,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3062 127),Z6666,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R Z4170 u78 78),(R Z7236 u82 82),Z691⟩,⟨Z1503,(R (R (R Z5150 u36 36) u78 78) u100 100),Z7768,Z1503⟩,⟨(R u49 Z2522 49),(R Z5982 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3258 127),(R Z6783 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z938,(R Z4396 u90 90),Z7351,Z938⟩,⟨Z1785,(R (R Z5272 u36 36) u100 100),Z1785,Z1785⟩,⟨Z2680,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2680,Z2680⟩,⟨Z3489,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z6908 u82 82),(R u1 Z5 1)⟩,⟨Z950,(R Z4408 u90 90),Z7369,Z950⟩,⟨Z1791,Z5288,Z1791,Z1791⟩,⟨Z2691,(R Z6194 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7024,(R u65 Z221 65)⟩,⟨Z1111,Z4636,(R (R Z7536 u24 24) u88 88),Z1111⟩,⟨Z2122,(R (R Z5471 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u104 Z2888 104),Z6443,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7146,(R u65 Z437 65)⟩,⟨Z1364,Z4855,Z7646,Z1364⟩,⟨Z2319,Z5747,Z2319,Z2319⟩,⟨Z3074,(R Z6678 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z696,(R Z4178 u78 78),(R Z7244 u82 82),Z696⟩,⟨Z1508,(R (R (R Z5155 u36 36) u78 78) u100 100),Z7793,Z1508⟩,⟨(R u113 Z2528 113),(R Z5995 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6792 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z6945,(R u65 Z27 65)⟩,⟨Z979,(R Z4468 u126 126),(R (R Z7408 u24 24) u88 88),Z979⟩,⟨Z1911,(R Z5329 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6230 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3741,(R Z7044 u82 82),(R u38 Z262 38)⟩,⟨Z1174,Z4696,(R (R Z7562 u24 24) u88 88),Z1174⟩,⟨Z2147,(R Z5535 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2946 113),Z6522,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,Z3988,(R Z7176 u82 82),Z484⟩,⟨Z1398,(R Z4893 u126 126),Z7688,Z1398⟩,⟨(R u38 Z2350 38),(R (R Z5775 u36 36) u100 100),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3115,(R Z6719 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z746 79),Z4234,(R Z7263 u82 82),(R u79 Z746 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5189 u78 78) u126 126),(R Z7846 u108 108),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2545 49),(R Z6034 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z6812 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z6968,(R u1 Z44 1)⟩,⟨Z1045,(R (R Z4515 u36 36) u100 100),(R (R Z7498 u24 24) u88 88),Z1045⟩,⟨(R u38 Z1944 38),Z5366,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,(R (R Z6355 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z317 15),Z3794,(R (R Z7087 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1277,(R Z4764 u78 78),Z7586,Z1277⟩,⟨Z2179,(R (R Z5580 u90 90) u126 126),Z2179,Z2179⟩,⟨Z2984,Z6579,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),Z4030,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u79 Z555 79)⟩,⟨Z1438,(R Z5081 u78 78),(R Z7726 u108 108),Z1438⟩,⟨Z2375,(R Z5827 u126 126),Z2375,Z2375⟩,⟨(R Z3175 u126 126),(R Z6740 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z768 15),Z4300,(R Z7289 u82 82),(R u15 Z768 15)⟩,⟨Z1629,(R Z5208 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6094,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R Z6844 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z6996 u108 108),(R u65 Z129 65)⟩,⟨Z1074,(R (R Z4570 u36 36) u100 100),(R (R Z7516 u24 24) u88 88),Z1074⟩,⟨(R u104 Z2076 104),Z5408,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2837 127),(R (R Z6388 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,Z7106,(R (R Z376 u24 24) u40 40)⟩,⟨Z1300,Z4795,Z7620,Z1300⟩,⟨(R Z2237 u108 108),(R (R (R Z5671 u36 36) u100 100) u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),Z6619,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4136 u78 78) u90 90),(R Z7219 u82 82),(R u15 Z632 15)⟩,⟨Z1491,(R (R (R Z5117 u36 36) u78 78) u100 100),Z7755,Z1491⟩,⟨Z2477,(R Z5957 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3245 63),(R (R Z6761 u68 68) u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z885,Z4364,(R (R Z7319 u24 24) u88 88),Z885⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5246 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6154,Z2645,Z2645⟩,⟨Z3452,(R Z6883 u68 68),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R Z6913 u82 82),(R u1 Z9 1)⟩,⟨Z961,Z4424,(R Z7388 u108 108),Z961⟩,⟨(R Z1813 u100 100),Z5296,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2697 u100 100),(R Z6202 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3701,(R Z7028 u108 108),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4648 u126 126),(R (R Z7542 u24 24) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2134,(R Z5508 u126 126),Z2134,Z2134⟩,⟨(R u104 Z2899 104),Z6463,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7158 u108 108),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z4863 u36 36) u100 100),Z7652,Z1375⟩,⟨Z2329,(R (R Z5762 u36 36) u100 100),Z2329,Z2329⟩,⟨Z3086,Z6691,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4186 u78 78) u126 126),(R Z7248 u82 82),(R u15 Z728 15)⟩,⟨Z1512,(R Z5168 u78 78),Z7807,Z1512⟩,⟨(R u113 Z2532 113),(R Z6007 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,(R (R Z6949 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z986,Z4484,Z7442,Z986⟩,⟨(R Z1919 u102 102),(R Z5335 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6280,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z285,Z3760,(R Z7051 u82 82),Z285⟩,⟨(R Z1180 u88 88),(R Z4708 u126 126),(R (R Z7566 u24 24) u88 88),(R Z1180 u88 88)⟩,⟨Z2151,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2955 113),Z6535,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4000,(R Z7185 u82 82),(R (R Z510 u78 78) u90 90)⟩,⟨Z1405,(R Z5057 u78 78),Z7695,Z1405⟩,⟨(R u38 Z2357 38),(R (R Z5780 u36 36) u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3121 u108 108),(R Z6727 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4248,(R Z7268 u82 82),(R u79 Z750 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z5195,Z7852,(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2549 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z6817 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z6974,(R u65 Z70 65)⟩,⟨Z1051,Z4534,(R (R Z7502 u24 24) u88 88),Z1051⟩,⟨(R Z2001 u40 40),(R Z5372 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u126 126),(R (R Z6363 u24 24) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,(R (R Z7092 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z4770 u90 90),Z7599,(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),Z5604,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,Z6588,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z603 76),Z4038,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u76 Z603 76)⟩,⟨Z1447,(R (R Z5088 u78 78) u90 90),Z7731,Z1447⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5849 u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3195,(R Z6747 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z792 79),(R Z4310 u126 126),Z7296,(R u79 Z792 79)⟩,⟨Z1645,(R Z5223 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2608 49),(R Z6102 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R Z6854 u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z153,Z3644,Z7000,Z153⟩,⟨Z1082,(R (R Z4578 u36 36) u100 100),(R (R Z7520 u24 24) u88 88),Z1082⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5419 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z6394 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3858,Z7126,(R u104 Z383 104)⟩,⟨Z1304,(R Z4815 u90 90),(R Z7626 u108 108),Z1304⟩,⟨Z2243,(R (R Z5710 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3045 127),Z6626,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4144 u78 78),(R Z7224 u82 82),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5137 u78 78) u126 126),(R Z7760 u108 108),Z1495⟩,⟨(R u104 Z2495 104),(R (R Z5962 u68 68) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3250 127),(R Z6767 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z889,(R Z4376 u90 90),Z7332,Z889⟩,⟨(R Z1736 u36 36),(R (R Z5258 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,Z6159,Z2665,Z2665⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z6917,(R u65 Z19 65)⟩,⟨Z966,Z4444,Z7397,Z966⟩,⟨Z1871,Z5307,Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3725,Z7033,(R u65 Z239 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4668,(R (R (R Z7552 u24 24) u88 88) u108 108),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2138,(R Z5515 u90 90),Z2138,Z2138⟩,⟨(R u49 Z2914 49),Z6482,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,Z3911,(R Z7165 u108 108),Z455⟩,⟨Z1388,(R (R (R Z4867 u36 36) u100 100) u126 126),(R Z7673 u108 108),Z1388⟩,⟨Z2340,(R (R (R Z5767 u36 36) u100 100) u126 126),Z2340,Z2340⟩,⟨Z3094,Z6702,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z737 15),(R Z4198 u90 90),(R Z7253 u82 82),(R u15 Z737 15)⟩,⟨Z1516,(R (R Z5177 u78 78) u126 126),Z7813,Z1516⟩,⟨(R u113 Z2536 113),(R Z6015 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R (R Z6954 u24 24) u88 88) u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4498,(R (R Z7489 u24 24) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1930 38),Z5341,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2756 38),Z6306,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3764,(R (R Z7068 u24 24) u88 88),(R (R Z297 u78 78) u102 102)⟩,⟨Z1238,(R Z4720 u126 126),Z7570,Z1238⟩,⟨Z2155,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2155,Z2155⟩,⟨Z2965,(R Z6551 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4010 u36 36) u100 100),(R Z7189 u82 82),(R u15 Z530 15)⟩,⟨(R Z1418 u12 12),(R Z5062 u78 78),Z7701,(R Z1418 u12 12)⟩,⟨Z2361,(R (R Z5784 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4258 u90 90),(R Z7281 u82 82),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5200,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6070,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z6829 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z6981,(R u1 Z90 1)⟩,⟨Z1058,(R Z4550 u126 126),(R (R (R Z7507 u24 24) u88 88) u108 108),Z1058⟩,⟨(R u104 Z2007 104),(R (R Z5377 u36 36) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z6370 u24 24) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z3827,Z7097,(R u79 Z343 79)⟩,⟨Z1292,Z4777,Z7604,Z1292⟩,⟨(R Z2188 u108 108),(R (R Z5615 u36 36) u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3012 u126 126),Z6594,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4046 u126 126),(R (R (R Z7211 u24 24) u82 82) u88 88),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1471,(R (R Z5104 u78 78) u90 90),Z7739,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5856 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3201,(R (R Z6751 u68 68) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4322,(R (R Z7309 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5228 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z6119,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z6861 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3661,Z7007,(R (R Z165 u12 12) u36 36)⟩,⟨Z1086,(R (R Z4584 u36 36) u100 100),(R (R (R Z7526 u24 24) u88 88) u108 108),Z1086⟩,⟨Z2104,(R (R Z5430 u90 90) u126 126),Z2104,Z2104⟩,⟨Z2855,(R (R Z6399 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3864,(R Z7132 u108 108),(R u1 Z408 1)⟩,⟨Z1308,(R Z4820 u90 90),Z7632,Z1308⟩,⟨(R Z2263 u36 36),(R (R Z5714 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3056 127),Z6660,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4158 u78 78),(R Z7230 u82 82),Z688⟩,⟨Z1500,(R Z5146 u78 78),Z7764,Z1500⟩,⟨(R u49 Z2514 49),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z6778 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z927,(R (R (R Z4383 u36 36) u90 90) u100 100),Z7345,Z927⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5269 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2672 u36 36),(R Z6175 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,Z6900,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z6931,(R u65 Z23 65)⟩,⟨Z972,Z4456,(R (R Z7402 u24 24) u88 88),Z972⟩,⟨(R u38 Z1879 38),(R Z5312 u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2727 113),(R Z6222 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3732,(R Z7040 u82 82),(R u38 Z251 38)⟩,⟨(R Z1154 u24 24),Z4684,(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z1154 u24 24)⟩,⟨Z2142,(R Z5526 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6498,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,(R Z3978 u78 78),Z7172,Z478⟩,⟨Z1393,(R Z4882 u126 126),Z7682,Z1393⟩,⟨Z2344,(R (R Z5771 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3106,(R Z6713 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4214 u36 36) u100 100),(R Z7257 u82 82),(R u79 Z742 79)⟩,⟨Z1520,(R (R Z5182 u78 78) u126 126),Z7839,Z1520⟩,⟨Z2541,(R Z6019 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z6806 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R (R Z6958 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4508,(R (R Z7493 u24 24) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1934 38),Z5352,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2768,Z6346,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z302 15),Z3771,(R (R Z7083 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1259,(R Z4751 u78 78),Z7580,Z1259⟩,⟨Z2169,(R (R Z5565 u90 90) u126 126),Z2169,Z2169⟩,⟨Z2977,Z6563,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4022,(R Z7194 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5071 u78 78),Z7711,(R u76 Z1428 76)⟩,⟨(R u38 Z2365 38),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3163 127),(R Z6735 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4282,(R (R Z7285 u82 82) u108 108),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5204,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6083 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R Z6837 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z113,Z3619,Z6991,Z113⟩,⟨Z1069,(R (R Z4562 u36 36) u100 100),(R (R Z7511 u24 24) u88 88),Z1069⟩,⟨Z2029,(R (R (R Z5381 u36 36) u100 100) u126 126),Z2029,Z2029⟩,⟨(R u63 Z2823 63),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z353,Z3832,(R Z7102 u108 108),Z353⟩,⟨Z1296,Z4788,Z7609,Z1296⟩,⟨Z2198,(R (R Z5653 u36 36) u100 100),Z2198,Z2198⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6611 u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4126 u78 78),(R Z7215 u82 82),(R u15 Z619 15)⟩,⟨Z1481,(R (R Z5110 u78 78) u90 90),Z7744,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5870 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4348,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5232 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6140,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R (R Z6876 u68 68) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3675,Z7012,(R u1 Z200 1)⟩,⟨Z1096,(R (R (R Z4588 u36 36) u100 100) u126 126),(R (R Z7530 u24 24) u88 88),Z1096⟩,⟨Z2109,(R (R Z5465 u36 36) u100 100),Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),Z6414,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R Z7140 u108 108),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z4825 u90 90) u126 126),Z7640,Z1341⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5737 u126 126),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,(R Z4172 u78 78),(R Z7237 u82 82),Z692⟩,⟨Z1504,(R (R (R Z5151 u36 36) u78 78) u100 100),Z7774,Z1504⟩,⟨(R u49 Z2524 49),(R Z5986 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R Z6784 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,(R Z4400 u90 90),Z7352,Z940⟩,⟨(R Z1786 u36 36),(R (R Z5273 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2682,(R Z6182 u82 82),Z2682,Z2682⟩,⟨Z3491,(R Z6904 u82 82),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z6909 u82 82),(R u1 Z6 1)⟩,⟨Z951,(R Z4410 u90 90),Z7375,Z951⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨(R Z2694 u100 100),(R Z6195 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,Z7025,(R u65 Z225 65)⟩,⟨Z1112,Z4638,(R (R Z7537 u24 24) u88 88),Z1112⟩,⟨Z2130,(R (R (R Z5472 u36 36) u100 100) u126 126),Z2130,Z2130⟩,⟨(R u104 Z2891 104),Z6446,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7147 u108 108),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z4860 u36 36) u100 100),(R Z7647 u108 108),Z1366⟩,⟨Z2326,Z5748,Z2326,Z2326⟩,⟨Z3082,(R Z6679 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z697,(R Z4180 u78 78),(R Z7245 u82 82),Z697⟩,⟨Z1509,(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),Z7794,Z1509⟩,⟨(R u113 Z2529 113),(R Z5998 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R (R Z6946 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z980,Z4470,(R (R Z7409 u24 24) u88 88),Z980⟩,⟨Z1912,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3756,(R Z7045 u82 82),(R u38 Z263 38)⟩,⟨(R Z1176 u88 88),Z4698,(R (R Z7563 u24 24) u88 88),(R Z1176 u88 88)⟩,⟨Z2148,(R Z5538 u90 90),Z2148,Z2148⟩,⟨(R u113 Z2947 113),Z6526,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z3994 u90 90),(R Z7177 u82 82),(R Z485 u12 12)⟩,⟨Z1399,Z4896,Z7689,Z1399⟩,⟨Z2351,(R (R Z5777 u36 36) u100 100),Z2351,Z2351⟩,⟨(R Z3118 u108 108),(R Z6721 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4238,(R Z7264 u82 82),(R u79 Z747 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R Z5192 u78 78) u126 126),(R Z7847 u108 108),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2546 49),(R Z6035 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u126 126),(R Z6814 u68 68),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z6970,(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4516 u36 36) u100 100),(R (R Z7499 u24 24) u88 88),Z1046⟩,⟨(R (R u38 Z1950 38) u40 40),Z5369,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2783,(R (R Z6358 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z320 15),Z3797,(R (R Z7089 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4766 u78 78),Z7587,(R Z1282 u90 90)⟩,⟨Z2180,(R (R Z5583 u90 90) u126 126),Z2180,Z2180⟩,⟨Z2986,(R Z6582 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4032,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u79 Z556 79)⟩,⟨(R u76 Z1439 76),(R Z5083 u78 78),Z7727,(R u76 Z1439 76)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5833,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3182,(R (R Z6743 u68 68) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4302,(R Z7290 u82 82),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1630 u24 24),Z5211,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6095,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R Z6846 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z6997,(R u65 Z130 65)⟩,⟨Z1075,(R (R Z4572 u36 36) u100 100),(R (R (R Z7517 u24 24) u88 88) u108 108),Z1075⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5411 u126 126),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3848,Z7107,(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R Z4798 u126 126),Z7622,Z1301⟩,⟨(R Z2238 u108 108),Z5700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),Z6622,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4138 u78 78),(R Z7221 u82 82),(R u15 Z634 15)⟩,⟨Z1492,(R Z5127 u78 78),Z7757,Z1492⟩,⟨(R Z2478 u40 40),(R Z5958 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z886,(R Z4366 u126 126),Z7321,Z886⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5247,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6155,Z2647,Z2647⟩,⟨Z3454,(R Z6884 u82 82),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z6914 u82 82),(R u1 Z12 1)⟩,⟨Z963,Z4426,Z7393,Z963⟩,⟨(R Z1814 u100 100),(R Z5297 u126 126),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2698 u100 100),(R Z6203 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7029 u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4652,(R (R Z7543 u24 24) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2135,(R Z5509 u90 90),Z2135,Z2135⟩,⟨(R u104 Z2902 104),(R Z6474 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7159,(R u65 Z449 65)⟩,⟨Z1376,(R (R Z4864 u36 36) u100 100),Z7659,Z1376⟩,⟨Z2330,(R (R Z5763 u36 36) u100 100),Z2330,Z2330⟩,⟨Z3087,Z6694,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4188 u78 78) u126 126),(R Z7249 u82 82),(R u15 Z731 15)⟩,⟨Z1513,(R Z5170 u78 78),(R Z7808 u108 108),Z1513⟩,⟨(R u113 Z2533 113),(R (R Z6010 u68 68) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z6950 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z990,Z4488,Z7458,Z990⟩,⟨(R Z1920 u102 102),(R Z5336 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,(R (R Z6294 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z294 u78 78),Z3761,(R Z7052 u82 82),(R Z294 u78 78)⟩,⟨Z1181,Z4712,Z7567,Z1181⟩,⟨Z2152,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2956 113),Z6539,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4002,(R Z7186 u82 82),Z512⟩,⟨Z1407,(R (R Z5059 u78 78) u90 90),Z7696,Z1407⟩,⟨Z2358,(R (R Z5781 u36 36) u100 100),Z2358,Z2358⟩,⟨(R Z3122 u108 108),(R Z6728 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4250 u126 126),(R Z7270 u82 82),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5196,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6826 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3602,Z6976,(R (R Z87 u68 68) u82 82)⟩,⟨Z1052,Z4539,(R (R Z7503 u24 24) u88 88),Z1052⟩,⟨(R Z2002 u40 40),(R (R Z5374 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2802 u102 102),(R (R Z6364 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3813,(R (R Z7093 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1287,Z4771,(R Z7600 u108 108),Z1287⟩,⟨(R Z2184 u108 108),(R (R Z5610 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,Z6589,Z2991,Z2991⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4040,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1452,(R (R (R Z5092 u36 36) u78 78) u100 100),Z7732,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,(R (R Z6748 u68 68) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z793 79),(R Z4312 u126 126),Z7305,(R u79 Z793 79)⟩,⟨(R Z1653 u88 88),(R Z5224 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R Z6857 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3647,Z7001,(R Z162 u12 12)⟩,⟨Z1083,(R (R Z4580 u36 36) u100 100),(R (R Z7521 u24 24) u88 88),Z1083⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3860,Z7127,(R u104 Z394 104)⟩,⟨Z1305,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7627,Z1305⟩,⟨Z2245,(R (R Z5711 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u127 Z3049 127),Z6628,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4146 u78 78),(R Z7225 u82 82),(R u79 Z659 79)⟩,⟨Z1496,(R (R (R Z5138 u36 36) u78 78) u100 100),(R Z7761 u108 108),Z1496⟩,⟨(R Z2503 u108 108),(R (R Z5963 u68 68) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),(R Z6768 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,(R Z4378 u90 90),Z7340,Z917⟩,⟨Z1758,Z5261,Z1758,Z1758⟩,⟨(R Z2668 u36 36),Z6163,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z6895,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R Z6918 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z967,Z4448,(R (R Z7399 u24 24) u88 88),Z967⟩,⟨(R u38 Z1873 38),Z5308,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2706 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3726,Z7035,Z244⟩,⟨Z1129,(R Z4672 u126 126),(R (R Z7555 u24 24) u88 88),Z1129⟩,⟨Z2139,(R Z5517 u90 90),Z2139,Z2139⟩,⟨(R u49 Z2917 49),Z6483,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,Z3927,(R Z7166 u108 108),Z459⟩,⟨Z1389,Z4877,Z7677,Z1389⟩,⟨Z2341,(R (R Z5768 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3096,Z6703,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z738 15),Z4202,(R Z7254 u82 82),(R u15 Z738 15)⟩,⟨Z1517,(R Z5178 u78 78),Z7817,Z1517⟩,⟨(R u113 Z2537 113),(R Z6016 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R (R Z6955 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4500,(R (R Z7490 u24 24) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z5342 u36 36) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2761 38),Z6311,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3765,Z7069,(R (R Z298 u78 78) u102 102)⟩,⟨Z1247,(R Z4726 u126 126),Z7572,Z1247⟩,⟨Z2156,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2156,Z2156⟩,⟨Z2966,Z6555,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4012 u36 36) u100 100),(R Z7190 u82 82),(R u15 Z531 15)⟩,⟨Z1425,(R (R (R Z5063 u36 36) u78 78) u100 100),Z7706,Z1425⟩,⟨(R u38 Z2362 38),(R (R (R Z5785 u36 36) u100 100) u126 126),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),(R Z6732 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4262,(R Z7282 u82 82),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5201,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6071,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R (R Z6834 u68 68) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z6983,(R u1 Z91 1)⟩,⟨Z1063,(R (R Z4558 u36 36) u100 100),(R (R Z7508 u24 24) u88 88),Z1063⟩,⟨(R u104 Z2009 104),(R (R Z5378 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,(R (R Z6371 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7098,(R u79 Z344 79)⟩,⟨Z1293,Z4781,Z7606,Z1293⟩,⟨Z2189,(R (R (R Z5616 u36 36) u100 100) u126 126),Z2189,Z2189⟩,⟨(R (R Z3013 u90 90) u126 126),Z6595,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4048 u126 126),(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1478,(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100),Z7740,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5857,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3202,(R (R Z6752 u68 68) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4326,(R (R Z7310 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),(R Z5229 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),Z6131,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3403,(R Z6862 u68 68),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3665,Z7008,(R (R Z166 u12 12) u36 36)⟩,⟨Z1093,(R (R (R Z4585 u36 36) u100 100) u126 126),(R (R Z7527 u24 24) u88 88),Z1093⟩,⟨Z2105,Z5439,Z2105,Z2105⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),Z3866,Z7133,(R u1 Z411 1)⟩,⟨Z1310,(R Z4821 u90 90),Z7633,Z1310⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5715 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3057 127),Z6662,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R Z4164 u78 78),(R Z7234 u82 82),Z689⟩,⟨Z1501,(R (R Z5147 u78 78) u126 126),Z7765,Z1501⟩,⟨(R u49 Z2515 49),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7349,Z935⟩,⟨(R Z1763 u102 102),(R (R Z5270 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2673 u36 36),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3467,(R Z6901 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R Z6932 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z973,Z4462,(R (R Z7403 u24 24) u88 88),Z973⟩,⟨(R u38 Z1880 38),(R (R Z5317 u36 36) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2731 113),(R Z6223 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3733,(R Z7041 u82 82),(R u38 Z256 38)⟩,⟨Z1167,Z4688,(R (R (R Z7559 u24 24) u88 88) u108 108),Z1167⟩,⟨Z2144,(R Z5528 u90 90),Z2144,Z2144⟩,⟨Z2935,Z6510,Z2935,Z2935⟩⟩,⟨⟨(R Z481 u12 12),(R Z3980 u78 78),(R Z7173 u82 82),(R Z481 u12 12)⟩,⟨Z1394,Z4889,Z7684,Z1394⟩,⟨Z2345,(R (R Z5772 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3108,(R (R Z6714 u68 68) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4215 u36 36) u100 100),(R (R Z7260 u82 82) u108 108),(R u79 Z743 79)⟩,⟨Z1522,(R Z5185 u78 78),(R Z7843 u108 108),Z1522⟩,⟨(R u49 Z2542 49),(R Z6022 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z6807 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z6959,(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4510 u126 126),(R (R Z7495 u24 24) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1941 38),(R (R Z5353 u36 36) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2769 38),(R (R Z6350 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R (R Z7084 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1260,(R (R Z4754 u78 78) u90 90),(R Z7583 u108 108),Z1260⟩,⟨Z2170,(R Z5573 u90 90),Z2170,Z2170⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4024,(R (R Z7197 u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1429,(R (R Z5072 u78 78) u126 126),Z7720,Z1429⟩,⟨(R u38 Z2366 38),(R Z5822 u126 126),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3164 127),(R Z6736 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4284,(R (R Z7286 u82 82) u108 108),(R u15 Z762 15)⟩,⟨Z1606,Z5205,Z1606,Z1606⟩,⟨(R Z2593 u82 82),Z6087,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3341,(R Z6838 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z6992,(R u65 Z126 65)⟩,⟨Z1070,(R (R Z4564 u36 36) u100 100),(R (R Z7512 u24 24) u88 88),Z1070⟩,⟨(R u104 Z2064 104),Z5391,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2824 63),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3837,Z7103,Z354⟩,⟨Z1297,(R (R Z4789 u36 36) u100 100),Z7611,Z1297⟩,⟨Z2229,(R Z5662 u126 126),Z2229,Z2229⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6612 u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4128 u78 78),(R Z7216 u82 82),(R u15 Z621 15)⟩,⟨Z1482,(R (R Z5111 u78 78) u90 90),Z7746,Z1482⟩,⟨Z2454,(R Z5872 u126 126),Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4350,(R (R Z7316 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5234 u90 90) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R Z6880 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3680,Z7014,(R u1 Z201 1)⟩,⟨(R Z1097 u24 24),Z4628,(R (R Z7533 u24 24) u88 88),(R Z1097 u24 24)⟩,⟨Z2110,(R (R Z5466 u36 36) u100 100),Z2110,Z2110⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6430 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7142,(R u1 Z426 1)⟩,⟨Z1343,Z4847,Z7642,Z1343⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨Z3068,Z6670,Z3068,Z3068⟩⟩,⟨⟨Z693,(R Z4174 u78 78),(R Z7238 u82 82),Z693⟩,⟨Z1505,(R (R (R Z5152 u36 36) u78 78) u100 100),Z7775,Z1505⟩,⟨(R u113 Z2525 113),(R Z5990 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,(R Z4402 u90 90),(R Z7357 u108 108),Z941⟩,⟨(R Z1787 u36 36),(R (R Z5274 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z6186 u82 82),Z2684,Z2684⟩,⟨Z3493,(R Z6905 u82 82),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36690 ok36690)
